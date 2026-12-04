const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const runtime = @import("../kernel/value.zig");
const codec = @import("json_codec.zig");
const Source = @import("../frontend/bundle.zig").Source;
const Span = @import("../ir/span.zig").Span;
const Allocator = std.mem.Allocator;

pub const Purpose = enum { normal, witness, shrink, setup };

const Field = struct {
    name: ir.SymId,
    varied: bool = false,
};
const BranchKey = struct {
    action: ir.SymId,
    branch: eval.Branch,
};

/// Accumulates coverage for one named machine during a caller's verification run.
pub const Run = struct {
    module: *const ir.CoreModule,
    machine: ir.MachineMetadata,
    allocator: Allocator,
    first_memory: std.heap.ArenaAllocator,
    actions: []const ir.Constructor,
    action_counts: []u64,
    branches: std.AutoArrayHashMapUnmanaged(BranchKey, u64) = .empty,
    fields: []Field,
    first: ?runtime.Value = null,
    snapshots: u64 = 0,

    pub fn init(module: *const ir.CoreModule, allocator: Allocator, name: []const u8) codec.Error!Run {
        const machine = try codec.machine(module, name);
        const state = module.types.items[@backingInt(machine.state_type)];
        const action = module.types.items[@backingInt(machine.action_type)];
        const state_decl = module.type_decls.items[state.decl orelse return error.InvalidValue];
        const action_decl = module.type_decls.items[action.decl orelse return error.InvalidValue];
        const fields = try allocator.alloc(Field, state_decl.fields.len);
        errdefer allocator.free(fields);
        for (fields, state_decl.fields) |*field, definition| field.* = .{ .name = definition.name };
        const counts = try allocator.alloc(u64, action_decl.constructors.len);
        @memset(counts, 0);
        return .{
            .module = module,
            .machine = machine,
            .allocator = allocator,
            .first_memory = .init(allocator),
            .actions = action_decl.constructors,
            .action_counts = counts,
            .fields = fields,
        };
    }

    pub fn deinit(self: *Run) void {
        self.first_memory.deinit();
        self.allocator.free(self.action_counts);
        self.allocator.free(self.fields);
        self.branches.deinit(self.allocator);
    }

    /// Credit only after receiving a valid observation for the staged action.
    /// The verdict may still report a divergence. The observed value is used
    /// solely for variation and never becomes the model successor.
    pub fn observe(self: *Run, action: ir.SymId, branches: []const eval.Branch, observation: codec.Observation) codec.Error!void {
        const snapshot = switch (observation) {
            .accepted => |state| state,
            .rejected => |rejected| rejected.state,
            .host_crash => return,
        };
        const index = for (self.actions, 0..) |candidate, index| {
            if (candidate.name == action) break index;
        } else return error.InvalidValue;
        try self.branches.ensureUnusedCapacity(self.allocator, branches.len);
        if (self.first == null) {
            if (snapshot) |state| {
                errdefer _ = self.first_memory.reset(.free_all);
                self.first = try state.clone(&self.first_memory);
            }
        }

        self.action_counts[index] +|= 1;
        for (branches) |branch| {
            const hit = self.branches.getOrPutAssumeCapacity(.{ .action = action, .branch = branch });
            if (!hit.found_existing) hit.value_ptr.* = 0;
            hit.value_ptr.* +|= 1;
        }

        if (snapshot) |state| {
            self.snapshots +|= 1;
            const first = self.first.?;
            for (self.fields) |*field| {
                field.varied = field.varied or !first.field(field.name).?.eql(state.field(field.name).?);
            }
        }
    }

    pub fn writeReport(self: *const Run, sources: []const Source, writer: *std.Io.Writer) codec.Error!void {
        var json: std.json.Stringify = .{ .writer = writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("machine");
        try json.write(self.module.interner.get(self.machine.name));
        try json.objectField("snapshots");
        try json.write(self.snapshots);

        try json.objectField("actions");
        try json.beginArray();
        for (self.actions, self.action_counts) |action, count| {
            try json.write(.{ .name = self.actionName(action.name), .span = sourceSpan(sources, action.span), .count = count });
        }
        try json.endArray();

        try json.objectField("branches");
        try json.beginArray();
        for (self.branches.keys(), self.branches.values()) |key, count| {
            const branch = key.branch;
            const declaration = self.module.signatures.items[@backingInt(branch.declaration)];
            try json.write(.{
                .action = self.actionName(key.action),
                .declaration = self.module.interner.get(declaration.name),
                .span = sourceSpan(sources, branch.span),
                .kind = @tagName(branch.kind),
                .outcome = branch.outcome,
                .count = count,
            });
        }
        try json.endArray();

        try json.objectField("fields");
        try json.beginArray();
        for (self.fields) |field| {
            try json.beginObject();
            try json.objectField("name");
            try json.write(self.module.interner.get(field.name));
            try json.objectField("varied");
            try json.write(field.varied);
            try json.objectField("first");
            if (self.first) |first| {
                try codec.writeValue(&json, self.module, self.allocator, first.field(field.name).?);
            } else {
                try json.write(null);
            }
            try json.endObject();
        }
        try json.endArray();
        try json.endObject();
    }

    fn actionName(self: *const Run, symbol: ir.SymId) []const u8 {
        return codec.shortName(self.module.interner.get(symbol));
    }
};

const SourceSpan = struct { source: []const u8, start: u32, end: u32 };

fn sourceSpan(sources: []const Source, span: ?Span) ?SourceSpan {
    const location = span orelse return null;
    const source = @backingInt(location.source);
    if (source >= sources.len) return null;
    return .{ .source = sources[source].name, .start = location.start, .end = location.end };
}
