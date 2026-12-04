const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const runtime = @import("../kernel/value.zig");
const codec = @import("json_codec.zig");
const premise = @import("premise.zig");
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
    target_memory: std.heap.ArenaAllocator,
    targets: []premise.Target,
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
        errdefer allocator.free(counts);
        @memset(counts, 0);
        var target_memory: std.heap.ArenaAllocator = .init(allocator);
        errdefer target_memory.deinit();
        const targets = try premise.compile(module, target_memory.allocator(), machine, action_decl.constructors);
        return .{
            .module = module,
            .machine = machine,
            .allocator = allocator,
            .first_memory = .init(allocator),
            .target_memory = target_memory,
            .targets = targets,
            .actions = action_decl.constructors,
            .action_counts = counts,
            .fields = fields,
        };
    }

    pub fn deinit(self: *Run) void {
        self.first_memory.deinit();
        self.target_memory.deinit();
        self.allocator.free(self.action_counts);
        self.allocator.free(self.fields);
        self.branches.deinit(self.allocator);
    }

    /// Credit only after receiving a valid observation for the staged action.
    /// The verdict may still report a divergence. The observed value is used
    /// solely for variation and never becomes the model successor.
    pub fn observe(self: *Run, action: runtime.Value, pre_state: runtime.Value, branches: []const eval.Branch, observation: codec.Observation) codec.Error!void {
        const snapshot = switch (observation) {
            .accepted => |state| state,
            .rejected => |rejected| rejected.state,
            .host_crash => return,
        };
        const index = for (self.actions, 0..) |candidate, index| {
            if (candidate.name == action.variant.name) break index;
        } else return error.InvalidValue;
        var memory: std.heap.ArenaAllocator = .init(self.allocator);
        defer memory.deinit();
        const statuses = try self.evaluateTargets(memory.allocator(), action, pre_state);
        try self.branches.ensureUnusedCapacity(self.allocator, branches.len);
        if (self.first == null) {
            if (snapshot) |state| {
                errdefer _ = self.first_memory.reset(.free_all);
                self.first = try state.clone(&self.first_memory);
            }
        }

        self.action_counts[index] +|= 1;
        for (branches) |branch| {
            const hit = self.branches.getOrPutAssumeCapacity(.{ .action = action.variant.name, .branch = branch });
            if (!hit.found_existing) hit.value_ptr.* = 0;
            hit.value_ptr.* +|= 1;
        }

        self.creditTargets(statuses);

        if (snapshot) |state| {
            self.snapshots +|= 1;
            const first = self.first.?;
            for (self.fields) |*field| {
                field.varied = field.varied or !first.field(field.name).?.eql(state.field(field.name).?);
            }
        }
    }

    pub fn observeWitness(self: *Run, action: runtime.Value, pre_state: runtime.Value) codec.Error!void {
        var memory: std.heap.ArenaAllocator = .init(self.allocator);
        defer memory.deinit();
        self.creditTargets(try self.evaluateTargets(memory.allocator(), action, pre_state));
    }

    const Credit = enum { miss, hit, unavailable };

    fn evaluateTargets(self: *const Run, scratch: Allocator, action: runtime.Value, pre_state: runtime.Value) codec.Error![]const Credit {
        const statuses = try scratch.alloc(Credit, self.targets.len);
        for (self.targets, statuses) |target, *status| {
            const hit = target.observe(self.module, scratch, pre_state, action) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    status.* = .unavailable;
                    continue;
                },
            };
            status.* = if (hit) .hit else .miss;
        }
        return statuses;
    }

    fn creditTargets(self: *Run, statuses: []const Credit) void {
        for (self.targets, statuses) |*target, status| switch (status) {
            .hit => target.count +|= 1,
            .unavailable => target.unsupported = .evaluation_failed,
            .miss => {},
        };
    }

    pub fn writeReport(self: *const Run, sources: []const Source, writer: *std.Io.Writer) codec.Error!void {
        return self.writeReportRequired(sources, &.{}, writer);
    }

    pub fn writeReportRequired(self: *const Run, sources: []const Source, required: []const []const u8, writer: *std.Io.Writer) codec.Error!void {
        var json: std.json.Stringify = .{ .writer = writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("machine");
        try json.write(self.module.interner.get(self.machine.name));
        try json.objectField("contract_id");
        const identity = contractId(sources);
        try json.write(identity[0..]);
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
        try json.objectField("targets");
        try json.beginArray();
        for (self.targets) |target| {
            try json.write(.{
                .name = self.module.interner.get(target.law.name),
                .span = sourceSpan(sources, target.law.span),
                .action = if (target.call) |call| self.actionName(call.action) else null,
                .eligibility = if (target.unsupported != null) "unsupported" else "eligible",
                .reason = target.unsupported,
                .count = target.count,
            });
        }
        try json.endArray();

        var met = true;
        try json.objectField("requirements");
        try json.beginArray();
        for (required) |name| {
            const target = for (self.targets) |entry| {
                if (std.mem.eql(u8, self.module.interner.get(entry.law.name), name)) break entry;
            } else null;
            const status: []const u8 = if (target) |entry|
                if (entry.unsupported != null) "unsupported" else if (entry.count == 0) "unhit" else "hit"
            else
                "unknown";
            met = met and std.mem.eql(u8, status, "hit");
            try json.write(.{
                .name = name,
                .status = status,
                .span = if (target) |entry| sourceSpan(sources, entry.law.span) else null,
                .reason = if (target) |entry| entry.unsupported else null,
                .count = if (target) |entry| entry.count else null,
            });
        }
        try json.endArray();
        try json.objectField("requirements_met");
        try json.write(met);
        try json.endObject();
    }

    fn actionName(self: *const Run, symbol: ir.SymId) []const u8 {
        return codec.shortName(self.module.interner.get(symbol));
    }
};

pub fn contractId(sources: []const Source) [64]u8 {
    var hash = std.crypto.hash.sha2.Sha256.init(.{});
    for (sources) |source| {
        var length: [8]u8 = undefined;
        std.mem.writeInt(u64, &length, source.text.len, .little);
        hash.update(&length);
        hash.update(source.text);
    }
    return std.fmt.bytesToHex(hash.finalResult(), .lower);
}

const SourceSpan = struct { source: []const u8, start: u32, end: u32 };

fn sourceSpan(sources: []const Source, span: ?Span) ?SourceSpan {
    const location = span orelse return null;
    const source = @backingInt(location.source);
    if (source >= sources.len) return null;
    return .{ .source = sources[source].name, .start = location.start, .end = location.end };
}
