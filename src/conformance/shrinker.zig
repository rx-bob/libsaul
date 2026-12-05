const std = @import("std");
const ir = @import("../ir/core.zig");
const codec = @import("json_codec.zig");
const generator = @import("generator.zig");
const Value = codec.Value;

pub const ShrinkSession = struct {
    allocator: std.mem.Allocator,
    scratch: std.heap.ArenaAllocator,
    module: *ir.CoreModule,
    machine: ir.MachineMetadata,
    smallest: []u8,
    pending: ?[]const u8 = null,
    phase: enum { delete, numeric, done } = .delete,
    deletion_size: usize,
    deletion_offset: usize = 0,
    numeric_index: usize = 0,
    numeric_phase: enum { zero, boundary, bisect } = .zero,
    low: u64 = 0,
    candidate_magnitude: u64 = 0,
    numeric_floor: u64 = 0,

    pub fn start(module: *ir.CoreModule, allocator: std.mem.Allocator, name: []const u8, trace_json: []const u8) codec.Error!ShrinkSession {
        const machine = try codec.machine(module, name);
        var scratch = std.heap.ArenaAllocator.init(allocator);
        errdefer scratch.deinit();
        const scratch_allocator = scratch.allocator();
        const trace = try load(module, scratch_allocator, machine, trace_json);
        const initial = try encodeCandidate(module, allocator, scratch_allocator, machine, trace.init_args, trace.actions);
        _ = scratch.reset(.retain_capacity);
        return .{
            .allocator = allocator,
            .scratch = scratch,
            .module = module,
            .machine = machine,
            .smallest = initial.json,
            .deletion_size = initial.steps,
        };
    }

    pub fn deinit(self: *ShrinkSession) void {
        self.scratch.deinit();
        self.allocator.free(self.smallest);
    }

    pub fn best(self: *const ShrinkSession) []const u8 {
        return self.smallest;
    }

    pub fn next(self: *ShrinkSession) codec.Error!?[]const u8 {
        if (self.pending) |candidate| return candidate;
        if (self.phase == .done) return null;
        _ = self.scratch.reset(.retain_capacity);
        const allocator = self.scratch.allocator();
        var trace = try load(self.module, allocator, self.machine, self.smallest);
        while (self.phase == .delete) {
            if (self.deletion_size == 0 or trace.actions.len == 0) {
                self.phase = .numeric;
                break;
            }
            if (self.deletion_offset >= trace.actions.len) {
                self.deletion_size /= 2;
                self.deletion_offset = 0;
                continue;
            }
            const end = @min(self.deletion_offset + self.deletion_size, trace.actions.len);
            const reduced = try std.mem.concat(allocator, Value, &.{
                trace.actions[0..self.deletion_offset], trace.actions[end..],
            });
            return try self.propose(allocator, trace.init_args, reduced);
        }
        while (self.phase == .numeric) {
            const target = numericAt(self.module, self.machine, &trace, self.numeric_index) orelse {
                self.phase = .done;
                break;
            };
            const magnitude = magnitudeOf(target.value.*);
            self.numeric_floor = target.floor();
            const low = @max(self.low, self.numeric_floor);
            if (magnitude <= self.numeric_floor) {
                self.advanceNumber();
                continue;
            }
            switch (self.numeric_phase) {
                .zero => self.candidate_magnitude = self.numeric_floor,
                .boundary => {
                    const value = try self.boundary(allocator, trace) orelse {
                        self.numeric_phase = .bisect;
                        continue;
                    };
                    if (value <= low or value >= magnitude) {
                        self.numeric_phase = .bisect;
                        continue;
                    }
                    self.candidate_magnitude = value;
                },
                .bisect => {
                    if (low >= magnitude - 1) {
                        self.advanceNumber();
                        continue;
                    }
                    self.candidate_magnitude = low + (magnitude - low) / 2;
                },
            }
            target.value.* = withMagnitude(target.value.*, self.candidate_magnitude);
            return try self.propose(allocator, trace.init_args, trace.actions);
        }
        return null;
    }

    pub fn report(self: *ShrinkSession, still_failing: bool) codec.Error!void {
        const candidate = self.pending orelse return;
        if (still_failing) {
            const copy = try self.allocator.dupe(u8, candidate);
            self.allocator.free(self.smallest);
            self.smallest = copy;
        }
        self.pending = null;
        switch (self.phase) {
            .delete => {
                if (still_failing) {
                    self.deletion_offset = 0;
                } else {
                    self.deletion_offset += self.deletion_size;
                }
            },
            .numeric => {
                if (still_failing and self.candidate_magnitude == self.numeric_floor) {
                    self.advanceNumber();
                } else {
                    if (!still_failing and self.numeric_phase != .boundary) {
                        self.low = self.candidate_magnitude;
                    }
                    self.numeric_phase = if (self.numeric_phase == .zero) .boundary else .bisect;
                }
            },
            .done => {},
        }
    }

    fn advanceNumber(self: *ShrinkSession) void {
        self.numeric_index += 1;
        self.numeric_phase = .zero;
        self.low = 0;
    }

    fn propose(self: *ShrinkSession, allocator: std.mem.Allocator, init_args: []const Value, actions: []const Value) codec.Error![]const u8 {
        const proposal = try encodeCandidate(self.module, allocator, allocator, self.machine, init_args, actions);
        self.pending = proposal.json;
        return proposal.json;
    }

    fn boundary(self: *ShrinkSession, allocator: std.mem.Allocator, trace: Input) codec.Error!?u64 {
        const simulated = try generator.simulate(self.module, allocator, self.machine, trace.init_args, &.{});
        if (simulated.init_result != .accepted or simulated.init_result.accepted != .record) return null;
        for (simulated.init_result.accepted.record) |entry| {
            if (std.mem.eql(u8, self.module.interner.get(entry.name), "min_balance")) {
                return switch (entry.value) {
                    .nat, .int => magnitudeOf(entry.value),
                    else => null,
                };
            }
        }
        return null;
    }
};

const Encoded = struct { json: []u8, steps: usize };

fn encodeCandidate(
    module: *const ir.CoreModule,
    allocator: std.mem.Allocator,
    scratch: std.mem.Allocator,
    machine: ir.MachineMetadata,
    init_args: []const Value,
    actions: []const Value,
) codec.Error!Encoded {
    if (!machine.has_choice) {
        const simulated = try generator.simulate(module, scratch, machine, init_args, actions);
        return .{ .json = try codec.encodeTrace(allocator, module, simulated), .steps = simulated.steps.len };
    }
    const environment = if (codec.world(module, machine)) |world| try codec.actionConstructors(module, world) else &.{};
    var output: std.Io.Writer.Allocating = .init(allocator);
    errdefer output.deinit();
    var json: std.json.Stringify = .{ .writer = &output.writer };
    try json.beginObject();
    try json.objectField("incremental");
    try json.write(true);
    try json.objectField("init_args");
    try json.beginArray();
    for (init_args) |arg| try codec.writeValue(&json, module, scratch, arg);
    try json.endArray();
    try json.objectField("steps");
    try json.beginArray();
    for (actions) |action| {
        try json.beginObject();
        try json.objectField("action");
        try codec.writeAction(&json, module, scratch, action);
        for (environment) |candidate| {
            if (candidate.name != action.variant.name) continue;
            try json.objectField("environment");
            try json.write(true);
            break;
        }
        try json.endObject();
    }
    try json.endArray();
    try json.endObject();
    return .{ .json = try output.toOwnedSlice(), .steps = actions.len };
}

const Input = struct {
    init_args: []Value,
    actions: []Value,
};

fn load(module: *ir.CoreModule, allocator: std.mem.Allocator, info: ir.MachineMetadata, encoded: []const u8) codec.Error!Input {
    const json = try codec.parse(allocator, encoded);
    const args = try codec.decodeArgs(module, allocator, info, try codec.field(json, "init_args"));
    const steps = try codec.field(json, "steps");
    if (steps != .array) return error.InvalidValue;
    const actions = try allocator.alloc(Value, steps.array.items.len);
    for (steps.array.items, actions) |step, *action| {
        const action_json = try codec.field(step, "action");
        const target = if (step.object.get("environment")) |environment| target: {
            if (environment != .bool or !environment.bool) return error.InvalidValue;
            break :target codec.world(module, info) orelse return error.InvalidValue;
        } else info;
        action.* = try codec.decodeAction(module, allocator, target, action_json);
    }
    return .{ .init_args = @constCast(args), .actions = actions };
}

const NumericTarget = struct {
    value: *Value,
    bounds: ?ir.Bounds,

    fn floor(self: NumericTarget) u64 {
        const bounds = self.bounds orelse return 0;
        if (bounds.lower > 0) return @intCast(bounds.lower);
        if (bounds.upper < 0) return @intCast(-bounds.upper);
        return 0;
    }
};

fn numericAt(module: *const ir.CoreModule, machine: ir.MachineMetadata, trace: *Input, index: usize) ?NumericTarget {
    var remaining = index;
    const init = module.signatures.items[@backingInt(machine.init_fn)];
    for (trace.init_args, init.params) |*arg, param| {
        if (numericIn(module, arg, .{ .id = param.ty }, &remaining)) |value| return value;
    }
    const environment = codec.world(module, machine);
    for (trace.actions) |*action| {
        for ([_]?ir.MachineMetadata{ machine, environment }) |maybe_owner| {
            const owner = maybe_owner orelse continue;
            const constructors = codec.actionConstructors(module, owner) catch continue;
            for (constructors) |ctor| {
                if (ctor.name != action.variant.name) continue;
                // Replay inputs omit the implicit world supplied by the model.
                const fields = codec.wireFields(module, owner, ctor.fields);
                for (@constCast(action.variant.args), fields) |*arg, field| {
                    if (numericIn(module, arg, .{ .id = field.ty }, &remaining)) |target| return target;
                }
                break;
            } else continue;
            break;
        }
    }
    return null;
}

fn numericIn(module: *const ir.CoreModule, value: *Value, ref: codec.TypeReference, remaining: *usize) ?NumericTarget {
    const node = module.types.items[@backingInt(ref.id)];
    if (node.kind == .parameter) {
        const scope = ref.parameters orelse return null;
        const index = node.param_index orelse return null;
        if (index >= scope.args.len) return null;
        return numericIn(module, value, .{ .id = scope.args[index], .parameters = scope.parent }, remaining);
    }
    switch (value.*) {
        .nat, .int => {
            if (remaining.* == 0) return .{ .value = value, .bounds = node.bounds };
            remaining.* -= 1;
        },
        .record => |fields| {
            if (ir.mapType(module, ref.id)) |map| {
                for (@constCast(fields)) |*field| {
                    const inner: codec.TypeReference = .{ .id = map.value, .parameters = ref.parameters };
                    if (numericIn(module, &field.value, inner, remaining)) |target| return target;
                }
                return null;
            }
            const declaration = module.type_decls.items[node.decl orelse return null];
            const scope: codec.Parameters = .{ .args = node.type_args, .parent = ref.parameters };
            const parameters = if (node.kind == .application) &scope else ref.parameters;
            for (@constCast(fields), declaration.fields) |*field, definition| {
                if (numericIn(module, &field.value, .{ .id = definition.ty, .parameters = parameters }, remaining)) |target| return target;
            }
        },
        .variant => |variant| {
            const declaration = module.type_decls.items[node.decl orelse return null];
            const scope: codec.Parameters = .{ .args = node.type_args, .parent = ref.parameters };
            const parameters = if (node.kind == .application) &scope else ref.parameters;
            for (declaration.constructors) |ctor| {
                if (ctor.name != variant.name) continue;
                const arguments = @constCast(variant.args);
                for (arguments[0..ctor.fields.len], ctor.fields) |*argument, definition| {
                    if (numericIn(module, argument, .{ .id = definition.ty, .parameters = parameters }, remaining)) |target| return target;
                }
                if (arguments.len > ctor.fields.len and node.type_args.len == 1) {
                    return numericIn(module, &arguments[ctor.fields.len], .{ .id = node.type_args[0], .parameters = ref.parameters }, remaining);
                }
                break;
            }
        },
        else => {},
    }
    return null;
}

fn magnitudeOf(value: Value) u64 {
    return switch (value) {
        .nat => |n| n,
        .int => |n| @abs(n),
        else => unreachable,
    };
}

fn withMagnitude(value: Value, magnitude: u64) Value {
    return switch (value) {
        .nat => .{ .nat = magnitude },
        .int => |n| .{ .int = @intCast(if (n < 0) -@as(i128, magnitude) else @as(i128, magnitude)) },
        else => unreachable,
    };
}
