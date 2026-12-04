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
            const target = numericAt(&trace, self.numeric_index) orelse {
                self.phase = .done;
                break;
            };
            const magnitude = magnitudeOf(target.*);
            if (magnitude == 0) {
                self.advanceNumber();
                continue;
            }
            switch (self.numeric_phase) {
                .zero => self.candidate_magnitude = 0,
                .boundary => {
                    const value = try self.boundary(allocator, trace) orelse {
                        self.numeric_phase = .bisect;
                        continue;
                    };
                    if (value <= self.low or value >= magnitude) {
                        self.numeric_phase = .bisect;
                        continue;
                    }
                    self.candidate_magnitude = value;
                },
                .bisect => {
                    if (self.low >= magnitude - 1) {
                        self.advanceNumber();
                        continue;
                    }
                    self.candidate_magnitude = self.low + (magnitude - self.low) / 2;
                },
            }
            target.* = withMagnitude(target.*, self.candidate_magnitude);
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
                if (still_failing and self.candidate_magnitude == 0) {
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

fn numericAt(trace: *Input, index: usize) ?*Value {
    var remaining = index;
    for (trace.init_args) |*arg| if (numericIn(arg, &remaining)) |value| return value;
    for (trace.actions) |*action| if (numericIn(action, &remaining)) |value| return value;
    return null;
}

fn numericIn(value: *Value, remaining: *usize) ?*Value {
    switch (value.*) {
        .nat, .int => {
            if (remaining.* == 0) return value;
            remaining.* -= 1;
        },
        .record => |fields| for (@constCast(fields)) |*field| {
            if (numericIn(&field.value, remaining)) |target| return target;
        },
        .variant => |variant| for (@constCast(variant.args)) |*argument| {
            if (numericIn(argument, remaining)) |target| return target;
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
        .int => |n| .{ .int = if (n < 0) -@as(i64, @intCast(magnitude)) else @intCast(magnitude) },
        else => unreachable,
    };
}
