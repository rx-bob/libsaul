const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const runtime = @import("../kernel/value.zig");
const codec = @import("json_codec.zig");

const Allocator = std.mem.Allocator;
const Arena = std.heap.ArenaAllocator;
const Value = runtime.Value;
const Error = codec.Error || error{ InvalidReplayOrder, ReplayTerminated };

pub const Operation = enum { init, action };

const Pending = struct {
    memory: Arena,
    operation: Operation,
    action: ?ir.SymId,
    expected: codec.Outcome,
};

pub const Session = struct {
    module: *ir.CoreModule,
    machine: ir.MachineMetadata,
    allocator: Allocator,
    state_memory: Arena,
    state: ?Value = null,
    pending: ?Pending = null,
    terminated: bool = false,

    pub fn start(module: *ir.CoreModule, allocator: Allocator, name: []const u8) Error!Session {
        return .{
            .module = module,
            .machine = try codec.machine(module, name),
            .allocator = allocator,
            .state_memory = Arena.init(allocator),
        };
    }

    pub fn deinit(self: *Session) void {
        if (self.pending) |*pending| pending.memory.deinit();
        self.state_memory.deinit();
    }

    pub fn beginReply(self: *const Session, operation: Operation) Error![]u8 {
        if (operation == .action) return self.allocator.dupe(u8, "{\"ok\":true}");

        const ty = self.module.types.items[@backingInt(self.machine.state_type)];
        const declaration = self.module.type_decls.items[ty.decl orelse return error.InvalidValue];
        var output: std.Io.Writer.Allocating = .init(self.allocator);
        errdefer output.deinit();
        var json: std.json.Stringify = .{ .writer = &output.writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("state_fields");
        try json.beginArray();
        for (declaration.fields) |field| try json.write(self.module.interner.get(field.name));
        try json.endArray();
        try json.endObject();
        return output.toOwnedSlice();
    }

    pub fn begin(self: *Session, operation: Operation, input: []const u8) Error!void {
        if (self.terminated) return error.ReplayTerminated;
        if (self.pending != null or ((operation == .init) != (self.state == null)))
            return error.InvalidReplayOrder;

        var memory = Arena.init(self.allocator);
        errdefer memory.deinit();
        const scratch = memory.allocator();
        const json = try codec.parse(scratch, input);
        var evaluator = eval.Evaluator.init(self.module, scratch);
        var action_name: ?ir.SymId = null;
        const result = switch (operation) {
            .init => try evaluator.call(self.machine.init_fn, try codec.decodeArgs(self.module, scratch, self.machine, json)),
            .action => result: {
                const action = try codec.decodeAction(self.module, scratch, self.machine, json);
                action_name = action.variant.name;
                // Evaluation can reuse values from the input state. Copy that state
                // into the pending arena so the old arena can be released at commit.
                const state = try copyValue(scratch, self.state.?);
                break :result try evaluator.call(self.machine.step_fn, &.{ state, action });
            },
        };
        self.pending = .{
            .memory = memory,
            .operation = operation,
            .action = action_name,
            .expected = try codec.outcome(self.module, result),
        };
    }

    // Returns a caller-owned verdict. Errors leave the pending transition available
    // for a corrected observation and never commit state.
    pub fn finish(self: *Session, operation: Operation, input: []const u8) Error![]u8 {
        if (self.terminated) return error.ReplayTerminated;
        const pending = if (self.pending) |*step| step else return error.InvalidReplayOrder;
        if (pending.operation != operation) return error.InvalidReplayOrder;

        var memory = Arena.init(self.allocator);
        defer memory.deinit();
        const scratch = memory.allocator();
        const observation = try codec.decodeObservation(self.module, scratch, self.machine, try codec.parse(scratch, input));
        const name = if (pending.action) |id| codec.shortName(self.module.interner.get(id)) else "init";
        var verdict: Verdict = .{ .action = name };
        try verdict.compare(self.module, scratch, pending.expected, observation);
        const bytes = try verdict.encode(self.module, self.allocator);

        if (verdict.kind != .matched) {
            self.terminated = true;
        } else switch (pending.expected) {
            .accepted => |state| {
                self.state_memory.deinit();
                self.state_memory = pending.memory;
                pending.memory = Arena.init(self.allocator);
                self.state = state;
            },
            .rejected => self.terminated = operation == .init,
        }
        pending.memory.deinit();
        self.pending = null;
        if (self.terminated) {
            _ = self.state_memory.reset(.free_all);
            self.state = null;
        }
        return bytes;
    }
};

fn copyValue(allocator: Allocator, value: Value) Error!Value {
    return switch (value) {
        .record => |fields| record: {
            const copy = try allocator.alloc(runtime.Field, fields.len);
            for (fields, copy) |field, *out| {
                out.* = .{ .name = field.name, .value = try copyValue(allocator, field.value) };
            }
            break :record .{ .record = copy };
        },
        .variant => |variant| variant: {
            const copy = try allocator.alloc(Value, variant.args.len);
            for (variant.args, copy) |arg, *out| out.* = try copyValue(allocator, arg);
            break :variant .{ .variant = .{ .name = variant.name, .args = copy } };
        },
        .big_nat, .big_int => |number| number: {
            var copy = number;
            copy.limbs = try allocator.dupe(std.math.big.Limb, number.limbs);
            break :number if (value == .big_nat) .{ .big_nat = copy } else .{ .big_int = copy };
        },
        else => value,
    };
}

const PathPart = union(enum) { field: []const u8, index: usize };
const Evidence = union(enum) { none, text: []const u8, value: Value };

const Verdict = struct {
    kind: enum { matched, status_mismatch, field_mismatch, reason_mismatch, host_crash } = .matched,
    action: []const u8,
    path: std.ArrayList(PathPart) = .empty,
    expected: Evidence = .none,
    actual: Evidence = .none,

    fn compare(self: *Verdict, module: *const ir.CoreModule, scratch: Allocator, expected: codec.Outcome, actual: codec.Observation) Error!void {
        if (actual == .host_crash) {
            self.kind = .host_crash;
            try self.path.append(scratch, .{ .field = "status" });
            self.expected = .{ .text = @tagName(expected) };
            self.actual = .{ .text = @tagName(actual) };
        } else if ((expected == .accepted) != (actual == .accepted)) {
            self.kind = .status_mismatch;
            try self.path.append(scratch, .{ .field = "status" });
            self.expected = .{ .text = @tagName(expected) };
            self.actual = .{ .text = @tagName(actual) };
        } else switch (expected) {
            .accepted => |state| {
                _ = try self.compareValue(module, scratch, state, actual.accepted);
            },
            .rejected => |reason| if (actual.rejected) |observed| {
                const name = module.interner.get(reason);
                if (!std.mem.eql(u8, name, observed)) {
                    self.kind = .reason_mismatch;
                    try self.path.append(scratch, .{ .field = "reason" });
                    self.expected = .{ .text = name };
                    self.actual = .{ .text = observed };
                }
            },
        }
    }

    // Typed observations have the same set of record fields as the corresponding
    // model type. Walk model field order and match record values by name.
    fn compareValue(self: *Verdict, module: *const ir.CoreModule, scratch: Allocator, expected: Value, actual: Value) Error!bool {
        if (expected == .record and actual == .record and expected.record.len == actual.record.len) {
            for (expected.record) |field| {
                const observed = actual.field(field.name) orelse break;
                try self.path.append(scratch, .{ .field = module.interner.get(field.name) });
                if (!try self.compareValue(module, scratch, field.value, observed)) return false;
                _ = self.path.pop();
            } else return true;
        } else if (expected == .variant and actual == .variant and
            expected.variant.name == actual.variant.name and expected.variant.args.len == actual.variant.args.len)
        {
            try self.path.append(scratch, .{ .field = "$args" });
            for (expected.variant.args, actual.variant.args, 0..) |left, right, index| {
                try self.path.append(scratch, .{ .index = index });
                if (!try self.compareValue(module, scratch, left, right)) return false;
                _ = self.path.pop();
            }
            _ = self.path.pop();
            return true;
        } else if (expected.eql(actual)) return true;

        self.kind = .field_mismatch;
        self.expected = .{ .value = expected };
        self.actual = .{ .value = actual };
        return false;
    }

    fn encode(self: Verdict, module: *const ir.CoreModule, allocator: Allocator) Error![]u8 {
        var output: std.Io.Writer.Allocating = .init(allocator);
        errdefer output.deinit();
        var json: std.json.Stringify = .{ .writer = &output.writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("kind");
        try json.write(@tagName(self.kind));
        try json.objectField("action");
        try json.write(self.action);
        try json.objectField("field_path");
        try json.beginArray();
        for (self.path.items) |part| switch (part) {
            .field => |field| try json.write(field),
            .index => |index| try json.write(index),
        };
        try json.endArray();
        try json.objectField("expected");
        try writeEvidence(&json, module, allocator, self.expected);
        try json.objectField("actual");
        try writeEvidence(&json, module, allocator, self.actual);
        try json.endObject();
        return output.toOwnedSlice();
    }
};

fn writeEvidence(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: Allocator, evidence: Evidence) Error!void {
    switch (evidence) {
        .none => try json.write(null),
        .text => |text| try json.write(text),
        .value => |value| try codec.writeValue(json, module, allocator, value),
    }
}
