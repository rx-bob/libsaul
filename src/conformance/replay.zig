const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const runtime = @import("../kernel/value.zig");
const codec = @import("json_codec.zig");
const coverage = @import("coverage.zig");
const effects = @import("effects.zig");
const generator = @import("generator.zig");

const Allocator = std.mem.Allocator;
const Arena = std.heap.ArenaAllocator;
const Value = runtime.Value;
const Error = codec.Error || error{ InvalidReplayOrder, ReplayTerminated, NoWorld, UnknownWorldField, UnknownEffect };

pub const Operation = enum { init, action };

const Pending = struct {
    memory: Arena,
    operation: Operation,
    action: ?ir.SymId,
    expected: codec.Outcome,
    initial_world: ?Value = null,
    branches: []const eval.Branch,
    choices: []const eval.Choice,
    action_value: ?Value,
    fuel: usize,
    effects: std.ArrayList(effects.Call) = .empty,
    expected_effects: ?[]const eval.ExpectedEffect = null,
};

pub const Session = struct {
    module: *ir.CoreModule,
    machine: ir.MachineMetadata,
    allocator: Allocator,
    state_memory: Arena,
    world_memory: Arena,
    world_machine: ?ir.MachineMetadata,
    world_state: ?Value = null,
    state: ?Value = null,
    pending: ?Pending = null,
    terminated: bool = false,
    coverage_run: ?*coverage.Run = null,
    purpose: coverage.Purpose = .normal,

    pub fn start(module: *ir.CoreModule, allocator: Allocator, name: []const u8) Error!Session {
        const machine = try codec.machine(module, name);
        return .{
            .module = module,
            .machine = machine,
            .allocator = allocator,
            .state_memory = Arena.init(allocator),
            .world_memory = Arena.init(allocator),
            .world_machine = codec.world(module, machine),
        };
    }

    pub fn startCovered(module: *ir.CoreModule, allocator: Allocator, run: *coverage.Run, purpose: coverage.Purpose) Error!Session {
        if (module != run.module) return error.InvalidValue;
        var session = try start(module, allocator, module.interner.get(run.machine.name));
        session.purpose = purpose;
        session.coverage_run = run;
        return session;
    }

    pub fn deinit(self: *Session) void {
        if (self.pending) |*pending| pending.memory.deinit();
        self.state_memory.deinit();
        self.world_memory.deinit();
    }

    pub fn nextAction(self: *const Session, seed: u64) Error![]u8 {
        if (self.terminated) return error.ReplayTerminated;
        const state = self.state orelse return error.InvalidReplayOrder;
        if (self.pending != null) return error.InvalidReplayOrder;
        var arena = Arena.init(self.allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        var random = std.Random.Xoroshiro128.init(seed);
        var boundaries: std.ArrayList(Value) = .empty;
        const input = try generator.nextInput(self.module, scratch, self.machine, state, self.world_state, random.random(), &boundaries);
        var output: std.Io.Writer.Allocating = .init(self.allocator);
        errdefer output.deinit();
        var json: std.json.Stringify = .{ .writer = &output.writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("action");
        if (input) |step| {
            try codec.writeAction(&json, self.module, self.allocator, step.action);
            try json.objectField("environment");
            try json.write(step.environment);
        } else {
            try json.write(null);
        }
        try json.endObject();
        return output.toOwnedSlice();
    }

    pub fn readWorld(self: *const Session, name: []const u8) Error![]u8 {
        if (self.terminated) return error.ReplayTerminated;
        if (self.world_machine == null) return error.NoWorld;
        const world = self.world_state orelse if (self.pending) |pending|
            pending.initial_world orelse return error.InvalidReplayOrder
        else
            return error.InvalidReplayOrder;
        if (world != .record) return error.InvalidOutcome;
        const value = for (world.record) |field| {
            if (std.mem.eql(u8, self.module.interner.get(field.name), name)) break field.value;
        } else return error.UnknownWorldField;
        var output: std.Io.Writer.Allocating = .init(self.allocator);
        errdefer output.deinit();
        var json: std.json.Stringify = .{ .writer = &output.writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("value");
        try codec.writeValue(&json, self.module, self.allocator, value);
        try json.endObject();
        return output.toOwnedSlice();
    }

    pub fn applyEnvironment(self: *Session, input: []const u8) Error![]u8 {
        if (self.terminated) return error.ReplayTerminated;
        const machine = self.world_machine orelse return error.NoWorld;
        if (self.pending != null or self.world_state == null) return error.InvalidReplayOrder;
        var arena = Arena.init(self.allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        const action = try codec.decodeAction(self.module, scratch, machine, try codec.parse(scratch, input));
        const old = try self.world_state.?.clone(&arena);
        var evaluator = eval.Evaluator.init(self.module, scratch);
        const result = try codec.outcome(self.module, try evaluator.call(machine.step_fn, &.{ old, action }));
        var output: std.Io.Writer.Allocating = .init(self.allocator);
        errdefer output.deinit();
        var json: std.json.Stringify = .{ .writer = &output.writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("status");
        try json.write(@tagName(result));
        if (result == .rejected) {
            try json.objectField("reason");
            try json.write(self.module.interner.get(result.rejected.reason));
        }
        try json.endObject();
        const reply = try output.toOwnedSlice();
        if (result.successor()) |successor| {
            self.world_memory.deinit();
            self.world_memory = arena;
            arena = Arena.init(self.allocator);
            self.world_state = successor;
        }
        return reply;
    }

    pub fn callEffect(self: *Session, input: []const u8) Error![]u8 {
        if (self.terminated) return error.ReplayTerminated;
        const pending = if (self.pending) |*step| step else return error.InvalidReplayOrder;
        if (pending.operation != .action) return error.InvalidReplayOrder;
        if (self.world_machine == null) return error.NoWorld;
        var arena = Arena.init(self.allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        const request = try codec.parse(scratch, input);
        const name = try codec.field(request, "name");
        const arguments = try codec.field(request, "args");
        if (request.object.count() != 2 or name != .string or arguments != .array) return error.InvalidValue;
        const effect = for (self.module.effects.items) |candidate| {
            if (candidate.owner == self.machine.name and std.mem.eql(u8, self.module.interner.get(candidate.name), name.string)) break candidate;
        } else return error.UnknownEffect;
        const signature = self.module.signatures.items[@backingInt(effect.function)];
        if (arguments.array.items.len != signature.params.len - 1) return error.InvalidValue;
        const values = try scratch.alloc(Value, signature.params.len);
        values[0] = try self.world_state.?.clone(&arena);
        for (arguments.array.items, signature.params[1..], values[1..]) |arg, param, *value| {
            value.* = try codec.decodeValue(self.module, scratch, param.ty, arg);
        }
        var evaluator = eval.Evaluator.init(self.module, scratch);
        const evaluated = try evaluator.call(effect.function, values);
        const world_field = self.module.interner.find("world") orelse return error.InvalidOutcome;
        const result_field = self.module.interner.find("result") orelse return error.InvalidOutcome;
        const world = evaluated.field(world_field) orelse return error.InvalidOutcome;
        const result = evaluated.field(result_field) orelse return error.InvalidOutcome;

        var output: std.Io.Writer.Allocating = .init(self.allocator);
        errdefer output.deinit();
        var json: std.json.Stringify = .{ .writer = &output.writer };
        try json.beginObject();
        try json.objectField("ok");
        try json.write(true);
        try json.objectField("result");
        try codec.writeValue(&json, self.module, self.allocator, result);
        try json.endObject();
        const reply = try output.toOwnedSlice();
        errdefer self.allocator.free(reply);

        const journal = pending.memory.allocator();
        try pending.effects.ensureUnusedCapacity(journal, 1);
        const saved_args = try journal.alloc(Value, values.len - 1);
        for (saved_args, values[1..]) |*saved, arg| saved.* = try arg.clone(&pending.memory);
        const saved_result = try result.clone(&pending.memory);
        pending.effects.appendAssumeCapacity(.{ .name = effect.name, .arguments = saved_args, .result = saved_result });

        self.world_memory.deinit();
        self.world_memory = arena;
        arena = Arena.init(self.allocator);
        self.world_state = world;
        return reply;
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
        var branches: std.ArrayList(eval.Branch) = .empty;
        var choices: std.ArrayList(eval.Choice) = .empty;
        var expected_effects: std.ArrayList(eval.ExpectedEffect) = .empty;
        var action_value: ?Value = null;
        if (operation == .action) evaluator.choices = &choices;
        if (operation == .action and self.coverage_run != null and self.purpose == .normal) evaluator.branches = &branches;
        var action_name: ?ir.SymId = null;
        const result = switch (operation) {
            .init => try evaluator.call(self.machine.init_fn, try codec.decodeArgs(self.module, scratch, self.machine, json)),
            .action => result: {
                const action_input = try codec.decodeAction(self.module, scratch, self.machine, json);
                const projected = try codec.bindWorld(self.module, scratch, self.machine, action_input, self.world_state);
                // Effect calls replace live world storage while the action is open.
                const action = if (projected.variant.args.len == action_input.variant.args.len)
                    projected
                else
                    try projected.clone(&memory);
                action_name = action.variant.name;
                action_value = action;
                for (self.module.monitors.items) |monitor| {
                    if (monitor.step == self.machine.step_fn and monitor.action == action.variant.name) {
                        evaluator.expected_effects = &expected_effects;
                        break;
                    }
                }
                // Evaluation can reuse values from the input state. Copy that state
                // into the pending arena so the old arena can be released at commit.
                const state = try self.state.?.clone(&memory);
                break :result try evaluator.call(self.machine.step_fn, &.{ state, action });
            },
        };
        self.pending = .{
            .memory = memory,
            .operation = operation,
            .action = action_name,
            .expected = try codec.outcome(self.module, result),
            .initial_world = if (operation == .init and self.world_machine != null)
                try codec.initWorld(self.module, &evaluator, self.world_machine.?)
            else
                null,
            .branches = branches.items,
            .choices = choices.items,
            .action_value = action_value,
            .fuel = evaluator.fuel,
            .expected_effects = if (evaluator.expected_effects != null) expected_effects.items else null,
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
        const observation = try codec.decodeObservation(self.module, scratch, self.machine, try codec.parse(scratch, input), operation == .action);
        const name = if (pending.action) |id| codec.shortName(self.module.interner.get(id)) else "init";
        var verdict: Verdict = .{ .action = name };
        try verdict.compare(self.module, scratch, pending.expected, observation, self.state);
        if (pending.expected_effects) |expected| {
            try verdict.compareEffects(self.module, scratch, expected, pending.effects.items);
        }
        var successor = pending.expected.successor();
        var branches = pending.branches;
        var alternate_memory = Arena.init(self.allocator);
        defer alternate_memory.deinit();
        var alternate_selected = false;

        if (verdict.kind != .host_crash and pending.choices.len != 0) {
            var choices = pending.choices;
            var fuel = pending.fuel;
            var rejected: std.ArrayList(RejectedCandidate) = .empty;
            var matched_paths: std.ArrayList([]const ir.ExprId) = .empty;
            var plausible_paths: std.ArrayList([]const ir.ExprId) = .empty;
            var rank = verdict.evidenceRank();
            const first = try choicePath(scratch, choices);
            if (verdict.kind == .matched) {
                try matched_paths.append(scratch, first);
            } else {
                try rejected.append(scratch, candidateEvidence(first, verdict));
                try plausible_paths.append(scratch, first);
            }
            while (try eval.nextDecisions(scratch, choices)) |decisions| {
                var history: std.ArrayList(eval.Choice) = .empty;
                var journal: std.ArrayList(eval.Branch) = .empty;
                var expected_effects: std.ArrayList(eval.ExpectedEffect) = .empty;
                var evaluator = eval.Evaluator.init(self.module, scratch);
                evaluator.fuel = fuel;
                evaluator.choices = &history;
                evaluator.decisions = decisions;
                if (pending.expected_effects != null) evaluator.expected_effects = &expected_effects;
                if (self.coverage_run != null and self.purpose == .normal) evaluator.branches = &journal;
                const candidate = try codec.outcome(self.module, try evaluator.call(
                    self.machine.step_fn,
                    &.{ self.state.?, pending.action_value.? },
                ));
                fuel = evaluator.fuel;
                choices = history.items;
                const path = try choicePath(scratch, choices);

                var alternate: Verdict = .{ .action = name };
                try alternate.compare(self.module, scratch, candidate, observation, self.state);
                if (pending.expected_effects != null) {
                    try alternate.compareEffects(self.module, scratch, expected_effects.items, pending.effects.items);
                }
                if (alternate.kind == .matched) {
                    if (matched_paths.items.len == 0) {
                        successor = if (candidate.successor()) |state| try state.clone(&alternate_memory) else null;
                        verdict = alternate;
                        branches = journal.items;
                        alternate_selected = true;
                    } else {
                        // An observation contains the complete service record.
                        // All compatible outcomes therefore have the same
                        // effective successor, including unchanged rejection.
                        // Keep the possible paths and credit their common hits.
                        branches = try intersectBranches(scratch, branches, journal.items);
                    }
                    try matched_paths.append(scratch, path);
                } else {
                    try rejected.append(scratch, candidateEvidence(path, alternate));
                    if (matched_paths.items.len == 0 and alternate.evidenceRank() >= rank) {
                        if (alternate.evidenceRank() > rank) {
                            rank = alternate.evidenceRank();
                            plausible_paths.clearRetainingCapacity();
                            verdict = alternate;
                        }
                        try plausible_paths.append(scratch, path);
                    }
                }
            }
            if (matched_paths.items.len == 0) {
                verdict.rejected_candidates = rejected.items;
                verdict.choice_paths = plausible_paths.items;
                branches = &.{};
            } else {
                verdict.choice_paths = matched_paths.items;
            }
        }
        verdict.effects = pending.effects.items;
        const bytes = try verdict.encode(self.module, self.allocator);
        errdefer self.allocator.free(bytes);
        if (self.coverage_run) |run| {
            if (pending.action_value) |action| {
                switch (self.purpose) {
                    .normal => try run.observe(action, self.state.?, branches, observation),
                    .witness => if (verdict.kind == .matched) try run.observeWitness(action, self.state.?),
                    .shrink, .setup => {},
                }
            }
        }

        if (verdict.kind == .matched and pending.expected == .accepted) {
            if (pending.initial_world) |world| {
                errdefer _ = self.world_memory.reset(.free_all);
                self.world_state = try world.clone(&self.world_memory);
            }
        }

        if (verdict.kind != .matched) {
            self.terminated = true;
        } else if (pending.expected == .rejected and operation == .init) {
            self.terminated = true;
        } else if (successor) |state| {
            self.state_memory.deinit();
            if (alternate_selected) {
                self.state_memory = alternate_memory;
                alternate_memory = Arena.init(self.allocator);
            } else {
                self.state_memory = pending.memory;
                pending.memory = Arena.init(self.allocator);
            }
            self.state = state;
        }
        pending.memory.deinit();
        self.pending = null;
        if (self.terminated) {
            _ = self.state_memory.reset(.free_all);
            self.state = null;
            _ = self.world_memory.reset(.free_all);
            self.world_state = null;
        }
        return bytes;
    }
};

const PathPart = union(enum) { field: []const u8, index: usize };
const RejectedCandidate = struct {
    alternatives: []const ir.ExprId,
    kind: []const u8,
    path: []const PathPart,
};

fn choicePath(allocator: Allocator, path: []const eval.Choice) Error![]const ir.ExprId {
    const alternatives = try allocator.alloc(ir.ExprId, path.len);
    for (path, alternatives) |choice, *alternative| alternative.* = choice.alternatives[choice.selected];
    return alternatives;
}

fn candidateEvidence(alternatives: []const ir.ExprId, verdict: Verdict) RejectedCandidate {
    return .{ .alternatives = alternatives, .kind = @tagName(verdict.kind), .path = verdict.path.items };
}

fn intersectBranches(allocator: Allocator, left: []const eval.Branch, right: []const eval.Branch) Error![]const eval.Branch {
    const used = try allocator.alloc(bool, right.len);
    defer allocator.free(used);
    @memset(used, false);
    var common: std.ArrayList(eval.Branch) = .empty;
    for (left) |branch| {
        for (right, used) |candidate, *taken| {
            if (taken.* or !std.meta.eql(branch, candidate)) continue;
            try common.append(allocator, branch);
            taken.* = true;
            break;
        }
    }
    return common.items;
}

const Evidence = union(enum) { none, text: []const u8, value: Value, arguments: []const Value };

const Verdict = struct {
    kind: enum {
        matched,
        status_mismatch,
        field_mismatch,
        reason_mismatch,
        host_crash,
        effect_missing,
        effect_extra,
        effect_arguments,
        effect_forbidden,
        effect_order,
    } = .matched,
    action: []const u8,
    path: std.ArrayList(PathPart) = .empty,
    expected: Evidence = .none,
    actual: Evidence = .none,
    rejected_candidates: []const RejectedCandidate = &.{},
    effects: []const effects.Call = &.{},
    effect_difference: ?effects.Difference = null,
    effects_match: bool = true,
    choice_paths: []const []const ir.ExprId = &.{},

    fn compare(self: *Verdict, module: *const ir.CoreModule, scratch: Allocator, expected: codec.Outcome, actual: codec.Observation, pre_state: ?Value) Error!void {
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
            .rejected => |rejection| {
                const rejected = actual.rejected;
                const name = module.interner.get(rejection.reason);
                if (rejected.reason == null or !std.mem.eql(u8, name, rejected.reason.?)) {
                    self.kind = .reason_mismatch;
                    try self.path.append(scratch, .{ .field = "reason" });
                    self.expected = .{ .text = name };
                    self.actual = if (rejected.reason) |observed| .{ .text = observed } else .none;
                } else if (rejected.state) |state| {
                    _ = try self.compareValue(module, scratch, rejection.successor orelse pre_state.?, state);
                }
            },
        }
    }

    fn compareEffects(
        self: *Verdict,
        module: *const ir.CoreModule,
        allocator: Allocator,
        expected: []const eval.ExpectedEffect,
        actual: []const effects.Call,
    ) Error!void {
        const difference = try effects.compare(allocator, expected, actual) orelse return;
        self.effects_match = false;
        if (self.kind != .matched) return;
        self.kind = switch (difference.kind) {
            .missing => .effect_missing,
            .extra => .effect_extra,
            .arguments => .effect_arguments,
            .forbidden => .effect_forbidden,
            .order => .effect_order,
        };
        try self.path.appendSlice(allocator, &.{
            .{ .field = "effects" },
            .{ .field = module.interner.get(difference.name) },
        });
        self.expected = if (difference.expected) |args| .{ .arguments = args } else .none;
        self.actual = if (difference.actual) |args| .{ .arguments = args } else .none;
        self.effect_difference = difference;
    }

    fn evidenceRank(self: Verdict) u8 {
        const outcome_matches = self.kind != .status_mismatch and self.kind != .reason_mismatch;
        return @as(u8, @intFromBool(self.effects_match)) * 2 + @intFromBool(outcome_matches);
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
        try writePath(&json, self.path.items);
        try json.objectField("expected");
        try writeEvidence(&json, module, allocator, self.expected);
        try json.objectField("actual");
        try writeEvidence(&json, module, allocator, self.actual);
        if (self.choice_paths.len != 0) {
            try json.objectField("choice_paths");
            try json.beginArray();
            for (self.choice_paths) |path| try writeChoicePath(&json, module, path);
            try json.endArray();
        }
        if (self.rejected_candidates.len != 0) {
            try json.objectField("rejected_candidates");
            try json.beginArray();
            for (self.rejected_candidates) |candidate| {
                try json.beginObject();
                try json.objectField("alternatives");
                try writeChoicePath(&json, module, candidate.alternatives);
                try json.objectField("kind");
                try json.write(candidate.kind);
                try json.objectField("field_path");
                try writePath(&json, candidate.path);
                try json.endObject();
            }
            try json.endArray();
        }
        if (self.effect_difference) |difference| {
            try json.objectField("effect_difference");
            try json.write(.{
                .operation = module.interner.get(difference.name),
                .observed_index = difference.observed_index,
            });
        }
        if (self.effects.len != 0) {
            try json.objectField("effects");
            try json.beginArray();
            for (self.effects) |effect| {
                try json.beginObject();
                try json.objectField("name");
                try json.write(module.interner.get(effect.name));
                try json.objectField("args");
                try json.beginArray();
                for (effect.arguments) |arg| try codec.writeValue(&json, module, allocator, arg);
                try json.endArray();
                try json.objectField("result");
                try codec.writeValue(&json, module, allocator, effect.result);
                try json.endObject();
            }
            try json.endArray();
        }
        try json.endObject();
        return output.toOwnedSlice();
    }
};

fn writeChoicePath(json: *std.json.Stringify, module: *const ir.CoreModule, path: []const ir.ExprId) Error!void {
    try json.beginArray();
    for (path) |id| {
        if (module.expression_spans.items[@backingInt(id)]) |span| {
            try json.write(.{ .source = @backingInt(span.source), .start = span.start, .end = span.end });
        } else {
            try json.write(null);
        }
    }
    try json.endArray();
}

fn writePath(json: *std.json.Stringify, path: []const PathPart) Error!void {
    try json.beginArray();
    for (path) |part| switch (part) {
        .field => |field| try json.write(field),
        .index => |index| try json.write(index),
    };
    try json.endArray();
}

fn writeEvidence(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: Allocator, evidence: Evidence) Error!void {
    switch (evidence) {
        .none => try json.write(null),
        .text => |text| try json.write(text),
        .value => |value| try codec.writeValue(json, module, allocator, value),
        .arguments => |arguments| {
            try json.beginArray();
            for (arguments) |argument| try codec.writeValue(json, module, allocator, argument);
            try json.endArray();
        },
    }
}
