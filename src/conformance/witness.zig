const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const codec = @import("json_codec.zig");
const coverage = @import("coverage.zig");
const premise = @import("premise.zig");
const Inputs = @import("witness_inputs.zig").Inputs;
const generator = @import("generator.zig");
const Value = codec.Value;
const Arena = std.heap.ArenaAllocator;
const Allocator = std.mem.Allocator;

pub const Limits = struct { depth: u32, states: u32, inputs: u32 };

const Edge = struct { action: Value, environment: bool };
const Node = struct {
    state: Value,
    world: ?Value,
    depth: u32 = 0,
    parent: ?usize = null,
    edge: ?Edge = null,
    init_args: []const Value = &.{},
};
const Witness = struct { init_args: []const Value, edges: []const Edge };
const Goal = struct {
    name: []const u8,
    target: ?premise.Target,
    reached: ?Witness = null,
    unavailable: bool = false,
};
const Action = struct {
    constructor: ir.Constructor,
    environment: bool,
    arguments: Inputs.Product,
};

pub fn writeSearch(run: *const coverage.Run, sources: []const @import("../frontend/bundle.zig").Source, allocator: Allocator, names: []const []const u8, limits: Limits, writer: *std.Io.Writer) codec.Error!void {
    var memory: Arena = .init(allocator);
    defer memory.deinit();
    const permanent = memory.allocator();
    const goals = try permanent.alloc(Goal, names.len);
    var remaining: usize = 0;
    for (goals, names) |*goal, name| {
        goal.* = .{ .name = name, .target = findTarget(run, name) };
        if (goal.target) |target| if (target.unsupported == null) {
            remaining += 1;
        };
    }

    var nodes: std.ArrayList(Node) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var scratch_memory: Arena = .init(allocator);
    defer scratch_memory.deinit();
    const scratch = scratch_memory.allocator();
    const module = run.module;
    const machine = run.machine;
    const world_info = codec.world(module, machine);

    if (remaining > 0 and limits.states > 0 and limits.inputs > 0) {
        const input: Inputs = .{ .module = module, .allocator = scratch, .limit = limits.inputs, .edges = &.{} };
        const signature = module.signatures.items[@backingInt(machine.init_fn)];
        const initialization = try input.product(signature.params, null, 0);
        for (0..initialization.count) |ordinal| {
            var init_memory: Arena = .init(allocator);
            defer init_memory.deinit();
            const temporary = init_memory.allocator();
            const args = try initialization.at(temporary, ordinal);
            var evaluator = eval.Evaluator.init(module, temporary);
            const outcome = try codec.outcome(module, try evaluator.call(machine.init_fn, args));
            if (outcome != .accepted) continue;
            const world = if (world_info) |info| try codec.initWorld(module, &evaluator, info) else null;
            try enqueue(module, &memory, temporary, &nodes, &seen, .{ .state = outcome.accepted, .world = world, .init_args = args }, limits.states);
            if (nodes.items.len == limits.states) break;
        }
    }

    var explored: usize = 0;
    while (explored < nodes.items.len and remaining > 0) {
        const index = explored;
        explored += 1;
        const node = nodes.items[index];
        if (node.depth >= limits.depth) continue;
        _ = scratch_memory.reset(.retain_capacity);

        var numbers: std.ArrayList(Value) = .empty;
        try generator.collectNumeric(scratch, node.state, &numbers);
        if (node.world) |world| try generator.collectNumeric(scratch, world, &numbers);
        const input: Inputs = .{ .module = module, .allocator = scratch, .limit = limits.inputs, .edges = numbers.items };
        const service = try codec.actionConstructors(module, machine);
        const environment = if (world_info) |info| try codec.actionConstructors(module, info) else &.{};
        const actions = try scratch.alloc(Action, service.len + environment.len);
        for (service, actions[0..service.len]) |constructor, *action| {
            action.* = .{ .constructor = constructor, .environment = false, .arguments = try input.product(constructor.fields, null, 0) };
        }
        for (environment, actions[service.len..]) |constructor, *action| {
            action.* = .{ .constructor = constructor, .environment = true, .arguments = try input.product(constructor.fields, null, 0) };
        }

        var attempts: usize = 0;
        var round: usize = 0;
        while (attempts < limits.inputs and remaining > 0) : (round += 1) {
            const start = attempts;
            for (actions) |action| {
                if (attempts >= limits.inputs or remaining == 0) break;
                if (round >= action.arguments.count) continue;
                attempts += 1;

                var edge_memory: Arena = .init(allocator);
                defer edge_memory.deinit();
                const temporary = edge_memory.allocator();
                const value: Value = .{ .variant = .{ .name = action.constructor.name, .args = try action.arguments.at(temporary, round) } };
                const edge: Edge = .{ .action = value, .environment = action.environment };
                const pre_state = if (edge.environment) node.world.? else node.state;
                const action_machine = if (edge.environment) world_info.? else machine;
                var decisions: []const usize = &.{};
                var fuel = eval.Evaluator.default_fuel;
                var first = true;
                while (true) {
                    var candidate_memory: Arena = .init(allocator);
                    defer candidate_memory.deinit();
                    const candidate_allocator = candidate_memory.allocator();
                    var evaluator = eval.Evaluator.init(module, candidate_allocator);
                    evaluator.fuel = fuel;
                    var expected_effects: std.ArrayList(eval.ExpectedEffect) = .empty;
                    var choices: std.ArrayList(eval.Choice) = .empty;
                    if (!edge.environment) evaluator.expected_effects = &expected_effects;
                    if (action_machine.has_choice) evaluator.choices = &choices;
                    evaluator.decisions = decisions;
                    const outcome = try codec.outcome(module, try evaluator.call(action_machine.step_fn, &.{ pre_state, value }));
                    if (first and !edge.environment) {
                        for (goals) |*goal| {
                            const target = goal.target orelse continue;
                            if (goal.reached != null or goal.unavailable or target.unsupported != null) continue;
                            if (target.observe(module, temporary, node.state, value) catch |err| switch (err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => unavailable: {
                                    goal.unavailable = true;
                                    remaining -= 1;
                                    break :unavailable false;
                                },
                            }) {
                                goal.reached = try reconstruct(&memory, nodes.items, index, edge);
                                remaining -= 1;
                            }
                        }
                    }
                    if (remaining == 0 or node.depth + 1 >= limits.depth or nodes.items.len == limits.states) break;

                    const successor = outcome.successor() orelse pre_state;
                    const forecast = if (edge.environment) successor else if (node.world) |world|
                        try applyExpectedEffects(module, &evaluator, machine.name, world, expected_effects.items)
                    else
                        null;
                    try enqueue(module, &memory, candidate_allocator, &nodes, &seen, .{
                        .state = if (edge.environment) node.state else successor,
                        .world = forecast,
                        .depth = node.depth + 1,
                        .parent = index,
                        .edge = edge,
                    }, limits.states);
                    decisions = try eval.nextDecisions(temporary, choices.items) orelse break;
                    fuel = evaluator.fuel;
                    first = false;
                }
            }
            if (attempts == start) break;
        }
    }

    var json: std.json.Stringify = .{ .writer = writer };
    try json.beginObject();
    try json.objectField("ok");
    try json.write(true);
    try json.objectField("machine");
    try json.write(module.interner.get(machine.name));
    try json.objectField("contract_id");
    const identity = coverage.contractId(sources);
    try json.write(identity[0..]);
    try json.objectField("limits");
    try json.write(limits);
    try json.objectField("explored_states");
    try json.write(explored);
    try json.objectField("targets");
    try json.beginArray();
    for (goals) |goal| {
        try json.beginObject();
        try json.objectField("name");
        try json.write(goal.name);
        try json.objectField("status");
        if (goal.reached) |reached| {
            try json.write("found");
            try json.objectField("witness");
            try writeWitness(&json, module, scratch, reached);
        } else if (goal.target == null or goal.target.?.unsupported != null or goal.unavailable) {
            try json.write("unsupported");
            try json.objectField("reason");
            if (goal.target) |target| {
                try json.write(if (goal.unavailable) premise.Unsupported.evaluation_failed else target.unsupported.?);
            } else {
                try json.write("unknown_target");
            }
        } else {
            try json.write("no_witness");
        }
        try json.endObject();
    }
    try json.endArray();
    try json.endObject();
}

// A witness predicts one legal ordering of required calls. The real replay
// supplies the actual calls and world, so optional effects never earn credit
// based on this prediction alone.
fn applyExpectedEffects(module: *const ir.CoreModule, evaluator: *eval.Evaluator, owner: ir.SymId, before: Value, expected: []const eval.ExpectedEffect) codec.Error!Value {
    var world = before;
    for (expected) |call| {
        if (call.mode != .required and call.mode != .ordered) continue;
        const effect = for (module.effects.items) |candidate| {
            if (candidate.owner == owner and candidate.name == call.name) break candidate;
        } else return error.InvalidOutcome;
        const arguments = try evaluator.allocator.alloc(Value, call.arguments.len + 1);
        arguments[0] = world;
        @memcpy(arguments[1..], call.arguments);
        const result = try evaluator.call(effect.function, arguments);
        const world_field = module.interner.find("world") orelse return error.InvalidOutcome;
        world = result.field(world_field) orelse return error.InvalidOutcome;
    }
    return world;
}

fn findTarget(run: *const coverage.Run, name: []const u8) ?premise.Target {
    for (run.targets) |target| if (std.mem.eql(u8, run.module.interner.get(target.law.name), name)) return target;
    return null;
}

fn enqueue(module: *const ir.CoreModule, memory: *Arena, scratch: Allocator, nodes: *std.ArrayList(Node), seen: *std.StringHashMapUnmanaged(void), node: Node, limit: u32) codec.Error!void {
    if (nodes.items.len >= limit) return;
    var output: std.Io.Writer.Allocating = .init(scratch);
    var json: std.json.Stringify = .{ .writer = &output.writer };
    try json.beginArray();
    try codec.writeValue(&json, module, scratch, node.state);
    if (node.world) |world| try codec.writeValue(&json, module, scratch, world);
    try json.endArray();
    const key = output.written();
    if (seen.contains(key)) return;
    const permanent = memory.allocator();
    try seen.put(permanent, try permanent.dupe(u8, key), {});
    try nodes.append(permanent, .{
        .state = try node.state.clone(memory),
        .world = if (node.world) |world| try world.clone(memory) else null,
        .depth = node.depth,
        .parent = node.parent,
        .edge = if (node.edge) |edge| .{ .action = try edge.action.clone(memory), .environment = edge.environment } else null,
        .init_args = try cloneValues(memory, node.init_args),
    });
}

fn cloneValues(memory: *Arena, values: []const Value) Allocator.Error![]const Value {
    const copy = try memory.allocator().alloc(Value, values.len);
    for (values, copy) |value, *out| out.* = try value.clone(memory);
    return copy;
}

fn reconstruct(memory: *Arena, nodes: []const Node, parent: usize, edge: Edge) Allocator.Error!Witness {
    const edges = try memory.allocator().alloc(Edge, nodes[parent].depth + 1);
    edges[edges.len - 1] = .{ .action = try edge.action.clone(memory), .environment = edge.environment };
    var index = parent;
    while (nodes[index].parent) |previous| : (index = previous) {
        edges[nodes[index].depth - 1] = nodes[index].edge.?;
    }
    return .{ .init_args = nodes[index].init_args, .edges = edges };
}

fn writeWitness(json: *std.json.Stringify, module: *const ir.CoreModule, scratch: Allocator, witness: Witness) codec.Error!void {
    try json.beginObject();
    try json.objectField("init_args");
    try codec.writeValues(json, module, scratch, witness.init_args);
    try json.objectField("steps");
    try json.beginArray();
    for (witness.edges) |edge| {
        try json.beginObject();
        try json.objectField("action");
        try codec.writeAction(json, module, scratch, edge.action);
        if (edge.environment) {
            try json.objectField("environment");
            try json.write(true);
        }
        try json.endObject();
    }
    try json.endArray();
    try json.endObject();
}
