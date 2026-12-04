const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const effects = @import("effects.zig");
const codec = @import("json_codec.zig");
const runtime = @import("../kernel/value.zig");
const Value = runtime.Value;

pub fn generateTraces(module: *const ir.CoreModule, allocator: std.mem.Allocator, name: []const u8, seed: u64, count: u32, max_steps: u32, writer: *std.Io.Writer) codec.Error!void {
    const info = try codec.machine(module, name);
    var random = std.Random.Xoroshiro128.init(seed);
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    var json: std.json.Stringify = .{ .writer = writer };
    try json.beginObject();
    try json.objectField("machine");
    try json.write(name);
    try json.objectField("seed");
    try json.write(seed);
    if (info.has_choice) {
        try json.objectField("incremental");
        try json.write(true);
    }
    try json.objectField("traces");
    try json.beginArray();
    for (0..count) |index| {
        _ = scratch.reset(.retain_capacity);
        const trace = try generateTrace(module, scratch.allocator(), info, random.random(), if (info.has_choice) 0 else max_steps, index % 8 != 0);
        try codec.writeTrace(&json, module, scratch.allocator(), trace);
    }
    try json.endArray();
    try json.endObject();
}

pub fn generateTrace(module: *const ir.CoreModule, allocator: std.mem.Allocator, info: ir.MachineMetadata, random: std.Random, max_steps: u32, prefer_accepted: bool) codec.Error!codec.Trace {
    var evaluator = eval.Evaluator.init(module, allocator);
    const signature = module.signatures.items[@backingInt(info.init_fn)];
    const init_args = try allocator.alloc(Value, signature.params.len);
    var result: codec.Outcome = undefined;
    const attempts: usize = if (prefer_accepted) 16 else 1;
    for (0..attempts) |_| {
        for (signature.params, 0..) |parameter, index| {
            const previous = init_args[0..index];
            init_args[index] = try sample(module, allocator, random, .{ .id = parameter.ty }, previous, 0);
        }
        result = try codec.outcome(module, try evaluator.call(info.init_fn, init_args));
        if (result == .accepted) break;
    }
    if (result == .rejected or max_steps == 0) return .{ .init_args = init_args, .init_result = result, .steps = &.{} };

    const world_info = codec.world(module, info);
    var world_state = if (world_info) |world| try codec.initWorld(module, &evaluator, world) else null;
    const steps = try allocator.alloc(codec.Step, max_steps);
    var state = result.accepted;
    var boundaries: std.ArrayList(Value) = .empty;
    for (steps, 0..) |*step, index| {
        const input = try nextInput(module, allocator, info, state, world_state, random, &boundaries) orelse {
            return .{ .init_args = init_args, .init_result = result, .steps = steps[0..index] };
        };
        const environment = input.environment;
        const value = input.action;
        const expected = try transition(module, &evaluator, info, world_info, state, &world_state, input);
        step.* = .{ .action = value, .expected = expected, .environment = environment };
        if (!environment) state = expected.successor() orelse state;
    }
    return .{ .init_args = init_args, .init_result = result, .steps = steps };
}

pub const ActionInput = struct { action: Value, environment: bool };

pub fn nextInput(
    module: *const ir.CoreModule,
    allocator: std.mem.Allocator,
    info: ir.MachineMetadata,
    state: Value,
    world_state: ?Value,
    random: std.Random,
    boundaries: *std.ArrayList(Value),
) codec.Error!?ActionInput {
    const actions = try codec.actionConstructors(module, info);
    const world_info = codec.world(module, info);
    const environment_actions = if (world_info) |world| try codec.actionConstructors(module, world) else &.{};
    const count = actions.len + environment_actions.len;
    if (count == 0) return null;
    const index = random.uintLessThan(usize, count);
    const environment = index >= actions.len;
    const pre_state = if (environment) world_state orelse return error.InvalidValue else state;
    boundaries.clearRetainingCapacity();
    try collectNumeric(allocator, pre_state, boundaries);
    const action = if (environment) environment_actions[index - actions.len] else actions[index];
    const target = if (environment) world_info.? else info;
    const fields = codec.wireFields(module, target, action.fields);
    const args = try allocator.alloc(Value, fields.len);
    for (fields, args) |entry, *arg| {
        arg.* = try sample(module, allocator, random, .{ .id = entry.ty }, boundaries.items, 0);
    }
    return .{ .action = .{ .variant = .{ .name = action.name, .args = args } }, .environment = environment };
}

pub fn collectNumeric(allocator: std.mem.Allocator, value: Value, out: *std.ArrayList(Value)) std.mem.Allocator.Error!void {
    switch (value) {
        .nat, .int => try out.append(allocator, value),
        .record => |fields| for (fields) |entry| try collectNumeric(allocator, entry.value, out),
        .variant => |variant| for (variant.args) |arg| try collectNumeric(allocator, arg, out),
        else => {},
    }
}

pub fn sample(module: *const ir.CoreModule, allocator: std.mem.Allocator, random: std.Random, ref: codec.TypeReference, edges: []const Value, depth: usize) codec.Error!Value {
    var remaining: usize = 4096;
    return sampleValue(module, allocator, random, ref, edges, depth, &remaining);
}

fn sampleValue(module: *const ir.CoreModule, allocator: std.mem.Allocator, random: std.Random, ref: codec.TypeReference, edges: []const Value, depth: usize, remaining: *usize) codec.Error!Value {
    if (depth >= 16 or remaining.* == 0) return error.InvalidValue;
    remaining.* -= 1;
    const ty = module.types.items[@backingInt(ref.id)];
    if (ty.kind == .parameter) {
        const scope = ref.parameters orelse return error.InvalidValue;
        const index = ty.param_index orelse return error.InvalidValue;
        if (index >= scope.args.len) return error.InvalidValue;
        return sampleValue(module, allocator, random, .{ .id = scope.args[index], .parameters = scope.parent }, edges, depth + 1, remaining);
    }
    if (ty.bounds) |bounds| {
        return switch (ty.builtin orelse return error.InvalidValue) {
            .nat => .{ .nat = sampleBounded(u64, random, @intCast(bounds.lower), @intCast(bounds.upper)) },
            .int => .{ .int = sampleBounded(i64, random, @intCast(bounds.lower), @intCast(bounds.upper)) },
            else => error.InvalidValue,
        };
    }
    if (ty.builtin) |builtin| return switch (builtin) {
        .nat => .{ .nat = if (sampleRangeEdge(module, random, .nat)) |edge|
            std.math.cast(u64, edge) orelse sampleNat(random, edges)
        else sampleNat(random, edges) },
        .int => .{ .int = if (sampleRangeEdge(module, random, .int)) |edge|
            std.math.cast(i64, edge) orelse sampleInt(random, edges)
        else sampleInt(random, edges) },
        .bool => .{ .boolean = random.boolean() },
        .symbol => .{ .symbol = @fromBackingInt(@intCast(random.uintLessThan(u32, @intCast(module.interner.count())))) },
    };
    if (ir.mapType(module, ref.id)) |map| {
        const keys = ir.mapKeys(module, map.key) orelse return error.InvalidValue;
        if (keys.len > remaining.*) return error.InvalidValue;
        const entries = try allocator.alloc(runtime.Field, keys.len);
        for (keys, entries) |key, *entry| {
            entry.* = .{
                .name = ir.mapKeyName(module, key.name) orelse return error.InvalidValue,
                .value = try sampleValue(module, allocator, random, .{ .id = map.value, .parameters = ref.parameters }, edges, depth + 1, remaining),
            };
        }
        return .{ .record = entries };
    }
    const declaration = module.type_decls.items[ty.decl orelse return error.InvalidValue];
    const scope: codec.Parameters = .{ .args = ty.type_args, .parent = ref.parameters };
    const parameters = if (ty.kind == .application) &scope else ref.parameters;
    return switch (declaration.kind) {
        .record => blk: {
            if (declaration.fields.len > remaining.*) return error.InvalidValue;
            const fields = try allocator.alloc(runtime.Field, declaration.fields.len);
            for (fields, declaration.fields) |*result, entry| {
                result.* = .{ .name = entry.name, .value = try sampleValue(module, allocator, random, .{ .id = entry.ty, .parameters = parameters }, edges, depth + 1, remaining) };
            }
            break :blk .{ .record = fields };
        },
        .sum => blk: {
            const ctors = declaration.constructors;
            if (ctors.len == 0) break :blk error.InvalidValue;
            const start = random.uintLessThan(usize, ctors.len);
            for (0..ctors.len) |offset| {
                const ctor = ctors[(start + offset) % ctors.len];
                if (ctor.fields.len > remaining.*) continue;
                const args = try allocator.alloc(Value, ctor.fields.len);
                for (args, ctor.fields) |*arg, entry| {
                    arg.* = sampleValue(module, allocator, random, .{ .id = entry.ty, .parameters = parameters }, edges, depth + 1, remaining) catch |err| switch (err) {
                        error.InvalidValue => break,
                        else => return err,
                    };
                } else break :blk .{ .variant = .{ .name = ctor.name, .args = args } };
            }
            break :blk error.InvalidValue;
        },
        else => error.InvalidValue,
    };
}

fn sampleBounded(comptime T: type, random: std.Random, lower: T, upper: T) T {
    if (lower == upper) return lower;
    return switch (random.uintLessThan(u8, 4)) {
        0 => lower,
        1 => upper,
        else => random.intRangeAtMost(T, lower, upper),
    };
}

// A wide input can exercise the declared rejection at one past a stored bound.
fn sampleRangeEdge(module: *const ir.CoreModule, random: std.Random, base: ir.BuiltinType) ?i128 {
    var count: usize = 0;
    for (module.types.items) |node| if (node.builtin == base and node.bounds != null) {
        count += 1;
    };
    if (count == 0 or random.uintLessThan(u8, 4) != 0) return null;
    var index = random.uintLessThan(usize, count);
    for (module.types.items) |node| {
        if (node.builtin != base) continue;
        const bounds = node.bounds orelse continue;
        if (index != 0) {
            index -= 1;
            continue;
        }
        return switch (random.uintLessThan(u8, 4)) {
            0 => bounds.lower,
            1 => bounds.lower - 1,
            2 => bounds.upper,
            else => bounds.upper + 1,
        };
    }
    return null;
}

fn sampleNat(random: std.Random, edges: []const Value) u64 {
    const bucket = random.uintLessThan(u8, 100);
    if (bucket < 35 and edges.len != 0) {
        const a = asNat(edges[random.uintLessThan(usize, edges.len)]) orelse 0;
        const b = asNat(edges[random.uintLessThan(usize, edges.len)]) orelse 0;
        const difference = @max(a, b) - @min(a, b);
        return switch (random.uintLessThan(u8, 7)) {
            0 => a,
            1 => a -| 1,
            2 => a +| 1,
            3 => difference,
            4 => difference +| 1,
            5 => difference -| 1,
            else => a +| b,
        };
    }
    if (bucket < 60) return random.uintLessThan(u8, 3);
    return if (random.uintLessThan(u8, 16) == 0) random.int(u32) else random.uintLessThan(u16, 1001);
}

fn sampleInt(random: std.Random, edges: []const Value) i64 {
    const bucket = random.uintLessThan(u8, 100);
    if (bucket < 35 and edges.len != 0) {
        const a = asInt(edges[random.uintLessThan(usize, edges.len)]) orelse 0;
        const b = asInt(edges[random.uintLessThan(usize, edges.len)]) orelse 0;
        return switch (random.uintLessThan(u8, 6)) {
            0 => a,
            1 => a -| 1,
            2 => a +| 1,
            3 => a -| b,
            4 => (a -| b) +| 1,
            else => a +| b,
        };
    }
    if (bucket < 60) return @as(i64, random.uintLessThan(u8, 5)) - 2;
    return if (random.uintLessThan(u8, 16) == 0) random.int(i32) else @as(i64, random.uintLessThan(u16, 2001)) - 1000;
}

fn asNat(value: Value) ?u64 {
    return switch (value) {
        .nat => |n| n,
        .int => |n| std.math.cast(u64, n),
        else => null,
    };
}

fn asInt(value: Value) ?i64 {
    return switch (value) {
        .nat => |n| std.math.cast(i64, n),
        .int => |n| n,
        else => null,
    };
}

pub fn simulate(module: *const ir.CoreModule, allocator: std.mem.Allocator, info: ir.MachineMetadata, init_args: []const Value, actions: []const Value) codec.Error!codec.Trace {
    var evaluator = eval.Evaluator.init(module, allocator);
    const init_result = try codec.outcome(module, try evaluator.call(info.init_fn, init_args));
    if (init_result == .rejected) return .{ .init_args = init_args, .init_result = init_result, .steps = &.{} };
    var state = init_result.accepted;
    const world_info = codec.world(module, info);
    var world_state = if (world_info) |world| try codec.initWorld(module, &evaluator, world) else null;
    const env_actions = if (world_info) |world| try codec.actionConstructors(module, world) else &.{};
    const steps = try allocator.alloc(codec.Step, actions.len);
    for (steps, actions) |*step, action| {
        const environment = for (env_actions) |constructor| {
            if (constructor.name == action.variant.name) break true;
        } else false;
        const result = try transition(module, &evaluator, info, world_info, state, &world_state, .{ .action = action, .environment = environment });
        step.* = .{ .action = action, .expected = result, .environment = environment };
        if (!environment) state = result.successor() orelse state;
    }
    return .{ .init_args = init_args, .init_result = init_result, .steps = steps };
}

fn transition(module: *const ir.CoreModule, evaluator: *eval.Evaluator, service: ir.MachineMetadata, world_info: ?ir.MachineMetadata, service_state: Value, world_state: *?Value, input: ActionInput) codec.Error!codec.Outcome {
    const target = if (input.environment) world_info orelse return error.InvalidValue else service;
    const before = if (input.environment) world_state.* orelse return error.InvalidValue else service_state;
    const projected = try codec.bindWorld(module, evaluator.allocator, target, input.action, world_state.*);
    var required: std.ArrayList(eval.ExpectedEffect) = .empty;
    evaluator.expected_effects = if (!input.environment and world_state.* != null) &required else null;
    defer evaluator.expected_effects = null;
    const outcome = try codec.outcome(module, try evaluator.call(target.step_fn, &.{ before, projected }));
    if (input.environment) {
        world_state.* = outcome.successor() orelse before;
    } else if (world_state.*) |world| {
        world_state.* = try effects.forecastWorld(module, evaluator, service.name, world, required.items);
    }
    return outcome;
}
