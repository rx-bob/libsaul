const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const codec = @import("json_codec.zig");
const generator = @import("generator.zig");

pub const StateDomain = enum { universal, reachable };

/// Returns a canonical JSON object of concrete bindings, if they falsify the goal.
pub fn find(io: std.Io, module: *const ir.CoreModule, allocator: std.mem.Allocator, goal: ir.PropId, params: []const ir.Param, domain: StateDomain) std.mem.Allocator.Error!?[]const u8 {
    const clock: std.Io.Clock = .awake;
    const start = clock.now(io);
    var random = std.Random.Xoroshiro128.init(0x7361756c);
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    var quantify: std.ArrayList(ir.Param) = .empty;
    defer quantify.deinit(allocator);
    try quantify.appendSlice(allocator, params);
    var proposition = goal;
    while (module.propositions.items[@backingInt(proposition)] == .forall_prop) {
        const quantified = module.propositions.items[@backingInt(proposition)].forall_prop;
        try quantify.appendSlice(allocator, quantified.binders);
        proposition = quantified.body;
    }
    for (0..250) |attempt| {
        if (clock.now(io).toNanoseconds() - start.toNanoseconds() >= std.time.ns_per_ms) break;
        _ = scratch.reset(.retain_capacity);
        const temporary = scratch.allocator();
        const bindings = try temporary.alloc(eval.Binding, quantify.items.len);
        if (!try assign(module, temporary, random.random(), quantify.items, bindings, attempt, domain)) continue;
        var evaluator = eval.Evaluator.init(module, temporary);
        evaluator.fuel = 128;
        const passed = evaluator.check(proposition, bindings) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => continue,
        };
        if (passed) continue;

        var buffer: std.Io.Writer.Allocating = .init(temporary);
        var json: std.json.Stringify = .{ .writer = &buffer.writer };
        json.beginObject() catch return error.OutOfMemory;
        for (bindings) |binding| {
            json.objectField(module.interner.get(binding.name)) catch return error.OutOfMemory;
            codec.writeValue(&json, module, temporary, binding.value) catch return error.OutOfMemory;
        }
        json.endObject() catch return error.OutOfMemory;
        return try allocator.dupe(u8, buffer.written());
    }
    return null;
}

fn assign(module: *const ir.CoreModule, allocator: std.mem.Allocator, random: std.Random, params: []const ir.Param, bindings: []eval.Binding, attempt: usize, domain: StateDomain) std.mem.Allocator.Error!bool {
    var edges: std.ArrayList(codec.Value) = .empty;
    for (params, bindings, 0..) |parameter, *binding, index| {
        const value: codec.Value = value: {
            if (domain == .reachable) for (module.machines.items) |machine| {
                if (parameter.ty != machine.state_type) continue;
                const trace = generator.generateTrace(module, allocator, machine, random, @intCast(attempt % 3), true) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return false,
                };
                if (trace.init_result != .accepted) return false;
                var state = trace.init_result.accepted;
                for (trace.steps) |step| {
                    state = step.expected.successor() orelse state;
                }
                break :value state;
            };
            const ty = module.types.items[@backingInt(parameter.ty)];
            if (attempt < 8 and ty.bounds == null) {
                if (ty.builtin) |builtin| switch (builtin) {
                    .nat => break :value .{ .nat = @intFromBool((attempt & (@as(usize, 1) << @intCast(index % 3))) != 0) },
                    .int => break :value .{ .int = @as(i64, @intCast((attempt + index) % 3)) - 1 },
                    .bool => break :value .{ .boolean = (attempt + index) % 2 != 0 },
                    .symbol => {},
                };
            }
            break :value generator.sample(module, allocator, random, .{ .id = parameter.ty }, edges.items, 0) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
        };
        binding.* = .{ .name = parameter.name, .value = value };
        try generator.collectNumeric(allocator, value, &edges);
    }
    return true;
}
