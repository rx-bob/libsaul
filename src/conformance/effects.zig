const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const Value = @import("../kernel/value.zig").Value;
const Allocator = std.mem.Allocator;

pub const Call = struct {
    name: ir.SymId,
    arguments: []const Value,
    result: Value,
};

pub const Difference = struct {
    kind: enum { missing, extra, arguments, forbidden, order },
    name: ir.SymId,
    expected: ?[]const Value = null,
    actual: ?[]const Value = null,
    observed_index: ?usize = null,
};

fn sameArgs(expected: []const Value, actual: []const Value) bool {
    if (expected.len != actual.len) return false;
    for (expected, actual) |left, right| if (!left.eql(right)) return false;
    return true;
}

fn matches(requirement: eval.ExpectedEffect, call: Call) bool {
    return requirement.name == call.name and sameArgs(requirement.arguments, call.arguments);
}

pub fn compare(allocator: Allocator, expected: []const eval.ExpectedEffect, actual: []const Call) Allocator.Error!?Difference {
    for (actual, 0..) |call, i| {
        var named: ?eval.ExpectedEffect = null;
        var allowed = false;
        for (expected) |requirement| {
            if (requirement.name != call.name) continue;
            if (matches(requirement, call)) {
                if (requirement.mode == .forbidden) {
                    return .{ .kind = .forbidden, .name = call.name, .actual = call.arguments, .observed_index = i };
                }
                allowed = true;
            }
            if (requirement.mode != .forbidden) named = named orelse requirement;
        }
        if (!allowed) {
            return .{
                .kind = if (named != null) .arguments else .forbidden,
                .name = call.name,
                .expected = if (named) |requirement| requirement.arguments else null,
                .actual = call.arguments,
                .observed_index = i,
            };
        }
    }

    const claimed = try allocator.alloc(bool, actual.len);
    defer allocator.free(claimed);
    @memset(claimed, false);
    for (expected) |requirement| {
        if (requirement.mode != .required and requirement.mode != .ordered) continue;
        if (!claim(requirement, actual, claimed)) {
            return .{ .kind = .missing, .name = requirement.name, .expected = requirement.arguments };
        }
    }
    for (expected) |requirement| {
        if (requirement.mode == .optional) _ = claim(requirement, actual, claimed);
    }
    for (actual, claimed, 0..) |call, used, i| {
        if (!used) return .{ .kind = .extra, .name = call.name, .actual = call.arguments, .observed_index = i };
    }

    // Ordering constrains only the marked calls. After checking counts, a
    // greedy subsequence match keeps the earliest valid occurrence of each.
    var cursor: usize = 0;
    for (expected) |requirement| {
        if (requirement.mode != .ordered) continue;
        for (actual[cursor..], cursor..) |call, i| {
            if (!matches(requirement, call)) continue;
            cursor = i + 1;
            break;
        } else {
            const observed_index = for (actual[0..cursor], 0..) |call, i| {
                if (matches(requirement, call)) break i;
            } else unreachable;
            return .{
                .kind = .order,
                .name = requirement.name,
                .expected = requirement.arguments,
                .actual = actual[observed_index].arguments,
                .observed_index = observed_index,
            };
        }
    }
    return null;
}

fn claim(requirement: eval.ExpectedEffect, actual: []const Call, claimed: []bool) bool {
    for (actual, claimed) |call, *used| {
        if (used.* or !matches(requirement, call)) continue;
        used.* = true;
        return true;
    }
    return false;
}

// A witness predicts one legal ordering of required calls. The real replay
// supplies the actual calls and world, so optional effects never earn credit
// based on this prediction alone.
pub fn forecastWorld(module: *const ir.CoreModule, evaluator: *eval.Evaluator, owner: ir.SymId, before: Value, expected: []const eval.ExpectedEffect) (eval.Error || error{InvalidOutcome})!Value {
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
