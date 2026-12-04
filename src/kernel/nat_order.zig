const std = @import("std");
const ir = @import("../ir/core.zig");

/// Proves Nat inequalities using nonnegativity, addition, and positive order
/// hypotheses. Returns false when this fragment does not settle the goal.
pub fn entails(module: *const ir.CoreModule, goal: anytype, facts: anytype, comptime same: anytype) bool {
    const relation = order(module, goal) orelse return false;
    if (relation.strict) return false;
    var budget: usize = 256;
    return le(module, relation.lhs, relation.rhs, facts, same, &budget, 0);
}

fn Relation(comptime Term: type) type {
    return struct { lhs: Term, rhs: Term, strict: bool };
}

fn order(module: *const ir.CoreModule, formula: anytype) ?Relation(@TypeOf(formula.atom)) {
    if (formula.* != .atom or formula.atom.* != .call) return null;
    const call = formula.atom.call;
    if (call.args.len != 2) return null;
    const name = module.interner.get(call.name);
    if (std.mem.eql(u8, name, "Nat.<=")) return .{ .lhs = call.args[0], .rhs = call.args[1], .strict = false };
    if (std.mem.eql(u8, name, "Nat.<")) return .{ .lhs = call.args[0], .rhs = call.args[1], .strict = true };
    return null;
}

fn le(module: *const ir.CoreModule, lhs: anytype, rhs: @TypeOf(lhs), facts: anytype, comptime same: anytype, budget: *usize, depth: usize) bool {
    if (budget.* == 0 or depth == 12) return false;
    budget.* -= 1;
    if (same(lhs.*, rhs.*) or (lhs.* == .nat and lhs.nat == 0)) return true;
    if (lhs.* == .nat and rhs.* == .nat) return lhs.nat <= rhs.nat;
    if (components(module, rhs)) |parts| {
        if (le(module, lhs, parts[0], facts, same, budget, depth + 1) or
            le(module, lhs, parts[1], facts, same, budget, depth + 1)) return true;
    }
    for (facts) |fact| {
        if (budget.* == 0) break;
        if (fact.value and fromFact(module, fact.formula, lhs, rhs, facts, same, budget, depth + 1)) return true;
    }
    return false;
}

fn fromFact(module: *const ir.CoreModule, formula: anytype, lhs: anytype, rhs: @TypeOf(lhs), facts: anytype, comptime same: anytype, budget: *usize, depth: usize) bool {
    if (budget.* == 0 or depth == 12) return false;
    budget.* -= 1;
    if (formula.* == .and_formula) {
        return fromFact(module, formula.and_formula.lhs, lhs, rhs, facts, same, budget, depth + 1) or
            fromFact(module, formula.and_formula.rhs, lhs, rhs, facts, same, budget, depth + 1);
    }
    const hypothesis = order(module, formula) orelse return false;
    if (!same(hypothesis.rhs.*, rhs.*) or same(hypothesis.lhs.*, rhs.*)) return false;
    return le(module, lhs, hypothesis.lhs, facts, same, budget, depth);
}

fn components(module: *const ir.CoreModule, term: anytype) ?[]const @TypeOf(term) {
    if (term.* != .call or term.call.args.len != 2) return null;
    if (!std.mem.eql(u8, module.interner.get(term.call.name), "Nat.+")) return null;
    return term.call.args;
}
