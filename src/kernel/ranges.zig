const std = @import("std");
const core = @import("../ir/core.zig");

pub const Fact = struct {
    condition: core.PropId,
    taken: bool,
    locals_len: usize,
};

/// An absent endpoint is unbounded, including for arbitrary-precision inputs.
pub const Interval = struct {
    lower: ?i128 = null,
    upper: ?i128 = null,

    pub fn within(self: Interval, bounds: core.Bounds) bool {
        return (self.lower orelse return false) >= bounds.lower and (self.upper orelse return false) <= bounds.upper;
    }

    fn intersect(self: *Interval, other: Interval) void {
        if (other.lower) |lo| self.lower = if (self.lower) |previous| @max(previous, lo) else lo;
        if (other.upper) |hi| self.upper = if (self.upper) |previous| @min(previous, hi) else hi;
    }
};

pub fn numericBase(module: *const core.CoreModule, id: core.TypeId) ?core.BuiltinType {
    const index = @backingInt(id);
    if (index >= module.types.items.len) return null;
    const builtin = module.types.items[index].builtin orelse return null;
    return if (builtin == .nat or builtin == .int) builtin else null;
}

pub fn numericCompatible(module: *const core.CoreModule, left: core.TypeId, right: core.TypeId) bool {
    const base = numericBase(module, left) orelse return false;
    return numericBase(module, right) == base;
}

/// Checks assignment or use of a refined scalar where a wider scalar is expected.
pub fn isSubtype(module: *const core.CoreModule, actual: core.TypeId, expected: core.TypeId) bool {
    if (!numericCompatible(module, actual, expected)) return false;
    const source = module.types.items[@backingInt(actual)].bounds;
    const target = module.types.items[@backingInt(expected)].bounds orelse return true;
    const bounds = source orelse return false;
    return bounds.lower >= target.lower and bounds.upper <= target.upper;
}

pub fn infer(module: *const core.CoreModule, id: core.ExprId, hint: ?core.TypeId, locals: anytype, facts: []const Fact) Interval {
    return inferAt(module, id, hint, locals, facts, 0);
}

fn inferAt(module: *const core.CoreModule, id: core.ExprId, hint: ?core.TypeId, locals: anytype, facts: []const Fact, depth: usize) Interval {
    if (depth >= 64) return .{};
    const expression = module.expressions.items[@backingInt(id)];
    const ty = hint orelse typeOf(module, id, locals, depth + 1);
    var result = if (ty) |type_id| typeInterval(module, type_id) else Interval{};
    switch (expression) {
        .nat => |value| result = exact(value),
        .int => |value| result = exact(value),
        .variable => |name| if (bindingIndex(locals, name)) |index| {
            if (locals[index].interval) |interval| result.intersect(interval);
        },
        .call => |call| {
            const signature = module.signatures.items[@backingInt(call.function)];
            const name = module.interner.get(signature.name);
            if (signature.role == .prelude and call.args.len == 2 and
                (std.mem.startsWith(u8, name, "Nat.") or std.mem.startsWith(u8, name, "Int.")))
            {
                const left = inferAt(module, call.args[0], null, locals, facts, depth + 1);
                const right = inferAt(module, call.args[1], null, locals, facts, depth + 1);
                if (arithmetic(name[4..], left, right, std.mem.startsWith(u8, name, "Nat."))) |interval| {
                    result.intersect(interval);
                }
            }
        },
        else => {},
    }
    for (facts) |fact| {
        if (fact.locals_len > locals.len) continue;
        applyFact(module, &result, id, locals, fact.condition, fact.taken, locals[0..fact.locals_len], depth + 1);
    }
    return result;
}

fn arithmetic(op: []const u8, left: Interval, right: Interval, natural: bool) ?Interval {
    if (std.mem.eql(u8, op, "+")) return .{
        .lower = sum(left.lower, right.lower),
        .upper = sum(left.upper, right.upper),
    };
    if (std.mem.eql(u8, op, "-")) {
        const lower = difference(left.lower, right.upper);
        const upper = difference(left.upper, right.lower);
        return .{
            .lower = if (natural) @max(0, lower orelse 0) else lower,
            .upper = if (natural and upper != null) @max(0, upper.?) else upper,
        };
    }
    if (!std.mem.eql(u8, op, "*")) return null;
    const ll = left.lower orelse return null;
    const lu = left.upper orelse return null;
    const rl = right.lower orelse return null;
    const ru = right.upper orelse return null;
    const values = [4]i128{
        std.math.mul(i128, ll, rl) catch return null,
        std.math.mul(i128, ll, ru) catch return null,
        std.math.mul(i128, lu, rl) catch return null,
        std.math.mul(i128, lu, ru) catch return null,
    };
    return .{ .lower = @min(values[0], values[1], values[2], values[3]), .upper = @max(values[0], values[1], values[2], values[3]) };
}

fn sum(a: ?i128, b: ?i128) ?i128 {
    return std.math.add(i128, a orelse return null, b orelse return null) catch null;
}

fn difference(a: ?i128, b: ?i128) ?i128 {
    return std.math.sub(i128, a orelse return null, b orelse return null) catch null;
}

fn exact(value: i128) Interval {
    return .{ .lower = value, .upper = value };
}

fn typeInterval(module: *const core.CoreModule, id: core.TypeId) Interval {
    const node = module.types.items[@backingInt(id)];
    if (node.bounds) |bounds| return .{ .lower = bounds.lower, .upper = bounds.upper };
    return if (node.builtin == .nat) .{ .lower = 0 } else .{};
}

fn bindingIndex(locals: anytype, name: core.SymId) ?usize {
    var i = locals.len;
    while (i > 0) {
        i -= 1;
        if (locals[i].name == name) return i;
    }
    return null;
}

fn typeOf(module: *const core.CoreModule, id: core.ExprId, locals: anytype, depth: usize) ?core.TypeId {
    if (depth >= 64) return null;
    return switch (module.expressions.items[@backingInt(id)]) {
        .nat => @fromBackingInt(1),
        .int => @fromBackingInt(2),
        .variable => |name| if (bindingIndex(locals, name)) |index| locals[index].ty else null,
        .record_init => |node| node.ty,
        .record_with => |node| typeOf(module, node.base, locals, depth + 1),
        .call => |call| module.signatures.items[@backingInt(call.function)].result,
        .field_get => |field| field: {
            const base = typeOf(module, field.base, locals, depth + 1) orelse break :field null;
            const node = module.types.items[@backingInt(base)];
            const declaration = module.type_decls.items[node.decl orelse break :field null];
            for (declaration.fields) |entry| {
                if (entry.name != field.field) continue;
                const ty = module.types.items[@backingInt(entry.ty)];
                if (ty.kind != .parameter) break :field entry.ty;
                const index = ty.param_index orelse break :field null;
                break :field if (index < node.type_args.len) node.type_args[index] else null;
            }
            break :field null;
        },
        else => null,
    };
}

const Relation = enum { equal, less, less_equal, greater, greater_equal };

fn applyFact(module: *const core.CoreModule, interval: *Interval, target: core.ExprId, locals: anytype, proposition: core.PropId, taken: bool, fact_locals: @TypeOf(locals), depth: usize) void {
    if (depth >= 64) return;
    switch (module.propositions.items[@backingInt(proposition)]) {
        .eq => |pair| if (taken) narrow(module, interval, target, locals, pair.lhs, pair.rhs, .equal, fact_locals, depth + 1),
        .neq => |pair| if (!taken) narrow(module, interval, target, locals, pair.lhs, pair.rhs, .equal, fact_locals, depth + 1),
        .not_prop => |inner| applyFact(module, interval, target, locals, inner, !taken, fact_locals, depth + 1),
        .and_prop => |pair| if (taken) {
            applyFact(module, interval, target, locals, pair.lhs, taken, fact_locals, depth + 1);
            applyFact(module, interval, target, locals, pair.rhs, taken, fact_locals, depth + 1);
        },
        .or_prop => |pair| if (!taken) {
            applyFact(module, interval, target, locals, pair.lhs, taken, fact_locals, depth + 1);
            applyFact(module, interval, target, locals, pair.rhs, taken, fact_locals, depth + 1);
        },
        .term_bool => |expr| {
            const term = module.expressions.items[@backingInt(expr)];
            if (term != .call or term.call.args.len != 2) return;
            const sig = module.signatures.items[@backingInt(term.call.function)];
            const name = module.interner.get(sig.name);
            if (sig.role != .prelude or
                (!std.mem.startsWith(u8, name, "Nat.") and !std.mem.startsWith(u8, name, "Int."))) return;
            const op = name[4..];
            const relation: Relation = if (std.mem.eql(u8, op, "<"))
                (if (taken) .less else .greater_equal)
            else if (std.mem.eql(u8, op, "<="))
                (if (taken) .less_equal else .greater)
            else if (std.mem.eql(u8, op, ">"))
                (if (taken) .greater else .less_equal)
            else if (std.mem.eql(u8, op, ">="))
                (if (taken) .greater_equal else .less)
            else
                return;
            narrow(module, interval, target, locals, term.call.args[0], term.call.args[1], relation, fact_locals, depth + 1);
        },
        else => {},
    }
}

fn narrow(module: *const core.CoreModule, interval: *Interval, target: core.ExprId, locals: anytype, left: core.ExprId, right: core.ExprId, relation: Relation, fact_locals: @TypeOf(locals), depth: usize) void {
    if (sameOperand(module, target, locals, left, fact_locals, depth)) {
        interval.intersect(limit(inferAt(module, right, null, fact_locals, &.{}, depth + 1), relation));
    }
    if (sameOperand(module, target, locals, right, fact_locals, depth)) {
        const reverse: Relation = switch (relation) {
            .equal => .equal,
            .less => .greater,
            .less_equal => .greater_equal,
            .greater => .less,
            .greater_equal => .less_equal,
        };
        interval.intersect(limit(inferAt(module, left, null, fact_locals, &.{}, depth + 1), reverse));
    }
}

fn limit(other: Interval, relation: Relation) Interval {
    return switch (relation) {
        .equal => other,
        .less => .{ .upper = difference(other.upper, 1) },
        .less_equal => .{ .upper = other.upper },
        .greater => .{ .lower = sum(other.lower, 1) },
        .greater_equal => .{ .lower = other.lower },
    };
}

fn sameOperand(module: *const core.CoreModule, left: core.ExprId, locals: anytype, right: core.ExprId, fact_locals: @TypeOf(locals), depth: usize) bool {
    if (depth >= 64) return false;
    const a = module.expressions.items[@backingInt(left)];
    const b = module.expressions.items[@backingInt(right)];
    return switch (a) {
        .variable => |name| b == .variable and b.variable == name and bindingIndex(locals, name) == bindingIndex(fact_locals, name),
        .field_get => |field| b == .field_get and field.field == b.field_get.field and
            sameOperand(module, field.base, locals, b.field_get.base, fact_locals, depth + 1),
        .nat => |value| b == .nat and b.nat == value,
        .int => |value| b == .int and b.int == value,
        else => false,
    };
}
