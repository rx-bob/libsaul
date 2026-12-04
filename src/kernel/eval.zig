const std = @import("std");
const ir = @import("../ir/core.zig");
const runtime = @import("value.zig");
pub const Value = runtime.Value;

pub const Error = std.mem.Allocator.Error || error{
    InvalidExpression,
    InvalidArgument,
    MissingDefinition,
    UnboundVariable,
    NonExhaustiveMatch,
    QuantifiedProposition,
    EvaluationLimit,
    NumericOutOfBounds,
};

pub const Binding = struct { name: ir.SymId, value: Value };

/// Source events are emitted only when the caller provides a journal.
pub const Branch = struct {
    declaration: ir.FnId,
    span: @import("../ir/span.zig").Span,
    kind: enum { guard, conditional, match_arm, choice },
    // Guard and conditional outcomes use false=0 and true=1.
    outcome: usize,
};

pub const Choice = struct {
    selected: usize,
    alternatives: []const ir.ExprId,
};

pub const ExpectedEffect = struct {
    name: ir.SymId,
    arguments: []const Value,
    mode: ir.EffectMode,
};

// A lexicographic prefix omits later choices; their first alternatives are
// selected on the next evaluation. Conditional branches can have different
// numbers of reachable choice sites.
pub fn nextDecisions(allocator: std.mem.Allocator, path: []const Choice) std.mem.Allocator.Error!?[]const usize {
    var len = path.len;
    while (len != 0) {
        const last = path[len - 1];
        if (last.selected + 1 < last.alternatives.len) {
            const prefix = try allocator.alloc(usize, len);
            for (path[0..len], prefix) |choice, *selected| selected.* = choice.selected;
            prefix[len - 1] += 1;
            return prefix;
        }
        len -= 1;
    }
    return null;
}

pub const Evaluator = struct {
    pub const default_fuel: usize = 1_000_000;

    module: *const ir.CoreModule,
    allocator: std.mem.Allocator,
    fuel: usize = default_fuel,
    depth: usize = 0,
    branches: ?*std.ArrayList(Branch) = null,
    declaration: ?ir.FnId = null,
    call_depth: usize = 0,
    expected_effects: ?*std.ArrayList(ExpectedEffect) = null,
    choices: ?*std.ArrayList(Choice) = null,
    decisions: []const usize = &.{},

    pub fn init(module: *const ir.CoreModule, allocator: std.mem.Allocator) Evaluator {
        return .{ .module = module, .allocator = allocator };
    }

    pub fn call(self: *Evaluator, id: ir.FnId, args: []const Value) Error!Value {
        const index = @backingInt(id);
        if (index >= self.module.signatures.items.len) return error.MissingDefinition;
        const signature = self.module.signatures.items[index];
        if (signature.params.len != args.len) return error.InvalidArgument;
        for (signature.params, args) |param, arg| try self.checkBounds(param.ty, arg);
        if (signature.role == .prelude) {
            const result = try self.builtin(self.module.interner.get(signature.name), args);
            try self.checkBounds(signature.result, result);
            return result;
        }
        for (self.module.definitions.items) |definition| {
            if (definition.sig != id) continue;
            const body = definition.body orelse continue;
            var bindings: std.ArrayList(Binding) = .empty;
            defer bindings.deinit(self.allocator);
            try bindings.ensureTotalCapacity(self.allocator, args.len);
            for (signature.params, args) |param, arg| {
                bindings.appendAssumeCapacity(.{ .name = param.name, .value = arg });
            }
            const caller = self.declaration;
            self.declaration = id;
            self.call_depth += 1;
            defer {
                self.declaration = caller;
                self.call_depth -= 1;
            }
            const result = try self.expression(body, &bindings);
            try self.checkBounds(signature.result, result);
            return result;
        }
        return error.MissingDefinition;
    }

    fn checkBounds(self: *const Evaluator, ty: ir.TypeId, value: Value) Error!void {
        if (self.module.types.items[@backingInt(ty)].bounds) |bounds| {
            if (!value.fitsBounds(bounds)) return error.NumericOutOfBounds;
        }
    }

    pub fn check(self: *Evaluator, id: ir.PropId, bindings: []const Binding) Error!bool {
        var scope: std.ArrayList(Binding) = .empty;
        defer scope.deinit(self.allocator);
        try scope.appendSlice(self.allocator, bindings);
        return self.proposition(id, &scope);
    }

    pub fn evaluate(self: *Evaluator, id: ir.ExprId, bindings: []const Binding) Error!Value {
        var scope: std.ArrayList(Binding) = .empty;
        defer scope.deinit(self.allocator);
        try scope.appendSlice(self.allocator, bindings);
        return self.expression(id, &scope);
    }

    fn enter(self: *Evaluator) Error!void {
        if (self.fuel == 0 or self.depth == 512) return error.EvaluationLimit;
        self.fuel -= 1;
        self.depth += 1;
    }

    pub fn proposition(self: *Evaluator, id: ir.PropId, scope: *std.ArrayList(Binding)) Error!bool {
        try self.enter();
        defer self.depth -= 1;
        const index = @backingInt(id);
        if (index >= self.module.propositions.items.len) return error.InvalidExpression;
        return switch (self.module.propositions.items[index]) {
            .eq => |pair| (try self.expression(pair.lhs, scope)).eql(try self.expression(pair.rhs, scope)),
            .neq => |pair| !(try self.expression(pair.lhs, scope)).eql(try self.expression(pair.rhs, scope)),
            .and_prop => |pair| (try self.proposition(pair.lhs, scope)) and (try self.proposition(pair.rhs, scope)),
            .or_prop => |pair| (try self.proposition(pair.lhs, scope)) or (try self.proposition(pair.rhs, scope)),
            .implies_prop => |pair| !(try self.proposition(pair.lhs, scope)) or (try self.proposition(pair.rhs, scope)),
            .not_prop => |inner| !try self.proposition(inner, scope),
            .forall_prop => error.QuantifiedProposition,
            .term_bool => |expr| truth(try self.expression(expr, scope)),
        };
    }

    fn recordBranch(self: *Evaluator, span: ?@import("../ir/span.zig").Span, kind: @FieldType(Branch, "kind"), outcome: usize) Error!void {
        const branches = self.branches orelse return;
        try branches.append(self.allocator, .{
            .declaration = self.declaration orelse return,
            .span = span orelse return,
            .kind = kind,
            .outcome = outcome,
        });
    }

    fn expression(self: *Evaluator, id: ir.ExprId, scope: *std.ArrayList(Binding)) Error!Value {
        try self.enter();
        defer self.depth -= 1;
        const index = @backingInt(id);
        if (index >= self.module.expressions.items.len) return error.InvalidExpression;
        return switch (self.module.expressions.items[index]) {
            .nat => |value| .{ .nat = value },
            .int => |value| .{ .int = value },
            .boolean => |value| .{ .boolean = value },
            .symbol => |value| .{ .symbol = value },
            .variable => |name| blk: {
                var i = scope.items.len;
                while (i != 0) {
                    i -= 1;
                    if (scope.items[i].name == name) break :blk scope.items[i].value;
                }
                break :blk error.UnboundVariable;
            },
            .call => |node| self.call(node.function, try self.arguments(node.args, scope)),
            .constructor => |node| self.construct(node.name, try self.arguments(node.args, scope)),
            .let_bind => |node| blk: {
                const len = scope.items.len;
                defer scope.shrinkRetainingCapacity(len);
                try scope.append(self.allocator, .{ .name = node.name, .value = try self.expression(node.value, scope) });
                break :blk self.expression(node.body, scope);
            },
            .if_expr => |node| blk: {
                const taken = try self.proposition(node.condition, scope);
                try self.recordBranch(self.module.expression_spans.items[index], if (node.is_guard) .guard else .conditional, @intFromBool(taken));
                break :blk self.expression(if (taken) node.then_expr else node.else_expr, scope);
            },
            .field_get => |node| (try self.expression(node.base, scope)).field(node.field) orelse error.InvalidExpression,
            .record_init => |node| self.record(node.ty, node.fields, scope),
            .record_with => |node| blk: {
                const base = try self.expression(node.base, scope);
                if (base != .record) return error.InvalidExpression;
                const fields = try self.allocator.dupe(runtime.Field, base.record);
                for (node.fields) |update| {
                    for (fields) |*field| {
                        if (field.name == update.name) {
                            field.value = try self.expression(update.value, scope);
                            break;
                        }
                    } else return error.InvalidExpression;
                }
                break :blk .{ .record = fields };
            },
            .expect_effect => |expectation| blk: {
                if (self.call_depth == 1) {
                    if (self.expected_effects) |expected| {
                        try expected.append(self.allocator, .{
                            .name = expectation.effect.name,
                            .arguments = try self.arguments(expectation.args, scope),
                            .mode = expectation.mode,
                        });
                    }
                }
                break :blk self.expression(expectation.next, scope);
            },
            .choose => |alternatives| blk: {
                if (alternatives.len == 0) return error.InvalidExpression;
                const selected = if (self.choices) |choices| select: {
                    const offset = choices.items.len;
                    const selected = if (offset < self.decisions.len) self.decisions[offset] else 0;
                    if (selected >= alternatives.len) return error.InvalidArgument;
                    try choices.append(self.allocator, .{ .selected = selected, .alternatives = alternatives });
                    break :select selected;
                } else 0;
                const alternative = alternatives[selected];
                try self.recordBranch(self.module.expression_spans.items[@backingInt(alternative)], .choice, selected);
                break :blk self.expression(alternative, scope);
            },
            .match_expr => |node| blk: {
                const subject = try self.expression(node.value, scope);
                const len = scope.items.len;
                defer scope.shrinkRetainingCapacity(len);
                for (node.arms, 0..) |arm, arm_index| {
                    if (try self.match(arm.pattern, subject, scope)) {
                        try self.recordBranch(arm.span, .match_arm, arm_index);
                        break :blk self.expression(arm.value, scope);
                    }
                    scope.shrinkRetainingCapacity(len);
                }
                break :blk error.NonExhaustiveMatch;
            },
        };
    }

    fn arguments(self: *Evaluator, ids: []const ir.ExprId, scope: *std.ArrayList(Binding)) Error![]const Value {
        if (ids.len == 0) return &.{};
        const values = try self.allocator.alloc(Value, ids.len);
        for (ids, values) |id, *value| value.* = try self.expression(id, scope);
        return values;
    }

    fn record(self: *Evaluator, id: ir.TypeId, nodes: []const ir.FieldValue, scope: *std.ArrayList(Binding)) Error!Value {
        if (ir.mapType(self.module, id)) |map| {
            const keys = ir.mapKeys(self.module, map.key) orelse return error.InvalidExpression;
            if (keys.len != nodes.len) return error.InvalidExpression;
            const fields = try self.allocator.alloc(runtime.Field, keys.len);
            for (keys, fields) |key, *out| {
                const name = ir.mapKeyName(self.module, key.name) orelse return error.InvalidExpression;
                for (nodes) |node| {
                    if (node.name != name) continue;
                    out.* = .{ .name = name, .value = try self.expression(node.value, scope) };
                    break;
                } else return error.InvalidExpression;
            }
            return .{ .record = fields };
        }
        const index = @backingInt(id);
        if (index >= self.module.types.items.len) return error.InvalidExpression;
        const decl_id = self.module.types.items[index].decl orelse return error.InvalidExpression;
        if (decl_id >= self.module.type_decls.items.len) return error.InvalidExpression;
        const declaration = self.module.type_decls.items[decl_id];
        if (declaration.kind != .record or declaration.fields.len != nodes.len) return error.InvalidExpression;
        const fields = try self.allocator.alloc(runtime.Field, declaration.fields.len);
        for (declaration.fields, fields) |decl_field, *out| {
            for (nodes) |node| {
                if (node.name != decl_field.name) continue;
                out.* = .{ .name = node.name, .value = try self.expression(node.value, scope) };
                break;
            } else return error.InvalidExpression;
        }
        return .{ .record = fields };
    }

    fn construct(self: *Evaluator, id: ir.SymId, args: []const Value) Error!Value {
        const name = self.module.interner.get(id);
        if (eql(name, "Nat.zero") or eql(name, "zero")) {
            if (args.len != 0) return error.InvalidArgument;
            return .{ .nat = 0 };
        }
        if (eql(name, "Nat.succ") or eql(name, "succ")) {
            if (args.len != 1) return error.InvalidArgument;
            return self.number("+", args[0], .{ .nat = 1 });
        }
        if (eql(name, "true") or eql(name, "false")) {
            if (args.len != 0) return error.InvalidArgument;
            return .{ .boolean = eql(name, "true") };
        }
        return .{ .variant = .{ .name = id, .args = args } };
    }

    fn match(self: *Evaluator, pattern: ir.Pattern, subject: Value, scope: *std.ArrayList(Binding)) Error!bool {
        try self.enter();
        defer self.depth -= 1;
        switch (pattern) {
            .wildcard => return true,
            .bind => |name| {
                try scope.append(self.allocator, .{ .name = name, .value = subject });
                return true;
            },
            .constructor => |pattern_ctor| {
                const name = self.module.interner.get(pattern_ctor.name);
                switch (subject) {
                    .nat, .big_nat => {
                        const zero = subject == .nat and subject.nat == 0;
                        if (eql(name, "Nat.zero") or eql(name, "zero")) return zero and pattern_ctor.fields.len == 0;
                        if ((!eql(name, "Nat.succ") and !eql(name, "succ")) or zero or pattern_ctor.fields.len != 1) return false;
                        const pred = try self.number("-", subject, .{ .nat = 1 });
                        return self.match(pattern_ctor.fields[0], pred, scope);
                    },
                    .boolean => |flag| return pattern_ctor.fields.len == 0 and eql(name, if (flag) "true" else "false"),
                    .variant => |variant| {
                        if (variant.name != pattern_ctor.name or ir.constructorPatternArity(name, variant.args.len) != pattern_ctor.fields.len)
                            return false;
                        for (variant.args[0..pattern_ctor.fields.len], pattern_ctor.fields) |arg, subpattern| {
                            if (!try self.match(subpattern, arg, scope)) return false;
                        }
                        return true;
                    },
                    else => return false,
                }
            },
        }
    }

    fn builtin(self: *Evaluator, name: []const u8, args: []const Value) Error!Value {
        const map_lookup = std.mem.startsWith(u8, name, ir.map_lookup_prefix);
        if (map_lookup or std.mem.startsWith(u8, name, ir.map_update_prefix)) {
            if (args[0] != .record or args[1] != .variant or args[1].variant.args.len != 0) return error.InvalidArgument;
            const key = ir.mapKeyName(self.module, args[1].variant.name) orelse return error.InvalidArgument;
            if (map_lookup) return args[0].field(key) orelse error.InvalidArgument;
            const fields = try self.allocator.dupe(runtime.Field, args[0].record);
            for (fields) |*entry| {
                if (entry.name != key) continue;
                entry.value = args[2];
                return .{ .record = fields };
            }
            return error.InvalidArgument;
        }
        if (eql(name, "Bool.not")) return .{ .boolean = !try truth(args[0]) };
        if (eql(name, "Bool.and")) return .{ .boolean = (try truth(args[0])) and (try truth(args[1])) };
        if (eql(name, "Bool.or")) return .{ .boolean = (try truth(args[0])) or (try truth(args[1])) };
        if (eql(name, ir.step_reject_successor_fn)) {
            const rejected = self.module.interner.find("StepResult.rejected") orelse return error.MissingDefinition;
            return .{ .variant = .{ .name = rejected, .args = args } };
        }
        if (eql(name, ir.step_result_successor_fn)) {
            if (args[0] != .variant) return error.InvalidArgument;
            const variant = args[0].variant;
            const constructor = self.module.interner.get(variant.name);
            if (ir.stepResultSuccessorIndex(constructor, variant.args.len)) |index| {
                const some = self.module.interner.find("Option.some") orelse return error.MissingDefinition;
                return .{ .variant = .{ .name = some, .args = variant.args[index..][0..1] } };
            }
            const none = self.module.interner.find("Option.none") orelse return error.MissingDefinition;
            return .{ .variant = .{ .name = none, .args = &.{} } };
        }
        if (eql(name, "StepResult.accepted?") or eql(name, "StepResult.rejected?")) {
            if (args[0] != .variant) return error.InvalidArgument;
            const constructor = self.module.interner.get(args[0].variant.name);
            const short = constructor[(std.mem.lastIndexOfScalar(u8, constructor, '.') orelse return .{
                .boolean = eql(constructor, name["StepResult.".len .. name.len - 1]),
            }) + 1 ..];
            return .{ .boolean = eql(short, name["StepResult.".len .. name.len - 1]) };
        }
        if ((std.mem.startsWith(u8, name, "Nat.") or std.mem.startsWith(u8, name, "Int.")) and args.len == 2) {
            return self.number(name[4..], args[0], args[1]);
        }
        return error.MissingDefinition;
    }

    fn number(self: *Evaluator, op: []const u8, a: Value, b: Value) Error!Value {
        if (a == .nat and b == .nat) {
            const x = a.nat;
            const y = b.nat;
            if (eql(op, "-")) return .{ .nat = x -| y };
            if (eql(op, "+")) {
                const sum = @addWithOverflow(x, y);
                if (sum[1] == 0) return .{ .nat = sum[0] };
            } else if (eql(op, "*")) {
                const product = @mulWithOverflow(x, y);
                if (product[1] == 0) return .{ .nat = product[0] };
            } else return .{ .boolean = try compare(op, std.math.order(x, y)) };
        }
        if (a == .int and b == .int) {
            const x = a.int;
            const y = b.int;
            if (eql(op, "+")) {
                const sum = @addWithOverflow(x, y);
                if (sum[1] == 0) return .{ .int = sum[0] };
            } else if (eql(op, "-")) {
                const difference = @subWithOverflow(x, y);
                if (difference[1] == 0) return .{ .int = difference[0] };
            } else if (eql(op, "*")) {
                const product = @mulWithOverflow(x, y);
                if (product[1] == 0) return .{ .int = product[0] };
            } else return .{ .boolean = try compare(op, std.math.order(x, y)) };
        }
        const natural = a == .nat or a == .big_nat;
        const integer = a == .int or a == .big_int;
        if ((!natural and !integer) or (natural and b != .nat and b != .big_nat) or
            (integer and b != .int and b != .big_int)) return error.InvalidArgument;
        var left = try big(self.allocator, a);
        defer left.deinit();
        var right = try big(self.allocator, b);
        defer right.deinit();
        const order = runtime.Big.order(left.toConst(), right.toConst());
        if (natural and eql(op, "-") and order == .lt) return .{ .nat = 0 };
        var result = try std.math.big.int.Managed.init(self.allocator);
        errdefer result.deinit();
        if (eql(op, "+")) {
            try result.add(&left, &right);
        } else if (eql(op, "-")) {
            try result.sub(&left, &right);
        } else if (eql(op, "*")) {
            try result.mul(&left, &right);
        } else {
            const flag = try compare(op, order);
            result.deinit();
            return .{ .boolean = flag };
        }
        if (natural) {
            if (result.toInt(u64)) |value| {
                result.deinit();
                return .{ .nat = value };
            } else |_| return .{ .big_nat = result.toConst() };
        }
        if (result.toInt(i64)) |value| {
            result.deinit();
            return .{ .int = value };
        } else |_| return .{ .big_int = result.toConst() };
    }
};

fn big(allocator: std.mem.Allocator, value: Value) Error!std.math.big.int.Managed {
    return switch (value) {
        .nat => |n| std.math.big.int.Managed.initSet(allocator, n),
        .int => |n| std.math.big.int.Managed.initSet(allocator, n),
        .big_nat, .big_int => |n| blk: {
            var out = try std.math.big.int.Managed.initCapacity(allocator, n.limbs.len);
            out.copy(n) catch |err| {
                out.deinit();
                return err;
            };
            break :blk out;
        },
        else => error.InvalidArgument,
    };
}

fn compare(op: []const u8, ordering: std.math.Order) Error!bool {
    if (eql(op, "==")) return ordering == .eq;
    if (eql(op, "<")) return ordering == .lt;
    if (eql(op, "<=")) return ordering != .gt;
    if (eql(op, ">")) return ordering == .gt;
    if (eql(op, ">=")) return ordering != .lt;
    return error.InvalidArgument;
}

fn truth(value: Value) Error!bool {
    return if (value == .boolean) value.boolean else error.InvalidArgument;
}

fn eql(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

test "Nat arithmetic stays unboxed until it exceeds u64" {
    var memory = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer memory.deinit();
    var module = try ir.CoreModule.init(std.testing.allocator);
    defer module.deinit();

    var evaluator = Evaluator.init(&module, memory.allocator());
    const sum = try evaluator.builtin("Nat.+", &.{ .{ .nat = 50_000 }, .{ .nat = 50_000 } });
    try std.testing.expectEqual(@as(u64, 100_000), sum.nat);
    const large = try evaluator.builtin("Nat.+", &.{ .{ .nat = std.math.maxInt(u64) }, .{ .nat = 1 } });
    try std.testing.expectEqual(@as(u128, 1) << 64, try large.big_nat.toInt(u128));
    try std.testing.expect((try evaluator.builtin("Nat.>", &.{ large, .{ .nat = std.math.maxInt(u64) } })).boolean);
    try std.testing.expectEqual(std.math.maxInt(u64), (try evaluator.builtin("Nat.-", &.{ large, .{ .nat = 1 } })).nat);
}
