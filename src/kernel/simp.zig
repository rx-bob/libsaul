const std = @import("std");
const core = @import("../ir/core.zig");

const Span = @import("../ir/span.zig").Span;

pub const Verdict = enum { proved, refuted, unknown };
pub const TermField = struct { name: core.SymId, value: *Term };
pub const Term = union(enum) {
    variable: core.SymId,
    nat: u64,
    int: i64,
    boolean: bool,
    symbol: core.SymId,
    ctor: struct { name: core.SymId, args: []*Term },
    record: []TermField,
    field: struct { base: *Term, name: core.SymId },
    call: struct { name: core.SymId, args: []*Term },
    conditional: struct { condition: *Formula, yes: *Term, no: *Term },
    opaque_expr: core.ExprId,
    choice_selector: struct { id: usize, first: ?Span, remaining: ?Span },
    fresh_value: usize,
};
pub const Formula = union(enum) {
    truth: bool,
    atom: *Term,
    eq: struct { lhs: *Term, rhs: *Term },
    neq: struct { lhs: *Term, rhs: *Term },
    not: *Formula,
    and_formula: struct { lhs: *Formula, rhs: *Formula },
    or_formula: struct { lhs: *Formula, rhs: *Formula },
    implies_formula: struct { lhs: *Formula, rhs: *Formula },
};
pub const Binding = struct { name: core.SymId, value: *Term };
pub const Fact = struct { formula: *Formula, value: bool = true };
pub const Context = struct {
    module: *const core.CoreModule,
    allocator: std.mem.Allocator,
    bindings: std.ArrayList(Binding) = .empty,
    facts: std.ArrayList(Fact) = .empty,
    fuel: usize = 20_000,
    proof_budget: usize = 4_096,
    next_choice_selector: usize = 0,
    next_fresh_value: usize = 0,
    choice_failure_span: ?Span = null,

    pub fn init(module: *const core.CoreModule, allocator: std.mem.Allocator) Context {
        return .{ .module = module, .allocator = allocator };
    }
    pub fn deinit(self: *Context) void {
        self.bindings.deinit(self.allocator);
        self.facts.deinit(self.allocator);
    }
    pub fn bind(self: *Context, name: core.SymId, value: *Term) std.mem.Allocator.Error!void {
        try self.bindings.append(self.allocator, .{ .name = name, .value = value });
    }
    pub fn assume(self: *Context, formula: *Formula, value: bool) std.mem.Allocator.Error!void {
        try self.facts.append(self.allocator, .{ .formula = formula, .value = value });
    }
    pub fn assumeNumericBounds(self: *Context, value: *Term, ty: core.TypeId) std.mem.Allocator.Error!void {
        const node = self.module.types.items[@backingInt(ty)];
        const bounds = node.bounds orelse return;
        const natural = node.builtin == .nat;
        const lower = try self.allocTerm(if (natural) .{ .nat = @intCast(bounds.lower) } else .{ .int = @intCast(bounds.lower) });
        const upper = try self.allocTerm(if (natural) .{ .nat = @intCast(bounds.upper) } else .{ .int = @intCast(bounds.upper) });
        const relation = try self.intern(if (natural) "Nat.<=" else "Int.<=");
        try self.assume(try self.allocFormula(.{ .atom = try self.makeCall(relation, &.{ lower, value }) }), true);
        try self.assume(try self.allocFormula(.{ .atom = try self.makeCall(relation, &.{ value, upper }) }), true);
    }
    pub fn expression(self: *Context, id: core.ExprId) std.mem.Allocator.Error!*Term {
        var stack: std.ArrayList(core.FnId) = .empty;
        defer stack.deinit(self.allocator);
        return self.normalizeExpr(id, &stack, 0);
    }
    pub fn proposition(self: *Context, id: core.PropId) std.mem.Allocator.Error!*Formula {
        return self.normalizeProp(id, 0);
    }
    pub fn prove(self: *Context, goal: *Formula) std.mem.Allocator.Error!Verdict {
        return self.proveFormula(goal, 0, 0);
    }
    pub fn equal(self: *Context, lhs: *Term, rhs: *Term) std.mem.Allocator.Error!*Formula { return self.compareTerms(lhs, rhs, false); }
    pub fn conjunction(self: *Context, lhs: *Formula, rhs: *Formula) std.mem.Allocator.Error!*Formula { return self.makeAnd(lhs, rhs); }
    pub fn implication(self: *Context, lhs: *Formula, rhs: *Formula) std.mem.Allocator.Error!*Formula { return self.makeImplies(lhs, rhs); }
    pub fn negate(self: *Context, inner: *Formula) std.mem.Allocator.Error!*Formula { return self.makeNot(inner); }
    pub fn trueFormula(self: *Context) std.mem.Allocator.Error!*Formula { return self.allocFormula(.{ .truth = true }); }

    pub fn functionCall(self: *Context, id: core.FnId, args: []*Term) std.mem.Allocator.Error!*Term {
        const index = @backingInt(id);
        if (index >= self.module.signatures.items.len) return self.allocTerm(.{ .opaque_expr = @fromBackingInt(@intCast(0)) });
        const signature = self.module.signatures.items[index];
        if (signature.role == .prelude) return self.reduceBuiltin(null, self.module.interner.get(signature.name), args);
        for (self.module.definitions.items) |definition| {
            if (definition.sig != id or definition.body == null) continue;
            const old_bindings = self.bindings.items.len;
            for (signature.params, args) |param, arg| try self.bind(param.name, arg);
            defer self.bindings.shrinkRetainingCapacity(old_bindings);
            var stack = std.ArrayList(core.FnId).empty;
            defer stack.deinit(self.allocator);
            try stack.append(self.allocator, id);
            const reduced = try self.normalizeExpr(definition.body.?, &stack, 0);
            if (reduced.* == .opaque_expr) return self.makeCall(signature.name, args);
            return reduced;
        }
        return self.allocTerm(.{ .call = .{ .name = signature.name, .args = try self.allocator.dupe(*Term, args) } });
    }

    pub fn makeFreshValue(self: *Context) std.mem.Allocator.Error!*Term {
        const value = try self.allocTerm(.{ .fresh_value = self.next_fresh_value });
        self.next_fresh_value += 1;
        return value;
    }
    pub fn makeVariable(self: *Context, name: core.SymId) std.mem.Allocator.Error!*Term { return self.allocTerm(.{ .variable = name }); }
    pub fn makeConstructor(self: *Context, name: core.SymId, args: []*Term) std.mem.Allocator.Error!*Term {
        const text = self.module.interner.get(name);
        if (std.mem.eql(u8, text, "Nat.zero") and args.len == 0) return self.allocTerm(.{ .nat = 0 });
        if (std.mem.eql(u8, text, "Nat.succ") and args.len == 1 and args[0].* == .nat and args[0].nat != std.math.maxInt(u64))
            return self.allocTerm(.{ .nat = args[0].nat + 1 });
        return self.allocTerm(.{ .ctor = .{ .name = name, .args = try self.allocator.dupe(*Term, args) } });
    }
    pub fn makeField(self: *Context, base: *Term, name: core.SymId) std.mem.Allocator.Error!*Term {
        return self.projectField(base, name, 0);
    }

    fn projectField(self: *Context, base: *Term, name: core.SymId, depth: usize) std.mem.Allocator.Error!*Term {
        switch (base.*) {
            .record => |fields| for (fields) |field| {
                if (field.name == name) return field.value;
            },
            .conditional => |branch| if (depth < 128 and self.proof_budget != 0) {
                self.proof_budget -= 1;
                const yes = try self.projectField(branch.yes, name, depth + 1);
                const no = try self.projectField(branch.no, name, depth + 1);
                if (yes == no or termEql(yes.*, no.*)) return yes;
                return self.allocTerm(.{ .conditional = .{ .condition = branch.condition, .yes = yes, .no = no } });
            },
            else => {},
        }
        return self.allocTerm(.{ .field = .{ .base = base, .name = name } });
    }
    pub fn makeTruth(self: *Context, value: bool) std.mem.Allocator.Error!*Formula { return self.allocFormula(.{ .truth = value }); }
    pub fn render(self: *Context, formula: *Formula) std.mem.Allocator.Error![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        try renderFormula(self.module, self.allocator, &out, formula.*, 0);
        return out.toOwnedSlice(self.allocator);
    }

    const MatchResult = union(enum) { matched, missed, unknown };

    fn allocTerm(self: *Context, value: Term) std.mem.Allocator.Error!*Term {
        const out = try self.allocator.create(Term);
        out.* = value;
        return out;
    }
    fn allocFormula(self: *Context, value: Formula) std.mem.Allocator.Error!*Formula {
        const out = try self.allocator.create(Formula);
        out.* = value;
        return out;
    }
    fn consume(self: *Context) std.mem.Allocator.Error!void {
        if (self.fuel == 0) return error.OutOfMemory;
        self.fuel -= 1;
    }

    fn normalizeExpr(self: *Context, id: core.ExprId, calls: *std.ArrayList(core.FnId), depth: usize) std.mem.Allocator.Error!*Term {
        try self.consume();
        if (depth > 256) return self.allocTerm(.{ .opaque_expr = id });
        const index = @intFromEnum(id);
        if (index >= self.module.expressions.items.len) return self.allocTerm(.{ .opaque_expr = id });
        const expr_node = self.module.expressions.items[index];
        switch (expr_node) {
            .variable => |name| {
                var i = self.bindings.items.len;
                while (i != 0) {
                    i -= 1;
                    if (self.bindings.items[i].name == name) return self.bindings.items[i].value;
                }
                return self.allocTerm(.{ .variable = name });
            },
            .nat => |value| return self.allocTerm(.{ .nat = value }),
            .int => |value| return self.allocTerm(.{ .int = value }),
            .boolean => |value| return self.allocTerm(.{ .boolean = value }),
            .symbol => |value| return self.allocTerm(.{ .symbol = value }),
            .constructor => |node| {
                const args = try self.termArgs(node.args, calls, depth + 1);
                const name = self.module.interner.get(node.name);
                if (std.mem.eql(u8, name, "Nat.zero") and args.len == 0) return self.allocTerm(.{ .nat = 0 });
                if (std.mem.eql(u8, name, "Nat.succ") and args.len == 1 and args[0].* == .nat and args[0].nat != std.math.maxInt(u64))
                    return self.allocTerm(.{ .nat = args[0].nat + 1 });
                if (std.mem.eql(u8, name, "true") and args.len == 0) return self.allocTerm(.{ .boolean = true });
                if (std.mem.eql(u8, name, "false") and args.len == 0) return self.allocTerm(.{ .boolean = false });
                return self.allocTerm(.{ .ctor = .{ .name = node.name, .args = args } });
            },
            .record_init => |node| {
                const fields = try self.allocator.alloc(TermField, node.fields.len);
                for (node.fields, fields) |field, *out| out.* = .{ .name = field.name, .value = try self.normalizeExpr(field.value, calls, depth + 1) };
                return self.allocTerm(.{ .record = fields });
            },
            .record_with => |node| {
                const base = try self.normalizeExpr(node.base, calls, depth + 1);
                if (base.* != .record) return self.allocTerm(.{ .opaque_expr = id });
                const fields = try self.allocator.dupe(TermField, base.record);
                for (node.fields) |update| {
                    for (fields) |*field| {
                        if (field.name == update.name) {
                            field.value = try self.normalizeExpr(update.value, calls, depth + 1);
                            break;
                        }
                    } else return self.allocTerm(.{ .opaque_expr = id });
                }
                return self.allocTerm(.{ .record = fields });
            },
            .field_get => |node| {
                const base = try self.normalizeExpr(node.base, calls, depth + 1);
                return self.projectField(base, node.field, depth + 1);
            },
            .let_bind => |node| {
                const value = try self.normalizeExpr(node.value, calls, depth + 1);
                const old_len = self.bindings.items.len;
                defer self.bindings.shrinkRetainingCapacity(old_len);
                try self.bind(node.name, value);
                return self.normalizeExpr(node.body, calls, depth + 1);
            },
            .if_expr => |node| {
                const condition = try self.normalizeProp(node.condition, depth + 1);
                const verdict = try self.proveFormula(condition, 0, depth + 1);
                if (verdict == .proved) return self.normalizeExpr(node.then_expr, calls, depth + 1);
                if (verdict == .refuted) return self.normalizeExpr(node.else_expr, calls, depth + 1);
                return self.allocTerm(.{ .conditional = .{
                    .condition = condition,
                    .yes = try self.normalizeExpr(node.then_expr, calls, depth + 1),
                    .no = try self.normalizeExpr(node.else_expr, calls, depth + 1),
                } });
            },
            .call => |node| {
                const args = try self.termArgs(node.args, calls, depth + 1);
                const signature_index = @intFromEnum(node.function);
                if (signature_index >= self.module.signatures.items.len) return self.allocTerm(.{ .opaque_expr = id });
                const signature = self.module.signatures.items[signature_index];
                const name = self.module.interner.get(signature.name);
                if (signature.role == .prelude) return self.reduceBuiltin(id, name, args);
                for (calls.items) |prior| if (prior == node.function) return self.allocTerm(.{ .call = .{ .name = signature.name, .args = args } });
                for (self.module.definitions.items) |definition| {
                    if (definition.sig != node.function or definition.body == null) continue;
                    const old_bindings = self.bindings.items.len;
                    const old_calls = calls.items.len;
                    defer {
                        self.bindings.shrinkRetainingCapacity(old_bindings);
                        calls.shrinkRetainingCapacity(old_calls);
                    }
                    for (signature.params, args) |param, arg| try self.bind(param.name, arg);
                    try calls.append(self.allocator, node.function);
                    const reduced = try self.normalizeExpr(definition.body.?, calls, depth + 1);
                    if (reduced.* == .opaque_expr) return self.makeCall(signature.name, args);
                    return reduced;
                }
                return self.allocTerm(.{ .call = .{ .name = signature.name, .args = args } });
            },
            .expect_effect => |expectation| return self.normalizeExpr(expectation.next, calls, depth + 1),
            .choose => |alternatives| return self.normalizeChoice(alternatives, calls, depth + 1),
            .match_expr => |node| {
                const subject = try self.normalizeExpr(node.value, calls, depth + 1);
                return self.normalizeMatch(subject, node.arms, id, calls, depth + 1);
            },
        }
    }

    fn normalizeChoice(self: *Context, alternatives: []const core.ExprId, calls: *std.ArrayList(core.FnId), depth: usize) std.mem.Allocator.Error!*Term {
        if (alternatives.len == 1) return self.normalizeExpr(alternatives[0], calls, depth);
        const middle = alternatives.len / 2;
        // Every inlining creates independent selectors. Repeated references
        // to a bound term share the result of that single invocation.
        const selector = try self.allocTerm(.{ .choice_selector = .{
            .id = self.next_choice_selector,
            .first = self.module.expression_spans.items[@backingInt(alternatives[0])],
            .remaining = self.module.expression_spans.items[@backingInt(alternatives[middle])],
        } });
        self.next_choice_selector += 1;
        return self.allocTerm(.{ .conditional = .{
            .condition = try self.allocFormula(.{ .atom = selector }),
            .yes = try self.normalizeChoice(alternatives[0..middle], calls, depth + 1),
            .no = try self.normalizeChoice(alternatives[middle..], calls, depth + 1),
        } });
    }

    fn normalizeMatch(self: *Context, subject: *Term, arms: []const core.MatchArm, original: core.ExprId, calls: *std.ArrayList(core.FnId), depth: usize) std.mem.Allocator.Error!*Term {
        if (depth > 256) return self.allocTerm(.{ .opaque_expr = original });
        if (subject.* == .conditional) {
            const yes = try self.normalizeMatch(subject.conditional.yes, arms, original, calls, depth + 1);
            const no = try self.normalizeMatch(subject.conditional.no, arms, original, calls, depth + 1);
            return self.allocTerm(.{ .conditional = .{ .condition = subject.conditional.condition, .yes = yes, .no = no } });
        }
        for (arms) |arm| {
            const old_len = self.bindings.items.len;
            const matched = try self.matchPattern(arm.pattern, subject, depth + 1);
            switch (matched) {
                .unknown => {
                    self.bindings.shrinkRetainingCapacity(old_len);
                    return self.allocTerm(.{ .opaque_expr = original });
                },
                .missed => self.bindings.shrinkRetainingCapacity(old_len),
                .matched => {
                    const value = try self.normalizeExpr(arm.value, calls, depth + 1);
                    self.bindings.shrinkRetainingCapacity(old_len);
                    return value;
                },
            }
        }
        return self.allocTerm(.{ .opaque_expr = original });
    }

    fn termArgs(self: *Context, ids: []const core.ExprId, calls: *std.ArrayList(core.FnId), depth: usize) std.mem.Allocator.Error![]*Term {
        const out = try self.allocator.alloc(*Term, ids.len);
        for (ids, out) |id, *term| term.* = try self.normalizeExpr(id, calls, depth + 1);
        return out;
    }
    fn matchPattern(self: *Context, pattern: core.Pattern, subject: *Term, depth: usize) std.mem.Allocator.Error!MatchResult {
        if (depth > 128) return .unknown;
        switch (pattern) {
            .wildcard => return .matched,
            .bind => |name| {
                try self.bind(name, subject);
                return .matched;
            },
            .constructor => |node| {
                if (subject.* == .nat) {
                    const constructor = self.module.interner.get(node.name);
                    if (std.mem.eql(u8, constructor, "Nat.zero")) return if (subject.nat == 0 and node.fields.len == 0) .matched else .missed;
                    if (std.mem.eql(u8, constructor, "Nat.succ")) {
                        if (subject.nat == 0 or node.fields.len != 1) return .missed;
                        const predecessor = try self.allocTerm(.{ .nat = subject.nat - 1 });
                        const old_len = self.bindings.items.len;
                        const result = try self.matchPattern(node.fields[0], predecessor, depth + 1);
                        if (result != .matched) self.bindings.shrinkRetainingCapacity(old_len);
                        return result;
                    }
                    return .missed;
                }
                if (subject.* == .boolean) {
                    const constructor = self.module.interner.get(node.name);
                    const matches = (subject.boolean and std.mem.eql(u8, constructor, "true")) or
                        (!subject.boolean and std.mem.eql(u8, constructor, "false"));
                    return if (matches and node.fields.len == 0) .matched else .missed;
                }
                if (subject.* != .ctor) return .unknown;
                const constructor = self.module.interner.get(node.name);
                if (subject.ctor.name != node.name or core.constructorPatternArity(constructor, subject.ctor.args.len) != node.fields.len)
                    return .missed;
                const old_len = self.bindings.items.len;
                for (node.fields, subject.ctor.args[0..node.fields.len]) |child, value| {
                    const result = try self.matchPattern(child, value, depth + 1);
                    if (result != .matched) {
                        self.bindings.shrinkRetainingCapacity(old_len);
                        return result;
                    }
                }
                return .matched;
            },
        }
    }

    fn mapLookup(self: *Context, name: []const u8, map: *Term, key: *Term) std.mem.Allocator.Error!*Term {
        if (map.* == .call and map.call.args.len == 3 and
            std.mem.startsWith(u8, self.module.interner.get(map.call.name), core.map_update_prefix))
        {
            const args = map.call.args;
            const same = try self.equal(args[1], key);
            if (same.* == .truth and same.truth) return args[2];
            const previous = try self.mapLookup(name, args[0], key);
            if (same.* == .truth) return previous;
            return self.allocTerm(.{ .conditional = .{ .condition = same, .yes = args[2], .no = previous } });
        }
        if (map.* == .record and key.* == .ctor) {
            if (core.mapKeyName(self.module, key.ctor.name)) |field| {
                return self.projectField(map, field, 0);
            }
        }
        const symbol = self.module.interner.find(name).?;
        return self.allocTerm(.{ .call = .{ .name = symbol, .args = try self.allocator.dupe(*Term, &.{ map, key }) } });
    }

    fn reduceBuiltin(self: *Context, expression_id: ?core.ExprId, name: []const u8, args: []const *Term) std.mem.Allocator.Error!*Term {
        if (std.mem.startsWith(u8, name, core.map_lookup_prefix) and args.len == 2) {
            return self.mapLookup(name, args[0], args[1]);
        }
        if (std.mem.startsWith(u8, name, core.map_update_prefix) and args.len == 3 and
            args[0].* == .record and args[1].* == .ctor)
        {
            if (core.mapKeyName(self.module, args[1].ctor.name)) |key| {
                const fields = try self.allocator.dupe(TermField, args[0].record);
                for (fields) |*field| {
                    if (field.name != key) continue;
                    field.value = args[2];
                    return self.allocTerm(.{ .record = fields });
                }
            }
        }
        if (std.mem.eql(u8, name, "Bool.not") and args.len == 1 and args[0].* == .boolean)
            return self.allocTerm(.{ .boolean = !args[0].boolean });
        if ((std.mem.eql(u8, name, "Bool.and") or std.mem.eql(u8, name, "Bool.or")) and args.len == 2) {
            if (args[0].* == .boolean and args[1].* == .boolean)
                return self.allocTerm(.{ .boolean = if (std.mem.eql(u8, name, "Bool.and")) args[0].boolean and args[1].boolean else args[0].boolean or args[1].boolean });
            if (std.mem.eql(u8, name, "Bool.and") and args[0].* == .boolean and args[0].boolean) return args[1];
            if (std.mem.eql(u8, name, "Bool.and") and args[1].* == .boolean and args[1].boolean) return args[0];
            if (std.mem.eql(u8, name, "Bool.or") and args[0].* == .boolean and !args[0].boolean) return args[1];
            if (std.mem.eql(u8, name, "Bool.or") and args[1].* == .boolean and !args[1].boolean) return args[0];
        }
        if (std.mem.eql(u8, name, core.step_reject_successor_fn) and args.len == 2) {
            const rejected = self.module.interner.find("StepResult.rejected").?;
            return self.allocTerm(.{ .ctor = .{ .name = rejected, .args = try self.allocator.dupe(*Term, args) } });
        }
        const successor = std.mem.eql(u8, name, core.step_result_successor_fn);
        if (successor or std.mem.eql(u8, name, "StepResult.accepted?") or std.mem.eql(u8, name, "StepResult.rejected?")) {
            if (args.len == 1 and args[0].* == .conditional) {
                const yes = try self.reduceBuiltin(null, name, &.{args[0].conditional.yes});
                const no = try self.reduceBuiltin(null, name, &.{args[0].conditional.no});
                return self.allocTerm(.{ .conditional = .{ .condition = args[0].conditional.condition, .yes = yes, .no = no } });
            }
            if (args.len == 1 and args[0].* == .ctor) {
                const constructor = self.module.interner.get(args[0].ctor.name);
                if (successor) {
                    const values = args[0].ctor.args;
                    if (core.stepResultSuccessorIndex(constructor, values.len)) |index| {
                        return self.allocTerm(.{ .ctor = .{
                            .name = self.module.interner.find("Option.some").?,
                            .args = values[index..][0..1],
                        } });
                    }
                    return self.allocTerm(.{ .ctor = .{
                        .name = self.module.interner.find("Option.none").?,
                        .args = &.{},
                    } });
                }
                const accepted = std.mem.endsWith(u8, constructor, "accepted");
                return self.allocTerm(.{ .boolean = if (std.mem.eql(u8, name, "StepResult.accepted?")) accepted else !accepted });
            }
        }
        const op = if (std.mem.lastIndexOfScalar(u8, name, '.')) |dot| name[dot + 1 ..] else name;
        if (args.len == 2 and (std.mem.startsWith(u8, name, "Nat.") or std.mem.startsWith(u8, name, "Int."))) {
            const lhs = args[0].*;
            const rhs = args[1].*;
            if (lhs == .nat and rhs == .nat) {
                if (std.mem.eql(u8, op, "+")) {
                    const sum = @addWithOverflow(lhs.nat, rhs.nat);
                    if (sum[1] == 0) return self.allocTerm(.{ .nat = sum[0] });
                } else if (std.mem.eql(u8, op, "-")) return self.allocTerm(.{ .nat = lhs.nat -| rhs.nat })
                else if (std.mem.eql(u8, op, "*")) {
                    const product = @mulWithOverflow(lhs.nat, rhs.nat);
                    if (product[1] == 0) return self.allocTerm(.{ .nat = product[0] });
                } else if (compare(op, std.math.order(lhs.nat, rhs.nat))) |value| return self.allocTerm(.{ .boolean = value });
            }
            if (lhs == .int and rhs == .int) {
                if (std.mem.eql(u8, op, "+")) {
                    const sum = @addWithOverflow(lhs.int, rhs.int);
                    if (sum[1] == 0) return self.allocTerm(.{ .int = sum[0] });
                } else if (std.mem.eql(u8, op, "-")) {
                    const difference = @subWithOverflow(lhs.int, rhs.int);
                    if (difference[1] == 0) return self.allocTerm(.{ .int = difference[0] });
                } else if (std.mem.eql(u8, op, "*")) {
                    const product = @mulWithOverflow(lhs.int, rhs.int);
                    if (product[1] == 0) return self.allocTerm(.{ .int = product[0] });
                } else if (compare(op, std.math.order(lhs.int, rhs.int))) |value| return self.allocTerm(.{ .boolean = value });
            }
            if (std.mem.eql(u8, op, "+")) {
                if (isZero(args[1])) return args[0];
                if (isZero(args[0])) return args[1];
                if (self.isSucc(args[1])) {
                    const inner = try self.makeCall(try self.intern(name), &.{ args[0], args[1].ctor.args[0] });
                    return self.allocTerm(.{ .ctor = .{ .name = try self.intern("Nat.succ"), .args = try self.allocator.dupe(*Term, &.{inner}) } });
                }
            }
            if (std.mem.eql(u8, op, "-")) {
                if (isZero(args[1])) return args[0];
                if (termEql(lhs, rhs)) return self.allocTerm(if (std.mem.startsWith(u8, name, "Int.")) .{ .int = 0 } else .{ .nat = 0 });
            }
            if (std.mem.eql(u8, op, "*")) {
                if (isZero(args[0]) or isZero(args[1])) return self.allocTerm(.{ .nat = 0 });
                if (isOne(args[0])) return args[1];
                if (isOne(args[1])) return args[0];
            }
            // Normalize order operators so hypotheses written with >=/greater
            // forms can discharge equivalent <= propositions.
            if (std.mem.eql(u8, op, ">=") or std.mem.eql(u8, op, ">")) {
                const reverse = if (std.mem.eql(u8, op, ">=")) "<=" else "<";
                return self.makeCall(try self.intern(if (std.mem.startsWith(u8, name, "Int.")) (if (std.mem.eql(u8, reverse, "<=")) "Int.<=" else "Int.<") else (if (std.mem.eql(u8, reverse, "<=")) "Nat.<=" else "Nat.<")), &.{ args[1], args[0] });
            }
        }
        const signature = findSignatureByName(self.module, name);
        if (signature) |id| return self.allocTerm(.{ .call = .{ .name = id, .args = try self.allocator.dupe(*Term, args) } });
        return if (expression_id) |id| self.allocTerm(.{ .opaque_expr = id }) else self.allocTerm(.{ .call = .{ .name = try self.intern(name), .args = try self.allocator.dupe(*Term, args) } });
    }

    fn makeCall(self: *Context, name: core.SymId, args: []const *Term) std.mem.Allocator.Error!*Term {
        return self.allocTerm(.{ .call = .{ .name = name, .args = try self.allocator.dupe(*Term, args) } });
    }
    fn isSucc(self: *Context, term: *const Term) bool {
        return term.* == .ctor and std.mem.eql(u8, self.module.interner.get(term.ctor.name), "Nat.succ");
    }
    fn intern(self: *Context, text: []const u8) std.mem.Allocator.Error!core.SymId {
        // The module's string pool is immutable during proof checking. Resolve
        // canonical prelude names from signatures/constructors when possible.
        for (self.module.signatures.items) |sig| if (std.mem.eql(u8, self.module.interner.get(sig.name), text)) return sig.name;
        for (self.module.type_decls.items) |decl| for (decl.constructors) |ctor| if (std.mem.eql(u8, self.module.interner.get(ctor.name), text)) return ctor.name;
        return error.OutOfMemory;
    }

    fn normalizeProp(self: *Context, id: core.PropId, depth: usize) std.mem.Allocator.Error!*Formula {
        try self.consume();
        if (depth > 128) return self.allocFormula(.{ .atom = try self.allocTerm(.{ .opaque_expr = @fromBackingInt(@intCast(@backingInt(id))) }) });
        const index = @backingInt(id);
        if (index >= self.module.propositions.items.len) return self.allocFormula(.{ .truth = false });
        return switch (self.module.propositions.items[index]) {
            .eq => |pair| self.compareTerms(try self.expression(pair.lhs), try self.expression(pair.rhs), false),
            .neq => |pair| self.compareTerms(try self.expression(pair.lhs), try self.expression(pair.rhs), true),
            .and_prop => |pair| self.makeAnd(try self.normalizeProp(pair.lhs, depth + 1), try self.normalizeProp(pair.rhs, depth + 1)),
            .or_prop => |pair| self.makeOr(try self.normalizeProp(pair.lhs, depth + 1), try self.normalizeProp(pair.rhs, depth + 1)),
            .implies_prop => |pair| self.makeImplies(try self.normalizeProp(pair.lhs, depth + 1), try self.normalizeProp(pair.rhs, depth + 1)),
            .not_prop => |inner| self.makeNot(try self.normalizeProp(inner, depth + 1)),
            .forall_prop => |node| blk: {
                _ = node;
                break :blk self.allocFormula(.{ .atom = try self.allocTerm(.{ .opaque_expr = @fromBackingInt(@intCast(@backingInt(id))) }) });
            },
            .term_bool => |expr| blk: {
                const term = try self.expression(expr);
                if (term.* == .boolean) break :blk self.allocFormula(.{ .truth = term.boolean });
                if (term.* == .call) {
                    const name = self.module.interner.get(term.call.name);
                    if (std.mem.eql(u8, name, "Bool.not") and term.call.args.len == 1) {
                        const inner = try self.allocFormula(.{ .atom = term.call.args[0] });
                        break :blk self.makeNot(inner);
                    }
                    if (std.mem.eql(u8, name, "Bool.and") and term.call.args.len == 2)
                        break :blk self.makeAnd(try self.termFormula(term.call.args[0]), try self.termFormula(term.call.args[1]));
                    if (std.mem.eql(u8, name, "Bool.or") and term.call.args.len == 2)
                        break :blk self.makeOr(try self.termFormula(term.call.args[0]), try self.termFormula(term.call.args[1]));
                }
                break :blk self.allocFormula(.{ .atom = term });
            },
        };
    }
    fn termFormula(self: *Context, term: *Term) std.mem.Allocator.Error!*Formula {
        if (term.* == .boolean) return self.allocFormula(.{ .truth = term.boolean });
        if (term.* == .call) {
            const name = self.module.interner.get(term.call.name);
            if (std.mem.eql(u8, name, "Nat.==") or std.mem.eql(u8, name, "Int.==")) {
                if (term.call.args.len == 2) return self.compareTerms(term.call.args[0], term.call.args[1], false);
            }
            if (std.mem.eql(u8, name, "Nat.!=" ) or std.mem.eql(u8, name, "Int.!=")) {
                if (term.call.args.len == 2) return self.compareTerms(term.call.args[0], term.call.args[1], true);
            }
            if (std.mem.eql(u8, name, "Bool.not") and term.call.args.len == 1)
                return self.makeNot(try self.termFormula(term.call.args[0]));
            if (std.mem.eql(u8, name, "Bool.and") and term.call.args.len == 2)
                return self.makeAnd(try self.termFormula(term.call.args[0]), try self.termFormula(term.call.args[1]));
            if (std.mem.eql(u8, name, "Bool.or") and term.call.args.len == 2)
                return self.makeOr(try self.termFormula(term.call.args[0]), try self.termFormula(term.call.args[1]));
        }
        return self.allocFormula(.{ .atom = term });
    }

    fn compareTerms(self: *Context, lhs: *Term, rhs: *Term, reversed: bool) std.mem.Allocator.Error!*Formula {
        if (termEql(lhs.*, rhs.*)) return self.allocFormula(.{ .truth = !reversed });
        if (lhs.* == .ctor and rhs.* == .ctor) {
            if (lhs.ctor.name != rhs.ctor.name or lhs.ctor.args.len != rhs.ctor.args.len)
                return self.allocFormula(.{ .truth = reversed });
            if (!reversed) {
                var result = try self.allocFormula(.{ .truth = true });
                for (lhs.ctor.args, rhs.ctor.args) |left, right|
                    result = try self.makeAnd(result, try self.compareTerms(left, right, false));
                return result;
            }
        }
        if (lhs.* == .nat and rhs.* == .nat) return self.allocFormula(.{ .truth = if (reversed) lhs.nat != rhs.nat else lhs.nat == rhs.nat });
        if (lhs.* == .int and rhs.* == .int) return self.allocFormula(.{ .truth = if (reversed) lhs.int != rhs.int else lhs.int == rhs.int });
        if (lhs.* == .boolean and rhs.* == .boolean) return self.allocFormula(.{ .truth = if (reversed) lhs.boolean != rhs.boolean else lhs.boolean == rhs.boolean });
        if (lhs.* == .symbol and rhs.* == .symbol) return self.allocFormula(.{ .truth = if (reversed) lhs.symbol != rhs.symbol else lhs.symbol == rhs.symbol });
        return self.allocFormula(if (reversed) .{ .neq = .{ .lhs = lhs, .rhs = rhs } } else .{ .eq = .{ .lhs = lhs, .rhs = rhs } });
    }
    fn makeNot(self: *Context, inner: *Formula) std.mem.Allocator.Error!*Formula {
        if (inner.* == .truth) return self.allocFormula(.{ .truth = !inner.truth });
        if (inner.* == .not) return inner.not;
        return self.allocFormula(.{ .not = inner });
    }
    fn makeAnd(self: *Context, lhs: *Formula, rhs: *Formula) std.mem.Allocator.Error!*Formula {
        if (lhs.* == .truth) return if (lhs.truth) rhs else lhs;
        if (rhs.* == .truth) return if (rhs.truth) lhs else rhs;
        if (formulaEql(lhs.*, rhs.*)) return lhs;
        return self.allocFormula(.{ .and_formula = .{ .lhs = lhs, .rhs = rhs } });
    }
    fn makeOr(self: *Context, lhs: *Formula, rhs: *Formula) std.mem.Allocator.Error!*Formula {
        if (lhs.* == .truth) return if (lhs.truth) lhs else rhs;
        if (rhs.* == .truth) return if (rhs.truth) rhs else lhs;
        if (formulaEql(lhs.*, rhs.*)) return lhs;
        return self.allocFormula(.{ .or_formula = .{ .lhs = lhs, .rhs = rhs } });
    }
    fn makeImplies(self: *Context, lhs: *Formula, rhs: *Formula) std.mem.Allocator.Error!*Formula {
        if (lhs.* == .truth) return if (lhs.truth) rhs else self.allocFormula(.{ .truth = true });
        if (rhs.* == .truth and rhs.truth) return rhs;
        if (lhs.* == .truth and !lhs.truth) return self.allocFormula(.{ .truth = true });
        if (formulaEql(lhs.*, rhs.*)) return self.allocFormula(.{ .truth = true });
        return self.allocFormula(.{ .implies_formula = .{ .lhs = lhs, .rhs = rhs } });
    }

    fn proveFormula(self: *Context, formula: *Formula, split_depth: usize, depth: usize) std.mem.Allocator.Error!Verdict {
        if (depth > 128 or self.proof_budget == 0) return .unknown;
        self.proof_budget -= 1;
        const reduced = try self.reduceByFacts(formula, depth + 1);
        if (reduced.* == .truth) return if (reduced.truth) .proved else .refuted;
        if (@import("nat_order.zig").entails(self.module, reduced, self.facts.items, termEql)) return .proved;
        for (self.facts.items) |fact| if (fact.value and fact.formula.* == .implies_formula) {
            if (formulaEql(fact.formula.implies_formula.rhs.*, reduced.*) and
                try self.proveFormula(fact.formula.implies_formula.lhs, split_depth, depth + 1) == .proved) return .proved;
        };
        if (try self.tautology(reduced)) |verdict| return verdict;
        switch (reduced.*) {
            .and_formula => |pair| {
                const left = try self.proveFormula(pair.lhs, split_depth, depth + 1);
                if (left != .proved) return left;
                return self.proveFormula(pair.rhs, split_depth, depth + 1);
            },
            .or_formula => |pair| {
                const left = try self.proveFormula(pair.lhs, split_depth, depth + 1);
                if (left == .proved) return .proved;
                const right = try self.proveFormula(pair.rhs, split_depth, depth + 1);
                if (right == .proved) return .proved;
            },
            .implies_formula => |pair| {
                const premise = try self.proveFormula(pair.lhs, split_depth, depth + 1);
                if (premise == .refuted) return .proved;
                if (premise == .proved) return self.proveFormula(pair.rhs, split_depth, depth + 1);
                const old_len = self.facts.items.len;
                defer self.facts.shrinkRetainingCapacity(old_len);
                try self.assume(pair.lhs, true);
                const consequent = try self.proveFormula(pair.rhs, split_depth, depth + 1);
                return if (consequent == .proved) .proved else .unknown;
            },
            else => {},
        }
        if (split_depth < 6) {
            if (findConditional(reduced)) |condition| {
                const old_len = self.facts.items.len;
                try self.assume(condition, true);
                const yes = try self.proveFormula(formula, split_depth + 1, depth + 1);
                self.facts.shrinkRetainingCapacity(old_len);
                try self.assume(condition, false);
                const no = try self.proveFormula(formula, split_depth + 1, depth + 1);
                self.facts.shrinkRetainingCapacity(old_len);
                if (yes == .proved and no == .proved) return .proved;
                if (condition.* == .atom and condition.atom.* == .choice_selector and self.choice_failure_span == null) {
                    const choice = condition.atom.choice_selector;
                    self.choice_failure_span = if (yes != .proved) choice.first else choice.remaining;
                }
                if (yes == .refuted and no == .refuted) return .refuted;
            }
        }
        return .unknown;
    }

    fn reduceByFacts(self: *Context, formula: *Formula, depth: usize) std.mem.Allocator.Error!*Formula {
        if (depth > 128) return formula;
        for (self.facts.items) |fact| {
            if (formulaEql(fact.formula.*, formula.*)) return self.allocFormula(.{ .truth = fact.value });
            if (formula.* == .eq and fact.formula.* == .neq and
                equalOperands(formula.eq.lhs, formula.eq.rhs, fact.formula.neq.lhs, fact.formula.neq.rhs))
            {
                return self.allocFormula(.{ .truth = !fact.value });
            }
            if (formula.* == .neq and fact.formula.* == .eq and
                equalOperands(formula.neq.lhs, formula.neq.rhs, fact.formula.eq.lhs, fact.formula.eq.rhs))
            {
                return self.allocFormula(.{ .truth = !fact.value });
            }
        }
        if (formula.* == .not) {
            const inner = formula.not;
            for (self.facts.items) |fact| {
                if (formulaEql(fact.formula.*, inner.*)) return self.allocFormula(.{ .truth = !fact.value });
                if (fact.formula.* == .not and formulaEql(fact.formula.not.*, inner.*)) return self.allocFormula(.{ .truth = fact.value });
            }
        }
        switch (formula.*) {
            .atom => |term| return self.termFormula(try self.resolveTerm(term, depth + 1)),
            .eq => |pair| return self.compareTerms(try self.resolveTerm(pair.lhs, depth + 1), try self.resolveTerm(pair.rhs, depth + 1), false),
            .neq => |pair| return self.compareTerms(try self.resolveTerm(pair.lhs, depth + 1), try self.resolveTerm(pair.rhs, depth + 1), true),
            .not => |inner| return self.makeNot(try self.reduceByFacts(inner, depth + 1)),
            .and_formula => |pair| return self.makeAnd(try self.reduceByFacts(pair.lhs, depth + 1), try self.reduceByFacts(pair.rhs, depth + 1)),
            .or_formula => |pair| return self.makeOr(try self.reduceByFacts(pair.lhs, depth + 1), try self.reduceByFacts(pair.rhs, depth + 1)),
            .implies_formula => |pair| return self.makeImplies(try self.reduceByFacts(pair.lhs, depth + 1), try self.reduceByFacts(pair.rhs, depth + 1)),
            else => return formula,
        }
    }
    fn resolveTerm(self: *Context, term: *Term, depth: usize) std.mem.Allocator.Error!*Term {
        if (depth > 128) return term;
        for (self.facts.items, 0..) |fact, fact_index| {
            if (!fact.value) continue;
            if (fact.formula.* == .eq and termEql(term.*, fact.formula.eq.lhs.*)) return fact.formula.eq.rhs;
            if (fact.formula.* != .implies_formula) continue;
            const implication_node = fact.formula.implies_formula;
            if (implication_node.rhs.* != .eq or !termEql(term.*, implication_node.rhs.eq.lhs.*)) continue;
            if (try self.proveWithoutFact(implication_node.lhs, fact_index, depth + 1) == .proved) return implication_node.rhs.eq.rhs;
        }
        switch (term.*) {
            .conditional => |node| {
                const verdict = try self.proveFormula(node.condition, 0, depth + 1);
                if (verdict == .proved) return self.resolveTerm(node.yes, depth + 1);
                if (verdict == .refuted) return self.resolveTerm(node.no, depth + 1);
                const yes = try self.resolveTerm(node.yes, depth + 1);
                const no = try self.resolveTerm(node.no, depth + 1);
                if (termEql(yes.*, no.*)) return yes;
                return self.allocTerm(.{ .conditional = .{ .condition = node.condition, .yes = yes, .no = no } });
            },
            .ctor => |node| {
                const args = try self.allocator.alloc(*Term, node.args.len);
                var changed = false;
                for (node.args, args) |child, *out| {
                    out.* = try self.resolveTerm(child, depth + 1);
                    changed = changed or out.* != child;
                }
                return if (changed) self.allocTerm(.{ .ctor = .{ .name = node.name, .args = args } }) else term;
            },
            .record => |fields| {
                const out = try self.allocator.dupe(TermField, fields);
                var changed = false;
                for (out) |*field| {
                    const value = try self.resolveTerm(field.value, depth + 1);
                    changed = changed or value != field.value;
                    field.value = value;
                }
                return if (changed) self.allocTerm(.{ .record = out }) else term;
            },
            .field => |node| {
                const base = try self.resolveTerm(node.base, depth + 1);
                return if (base != node.base) self.projectField(base, node.name, depth + 1) else term;
            },
            .call => |node| {
                const args = try self.allocator.alloc(*Term, node.args.len);
                var changed = false;
                for (node.args, args) |child, *out| {
                    out.* = try self.resolveTerm(child, depth + 1);
                    changed = changed or out.* != child;
                }
                if (changed) {
                    const name = self.module.interner.get(node.name);
                    return self.reduceBuiltin(null, name, args);
                }
                return term;
            },
            else => return term,
        }
    }

    fn proveWithoutFact(self: *Context, goal: *Formula, excluded: usize, depth: usize) std.mem.Allocator.Error!Verdict {
        if (depth > 128) return .unknown;
        var checker = Context.init(self.module, self.allocator);
        defer checker.deinit();
        checker.fuel = self.fuel;
        checker.proof_budget = self.proof_budget;
        defer {
            self.fuel = checker.fuel;
            self.proof_budget = checker.proof_budget;
        }
        try checker.bindings.appendSlice(self.allocator, self.bindings.items);
        for (self.facts.items, 0..) |fact, index| if (index != excluded) try checker.facts.append(self.allocator, fact);
        return checker.proveFormula(goal, 0, depth + 1);
    }
    fn tautology(self: *Context, formula: *Formula) std.mem.Allocator.Error!?Verdict {
        var atoms: std.ArrayList(*Formula) = .empty;
        try collectAtoms(self.allocator, formula, &atoms, 0);
        if (atoms.items.len == 0 or atoms.items.len > 8) return null;
        const cases = @as(usize, 1) << @intCast(atoms.items.len);
        var all_true = true;
        var all_false = true;
        for (0..cases) |mask| {
            const value = evalFormula(formula.*, atoms.items, mask, 0) orelse return null;
            all_true = all_true and value;
            all_false = all_false and !value;
        }
        if (all_true) return .proved;
        if (all_false) return .refuted;
        return null;
    }
};

pub fn termEqual(left: Term, right: Term) bool {
    return termEql(left, right);
}

fn appendText(allocator: std.mem.Allocator, out: *std.ArrayList(u8), text: []const u8) std.mem.Allocator.Error!void {
    try out.appendSlice(allocator, text);
}
fn appendFmt(allocator: std.mem.Allocator, out: *std.ArrayList(u8), comptime format: []const u8, args: anytype) std.mem.Allocator.Error!void {
    const text = try std.fmt.allocPrint(allocator, format, args);
    try out.appendSlice(allocator, text);
}
fn renderTerm(module: *const core.CoreModule, allocator: std.mem.Allocator, out: *std.ArrayList(u8), term: Term, depth: usize) std.mem.Allocator.Error!void {
    if (depth > 64) return appendText(allocator, out, "…");
    switch (term) {
        .variable => |id| try appendText(allocator, out, module.interner.get(id)),
        .nat => |value| try appendFmt(allocator, out, "{d}", .{value}),
        .int => |value| try appendFmt(allocator, out, "{d}", .{value}),
        .boolean => |value| try appendText(allocator, out, if (value) "true" else "false"),
        .symbol => |id| {
            try appendText(allocator, out, ":");
            try appendText(allocator, out, module.interner.get(id));
        },
        .ctor => |node| {
            try appendText(allocator, out, module.interner.get(node.name));
            if (node.args.len != 0) {
                try appendText(allocator, out, "(");
                for (node.args, 0..) |arg, i| {
                    if (i != 0) try appendText(allocator, out, ", ");
                    try renderTerm(module, allocator, out, arg.*, depth + 1);
                }
                try appendText(allocator, out, ")");
            }
        },
        .record => |fields| {
            try appendText(allocator, out, "{");
            for (fields, 0..) |field, i| {
                if (i != 0) try appendText(allocator, out, ", ");
                try appendText(allocator, out, module.interner.get(field.name));
                try appendText(allocator, out, ": ");
                try renderTerm(module, allocator, out, field.value.*, depth + 1);
            }
            try appendText(allocator, out, "}");
        },
        .field => |node| {
            try renderTerm(module, allocator, out, node.base.*, depth + 1);
            try appendText(allocator, out, ".");
            try appendText(allocator, out, module.interner.get(node.name));
        },
        .call => |node| {
            try appendText(allocator, out, module.interner.get(node.name));
            try appendText(allocator, out, "(");
            for (node.args, 0..) |arg, i| {
                if (i != 0) try appendText(allocator, out, ", ");
                try renderTerm(module, allocator, out, arg.*, depth + 1);
            }
            try appendText(allocator, out, ")");
        },
        .conditional => |node| {
            try appendText(allocator, out, "if ");
            try renderFormula(module, allocator, out, node.condition.*, depth + 1);
            try appendText(allocator, out, " then ");
            try renderTerm(module, allocator, out, node.yes.*, depth + 1);
            try appendText(allocator, out, " else ");
            try renderTerm(module, allocator, out, node.no.*, depth + 1);
        },
        .choice_selector => |choice| try appendFmt(allocator, out, "choose#{d}", .{choice.id}),
        .fresh_value => |id| try appendFmt(allocator, out, "<arbitrary#{d}>", .{id}),
        .opaque_expr => |id| try appendFmt(allocator, out, "<opaque#{d}>", .{@intFromEnum(id)}),
    }
}
fn renderFormula(module: *const core.CoreModule, allocator: std.mem.Allocator, out: *std.ArrayList(u8), formula: Formula, depth: usize) std.mem.Allocator.Error!void {
    if (depth > 64) return appendText(allocator, out, "…");
    switch (formula) {
        .truth => |value| try appendText(allocator, out, if (value) "true" else "false"),
        .atom => |term| try renderTerm(module, allocator, out, term.*, depth + 1),
        .eq => |pair| {
            try renderTerm(module, allocator, out, pair.lhs.*, depth + 1);
            try appendText(allocator, out, " == ");
            try renderTerm(module, allocator, out, pair.rhs.*, depth + 1);
        },
        .neq => |pair| {
            try renderTerm(module, allocator, out, pair.lhs.*, depth + 1);
            try appendText(allocator, out, " != ");
            try renderTerm(module, allocator, out, pair.rhs.*, depth + 1);
        },
        .not => |inner| {
            try appendText(allocator, out, "not ");
            try renderFormula(module, allocator, out, inner.*, depth + 1);
        },
        .and_formula => |pair| {
            try appendText(allocator, out, "(");
            try renderFormula(module, allocator, out, pair.lhs.*, depth + 1);
            try appendText(allocator, out, " and ");
            try renderFormula(module, allocator, out, pair.rhs.*, depth + 1);
            try appendText(allocator, out, ")");
        },
        .or_formula => |pair| {
            try appendText(allocator, out, "(");
            try renderFormula(module, allocator, out, pair.lhs.*, depth + 1);
            try appendText(allocator, out, " or ");
            try renderFormula(module, allocator, out, pair.rhs.*, depth + 1);
            try appendText(allocator, out, ")");
        },
        .implies_formula => |pair| {
            try appendText(allocator, out, "(");
            try renderFormula(module, allocator, out, pair.lhs.*, depth + 1);
            try appendText(allocator, out, " implies ");
            try renderFormula(module, allocator, out, pair.rhs.*, depth + 1);
            try appendText(allocator, out, ")");
        },
    }
}

fn findSignatureByName(module: *const core.CoreModule, name: []const u8) ?core.SymId {
    for (module.signatures.items) |sig| if (std.mem.eql(u8, module.interner.get(sig.name), name)) return sig.name;
    return null;
}
fn isZero(term: *const Term) bool { return term.* == .nat and term.nat == 0; }
fn isOne(term: *const Term) bool { return term.* == .nat and term.nat == 1; }
fn compare(op: []const u8, order: std.math.Order) ?bool {
    if (std.mem.eql(u8, op, "==")) return order == .eq;
    if (std.mem.eql(u8, op, "<")) return order == .lt;
    if (std.mem.eql(u8, op, "<=")) return order != .gt;
    if (std.mem.eql(u8, op, ">")) return order == .gt;
    if (std.mem.eql(u8, op, ">=")) return order != .lt;
    return null;
}
fn termEql(a: Term, b: Term) bool {
    if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
    return switch (a) {
        .variable => |v| v == b.variable,
        .nat => |v| v == b.nat,
        .int => |v| v == b.int,
        .boolean => |v| v == b.boolean,
        .symbol => |v| v == b.symbol,
        .ctor => |c| c.name == b.ctor.name and termsEql(c.args, b.ctor.args),
        .record => |fields| blk: {
            if (fields.len != b.record.len) break :blk false;
            for (fields) |field| {
                var found = false;
                for (b.record) |other| if (field.name == other.name and termEql(field.value.*, other.value.*)) { found = true; break; };
                if (!found) break :blk false;
            }
            break :blk true;
        },
        .field => |field| field.name == b.field.name and termEql(field.base.*, b.field.base.*),
        .call => |call| call.name == b.call.name and termsEql(call.args, b.call.args),
        .conditional => |cond| formulaEql(cond.condition.*, b.conditional.condition.*) and termEql(cond.yes.*, b.conditional.yes.*) and termEql(cond.no.*, b.conditional.no.*),
        // Unsupported expressions may capture different symbolic substitutions
        // while sharing one source node. Never use source ID equality as proof.
        .choice_selector => |choice| choice.id == b.choice_selector.id,
        .fresh_value => |id| id == b.fresh_value,
        .opaque_expr => false,
    };
}
fn termsEql(a: []*Term, b: []*Term) bool {
    if (a.len != b.len) return false;
    for (a, b) |left, right| if (!termEql(left.*, right.*)) return false;
    return true;
}
fn equalOperands(left: *Term, right: *Term, other_left: *Term, other_right: *Term) bool {
    return (termEql(left.*, other_left.*) and termEql(right.*, other_right.*)) or
        (termEql(left.*, other_right.*) and termEql(right.*, other_left.*));
}

fn formulaEql(a: Formula, b: Formula) bool {
    if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
    return switch (a) {
        .truth => |v| v == b.truth,
        .atom => |v| termEql(v.*, b.atom.*),
        .eq => |v| equalOperands(v.lhs, v.rhs, b.eq.lhs, b.eq.rhs),
        .neq => |v| equalOperands(v.lhs, v.rhs, b.neq.lhs, b.neq.rhs),
        .not => |v| formulaEql(v.*, b.not.*),
        .and_formula => |v| formulaEql(v.lhs.*, b.and_formula.lhs.*) and formulaEql(v.rhs.*, b.and_formula.rhs.*),
        .or_formula => |v| formulaEql(v.lhs.*, b.or_formula.lhs.*) and formulaEql(v.rhs.*, b.or_formula.rhs.*),
        .implies_formula => |v| formulaEql(v.lhs.*, b.implies_formula.lhs.*) and formulaEql(v.rhs.*, b.implies_formula.rhs.*),
    };
}
fn findConditional(formula: *Formula) ?*Formula {
    switch (formula.*) {
        .atom => |term| return findConditionalTerm(term),
        .eq => |pair| {
            return findConditionalTerm(pair.lhs) orelse findConditionalTerm(pair.rhs);
        },
        .neq => |pair| {
            return findConditionalTerm(pair.lhs) orelse findConditionalTerm(pair.rhs);
        },
        .not => |inner| return findConditional(inner),
        .and_formula => |pair| return findConditional(pair.lhs) orelse findConditional(pair.rhs),
        .or_formula => |pair| return findConditional(pair.lhs) orelse findConditional(pair.rhs),
        .implies_formula => |pair| return findConditional(pair.lhs) orelse findConditional(pair.rhs),
        .truth => {},
    }
    return null;
}
fn findConditionalTerm(term: *Term) ?*Formula {
    switch (term.*) {
        .conditional => |node| return node.condition,
        .ctor => |node| for (node.args) |arg| if (findConditionalTerm(arg)) |found| return found,
        .record => |fields| for (fields) |field| if (findConditionalTerm(field.value)) |found| return found,
        .field => |node| return findConditionalTerm(node.base),
        .call => |node| for (node.args) |arg| if (findConditionalTerm(arg)) |found| return found,
        else => {},
    }
    return null;
}
fn collectAtoms(allocator: std.mem.Allocator, formula: *Formula, atoms: *std.ArrayList(*Formula), depth: usize) std.mem.Allocator.Error!void {
    if (depth > 128) return;
    switch (formula.*) {
        .truth => {},
        .not => |inner| try collectAtoms(allocator, inner, atoms, depth + 1),
        .and_formula => |pair| {
            try collectAtoms(allocator, pair.lhs, atoms, depth + 1);
            try collectAtoms(allocator, pair.rhs, atoms, depth + 1);
        },
        .or_formula => |pair| {
            try collectAtoms(allocator, pair.lhs, atoms, depth + 1);
            try collectAtoms(allocator, pair.rhs, atoms, depth + 1);
        },
        .implies_formula => |pair| {
            try collectAtoms(allocator, pair.lhs, atoms, depth + 1);
            try collectAtoms(allocator, pair.rhs, atoms, depth + 1);
        },
        else => {
            for (atoms.items) |old| if (formulaEql(old.*, formula.*)) return;
            try atoms.append(allocator, formula);
        },
    }
}
fn evalFormula(formula: Formula, atoms: []*Formula, mask: usize, depth: usize) ?bool {
    if (depth > 128) return null;
    return switch (formula) {
        .truth => |v| v,
        .not => |inner| !(evalFormula(inner.*, atoms, mask, depth + 1) orelse return null),
        .and_formula => |pair| (evalFormula(pair.lhs.*, atoms, mask, depth + 1) orelse return null) and (evalFormula(pair.rhs.*, atoms, mask, depth + 1) orelse return null),
        .or_formula => |pair| (evalFormula(pair.lhs.*, atoms, mask, depth + 1) orelse return null) or (evalFormula(pair.rhs.*, atoms, mask, depth + 1) orelse return null),
        .implies_formula => |pair| !(evalFormula(pair.lhs.*, atoms, mask, depth + 1) orelse return null) or (evalFormula(pair.rhs.*, atoms, mask, depth + 1) orelse return null),
        else => blk: {
            for (atoms, 0..) |atom, i| if (formulaEql(atom.*, formula)) break :blk ((mask >> @intCast(i)) & 1) == 1;
            break :blk null;
        },
    };
}
