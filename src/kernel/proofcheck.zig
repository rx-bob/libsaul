const std = @import("std");
const core = @import("../ir/core.zig");
const diag = @import("../ir/diagnostics.zig");
const simp = @import("simp.zig");

pub const Error = std.mem.Allocator.Error;
const TypeBinding = struct { name: core.SymId, ty: core.TypeId };

/// Checks proof declarations against their same-named laws. Only prelude laws
/// and earlier verified laws may be used as rewrite facts.
pub fn check(module: *const core.CoreModule, diagnostics: *diag.DiagnosticBag) Error!bool {
    var verifier = Verifier{
        .module = module,
        .diagnostics = diagnostics,
        .allocator = diagnostics.allocator,
        .verified = std.AutoHashMap(core.SymId, void).init(diagnostics.allocator),
    };
    const start = diagnostics.len();
    try checkMonitors(module, diagnostics);
    for (module.proof_decls.items, 0..) |proof_decl, proof_index| {
        if (proof_decl.role == .prelude) continue;
        const law_index = findLaw(module, proof_decl.name) orelse continue;
        const law = module.laws.items[law_index];
        const proof_diag_start = diagnostics.len();
        var okay = true;
        if (law.invariant) |invariant| {
            if (proof_decl.init_body) |body| {
                okay = try verifier.checkPhase(body, invariant.init, proof_decl.init_binders, &.{}, law_index, proof_index, proof_decl.span);
            } else {
                okay = false;
                var context = simp.Context.init(module, diagnostics.allocator);
                defer context.deinit();
                try verifier.failure(law_index, invariant.init.proposition, proof_decl.span, &context, "missing init proof phase");
            }
            if (okay) {
                if (proof_decl.step_body) |body| {
                    okay = try verifier.checkPhase(body, invariant.step, proof_decl.step_binders, &.{invariant.preservation_hypothesis}, law_index, proof_index, proof_decl.span);
                } else {
                    okay = false;
                    var context = simp.Context.init(module, diagnostics.allocator);
                    defer context.deinit();
                    try verifier.failure(law_index, invariant.step.proposition, proof_decl.span, &context, "missing step proof phase");
                }
            }
        } else if (proof_decl.body) |body| {
            var context = simp.Context.init(module, diagnostics.allocator);
            defer context.deinit();
            var typing: std.ArrayList(TypeBinding) = .empty;
            defer typing.deinit(diagnostics.allocator);
            if (proof_decl.binders.len != 0 and proof_decl.binders.len != law.binders.len) {
                okay = false;
            } else {
                var binders: std.ArrayList(core.Param) = .empty;
                defer binders.deinit(diagnostics.allocator);
                try binders.appendSlice(diagnostics.allocator, law.binders);
                for (law.binders, 0..) |parameter, index| {
                    const alias = if (index < proof_decl.binders.len) proof_decl.binders[index].name else parameter.name;
                    const value = try symbolicValue(&context, module, parameter.name, parameter.ty);
                    if (value.* == .record) try context.bind(parameter.name, value);
                    if (alias != parameter.name) try context.bind(alias, value);
                    try typing.append(diagnostics.allocator, .{ .name = alias, .ty = parameter.ty });
                }
                const goal_id = try peelForall(module, diagnostics.allocator, law.proposition, &binders);
                try addTypes(&typing, diagnostics.allocator, binders.items);
                for (binders.items[law.binders.len..]) |binder| {
                    const value = try symbolicValue(&context, module, binder.name, binder.ty);
                    if (value.* == .record) try context.bind(binder.name, value);
                }
                okay = try verifier.checkProof(body, goal_id, &context, &typing, law_index, proof_index);
                if (!okay and context.choice_failure_span != null) {
                    try verifier.failure(law_index, goal_id, proof_decl.span, &context, "choose alternative did not discharge its law");
                }
            }
        } else {
            okay = false;
        }
        if (okay) {
            try verifier.verified.put(proof_decl.name, {});
        } else {
            if (law.invariant == null and diagnostics.len() == proof_diag_start) {
                var context = simp.Context.init(module, diagnostics.allocator);
                defer context.deinit();
                var typing: std.ArrayList(TypeBinding) = .empty;
                defer typing.deinit(diagnostics.allocator);
                try addTypes(&typing, diagnostics.allocator, law.binders);
                try seedRecordBindings(&context, module, law.binders);
                try verifier.failure(law_index, law.proposition, proof_decl.span, &context, "proof did not discharge its goal");
            }
        }
    }
    return diagnostics.len() == start;
}

fn checkMonitors(module: *const core.CoreModule, diagnostics: *diag.DiagnosticBag) Error!void {
    for (module.monitors.items) |monitor| {
        const handler = monitoredHandler(module, monitor) orelse {
            try diagnostics.append(.{
                .kind = .proof_failure,
                .span = monitor.span,
                .message = "monitored action requires a proof action handler",
            });
            continue;
        };
        for (monitor.required) |effect| {
            if (guaranteesEffect(module, handler.value, effect)) continue;
            try diagnostics.append(.{
                .kind = .proof_failure,
                .span = handler.span orelse monitor.span,
                .message = try std.fmt.allocPrint(diagnostics.allocator,
                    "action '{s}' omits the required effect '{s}' on at least one branch",
                    .{ module.interner.get(monitor.action), module.interner.get(effect) }),
            });
        }
    }
}

fn monitoredHandler(module: *const core.CoreModule, monitor: core.Monitor) ?core.MatchArm {
    const body = for (module.definitions.items) |definition| {
        if (definition.sig == monitor.step and definition.body != null) break definition.body.?;
    } else return null;
    const dispatch = module.expressions.items[@backingInt(body)];
    if (dispatch != .match_expr) return null;
    for (dispatch.match_expr.arms) |arm| {
        if (arm.pattern == .constructor and arm.pattern.constructor.name == monitor.action) return arm;
    }
    return null;
}

fn guaranteesEffect(module: *const core.CoreModule, id: core.ExprId, effect: core.SymId) bool {
    return switch (module.expressions.items[@backingInt(id)]) {
        .expect_effect => |node| (node.effect.name == effect and (node.mode == .required or node.mode == .ordered)) or
            guaranteesEffect(module, node.next, effect),
        .let_bind => |node| guaranteesEffect(module, node.body, effect),
        .if_expr => |node| guaranteesEffect(module, node.then_expr, effect) and guaranteesEffect(module, node.else_expr, effect),
        .match_expr => |node| arms: {
            for (node.arms) |arm| if (!guaranteesEffect(module, arm.value, effect)) break :arms false;
            break :arms node.arms.len != 0;
        },
        .choose => |alternatives| branches: {
            for (alternatives) |alternative| if (!guaranteesEffect(module, alternative, effect)) break :branches false;
            break :branches alternatives.len != 0;
        },
        else => false,
    };
}

const Verifier = struct {
    module: *const core.CoreModule,
    diagnostics: *diag.DiagnosticBag,
    allocator: std.mem.Allocator,
    verified: std.AutoHashMap(core.SymId, void),

    fn checkProof(
        self: *Verifier,
        proof_id: core.ProofId,
        goal_id: core.PropId,
        context: *simp.Context,
        typing: *std.ArrayList(TypeBinding),
        law_index: usize,
        proof_index: usize,
    ) Error!bool {
        const index = @intFromEnum(proof_id);
        if (index >= self.module.proofs.items.len) return false;
        const proof = self.module.proofs.items[index];
        switch (proof) {
            .sequence => |items| {
                if (items.len == 0) return false;
                for (items, 0..) |item, item_index| {
                    if (self.module.proofs.items[@intFromEnum(item)] == .rewrite) {
                        if (!try self.applyRewrite(item, context, typing)) return false;
                        continue;
                    }
                    if (item_index + 1 != items.len) return false;
                    return self.checkProof(item, goal_id, context, typing, law_index, proof_index);
                }
                return false;
            },
            .qed => {
                const goal = try context.proposition(goal_id);
                return (try context.prove(goal)) == .proved;
            },
            .refl => {
                if (!isEqualityGoal(self.module, goal_id)) return false;
                const goal = try context.proposition(goal_id);
                return (try context.prove(goal)) == .proved;
            },
            .rewrite => |rewrite| {
                _ = rewrite;
                return false;
            },
            .have => |have| {
                const fact = try context.proposition(have.proposition);
                const old_facts = context.facts.items.len;
                defer context.facts.shrinkRetainingCapacity(old_facts);
                if (!try self.checkProof(have.proof, have.proposition, context, typing, law_index, proof_index)) return false;
                try context.assume(fact, true);
                return self.checkProof(have.next, goal_id, context, typing, law_index, proof_index);
            },
            .cases => |case| return self.checkBranches(case.value, case.branches, false, goal_id, context, typing, law_index, proof_index),
            .induct => |induction| return self.checkBranches(induction.value, induction.branches, true, goal_id, context, typing, law_index, proof_index),
            .split_if => |split| {
                if (split.branches.len != 2) return false;
                const goal = try context.proposition(goal_id);
                const condition = findConditionalFormula(goal) orelse return false;
                const old_facts = context.facts.items.len;
                try context.assume(condition, true);
                const yes = try self.checkProof(split.branches[0], goal_id, context, typing, law_index, proof_index);
                context.facts.shrinkRetainingCapacity(old_facts);
                try context.assume(condition, false);
                const no = try self.checkProof(split.branches[1], goal_id, context, typing, law_index, proof_index);
                context.facts.shrinkRetainingCapacity(old_facts);
                return yes and no;
            },
        }
    }

    fn checkPhase(
        self: *Verifier,
        proof_id: core.ProofId,
        obligation: core.Obligation,
        aliases: []const core.SymId,
        hypotheses: []const core.PropId,
        law_index: usize,
        proof_index: usize,
        span: ?@import("../ir/span.zig").Span,
    ) Error!bool {
        var context = simp.Context.init(self.module, self.allocator);
        defer context.deinit();
        var binders: std.ArrayList(core.Param) = .empty;
        defer binders.deinit(self.allocator);
        try binders.appendSlice(self.allocator, obligation.binders);
        const goal_id = try peelForall(self.module, self.allocator, obligation.proposition, &binders);
        var typing: std.ArrayList(TypeBinding) = .empty;
        defer typing.deinit(self.allocator);
        try addTypes(&typing, self.allocator, binders.items);
        for (obligation.binders, 0..) |binder, index| {
            const alias = if (index < aliases.len) aliases[index] else binder.name;
            const value = try symbolicValue(&context, self.module, alias, binder.ty);
            try context.bind(binder.name, value);
            if (alias != binder.name) try context.bind(alias, value);
            try typing.append(self.allocator, .{ .name = alias, .ty = binder.ty });
            if (alias != binder.name) try typing.append(self.allocator, .{ .name = binder.name, .ty = binder.ty });
        }
        for (binders.items[obligation.binders.len..]) |binder| {
            const value = try symbolicValue(&context, self.module, binder.name, binder.ty);
            try context.bind(binder.name, value);
        }
        for (hypotheses) |hypothesis| try context.assume(try context.proposition(hypothesis), true);
        const okay = try self.checkProof(proof_id, goal_id, &context, &typing, law_index, proof_index);
        if (!okay) try self.failure(law_index, goal_id, span, &context, "invariant proof phase did not discharge its goal");
        return okay;
    }

    fn applyRewrite(self: *Verifier, proof_id: core.ProofId, context: *simp.Context, typing: *std.ArrayList(TypeBinding)) Error!bool {
        const rewrite = self.module.proofs.items[@intFromEnum(proof_id)].rewrite;
        const law_index_found = findLaw(self.module, rewrite.law) orelse return false;
        const law = self.module.laws.items[law_index_found];
        // An invariant only holds on reachable states. Its predicate is not
        // a theorem over every value of the machine's state record.
        if (law.invariant != null) return false;
        if (law.role == .proof or (law.role == .laws and !self.verified.contains(law.name))) return false;
        var binders: std.ArrayList(core.Param) = .empty;
        defer binders.deinit(self.allocator);
        try binders.appendSlice(self.allocator, law.binders);
        const proposition_id = try peelForall(self.module, self.allocator, law.proposition, &binders);
        if (rewrite.args.len != binders.items.len) return false;
        const binding_len = context.bindings.items.len;
        defer context.bindings.shrinkRetainingCapacity(binding_len);
        for (binders.items, rewrite.args) |binder, arg| {
            const arg_type = exprType(self.module, arg, typing.items) orelse return false;
            if (!sameType(self.module, binder.ty, arg_type) and
                !@import("ranges.zig").isSubtype(self.module, arg_type, binder.ty)) return false;
            try context.bind(binder.name, try context.expression(arg));
        }
        var fact = try context.proposition(proposition_id);
        if (rewrite.reverse) {
            if (fact.* == .implies_formula) return false;
            if (fact.* != .eq) return false;
            fact = try context.equal(fact.eq.rhs, fact.eq.lhs);
        }
        try context.assume(fact, true);
        return true;
    }

    fn checkBranches(
        self: *Verifier,
        subject_expr: core.ExprId,
        branches: []const core.ProofBranch,
        induction: bool,
        goal_id: core.PropId,
        context: *simp.Context,
        typing: *std.ArrayList(TypeBinding),
        law_index: usize,
        proof_index: usize,
    ) Error!bool {
        const subject_type = exprType(self.module, subject_expr, typing.items) orelse return false;
        const decl_index = typeDeclaration(self.module, subject_type) orelse return false;
        const constructors = self.module.type_decls.items[decl_index].constructors;
        if (constructors.len == 0) return false;
        if (branches.len != constructors.len) return false;
        for (branches, 0..) |branch, index| for (branches[0..index]) |previous| {
            if (branch.constructor == previous.constructor) return false;
        };
        const subject = try context.expression(subject_expr);
        const old_bindings = context.bindings.items.len;
        const old_typing = typing.items.len;
        const old_facts = context.facts.items.len;
        defer {
            context.bindings.shrinkRetainingCapacity(old_bindings);
            typing.shrinkRetainingCapacity(old_typing);
            context.facts.shrinkRetainingCapacity(old_facts);
        }

        for (constructors) |constructor| {
            const branch = findBranch(self.module, branches, constructor.name) orelse return false;
            if (branch.binders.len != constructor.fields.len) return false;
            for (branch.binders, 0..) |name, binder_index| {
                for (typing.items) |active| if (active.name == name) return false;
                for (branch.binders[0..binder_index]) |earlier| if (earlier == name) return false;
            }
            const args = try self.allocator.alloc(*simp.Term, branch.binders.len);
            for (branch.binders, constructor.fields, args) |name, field, *arg| {
                arg.* = try context.makeVariable(name);
                try typing.append(self.allocator, .{ .name = name, .ty = field.ty });
            }
            const target_name: ?core.SymId = if (self.module.expressions.items[@backingInt(subject_expr)] == .variable)
                self.module.expressions.items[@backingInt(subject_expr)].variable
            else
                null;
            const aliases = if (target_name) |name| try collectAliases(self.allocator, context, name, subject) else &.{};

            var cases: [2][]*simp.Term = undefined;
            cases[0] = args;
            var case_count: usize = 1;
            if (std.mem.eql(u8, self.module.interner.get(constructor.name), "StepResult.rejected")) {
                // Both forms share the public reason binder. The hidden cleanup
                // state is arbitrary and independent of the visible reason.
                const successor = try context.makeFreshValue();
                cases[1] = try self.allocator.dupe(*simp.Term, &.{ args[0], successor });
                case_count = 2;
            }
            for (cases[0..case_count]) |arguments| {
                const value = try context.makeConstructor(constructor.name, arguments);
                if (aliases.len != 0) {
                    try bindNames(context, aliases, value);
                } else {
                    try context.assume(try context.equal(subject, value), true);
                }

                if (induction) {
                    if (target_name != null) for (constructor.fields, branch.binders) |field, binder_name| {
                        if (!isRecursiveType(self.module, subject_type, field.ty)) continue;
                        const recursive = try context.makeVariable(binder_name);
                        try bindNames(context, aliases, recursive);
                        const ih = try context.proposition(goal_id);
                        try bindNames(context, aliases, value);
                        try context.assume(ih, true);
                    };
                }
                if (!try self.checkProof(branch.proof, goal_id, context, typing, law_index, proof_index)) {
                    try self.failure(law_index, goal_id, null, context, "proof branch did not discharge its goal");
                    return false;
                }
                context.bindings.shrinkRetainingCapacity(old_bindings);
                context.facts.shrinkRetainingCapacity(old_facts);
            }
            typing.shrinkRetainingCapacity(old_typing);
        }
        return true;
    }

    fn failure(self: *Verifier, law_index: usize, goal_id: core.PropId, span: ?@import("../ir/span.zig").Span, context: *simp.Context, message: []const u8) Error!void {
        const goal = try context.proposition(goal_id);
        const normalized = try context.render(goal);
        var hypotheses: std.ArrayList([]const u8) = .empty;
        for (context.facts.items) |fact| try hypotheses.append(self.allocator, try context.render(fact.formula));
        try self.diagnostics.append(.{
            .kind = .proof_failure,
            .span = context.choice_failure_span orelse span,
            .message = message,
            .goal = goal_id,
            .failed_law = law_index,
            .normalized_goal = normalized,
            .normalized_hypotheses = try hypotheses.toOwnedSlice(self.allocator),
        });
    }
};

fn collectAliases(allocator: std.mem.Allocator, context: *simp.Context, subject_name: core.SymId, subject_value: *simp.Term) Error![]const core.SymId {
    var names: std.ArrayList(core.SymId) = .empty;
    try names.append(allocator, subject_name);
    for (context.bindings.items) |binding| {
        if (!simp.termEqual(binding.value.*, subject_value.*)) continue;
        var found = false;
        for (names.items) |name| if (name == binding.name) { found = true; break; };
        if (!found) try names.append(allocator, binding.name);
    }
    return names.toOwnedSlice(allocator);
}

fn bindNames(context: *simp.Context, names: []const core.SymId, value: *simp.Term) Error!void {
    for (names) |name| try context.bind(name, value);
}

fn addTypes(out: *std.ArrayList(TypeBinding), allocator: std.mem.Allocator, params: []const core.Param) Error!void {
    for (params) |param| try out.append(allocator, .{ .name = param.name, .ty = param.ty });
}
fn isEqualityGoal(module: *const core.CoreModule, id: core.PropId) bool {
    const index = @intFromEnum(id);
    if (index >= module.propositions.items.len) return false;
    return switch (module.propositions.items[index]) {
        .eq, .neq => true,
        .term_bool => |expr| blk: {
            const expr_index = @intFromEnum(expr);
            if (expr_index >= module.expressions.items.len or module.expressions.items[expr_index] != .call) break :blk false;
            const call = module.expressions.items[expr_index].call;
            if (@intFromEnum(call.function) >= module.signatures.items.len) break :blk false;
            const name = module.interner.get(module.signatures.items[@intFromEnum(call.function)].name);
            break :blk std.mem.eql(u8, name, "Nat.==") or std.mem.eql(u8, name, "Int.==");
        },
        else => false,
    };
}
fn peelForall(module: *const core.CoreModule, allocator: std.mem.Allocator, start: core.PropId, binders: *std.ArrayList(core.Param)) Error!core.PropId {
    var proposition = start;
    while (@intFromEnum(proposition) < module.propositions.items.len and module.propositions.items[@intFromEnum(proposition)] == .forall_prop) {
        const quantified = module.propositions.items[@intFromEnum(proposition)].forall_prop;
        try binders.appendSlice(allocator, quantified.binders);
        proposition = quantified.body;
    }
    return proposition;
}
fn seedRecordBindings(context: *simp.Context, module: *const core.CoreModule, params: []const core.Param) Error!void {
    for (params) |param| {
        const value = try symbolicValue(context, module, param.name, param.ty);
        if (value.* == .record) try context.bind(param.name, value);
    }
}
fn symbolicValue(context: *simp.Context, module: *const core.CoreModule, name: core.SymId, ty: core.TypeId) Error!*simp.Term {
    const base = try context.makeVariable(name);
    try context.assumeNumericBounds(base, ty);
    if (core.mapType(module, ty) != null) return base;
    const decl_index = typeDeclaration(module, ty) orelse return base;
    const decl = module.type_decls.items[decl_index];
    if (decl.kind != .record) return base;
    const arguments = module.types.items[@backingInt(ty)].type_args;
    const fields = try context.allocator.alloc(simp.TermField, decl.fields.len);
    for (decl.fields, fields) |field, *out| {
        out.* = .{ .name = field.name, .value = try context.makeField(base, field.name) };
        const node = module.types.items[@backingInt(field.ty)];
        if (node.kind == .parameter) {
            if (node.param_index) |index| if (index < arguments.len) {
                try context.assumeNumericBounds(out.value, arguments[index]);
            };
        } else {
            try context.assumeNumericBounds(out.value, field.ty);
        }
    }
    const record = try context.allocator.create(simp.Term);
    record.* = .{ .record = fields };
    return record;
}
fn findLaw(module: *const core.CoreModule, name: core.SymId) ?usize {
    for (module.laws.items, 0..) |law, index| if (law.name == name) return index;
    return null;
}
fn findBranch(module: *const core.CoreModule, branches: []const core.ProofBranch, name: core.SymId) ?core.ProofBranch {
    const wanted = module.interner.get(name);
    for (branches) |branch| {
        const got = module.interner.get(branch.constructor);
        if (branch.constructor == name or std.mem.eql(u8, got, wanted)) return branch;
    }
    return null;
}
fn shortName(left: []const u8, right: []const u8) bool {
    const l = if (std.mem.lastIndexOfScalar(u8, left, '.')) |i| left[i + 1 ..] else left;
    const r = if (std.mem.lastIndexOfScalar(u8, right, '.')) |i| right[i + 1 ..] else right;
    return std.mem.eql(u8, l, r);
}
fn typeDeclaration(module: *const core.CoreModule, id: core.TypeId) ?usize {
    const index = @intFromEnum(id);
    if (index >= module.types.items.len) return null;
    const node = module.types.items[index];
    if (node.decl) |decl| if (decl < module.type_decls.items.len) return decl;
    return null;
}
fn exprType(module: *const core.CoreModule, id: core.ExprId, bindings: []const TypeBinding) ?core.TypeId {
    const index = @intFromEnum(id);
    if (index >= module.expressions.items.len) return null;
    return switch (module.expressions.items[index]) {
        .variable => |name| blk: {
            var i = bindings.len;
            while (i != 0) {
                i -= 1;
                if (bindings[i].name == name) break :blk bindings[i].ty;
            }
            break :blk null;
        },
        .nat => @enumFromInt(1),
        .int => @enumFromInt(2),
        .boolean => @enumFromInt(0),
        .symbol => @enumFromInt(3),
        .constructor => |node| blk: {
            const decl_index = typeDeclarationIndex(module, node.name) orelse break :blk null;
            for (module.types.items, 0..) |ty, type_index| if (ty.decl != null and @as(usize, ty.decl.?) == decl_index) break :blk @enumFromInt(type_index);
            break :blk null;
        },
        .call => |node| if (@intFromEnum(node.function) < module.signatures.items.len) module.signatures.items[@intFromEnum(node.function)].result else null,
        .record_init => |node| node.ty,
        .record_with => |node| exprType(module, node.base, bindings),
        .field_get => |node| blk: {
            const base = exprType(module, node.base, bindings) orelse break :blk null;
            const decl_index = typeDeclaration(module, base) orelse break :blk null;
            for (module.type_decls.items[decl_index].fields) |field| if (field.name == node.field) break :blk field.ty;
            break :blk null;
        },
        else => null,
    };
}
fn typeDeclarationIndex(module: *const core.CoreModule, constructor: core.SymId) ?usize {
    for (module.type_decls.items, 0..) |decl, index| for (decl.constructors) |ctor| {
        if (ctor.name == constructor or shortName(module.interner.get(ctor.name), module.interner.get(constructor))) return index;
    };
    return null;
}
fn isRecursiveType(module: *const core.CoreModule, outer: core.TypeId, field: core.TypeId) bool {
    if (outer == field) return true;
    const outer_decl = typeDeclaration(module, outer) orelse return false;
    const field_decl = typeDeclaration(module, field) orelse return false;
    return outer_decl == field_decl;
}
fn sameType(module: *const core.CoreModule, left: core.TypeId, right: core.TypeId) bool {
    return sameTypeDepth(module, left, right, 0);
}
fn sameTypeDepth(module: *const core.CoreModule, left: core.TypeId, right: core.TypeId, depth: usize) bool {
    if (left == right) return true;
    if (depth > 32) return false;
    const li = @intFromEnum(left);
    const ri = @intFromEnum(right);
    if (li >= module.types.items.len or ri >= module.types.items.len) return false;
    const a = module.types.items[li];
    const b = module.types.items[ri];
    if (a.kind != b.kind) return false;
    return switch (a.kind) {
        .builtin => a.builtin == b.builtin and std.meta.eql(a.bounds, b.bounds),
        .parameter => a.param_index == b.param_index,
        .application => blk: {
            if (a.decl != b.decl or a.type_args.len != b.type_args.len) break :blk false;
            for (a.type_args, b.type_args) |x, y| if (!sameTypeDepth(module, x, y, depth + 1)) break :blk false;
            break :blk true;
        },
        .sum, .record => a.decl == b.decl,
    };
}
fn findConditionalFormula(formula: *simp.Formula) ?*simp.Formula {
    return switch (formula.*) {
        .atom => |term| if (term.* == .conditional) term.conditional.condition else null,
        .eq => |pair| if (pair.lhs.* == .conditional) pair.lhs.conditional.condition else if (pair.rhs.* == .conditional) pair.rhs.conditional.condition else null,
        .neq => |pair| if (pair.lhs.* == .conditional) pair.lhs.conditional.condition else if (pair.rhs.* == .conditional) pair.rhs.conditional.condition else null,
        .not => |inner| findConditionalFormula(inner),
        .and_formula => |pair| findConditionalFormula(pair.lhs) orelse findConditionalFormula(pair.rhs),
        .or_formula => |pair| findConditionalFormula(pair.lhs) orelse findConditionalFormula(pair.rhs),
        .implies_formula => |pair| findConditionalFormula(pair.lhs) orelse findConditionalFormula(pair.rhs),
        .truth => null,
    };
}
