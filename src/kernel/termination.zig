const std = @import("std");
const core = @import("../ir/core.zig");
const diag = @import("../ir/diagnostics.zig");

const Edge = struct { from: usize, to: usize, argument_origins: []const ?Origin, span: ?@import("../ir/span.zig").Span };
const Origin = struct { parameter: usize, strict: bool };
const Local = struct { name: core.SymId, origin: ?Origin };

/// Checks structural decrease on all recursive function-call cycles and
/// rejects circular proof rewrites. A call cycle is valid only when each
/// possible cycle contains a call on a strict constructor subterm.
pub fn check(module: *core.CoreModule, diagnostics: *diag.DiagnosticBag) std.mem.Allocator.Error!bool {
    const start = diagnostics.len();
    const allocator = module.arena.allocator();
    const choices = try allocator.alloc(bool, module.signatures.items.len);
    @memset(choices, false);
    var checker = Checker{ .module = module, .diagnostics = diagnostics, .allocator = allocator, .choices = choices };
    try checker.checkFunctions();
    try checker.checkProofs();
    try checker.classifyChoices(module.machines.items);
    return diagnostics.len() == start;
}

const Checker = struct {
    module: *const core.CoreModule,
    diagnostics: *diag.DiagnosticBag,
    allocator: std.mem.Allocator,
    edges: std.ArrayList(Edge) = .empty,
    choices: []bool,

    fn report(self: *Checker, span: ?@import("../ir/span.zig").Span, comptime format: []const u8, args: anytype) std.mem.Allocator.Error!void {
        try self.diagnostics.append(.{ .kind = .termination, .span = span, .message = try std.fmt.allocPrint(self.allocator, format, args) });
    }
    fn name(self: *const Checker, id: core.SymId) []const u8 {
        return self.module.interner.get(id);
    }

    fn checkFunctions(self: *Checker) std.mem.Allocator.Error!void {
        self.edges = .empty;
        for (self.module.definitions.items) |definition| {
            if (definition.body == null) continue;
            const sig_index = @backingInt(definition.sig);
            if (sig_index >= self.module.signatures.items.len) continue;
            const signature = self.module.signatures.items[sig_index];
            var locals: std.ArrayList(Local) = .empty;
            for (signature.params, 0..) |param, i| try locals.append(self.allocator, .{ .name = param.name, .origin = .{ .parameter = i, .strict = false } });
            try self.scanExpr(@backingInt(definition.sig), definition.body.?, &locals, signature.params.len);
        }
        for (self.module.signatures.items, 0..) |_, root| {
            if (!self.hasDefinition(root)) continue;
            const members = try self.component(root);
            var recursive = false;
            var first_member = root;
            for (members, 0..) |inside, vertex| if (inside) {
                first_member = @min(first_member, vertex);
                for (self.edges.items) |edge| if (edge.from == vertex and members[edge.to]) {
                    recursive = true;
                    break;
                };
            };
            if (!recursive or root != first_member) continue;
            if (!try self.componentTerminates(members)) {
                try self.report(null, "recursive component containing '{s}' has no common structurally decreasing parameter", .{self.signatureName(root)});
            }
        }
    }

    fn classifyChoices(self: *Checker, machines: []core.MachineMetadata) std.mem.Allocator.Error!void {
        var changed = true;
        while (changed) {
            changed = false;
            for (self.edges.items) |edge| {
                if (self.choices[edge.to] and !self.choices[edge.from]) {
                    self.choices[edge.from] = true;
                    changed = true;
                }
            }
        }
        for (machines) |*machine| {
            machine.has_choice = self.choices[@backingInt(machine.step_fn)];
            if (self.choices[@backingInt(machine.init_fn)]) {
                try self.rejectChoice(machine.init_fn);
            }
            if (machine.world_owner != null and machine.has_choice) {
                try self.rejectChoice(machine.step_fn);
            }
        }
        for (self.module.effects.items) |effect| {
            if (self.choices[@backingInt(effect.function)]) try self.rejectChoice(effect.function);
        }
    }

    fn rejectChoice(self: *Checker, id: core.FnId) std.mem.Allocator.Error!void {
        const signature = self.module.signatures.items[@backingInt(id)];
        try self.report(signature.span, "'{s}' must be deterministic because it initializes a replay or updates its live world",
            .{self.name(signature.name)});
    }

    fn signatureName(self: *const Checker, index: usize) []const u8 {
        if (index >= self.module.signatures.items.len) return "<unknown>";
        return self.name(self.module.signatures.items[index].name);
    }

    fn component(self: *Checker, root: usize) std.mem.Allocator.Error![]bool {
        const result = try self.allocator.alloc(bool, self.module.signatures.items.len);
        for (result, 0..) |*inside, vertex| inside.* = try self.reachable(root, vertex) and try self.reachable(vertex, root);
        return result;
    }

    fn reachable(self: *Checker, start: usize, target: usize) std.mem.Allocator.Error!bool {
        if (start >= self.module.signatures.items.len or target >= self.module.signatures.items.len) return false;
        if (start == target) return true;
        const seen = try self.allocator.alloc(bool, self.module.signatures.items.len);
        @memset(seen, false);
        var queue: std.ArrayList(usize) = .empty;
        try queue.append(self.allocator, start);
        seen[start] = true;
        var cursor: usize = 0;
        while (cursor < queue.items.len) : (cursor += 1) {
            const current = queue.items[cursor];
            for (self.edges.items) |edge| if (edge.from == current and !seen[edge.to]) {
                if (edge.to == target) return true;
                seen[edge.to] = true;
                try queue.append(self.allocator, edge.to);
            };
        }
        return false;
    }

    fn componentTerminates(self: *Checker, members: []const bool) std.mem.Allocator.Error!bool {
        var max_arity: usize = 0;
        for (members, 0..) |inside, index| {
            if (inside) max_arity = @max(max_arity, self.module.signatures.items[index].params.len);
        }
        for (0..max_arity) |candidate| {
            var valid_mapping = true;
            for (self.edges.items) |edge| {
                if (!members[edge.from] or !members[edge.to]) continue;
                if (candidate >= edge.argument_origins.len) {
                    valid_mapping = false;
                    break;
                }
                const origin = edge.argument_origins[candidate] orelse {
                    valid_mapping = false;
                    break;
                };
                if (origin.parameter != candidate) {
                    valid_mapping = false;
                    break;
                }
            }
            if (!valid_mapping) continue;

            var has_equal_cycle = false;
            for (self.edges.items) |edge| {
                if (!members[edge.from] or !members[edge.to]) continue;
                const origin = edge.argument_origins[candidate].?;
                if (origin.strict) continue;
                if (try self.equalPathExists(edge.to, edge.from, candidate, members)) {
                    has_equal_cycle = true;
                    break;
                }
            }
            if (!has_equal_cycle) return true;
        }
        return false;
    }

    fn equalPathExists(self: *Checker, start: usize, target: usize, parameter: usize, members: []const bool) std.mem.Allocator.Error!bool {
        if (start == target) return true;
        const seen = try self.allocator.alloc(bool, self.module.signatures.items.len);
        @memset(seen, false);
        var queue: std.ArrayList(usize) = .empty;
        try queue.append(self.allocator, start);
        seen[start] = true;
        var cursor: usize = 0;
        while (cursor < queue.items.len) : (cursor += 1) {
            const current = queue.items[cursor];
            for (self.edges.items) |edge| {
                if (edge.from != current or !members[edge.to] or seen[edge.to] or parameter >= edge.argument_origins.len) continue;
                const origin = edge.argument_origins[parameter] orelse continue;
                if (origin.parameter != parameter or origin.strict) continue;
                if (edge.to == target) return true;
                seen[edge.to] = true;
                try queue.append(self.allocator, edge.to);
            }
        }
        return false;
    }

    fn scanExpr(self: *Checker, from: usize, expr_id: core.ExprId, locals: *std.ArrayList(Local), parameter_count: usize) std.mem.Allocator.Error!void {
        const index = @backingInt(expr_id);
        if (index >= self.module.expressions.items.len) return;
        const expression = self.module.expressions.items[index];
        const span = self.module.expression_spans.items[index];
        switch (expression) {
            .variable, .nat, .int, .boolean, .symbol => {},
            .constructor => |constructor| for (constructor.args) |arg| try self.scanExpr(from, arg, locals, parameter_count),
            .record_init => |record| for (record.fields) |field| try self.scanExpr(from, field.value, locals, parameter_count),
            .record_with => |update| {
                try self.scanExpr(from, update.base, locals, parameter_count);
                for (update.fields) |field| try self.scanExpr(from, field.value, locals, parameter_count);
            },
            .field_get => |access| try self.scanExpr(from, access.base, locals, parameter_count),
            .call => |call| {
                const callee = @backingInt(call.function);
                if (callee < self.module.signatures.items.len and self.hasDefinition(callee)) {
                    const origins = try self.allocator.alloc(?Origin, call.args.len);
                    for (call.args, 0..) |argument, i| origins[i] = self.originOf(argument, locals);
                    try self.edges.append(self.allocator, .{ .from = from, .to = callee, .argument_origins = origins, .span = span });
                }
                for (call.args) |argument| try self.scanExpr(from, argument, locals, parameter_count);
            },
            .let_bind => |binding| {
                try self.scanExpr(from, binding.value, locals, parameter_count);
                const origin = self.originOf(binding.value, locals);
                try locals.append(self.allocator, .{ .name = binding.name, .origin = origin });
                defer locals.items.len -= 1;
                try self.scanExpr(from, binding.body, locals, parameter_count);
            },
            .if_expr => |conditional| {
                try self.scanProp(from, conditional.condition, locals, parameter_count);
                try self.scanExpr(from, conditional.then_expr, locals, parameter_count);
                try self.scanExpr(from, conditional.else_expr, locals, parameter_count);
            },
            .expect_effect => |expectation| {
                for (expectation.args) |arg| try self.scanExpr(from, arg, locals, parameter_count);
                try self.scanExpr(from, expectation.next, locals, parameter_count);
            },
            .choose => |alternatives| {
                self.choices[from] = true;
                for (alternatives) |alternative| try self.scanExpr(from, alternative, locals, parameter_count);
            },
            .match_expr => |match| {
                try self.scanExpr(from, match.value, locals, parameter_count);
                const source_origin = self.originOf(match.value, locals);
                for (match.arms) |arm| {
                    const before = locals.items.len;
                    try self.bindPattern(arm.pattern, source_origin, locals);
                    try self.scanExpr(from, arm.value, locals, parameter_count);
                    locals.items.len = before;
                }
            },
        }
    }

    fn scanProp(self: *Checker, from: usize, prop_id: core.PropId, locals: *std.ArrayList(Local), parameter_count: usize) std.mem.Allocator.Error!void {
        const index = @backingInt(prop_id);
        if (index >= self.module.propositions.items.len) return;
        switch (self.module.propositions.items[index]) {
            .eq => |pair| {
                try self.scanExpr(from, pair.lhs, locals, parameter_count);
                try self.scanExpr(from, pair.rhs, locals, parameter_count);
            },
            .neq => |pair| {
                try self.scanExpr(from, pair.lhs, locals, parameter_count);
                try self.scanExpr(from, pair.rhs, locals, parameter_count);
            },
            .and_prop => |pair| {
                try self.scanProp(from, pair.lhs, locals, parameter_count);
                try self.scanProp(from, pair.rhs, locals, parameter_count);
            },
            .or_prop => |pair| {
                try self.scanProp(from, pair.lhs, locals, parameter_count);
                try self.scanProp(from, pair.rhs, locals, parameter_count);
            },
            .implies_prop => |pair| {
                try self.scanProp(from, pair.lhs, locals, parameter_count);
                try self.scanProp(from, pair.rhs, locals, parameter_count);
            },
            .not_prop => |child| try self.scanProp(from, child, locals, parameter_count),
            .forall_prop => |quantifier| {
                const before = locals.items.len;
                for (quantifier.binders) |binder| try locals.append(self.allocator, .{ .name = binder.name, .origin = null });
                try self.scanProp(from, quantifier.body, locals, parameter_count);
                locals.items.len = before;
            },
            .term_bool => |expression| try self.scanExpr(from, expression, locals, parameter_count),
        }
    }

    fn bindPattern(self: *Checker, pattern: core.Pattern, source: ?Origin, locals: *std.ArrayList(Local)) std.mem.Allocator.Error!void {
        switch (pattern) {
            .wildcard => {},
            .bind => |binding_name| try locals.append(self.allocator, .{ .name = binding_name, .origin = source }),
            .constructor => |constructor| {
                for (constructor.fields) |field| try self.bindPattern(field, if (source) |origin| Origin{ .parameter = origin.parameter, .strict = true } else null, locals);
            },
        }
    }

    fn originOf(self: *const Checker, expr_id: core.ExprId, locals: *const std.ArrayList(Local)) ?Origin {
        const index = @backingInt(expr_id);
        if (index >= self.module.expressions.items.len) return null;
        return switch (self.module.expressions.items[index]) {
            .variable => |id| self.lookup(locals, id),
            else => null,
        };
    }
    fn lookup(self: *const Checker, locals: *const std.ArrayList(Local), id: core.SymId) ?Origin {
        var index = locals.items.len;
        while (index > 0) {
            index -= 1;
            if (locals.items[index].name == id) return locals.items[index].origin;
        }
        _ = self;
        return null;
    }
    fn hasDefinition(self: *const Checker, sig_index: usize) bool {
        for (self.module.definitions.items) |definition| if (@backingInt(definition.sig) == sig_index and definition.body != null) return true;
        return false;
    }

    fn checkProofs(self: *Checker) std.mem.Allocator.Error!void {
        for (self.module.proof_decls.items, 0..) |declaration, i| {
            if (declaration.role != .proof) continue;
            const roots = [_]?core.ProofId{ declaration.body, declaration.init_body, declaration.step_body };
            var dependencies: std.ArrayList(core.SymId) = .empty;
            for (roots) |root| if (root) |proof_id| {
                try self.collectProofDependencies(proof_id, &dependencies);
            };
            for (dependencies.items) |law_name| {
                if (self.findProofDecl(law_name) == null) continue;
                var path: std.ArrayList(usize) = .empty;
                if (try self.proofPathTo(law_name, declaration.name, &path, 0)) {
                    try self.report(declaration.span, "proof '{s}' participates in a circular rewrite dependency", .{self.name(declaration.name)});
                    break;
                }
            }
            _ = i;
        }
    }

    fn collectProofDependencies(self: *Checker, proof_id: core.ProofId, out: *std.ArrayList(core.SymId)) std.mem.Allocator.Error!void {
        const index = @backingInt(proof_id);
        if (index >= self.module.proofs.items.len) return;
        switch (self.module.proofs.items[index]) {
            .qed, .refl => {},
            .sequence => |children| for (children) |child| try self.collectProofDependencies(child, out),
            .rewrite => |rewrite| try out.append(self.allocator, rewrite.law),
            .cases => |cases| for (cases.branches) |branch| try self.collectProofDependencies(branch.proof, out),
            .induct => |induct| for (induct.branches) |branch| try self.collectProofDependencies(branch.proof, out),
            .have => |have| {
                try self.collectProofDependencies(have.proof, out);
                try self.collectProofDependencies(have.next, out);
            },
            .split_if => |split| for (split.branches) |child| try self.collectProofDependencies(child, out),
        }
    }

    fn proofPathTo(self: *Checker, from_name: core.SymId, target_name: core.SymId, path: *std.ArrayList(usize), depth: usize) std.mem.Allocator.Error!bool {
        if (std.mem.eql(u8, self.name(from_name), self.name(target_name))) return true;
        if (depth > self.module.proof_decls.items.len) return false;
        const declaration_index = self.findProofDecl(from_name) orelse return false;
        for (path.items) |seen| if (seen == declaration_index) return false;
        try path.append(self.allocator, declaration_index);
        defer path.items.len -= 1;
        const declaration = self.module.proof_decls.items[declaration_index];
        const roots = [_]?core.ProofId{ declaration.body, declaration.init_body, declaration.step_body };
        for (roots) |root| if (root) |proof_id| {
            var dependencies: std.ArrayList(core.SymId) = .empty;
            try self.collectProofDependencies(proof_id, &dependencies);
            for (dependencies.items) |law_name| if (self.findProofDecl(law_name) != null) {
                if (try self.proofPathTo(law_name, target_name, path, depth + 1)) return true;
            };
        };
        return false;
    }

    fn findProofDecl(self: *const Checker, name_id: core.SymId) ?usize {
        for (self.module.proof_decls.items, 0..) |declaration, i| if (declaration.role == .proof and std.mem.eql(u8, self.name(declaration.name), self.name(name_id))) return i;
        return null;
    }
};

test "termination accepts Nat structural recursion and rejects direct recursion" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const name = try module.intern("countdown");
    const input = try module.intern("n");
    const sig = try module.addSignature(.{ .name = name, .params = try module.allocator().dupe(core.Param, &.{.{ .name = input, .ty = @fromBackingInt(@intCast(1)) }}), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const variable = try module.addExpression(.{ .variable = input });
    const zero = try module.addExpression(.{ .nat = 0 });
    const predecessor = try module.intern("pred");
    const predecessor_expr = try module.addExpression(.{ .variable = predecessor });
    const recursive_call = try module.addExpression(.{ .call = .{ .function = sig, .args = try module.allocator().dupe(core.ExprId, &.{predecessor_expr}) } });
    const arms = try module.allocator().dupe(core.MatchArm, &.{
        .{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.zero"), .fields = &.{} } }, .value = zero },
        .{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.succ"), .fields = try module.allocator().dupe(core.Pattern, &.{.{ .bind = try module.intern("pred") }}) } }, .value = recursive_call },
    });
    const match = try module.addExpression(.{ .match_expr = .{ .value = variable, .arms = arms } });
    try module.addDefinition(.{ .sig = sig, .body = match, .role = .laws });
    const bad_name = try module.intern("bad");
    const bad_input = try module.intern("x");
    const bad_sig = try module.addSignature(.{ .name = bad_name, .params = try module.allocator().dupe(core.Param, &.{.{ .name = bad_input, .ty = @fromBackingInt(@intCast(1)) }}), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const bad_arg = try module.addExpression(.{ .variable = bad_input });
    const bad_call = try module.addExpression(.{ .call = .{ .function = bad_sig, .args = try module.allocator().dupe(core.ExprId, &.{bad_arg}) } });
    try module.addDefinition(.{ .sig = bad_sig, .body = bad_call, .role = .laws });
    try std.testing.expect(!try check(&module, &diagnostics));
    try std.testing.expect(std.mem.indexOf(u8, diagnostics.slice()[0].message, "common structurally decreasing") != null);
}

test "termination tracks the same parameter through recursive edges" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const fn_name = try module.intern("growing");
    const x_name = try module.intern("x");
    const y_name = try module.intern("y");
    const sig = try module.addSignature(.{ .name = fn_name, .params = try module.allocator().dupe(core.Param, &.{ .{ .name = x_name, .ty = @fromBackingInt(@intCast(1)) }, .{ .name = y_name, .ty = @fromBackingInt(@intCast(1)) } }), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const x = try module.addExpression(.{ .variable = x_name });
    const pred_name = try module.intern("pred");
    const pred = try module.addExpression(.{ .variable = pred_name });
    const larger_x = try module.addExpression(.{ .constructor = .{ .name = try module.intern("Nat.succ"), .args = try module.allocator().dupe(core.ExprId, &.{x}) } });
    const recursive = try module.addExpression(.{ .call = .{ .function = sig, .args = try module.allocator().dupe(core.ExprId, &.{ larger_x, pred }) } });
    const zero = try module.addExpression(.{ .nat = 0 });
    const branches = try module.allocator().dupe(core.MatchArm, &.{
        .{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.zero"), .fields = &.{} } }, .value = zero },
        .{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.succ"), .fields = try module.allocator().dupe(core.Pattern, &.{.{ .bind = pred_name }}) } }, .value = recursive },
    });
    const match = try module.addExpression(.{ .match_expr = .{ .value = x, .arms = branches } });
    try module.addDefinition(.{ .sig = sig, .body = match, .role = .laws });
    try std.testing.expect(!try check(&module, &diagnostics));
    try std.testing.expect(std.mem.indexOf(u8, diagnostics.slice()[0].message, "common structurally decreasing") != null);
}

test "termination accepts mutual recursion with shared descent ranking" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const f_name = try module.intern("f");
    const g_name = try module.intern("g");
    const x_name = try module.intern("x");
    const y_name = try module.intern("y");
    const f = try module.addSignature(.{ .name = f_name, .params = try module.allocator().dupe(core.Param, &.{.{ .name = x_name, .ty = @fromBackingInt(@intCast(1)) }}), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const g = try module.addSignature(.{ .name = g_name, .params = try module.allocator().dupe(core.Param, &.{.{ .name = y_name, .ty = @fromBackingInt(@intCast(1)) }}), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const x = try module.addExpression(.{ .variable = x_name });
    const call_g = try module.addExpression(.{ .call = .{ .function = g, .args = try module.allocator().dupe(core.ExprId, &.{x}) } });
    try module.addDefinition(.{ .sig = f, .body = call_g, .role = .laws });
    const y = try module.addExpression(.{ .variable = y_name });
    const pred_name = try module.intern("pred");
    const pred = try module.addExpression(.{ .variable = pred_name });
    const call_f = try module.addExpression(.{ .call = .{ .function = f, .args = try module.allocator().dupe(core.ExprId, &.{pred}) } });
    const zero = try module.addExpression(.{ .nat = 0 });
    const arms = try module.allocator().dupe(core.MatchArm, &.{
        .{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.zero"), .fields = &.{} } }, .value = zero },
        .{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.succ"), .fields = try module.allocator().dupe(core.Pattern, &.{.{ .bind = pred_name }}) } }, .value = call_f },
    });
    const match = try module.addExpression(.{ .match_expr = .{ .value = y, .arms = arms } });
    try module.addDefinition(.{ .sig = g, .body = match, .role = .laws });
    try std.testing.expect(try check(&module, &diagnostics));
}

test "termination rejects circular proof rewrites" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const first_name = try module.intern("first");
    const second_name = try module.intern("second");
    const first_rewrite = try module.addProof(.{ .rewrite = .{ .law = second_name } });
    const second_rewrite = try module.addProof(.{ .rewrite = .{ .law = first_name } });
    try module.addProofDecl(.{ .name = first_name, .body = first_rewrite, .role = .proof });
    try module.addProofDecl(.{ .name = second_name, .body = second_rewrite, .role = .proof });
    try std.testing.expect(!try check(&module, &diagnostics));
    try std.testing.expect(std.mem.indexOf(u8, diagnostics.slice()[0].message, "circular") != null);
}
