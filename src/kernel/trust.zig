const std = @import("std");
const core = @import("../ir/core.zig");
const diag = @import("../ir/diagnostics.zig");

/// Checks independent LAWS and PROOF modules.
pub fn check(laws: *const core.CoreModule, proof: *const core.CoreModule, diagnostics: *diag.DiagnosticBag) std.mem.Allocator.Error!bool {
    return checkImpl(laws, proof, diagnostics, laws == proof);
}

/// Checks one parsed module containing both `.laws` and `.proof` declarations.
pub fn checkSingle(module: *const core.CoreModule, diagnostics: *diag.DiagnosticBag) std.mem.Allocator.Error!bool {
    return checkImpl(module, module, diagnostics, true);
}

/// Checks a lowered bundle. Both source roles remain in one CoreModule.
pub fn checkBundle(module: *const core.CoreModule, two_role: bool, diagnostics: *diag.DiagnosticBag) std.mem.Allocator.Error!bool {
    _ = two_role;
    return checkImplMode(module, module, diagnostics, true);
}

fn checkImpl(laws: *const core.CoreModule, proof: *const core.CoreModule, diagnostics: *diag.DiagnosticBag, single: bool) std.mem.Allocator.Error!bool {
    return checkImplMode(laws, proof, diagnostics, single);
}

fn checkImplMode(laws: *const core.CoreModule, proof: *const core.CoreModule, diagnostics: *diag.DiagnosticBag, single: bool) std.mem.Allocator.Error!bool {
    const start = diagnostics.len();
    var checker = Checker{ .laws = laws, .proof = proof, .diagnostics = diagnostics, .allocator = laws.arena.allocator(), .single = single };

    try checker.checkProofDeclarations();
    try checker.checkRoles();
    try checker.checkShadowing();
    try checker.checkAbstractImplementations();
    try checker.checkLawProofs();
    return diagnostics.len() == start;
}

const Checker = struct {
    laws: *const core.CoreModule,
    proof: *const core.CoreModule,
    diagnostics: *diag.DiagnosticBag,
    allocator: std.mem.Allocator,
    single: bool,

    fn report(self: *Checker, module: *const core.CoreModule, span: ?@import("../ir/span.zig").Span, comptime format: []const u8, args: anytype) std.mem.Allocator.Error!void {
        try self.diagnostics.append(.{ .kind = .trust, .span = span, .message = try std.fmt.allocPrint(self.allocator, format, args) });
        _ = module;
    }
    fn text(module: *const core.CoreModule, id: core.SymId) []const u8 {
        return module.interner.get(id);
    }

    fn checkProofDeclarations(self: *Checker) std.mem.Allocator.Error!void {
        for (self.proof.proof_decls.items) |declaration| {
            if (declaration.role != .proof) continue;
            const body_ok = declaration.body != null or (declaration.init_body != null and declaration.step_body != null);
            if (!body_ok) try self.report(self.proof, declaration.span, "proof '{s}' contains an unproved hole", .{text(self.proof, declaration.name)});
            if (!self.hasLaw(declaration.name)) try self.report(self.proof, declaration.span, "PROOF introduces proof '{s}' with no LAWS declaration", .{text(self.proof, declaration.name)});
        }
    }

    fn checkRoles(self: *Checker) std.mem.Allocator.Error!void {
        if (self.single) return;
        for (self.laws.type_decls.items) |declaration| if (declaration.role != .laws and declaration.role != .prelude)
            try self.report(self.laws, declaration.span, "LAWS module contains declaration with role {s}", .{@tagName(declaration.role)});
        for (self.laws.signatures.items) |declaration| if (declaration.role != .laws and declaration.role != .prelude)
            try self.report(self.laws, declaration.span, "LAWS module contains function with role {s}", .{@tagName(declaration.role)});
        for (self.laws.laws.items) |declaration| if (declaration.role != .laws and declaration.role != .prelude)
            try self.report(self.laws, declaration.span, "LAWS module contains law with role {s}", .{@tagName(declaration.role)});
        for (self.laws.definitions.items) |declaration| if (declaration.role != .laws and declaration.role != .prelude)
            try self.report(self.laws, declaration.span, "LAWS module contains definition with role {s}", .{@tagName(declaration.role)});
        for (self.proof.type_decls.items) |declaration| if (declaration.role != .proof and declaration.role != .prelude)
            try self.report(self.proof, declaration.span, "PROOF module contains declaration with role {s}", .{@tagName(declaration.role)});
        for (self.proof.signatures.items) |declaration| if (declaration.role != .proof and declaration.role != .prelude)
            try self.report(self.proof, declaration.span, "PROOF module contains function with role {s}", .{@tagName(declaration.role)});
        for (self.proof.proof_decls.items) |declaration| if (declaration.role != .proof and declaration.role != .prelude)
            try self.report(self.proof, declaration.span, "PROOF module contains proof with role {s}", .{@tagName(declaration.role)});
        for (self.proof.definitions.items) |declaration| if (declaration.role != .proof and declaration.role != .prelude)
            try self.report(self.proof, declaration.span, "PROOF module contains definition with role {s}", .{@tagName(declaration.role)});
    }

    fn checkShadowing(self: *Checker) std.mem.Allocator.Error!void {
        for (self.proof.type_decls.items) |declaration| {
            if (declaration.role != .proof) continue;
            if (self.findTypeRole(self.laws, text(self.proof, declaration.name), .laws))
                try self.report(self.proof, declaration.span, "PROOF redefines LAWS type '{s}'", .{text(self.proof, declaration.name)});
        }
        for (self.proof.signatures.items) |signature| {
            if (signature.role != .proof) continue;
            if (self.findSignatureRole(self.laws, text(self.proof, signature.name), .laws)) |law_signature| {
                if (!self.isAbstract(self.laws, law_signature) or !self.hasDefinitionNamed(self.proof, text(self.proof, signature.name), .proof)) {
                    try self.report(self.proof, signature.span, "PROOF redefines LAWS function '{s}'", .{text(self.proof, signature.name)});
                } else if (!self.signatureCompatible(self.laws, law_signature, self.proof, signature)) {
                    try self.report(self.proof, signature.span, "implementation of '{s}' has a type incompatible with LAWS signature", .{text(self.proof, signature.name)});
                }
            }
        }
        for (self.proof.definitions.items) |definition| {
            if (definition.role != .proof) continue;
            const sig_index = @backingInt(definition.sig);
            if (sig_index >= self.proof.signatures.items.len) continue;
            const proof_sig = self.proof.signatures.items[sig_index];
            const law_sig = self.findSignatureRole(self.laws, text(self.proof, proof_sig.name), .laws) orelse continue;
            if (!self.isAbstract(self.laws, law_sig))
                try self.report(self.proof, definition.span, "PROOF implementation shadows implemented LAWS function '{s}'", .{text(self.proof, proof_sig.name)});
        }
        for (self.proof.laws.items) |law| {
            if (law.role != .proof) continue;
            if (self.hasLawNamedRole(self.laws, text(self.proof, law.name), .laws))
                try self.report(self.proof, law.span, "PROOF redefines LAWS law '{s}'", .{text(self.proof, law.name)});
        }
    }

    fn checkAbstractImplementations(self: *Checker) std.mem.Allocator.Error!void {
        for (self.laws.signatures.items) |signature| {
            if (signature.role != .laws or !self.isAbstract(self.laws, signature)) continue;
            const implementation = self.findSignatureRole(self.proof, text(self.laws, signature.name), .proof);
            const has_proof_body = self.hasDefinitionNamed(self.proof, text(self.laws, signature.name), .proof);
            const has_same_module_proof_body = self.proof == self.laws and self.hasDefinitionNamed(self.proof, text(self.laws, signature.name), .proof);
            if ((!has_proof_body and !has_same_module_proof_body) or (self.proof != self.laws and implementation == null)) {
                try self.report(self.laws, signature.span, "abstract LAWS function '{s}' has no PROOF implementation", .{text(self.laws, signature.name)});
                continue;
            }
            if (implementation) |implementation_sig| if (!self.signatureCompatible(self.laws, signature, self.proof, implementation_sig))
                try self.report(self.proof, implementation.?.span, "implementation of '{s}' has a type incompatible with LAWS signature", .{text(self.laws, signature.name)});
        }
    }

    fn checkLawProofs(self: *Checker) std.mem.Allocator.Error!void {
        for (self.laws.laws.items) |law| {
            if (law.role != .laws) continue;
            const declaration = self.findProofRole(self.proof, text(self.laws, law.name), .proof);
            if (declaration == null or !self.proofBodyIsComplete(declaration.?))
                try self.report(self.laws, law.span, "LAWS law '{s}' has no complete PROOF", .{text(self.laws, law.name)});
        }
    }

    fn proofBodyIsComplete(_: *const Checker, declaration: core.ProofDecl) bool {
        return declaration.role == .proof and (declaration.body != null or (declaration.init_body != null and declaration.step_body != null));
    }

    fn isAbstract(self: *const Checker, module: *const core.CoreModule, signature: core.FnSig) bool {
        return !self.hasDefinitionNamed(module, text(module, signature.name), signature.role);
    }
    fn hasDefinitionNamed(self: *const Checker, module: *const core.CoreModule, name: []const u8, role: core.Role) bool {
        _ = self;
        for (module.definitions.items) |definition| {
            if (definition.role != role or definition.body == null) continue;
            const sig_index = @backingInt(definition.sig);
            if (sig_index < module.signatures.items.len and std.mem.eql(u8, text(module, module.signatures.items[sig_index].name), name)) return true;
        }
        return false;
    }
    fn findType(self: *const Checker, module: *const core.CoreModule, name: []const u8) ?core.TypeDecl {
        _ = self;
        for (module.type_decls.items) |declaration| if (std.mem.eql(u8, text(module, declaration.name), name)) return declaration;
        return null;
    }
    fn findTypeRole(self: *const Checker, module: *const core.CoreModule, name: []const u8, role: core.Role) bool {
        _ = self;
        for (module.type_decls.items) |declaration| if (declaration.role == role and std.mem.eql(u8, text(module, declaration.name), name)) return true;
        return false;
    }
    fn findSignature(self: *const Checker, module: *const core.CoreModule, name: []const u8) ?core.FnSig {
        _ = self;
        for (module.signatures.items) |signature| if (std.mem.eql(u8, text(module, signature.name), name)) return signature;
        return null;
    }
    fn findSignatureRole(self: *const Checker, module: *const core.CoreModule, name: []const u8, role: core.Role) ?core.FnSig {
        _ = self;
        for (module.signatures.items) |signature| if (signature.role == role and std.mem.eql(u8, text(module, signature.name), name)) return signature;
        return null;
    }
    fn findProof(self: *const Checker, module: *const core.CoreModule, name: []const u8) ?core.ProofDecl {
        _ = self;
        for (module.proof_decls.items) |declaration| if (std.mem.eql(u8, text(module, declaration.name), name)) return declaration;
        return null;
    }
    fn findProofRole(self: *const Checker, module: *const core.CoreModule, name: []const u8, role: core.Role) ?core.ProofDecl {
        _ = self;
        for (module.proof_decls.items) |declaration| if (declaration.role == role and std.mem.eql(u8, text(module, declaration.name), name)) return declaration;
        return null;
    }
    fn hasLaw(self: *const Checker, name: core.SymId) bool {
        for (self.laws.laws.items) |law| if (law.role == .laws and std.mem.eql(u8, text(self.laws, law.name), text(self.proof, name))) return true;
        return false;
    }
    fn hasLawNamed(self: *const Checker, module: *const core.CoreModule, name: []const u8) bool {
        _ = self;
        for (module.laws.items) |law| if (std.mem.eql(u8, text(module, law.name), name)) return true;
        return false;
    }
    fn hasLawNamedRole(self: *const Checker, module: *const core.CoreModule, name: []const u8, role: core.Role) bool {
        _ = self;
        for (module.laws.items) |law| if (law.role == role and std.mem.eql(u8, text(module, law.name), name)) return true;
        return false;
    }

    fn signatureCompatible(self: *const Checker, left_module: *const core.CoreModule, left: core.FnSig, right_module: *const core.CoreModule, right: core.FnSig) bool {
        if (left.params.len != right.params.len or left.type_params.len != right.type_params.len) return false;
        for (left.params, 0..) |param, i| if (!self.typeCompatible(left_module, param.ty, right_module, right.params[i].ty, 0)) return false;
        return self.typeCompatible(left_module, left.result, right_module, right.result, 0);
    }
    fn typeCompatible(self: *const Checker, left_module: *const core.CoreModule, left_id: core.TypeId, right_module: *const core.CoreModule, right_id: core.TypeId, depth: usize) bool {
        if (depth > 64) return false;
        const li = @backingInt(left_id);
        const ri = @backingInt(right_id);
        if (li >= left_module.types.items.len or ri >= right_module.types.items.len) return false;
        const left = left_module.types.items[li];
        const right = right_module.types.items[ri];
        if (left.kind != right.kind) return false;
        switch (left.kind) {
            .builtin => return left.builtin != null and left.builtin == right.builtin and std.meta.eql(left.bounds, right.bounds),
            .parameter => return left.param_index != null and left.param_index == right.param_index,
            .application => {
                if (left.decl == null or right.decl == null or left.type_args.len != right.type_args.len) return false;
                const ld = left.decl.?;
                const rd = right.decl.?;
                if (ld >= left_module.type_decls.items.len or rd >= right_module.type_decls.items.len) return false;
                if (!std.mem.eql(u8, text(left_module, left_module.type_decls.items[ld].name), text(right_module, right_module.type_decls.items[rd].name))) return false;
                for (left.type_args, 0..) |arg, i| if (!self.typeCompatible(left_module, arg, right_module, right.type_args[i], depth + 1)) return false;
                return true;
            },
            else => {
                if (left.decl == null or right.decl == null) return std.mem.eql(u8, text(left_module, left.name), text(right_module, right.name));
                const ld = left.decl.?;
                const rd = right.decl.?;
                if (ld >= left_module.type_decls.items.len or rd >= right_module.type_decls.items.len) return false;
                return std.mem.eql(u8, text(left_module, left_module.type_decls.items[ld].name), text(right_module, right_module.type_decls.items[rd].name));
            },
        }
    }
};

test "trust rejects shadowing missing implementations and missing proofs" {
    var laws = try core.CoreModule.init(std.testing.allocator);
    defer laws.deinit();
    var proof = try core.CoreModule.init(std.testing.allocator);
    defer proof.deinit();
    var diagnostics = diag.DiagnosticBag.init(laws.allocator());

    const helper = try laws.intern("helper");
    const sig = try laws.addSignature(.{ .name = helper, .params = &.{}, .result = @fromBackingInt(@intCast(0)), .role = .laws });
    _ = sig;
    const law_name = try laws.intern("always_true");
    const proposition = try laws.addProposition(.{ .term_bool = try laws.addExpression(.{ .boolean = true }) });
    try laws.addLaw(.{ .name = law_name, .binders = &.{}, .proposition = proposition, .role = .laws });
    const shadow = try proof.intern("helper");
    _ = try proof.addSignature(.{ .name = shadow, .params = &.{}, .result = @fromBackingInt(@intCast(1)), .role = .proof });
    const proof_name = try proof.intern("always_true");
    _ = try proof.addProofDecl(.{ .name = proof_name, .role = .proof });

    try std.testing.expect(!try check(&laws, &proof, &diagnostics));
    try std.testing.expect(diagnostics.len() >= 3);
}

test "trust accepts exact abstract function implementation and law proof" {
    var laws = try core.CoreModule.init(std.testing.allocator);
    defer laws.deinit();
    var proof = try core.CoreModule.init(std.testing.allocator);
    defer proof.deinit();
    var diagnostics = diag.DiagnosticBag.init(laws.allocator());
    const sig_name = try laws.intern("identity_bool");
    _ = try laws.addSignature(.{ .name = sig_name, .params = try laws.allocator().dupe(core.Param, &.{.{ .name = try laws.intern("x"), .ty = @fromBackingInt(@intCast(0)) }}), .result = @fromBackingInt(@intCast(0)), .role = .laws });
    const sig2 = try proof.addSignature(.{ .name = try proof.intern("identity_bool"), .params = try proof.allocator().dupe(core.Param, &.{.{ .name = try proof.intern("x"), .ty = @fromBackingInt(@intCast(0)) }}), .result = @fromBackingInt(@intCast(0)), .role = .proof });
    const value = try proof.addExpression(.{ .variable = try proof.intern("x") });
    try proof.addDefinition(.{ .sig = sig2, .body = value, .role = .proof });
    const law_name = try laws.intern("trivial");
    const proposition = try laws.addProposition(.{ .term_bool = try laws.addExpression(.{ .boolean = true }) });
    try laws.addLaw(.{ .name = law_name, .proposition = proposition, .binders = &.{}, .role = .laws });
    const proof_body = try proof.addProof(.qed);
    try proof.addProofDecl(.{ .name = try proof.intern("trivial"), .body = proof_body, .role = .proof });
    try std.testing.expect(try check(&laws, &proof, &diagnostics));
}

test "trust checks a bundled module by declaration roles" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const function = try module.intern("abstract_bool");
    const parameter = try module.intern("x");
    const signature = try module.addSignature(.{ .name = function, .params = try module.allocator().dupe(core.Param, &.{.{ .name = parameter, .ty = @fromBackingInt(@intCast(0)) }}), .result = @fromBackingInt(@intCast(0)), .role = .laws });
    const argument = try module.addExpression(.{ .variable = parameter });
    try module.addDefinition(.{ .sig = signature, .body = argument, .role = .proof });
    const law_name = try module.intern("identity");
    const proposition = try module.addProposition(.{ .eq = .{ .lhs = argument, .rhs = argument } });
    try module.addLaw(.{ .name = law_name, .binders = try module.allocator().dupe(core.Param, &.{.{ .name = parameter, .ty = @fromBackingInt(@intCast(0)) }}), .proposition = proposition, .role = .laws });
    const qed = try module.addProof(.qed);
    try module.addProofDecl(.{ .name = law_name, .body = qed, .role = .proof });
    try std.testing.expect(try checkBundle(&module, true, &diagnostics));
}
