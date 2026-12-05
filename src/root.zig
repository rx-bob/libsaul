const std = @import("std");

pub const ir = struct {
    pub const span = @import("ir/span.zig");
    pub const diagnostics = @import("ir/diagnostics.zig");
    pub const interner = @import("ir/interner.zig");
    pub const core = @import("ir/core.zig");
    pub const prelude = @import("ir/prelude.zig");
};

pub const frontend = struct {
    pub const ast = @import("frontend/ast.zig");
    pub const lexer = @import("frontend/lexer.zig");
    pub const parser = @import("frontend/parser.zig");
    pub const token = @import("frontend/token.zig");
    pub const desugar = @import("frontend/desugar.zig");
    pub const bundle = @import("frontend/bundle.zig");
};

pub const kernel = struct {
    pub const typecheck = @import("kernel/typecheck.zig");
    pub const trust = @import("kernel/trust.zig");
    pub const termination = @import("kernel/termination.zig");
    pub const value = @import("kernel/value.zig");
    pub const eval = @import("kernel/eval.zig");
    pub const simp = @import("kernel/simp.zig");
    pub const proofcheck = @import("kernel/proofcheck.zig");
};

pub const conformance = struct {
    pub const finite = @import("conformance/finite.zig");
    pub const model_terms = @import("conformance/model_terms.zig");
    pub const witness = @import("conformance/witness.zig");
    pub const replay = @import("conformance/replay.zig");
    pub const coverage = @import("conformance/coverage.zig");
    pub const json_codec = @import("conformance/json_codec.zig");
    pub const generator = @import("conformance/generator.zig");
    pub const shrinker = @import("conformance/shrinker.zig");
    pub const counterexample = @import("conformance/counterexample.zig");
};

pub const verify = @import("verification.zig").run;

test {
    _ = @import("cli/args.zig");
    _ = kernel.typecheck;
    _ = kernel.trust;
    _ = kernel.termination;
    _ = kernel.eval;
    _ = conformance.json_codec;
    _ = conformance.finite;
    _ = conformance.model_terms;
    std.testing.refAllDecls(@This());
}

test "CoreModule initializes the complete prelude" {
    var module = try ir.core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    try std.testing.expectEqual(@as(usize, 9), module.type_decls.items.len);
    try std.testing.expectEqual(@as(usize, 10), module.laws.items.len);
    try std.testing.expectEqual(module.laws.items.len, module.proof_decls.items.len);
    try std.testing.expect(module.signatures.items.len >= 20);
}

test "diagnostic bag carries proof failure detail" {
    var bag = ir.diagnostics.DiagnosticBag.init(std.testing.allocator);
    defer bag.deinit();
    try bag.append(.{ .kind = .proof_failure, .message = "goal remains", .normalized_goal = "x == x" });
    try std.testing.expectEqual(@as(usize, 1), bag.len());
    try std.testing.expectEqualStrings("x == x", bag.slice()[0].normalized_goal.?);
}
