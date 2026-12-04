const std = @import("std");
const Bundle = @import("frontend/bundle.zig").Bundle;
const trust = @import("kernel/trust.zig");
const typecheck = @import("kernel/typecheck.zig");
const termination = @import("kernel/termination.zig");
const proofcheck = @import("kernel/proofcheck.zig");
const counterexample = @import("conformance/counterexample.zig");

pub fn run(bundle: *Bundle, io: std.Io) std.mem.Allocator.Error!bool {
    for (bundle.diagnostics.slice()) |diagnostic| {
        if (diagnostic.severity == .@"error") return false;
    }
    const module = &bundle.module;
    const diagnostics = &bundle.diagnostics;
    if (!try trust.checkBundle(module, bundle.two_role, diagnostics)) return false;
    if (!try typecheck.check(module, diagnostics)) return false;
    if (!try termination.check(module, diagnostics)) return false;

    const first = diagnostics.len();
    const proven = try proofcheck.check(module, diagnostics);
    if (!proven) {
        for (diagnostics.items.items[first..]) |*diagnostic| {
            const id = diagnostic.failed_law orelse continue;
            const law = module.laws.items[id];
            var obligation: @import("ir/core.zig").Obligation = .{
                .binders = law.binders,
                .proposition = law.proposition,
            };
            if (law.invariant) |invariant| {
                if (diagnostic.goal == invariant.init.proposition) {
                    obligation = invariant.init;
                } else if (diagnostic.goal == invariant.step.proposition) {
                    obligation = invariant.step;
                }
            }
            const domain: counterexample.StateDomain = if (law.invariant != null) .reachable else .universal;
            if (try counterexample.find(io, module, module.allocator(), obligation.proposition, obligation.binders, domain)) |bindings| {
                diagnostic.kind = .counterexample;
                diagnostic.counterexample = .{ .summary = bindings, .bindings_json = bindings };
            }
        }
    }
    return proven;
}
