const std = @import("std");
const ir = @import("../ir/core.zig");
const Span = @import("../ir/span.zig").Span;

/// Builds a pair of universally quantified Core obligations. Binders are
/// carried separately, as on ordinary laws.
pub fn lower(module: *ir.CoreModule, law: ir.LawDecl, machine: ir.MachineMetadata) (error{InvalidInvariant} || std.mem.Allocator.Error)!ir.Invariant {
    if (law.binders.len != 1 or law.binders[0].ty != machine.state_type) return error.InvalidInvariant;
    const init = module.signatures.items[@backingInt(machine.init_fn)];
    const step = module.signatures.items[@backingInt(machine.step_fn)];
    if (step.params.len != 2) return error.InvalidInvariant;
    const allocator = module.allocator();
    const state = law.binders[0];
    const action: ir.Param = .{
        .name = if (step.params[1].name == state.name) try module.intern("$saul_action") else step.params[1].name,
        .ty = machine.action_type,
    };
    const step_binders = try allocator.dupe(ir.Param, &.{ state, action });
    const check_accepted = try module.addExpressionWithSpan(.{ .if_expr = .{
        .condition = law.proposition,
        .then_expr = try module.addExpressionWithSpan(.{ .boolean = true }, law.span),
        .else_expr = try module.addExpressionWithSpan(.{ .boolean = false }, law.span),
    } }, law.span);
    const accepted = try module.intern("StepResult.accepted");
    const rejected = try module.intern("StepResult.rejected");
    const arms = try allocator.dupe(ir.MatchArm, &.{
        .{
            .pattern = .{ .constructor = .{
                .name = accepted,
                .fields = try allocator.dupe(ir.Pattern, &.{.{ .bind = state.name }}),
            } },
            .value = check_accepted,
        },
        .{
            .pattern = .{ .constructor = .{
                .name = rejected,
                .fields = try allocator.dupe(ir.Pattern, &.{.wildcard}),
            } },
            .value = try module.addExpressionWithSpan(.{ .boolean = true }, law.span),
        },
    });
    const base_goal = try obligation(module, machine.init_fn, init.params, arms, law.span);
    const step_match = try obligation(module, machine.step_fn, step_binders, arms, law.span);
    const step_goal = try module.addPropositionWithSpan(.{ .implies_prop = .{
        .lhs = law.proposition,
        .rhs = step_match,
    } }, law.span);
    return .{
        .init = .{ .binders = init.params, .proposition = base_goal },
        .step = .{ .binders = step_binders, .proposition = step_goal },
        .preservation_hypothesis = law.proposition,
    };
}

fn obligation(module: *ir.CoreModule, function: ir.FnId, binders: []const ir.Param, arms: []const ir.MatchArm, span: ?Span) std.mem.Allocator.Error!ir.PropId {
    const args = try module.allocator().alloc(ir.ExprId, binders.len);
    for (binders, args) |param, *arg| arg.* = try module.addExpressionWithSpan(.{ .variable = param.name }, span);
    const transition = try module.addExpressionWithSpan(.{ .call = .{ .function = function, .args = args } }, span);
    const proof_goal = try module.addExpressionWithSpan(.{ .match_expr = .{ .value = transition, .arms = arms } }, span);
    return module.addPropositionWithSpan(.{ .term_bool = proof_goal }, span);
}
