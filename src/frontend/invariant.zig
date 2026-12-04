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
    const some = try module.intern("Option.some");
    const none = try module.intern("Option.none");
    const option_name = try module.intern("Option");
    const option_decl = for (module.type_decls.items, 0..) |decl, index| {
        if (decl.name == option_name) break @as(u32, @intCast(index));
    } else return error.InvalidInvariant;
    _ = try module.addType(.{
        .name = option_name,
        .kind = .application,
        .decl = option_decl,
        .type_args = try allocator.dupe(ir.TypeId, &.{machine.state_type}),
    });
    const projection_name = try module.intern(ir.step_result_successor_fn);
    const projection = for (module.signatures.items, 0..) |signature, index| {
        if (signature.name == projection_name) break @as(ir.FnId, @fromBackingInt(@intCast(index)));
    } else return error.InvalidInvariant;
    const arms = try allocator.dupe(ir.MatchArm, &.{
        .{
            .pattern = .{ .constructor = .{
                .name = some,
                .fields = try allocator.dupe(ir.Pattern, &.{.{ .bind = state.name }}),
            } },
            .value = check_accepted,
        },
        .{
            .pattern = .{ .constructor = .{
                .name = none,
                .fields = &.{},
            } },
            .value = try module.addExpressionWithSpan(.{ .boolean = true }, law.span),
        },
    });
    const base_goal = try obligation(module, machine.init_fn, projection, init.params, arms, law.span);
    const step_match = try obligation(module, machine.step_fn, projection, step_binders, arms, law.span);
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

fn obligation(module: *ir.CoreModule, function: ir.FnId, projection: ir.FnId, binders: []const ir.Param, arms: []const ir.MatchArm, span: ?Span) std.mem.Allocator.Error!ir.PropId {
    const args = try module.allocator().alloc(ir.ExprId, binders.len);
    for (binders, args) |param, *arg| arg.* = try module.addExpressionWithSpan(.{ .variable = param.name }, span);
    const transition = try module.addExpressionWithSpan(.{ .call = .{ .function = function, .args = args } }, span);
    const successor = try module.addExpressionWithSpan(.{ .call = .{
        .function = projection,
        .args = try module.allocator().dupe(ir.ExprId, &.{transition}),
    } }, span);
    const proof_goal = try module.addExpressionWithSpan(.{ .match_expr = .{ .value = successor, .arms = arms } }, span);
    return module.addPropositionWithSpan(.{ .term_bool = proof_goal }, span);
}
