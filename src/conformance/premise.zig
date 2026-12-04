const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const Value = @import("../kernel/value.zig").Value;
const codec = @import("json_codec.zig");

const Allocator = std.mem.Allocator;

pub const Unsupported = enum { no_action, multiple_actions, action_in_premise, conditional_action, ungrounded_receiver, ungrounded_binder, quantified_premise, evaluation_failed };
pub const ActionCall = struct { action: ir.SymId, receiver: ir.ExprId, args: []const ir.ExprId };
pub const Target = struct {
    law: ir.LawDecl,
    call: ?ActionCall = null,
    premises: []const ir.PropId = &.{},
    unsupported: ?Unsupported = null,
    count: u64 = 0,

    pub fn observe(self: Target, module: *const ir.CoreModule, allocator: Allocator, pre_state: Value, action: Value) eval.Error!bool {
        const call = self.call orelse return false;
        if (self.unsupported != null or call.action != action.variant.name) return false;

        var bindings: std.ArrayList(eval.Binding) = .empty;
        defer bindings.deinit(allocator);
        try bindings.ensureTotalCapacity(allocator, self.law.binders.len);
        if (!try bindArgument(module, allocator, self.law.binders, &bindings, call.receiver, pre_state)) return false;
        for (call.args, action.variant.args) |argument, observed| {
            if (!try bindArgument(module, allocator, self.law.binders, &bindings, argument, observed)) return false;
        }

        var evaluator = eval.Evaluator.init(module, allocator);
        for (call.args, action.variant.args) |argument, observed| {
            if (binder(module, self.law.binders, argument) != null) continue;
            const expected = try evaluator.evaluate(argument, bindings.items);
            if (!expected.eql(observed)) return false;
        }
        for (self.premises) |premise| {
            if (!try evaluator.check(premise, bindings.items)) return false;
        }
        return true;
    }
};

pub fn compile(module: *const ir.CoreModule, allocator: Allocator, machine: ir.MachineMetadata, actions: []const ir.Constructor) Allocator.Error![]Target {
    var targets: std.ArrayList(Target) = .empty;
    for (module.laws.items) |law| {
        if (law.role == .prelude or law.invariant != null) continue;
        if (law.machine != null and law.machine != machine.name) continue;

        var scan: Scan = .{ .module = module, .machine = machine, .actions = actions };
        var premises: std.ArrayList(ir.PropId) = .empty;
        var proposition = law.proposition;
        while (module.propositions.items[@backingInt(proposition)] == .implies_prop) {
            const implication = module.propositions.items[@backingInt(proposition)].implies_prop;
            try premises.append(allocator, implication.lhs);
            proposition = implication.rhs;
        }
        for (premises.items) |premise| scan.prop(premise);
        const premise_action = scan.call != null;
        const quantified_premise = scan.quantified;
        scan.prop(proposition);
        const binds_machine = for (law.binders) |parameter| {
            if (parameter.ty == machine.state_type) break true;
        } else false;
        if (law.machine == null and scan.call == null and !binds_machine) continue;

        var target: Target = .{ .law = law, .call = scan.call, .premises = premises.items };
        target.unsupported = if (scan.multiple)
            .multiple_actions
        else if (premise_action)
            .action_in_premise
        else if (scan.conditional_action)
            .conditional_action
        else if (quantified_premise or scan.quantified)
            .quantified_premise
        else if (scan.call) |call|
            grounding(module, machine, law.binders, call)
        else
            .no_action;
        try targets.append(allocator, target);
    }
    return targets.toOwnedSlice(allocator);
}

fn grounding(module: *const ir.CoreModule, machine: ir.MachineMetadata, binders: []const ir.Param, call: ActionCall) ?Unsupported {
    const receiver = binder(module, binders, call.receiver) orelse return .ungrounded_receiver;
    if (receiver.ty != machine.state_type) return .ungrounded_receiver;
    for (binders) |parameter| {
        if (parameter.name == receiver.name) continue;
        for (call.args) |argument| {
            if (binder(module, binders, argument)) |bound| {
                if (parameter.name == bound.name) break;
            }
        } else return .ungrounded_binder;
    }
    return null;
}

fn binder(module: *const ir.CoreModule, binders: []const ir.Param, expr: ir.ExprId) ?ir.Param {
    const node = module.expressions.items[@backingInt(expr)];
    if (node != .variable) return null;
    for (binders) |parameter| {
        if (parameter.name == node.variable) return parameter;
    }
    return null;
}

fn bindArgument(module: *const ir.CoreModule, allocator: Allocator, binders: []const ir.Param, bindings: *std.ArrayList(eval.Binding), argument: ir.ExprId, observed: Value) Allocator.Error!bool {
    const parameter = binder(module, binders, argument) orelse return true;
    if (module.types.items[@backingInt(parameter.ty)].bounds) |bounds| {
        if (!observed.fitsBounds(bounds)) return false;
    }
    for (bindings.items) |binding| {
        if (binding.name == parameter.name) return binding.value.eql(observed);
    }
    try bindings.append(allocator, .{ .name = parameter.name, .value = observed });
    return true;
}

const Scan = struct {
    module: *const ir.CoreModule,
    machine: ir.MachineMetadata,
    actions: []const ir.Constructor,
    call: ?ActionCall = null,
    multiple: bool = false,
    quantified: bool = false,
    conditional_action: bool = false,
    nested: bool = false,

    fn prop(self: *Scan, id: ir.PropId) void {
        switch (self.module.propositions.items[@backingInt(id)]) {
            inline .eq, .neq => |pair| {
                self.expr(pair.lhs);
                self.expr(pair.rhs);
            },
            inline .and_prop, .or_prop, .implies_prop => |pair| {
                self.prop(pair.lhs);
                const nested = self.nested;
                self.nested = true;
                defer self.nested = nested;
                self.prop(pair.rhs);
            },
            .not_prop => |value| self.prop(value),
            .forall_prop => |quantified| {
                self.quantified = true;
                self.prop(quantified.body);
            },
            .term_bool => |value| self.expr(value),
        }
    }

    fn recordCall(self: *Scan, call: ActionCall) void {
        self.conditional_action = self.conditional_action or self.nested;
        if (self.call != null) {
            self.multiple = true;
        } else {
            self.call = call;
        }
    }

    fn expr(self: *Scan, id: ir.ExprId) void {
        switch (self.module.expressions.items[@backingInt(id)]) {
            .call => |node| {
                if (node.function == self.machine.step_fn and node.args.len == 2) {
                    const action = self.module.expressions.items[@backingInt(node.args[1])];
                    if (action == .constructor) {
                        for (self.actions) |candidate| {
                            if (candidate.name != action.constructor.name) continue;
                            self.recordCall(.{
                                .action = candidate.name,
                                .receiver = node.args[0],
                                .args = action.constructor.args,
                            });
                            break;
                        }
                    }
                } else {
                    const signature = self.module.signatures.items[@backingInt(node.function)];
                    const name = self.module.interner.get(signature.name);
                    const machine_name = self.module.interner.get(self.machine.name);
                    if (std.mem.startsWith(u8, name, machine_name) and name.len > machine_name.len and name[machine_name.len] == '.') {
                        for (self.actions) |action| {
                            if (!std.mem.eql(u8, name[machine_name.len + 1 ..], codec.shortName(self.module.interner.get(action.name)))) continue;
                            if (node.args.len != action.fields.len + 1) continue;
                            self.recordCall(.{ .action = action.name, .receiver = node.args[0], .args = node.args[1..] });
                            break;
                        }
                    }
                }
                for (node.args) |argument| self.expr(argument);
            },
            .constructor => |node| for (node.args) |argument| self.expr(argument),
            .record_init => |node| for (node.fields) |field| self.expr(field.value),
            .record_with => |node| {
                self.expr(node.base);
                for (node.fields) |field| self.expr(field.value);
            },
            .field_get => |node| self.expr(node.base),
            .let_bind => |node| {
                self.expr(node.value);
                self.nestedExpr(node.body);
            },
            .if_expr => |node| {
                self.prop(node.condition);
                self.nestedExpr(node.then_expr);
                self.nestedExpr(node.else_expr);
            },
            .match_expr => |node| {
                self.expr(node.value);
                for (node.arms) |arm| self.nestedExpr(arm.value);
            },
            .choose => |alternatives| for (alternatives) |alternative| self.nestedExpr(alternative),
            else => {},
        }
    }
    fn nestedExpr(self: *Scan, id: ir.ExprId) void {
        const nested = self.nested;
        self.nested = true;
        defer self.nested = nested;
        self.expr(id);
    }
};
