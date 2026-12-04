const std = @import("std");
const core = @import("core.zig");

const Names = struct {
    bool: core.TypeId,
    nat: core.TypeId,
    int: core.TypeId,
    option_decl: u32,
    list_decl: u32,
    result_decl: u32,
    step_result_decl: u32,
};

/// Adds the generic algebraic types, total operator signatures and reusable
/// prelude laws to CoreModule. CoreModule.init calls this during construction.
pub fn bootstrap(module: *core.CoreModule) std.mem.Allocator.Error!void {
    var n = Names{
        .bool = @enumFromInt(0),
        .nat = @enumFromInt(1),
        .int = @enumFromInt(2),
        .option_decl = undefined,
        .list_decl = undefined,
        .result_decl = undefined,
        .step_result_decl = undefined,
    };
    n.option_decl = try addGeneric(module, "Option", &.{"T"}, &.{
        .{ .name = "Option.none", .fields = &.{} },
        .{ .name = "Option.some", .fields = &.{.{ .name = "value", .ty = .{ .parameter = 0 } }} },
    });
    n.list_decl = try addGeneric(module, "List", &.{"T"}, &.{
        .{ .name = "List.nil", .fields = &.{} },
        .{ .name = "List.cons", .fields = &.{ .{ .name = "head", .ty = .{ .parameter = 0 } }, .{ .name = "tail", .ty = .{ .application = .{ .decl_name = "List", .args = &.{.{ .parameter = 0 }} } } } } },
    });
    n.result_decl = try addGeneric(module, "Result", &.{ "T", "E" }, &.{
        .{ .name = "Result.ok", .fields = &.{.{ .name = "value", .ty = .{ .parameter = 0 } }} },
        .{ .name = "Result.err", .fields = &.{.{ .name = "error", .ty = .{ .parameter = 1 } }} },
    });
    n.step_result_decl = try addGeneric(module, "StepResult", &.{"S"}, &.{
        .{ .name = "StepResult.accepted", .fields = &.{.{ .name = "state", .ty = .{ .parameter = 0 } }} },
        .{ .name = "StepResult.rejected", .fields = &.{.{ .name = "reason", .ty = .{ .builtin = .symbol } }} },
    });
    _ = try module.addTypeDecl(.{
        .name = try module.intern("Map"),
        .kind = .record,
        .params = try module.allocator().dupe(core.TypeParam, &.{
            .{ .name = try module.intern("K") },
            .{ .name = try module.intern("V") },
        }),
        .role = .prelude,
    });
    for (module.types.items) |*ty| {
        if (ty.kind == .application and ty.decl == null) {
            for (module.type_decls.items, 0..) |decl, index| if (decl.name == ty.name) {
                ty.decl = @intCast(index);
                break;
            };
        }
    }

    try addBinary(module, "Nat.+", n.nat, n.nat);
    try addBinary(module, "Nat.-", n.nat, n.nat);
    try addBinary(module, "Nat.*", n.nat, n.nat);
    inline for (&.{ "==", "<", "<=", ">", ">=" }) |op| try addBinary(module, "Nat." ++ op, n.nat, n.bool);
    try addBinary(module, "Int.+", n.int, n.int);
    try addBinary(module, "Int.-", n.int, n.int);
    try addBinary(module, "Int.*", n.int, n.int);
    inline for (&.{ "<", "<=", ">", ">=" }) |op| try addBinary(module, "Int." ++ op, n.int, n.bool);
    try addUnary(module, "Bool.not", n.bool, n.bool);
    try addBinary(module, "Bool.and", n.bool, n.bool);
    try addBinary(module, "Bool.or", n.bool, n.bool);
    try addGenericPredicate(module, "StepResult.accepted?", "S", n.bool, n.step_result_decl);
    try addGenericPredicate(module, "StepResult.rejected?", "S", n.bool, n.step_result_decl);

    try addTransitionHelpers(module);
    try addNatLaws(module, n.nat);
}

const GenericField = struct { name: []const u8, ty: GenericType };
const GenericType = union(enum) { builtin: core.BuiltinType, parameter: u16, application: struct { decl_name: []const u8, args: []const GenericType } };
const GenericCtor = struct { name: []const u8, fields: []const GenericField };

fn addGeneric(module: *core.CoreModule, name: []const u8, param_names: []const []const u8, ctors: []const GenericCtor) std.mem.Allocator.Error!u32 {
    const allocator = module.allocator();
    const name_id = try module.intern(name);
    const params = try allocator.alloc(core.TypeParam, param_names.len);
    for (param_names, 0..) |param_name, index| params[index] = .{ .name = try module.intern(param_name) };
    const constructors = try allocator.alloc(core.Constructor, ctors.len);
    for (ctors, 0..) |ctor, index| {
        const fields = try allocator.alloc(core.Field, ctor.fields.len);
        for (ctor.fields, 0..) |field, field_index| fields[field_index] = .{ .name = try module.intern(field.name), .ty = try materializeType(module, field.ty) };
        constructors[index] = .{ .name = try module.intern(ctor.name), .fields = fields };
    }
    return module.addTypeDecl(.{ .name = name_id, .kind = .sum, .params = params, .constructors = constructors, .role = .prelude });
}

fn materializeType(module: *core.CoreModule, ty: GenericType) std.mem.Allocator.Error!core.TypeId {
    return switch (ty) {
        .builtin => |builtin| @enumFromInt(switch (builtin) { .bool => @as(u32, 0), .nat => 1, .int => 2, .symbol => 3 }),
        .parameter => |index| blk: {
            const name = try std.fmt.allocPrint(module.allocator(), "$T{d}", .{index});
            break :blk try module.addType(.{ .name = try module.intern(name), .kind = .parameter, .param_index = index });
        },
        .application => |app| blk: {
            const decl_name = try module.intern(app.decl_name);
            var decl_id: ?u32 = null;
            for (module.type_decls.items, 0..) |decl, index| if (decl.name == decl_name) { decl_id = @intCast(index); break; };
            const args = try module.allocator().alloc(core.TypeId, app.args.len);
            for (app.args, 0..) |arg, i| args[i] = try materializeType(module, arg);
            const id = try module.addType(.{ .name = decl_name, .kind = .application, .decl = decl_id, .type_args = args });
            break :blk id;
        },
    };
}

fn addBinary(module: *core.CoreModule, name: []const u8, arg_type: core.TypeId, result: core.TypeId) std.mem.Allocator.Error!void {
    const a = try module.intern("lhs");
    const b = try module.intern("rhs");
    _ = try module.addSignature(.{ .name = try module.intern(name), .params = try module.allocator().dupe(core.Param, &.{ .{ .name = a, .ty = arg_type }, .{ .name = b, .ty = arg_type } }), .result = result, .role = .prelude });
}
fn addUnary(module: *core.CoreModule, name: []const u8, arg_type: core.TypeId, result: core.TypeId) std.mem.Allocator.Error!void {
    _ = try module.addSignature(.{ .name = try module.intern(name), .params = try module.allocator().dupe(core.Param, &.{.{ .name = try module.intern("value"), .ty = arg_type }}), .result = result, .role = .prelude });
}
fn addGenericPredicate(module: *core.CoreModule, name_text: []const u8, param_text: []const u8, result: core.TypeId, decl_id: u32) std.mem.Allocator.Error!void {
    const allocator = module.allocator();
    const param_name = try module.intern(param_text);
    const param_name_text = try std.fmt.allocPrint(allocator, "$" ++ "{s}", .{param_text});
    const param_type = try module.addType(.{
        .name = try module.intern(param_name_text),
        .kind = .parameter,
        .param_index = 0,
    });
    const applied_type = try module.addType(.{
        .name = try module.intern("StepResult"),
        .kind = .application,
        .decl = decl_id,
        .type_args = try allocator.dupe(core.TypeId, &.{param_type}),
    });
    _ = try module.addSignature(.{
        .name = try module.intern(name_text),
        .params = try allocator.dupe(core.Param, &.{.{ .name = try module.intern("value"), .ty = applied_type }}),
        .result = result,
        .type_params = try allocator.dupe(core.TypeParam, &.{.{ .name = param_name }}),
        .role = .prelude,
    });
}

fn addTransitionHelpers(module: *core.CoreModule) std.mem.Allocator.Error!void {
    const allocator = module.allocator();
    const parameter: GenericType = .{ .parameter = 0 };
    const state_type = try materializeType(module, parameter);
    const step_result = try materializeType(module, .{ .application = .{ .decl_name = "StepResult", .args = &.{parameter} } });
    const optional_state = try materializeType(module, .{ .application = .{ .decl_name = "Option", .args = &.{parameter} } });
    const type_params = try allocator.dupe(core.TypeParam, &.{.{ .name = try module.intern("S") }});
    _ = try module.addSignature(.{
        .name = try module.intern(core.step_reject_successor_fn),
        .params = try allocator.dupe(core.Param, &.{
            .{ .name = try module.intern("reason"), .ty = try materializeType(module, .{ .builtin = .symbol }) },
            .{ .name = try module.intern("state"), .ty = state_type },
        }),
        .type_params = type_params,
        .result = step_result,
        .role = .prelude,
    });
    _ = try module.addSignature(.{
        .name = try module.intern(core.step_result_successor_fn),
        .params = try allocator.dupe(core.Param, &.{.{ .name = try module.intern("transition"), .ty = step_result }}),
        .type_params = type_params,
        .result = optional_state,
        .role = .prelude,
    });
}

fn addNatLaws(module: *core.CoreModule, nat: core.TypeId) std.mem.Allocator.Error!void {
    const zero = try module.addExpression(.{ .nat = 0 });
    const x_name = try module.intern("x");
    const y_name = try module.intern("y");
    const z_name = try module.intern("z");
    const x = try module.addExpression(.{ .variable = x_name });
    const y = try module.addExpression(.{ .variable = y_name });
    const z = try module.addExpression(.{ .variable = z_name });
    const add = try module.intern("Nat.+");
    const sub = try module.intern("Nat.-");
    const le = try module.intern("Nat.<=");
    const addFn = findFn(module, add).?;
    const subFn = findFn(module, sub).?;
    const leFn = findFn(module, le).?;
    const xadd0 = try call(module, addFn, &.{ x, zero });
    const zeroAddx = try call(module, addFn, &.{ zero, x });
    const xplusy = try call(module, addFn, &.{ x, y });
    const succ_y = try module.addExpression(.{ .constructor = .{ .name = try module.intern("Nat.succ"), .args = try module.allocator().dupe(core.ExprId, &.{y}) } });
    const succ_xplusy = try module.addExpression(.{ .constructor = .{ .name = try module.intern("Nat.succ"), .args = try module.allocator().dupe(core.ExprId, &.{xplusy}) } });
    const xplus_succ_y = try call(module, addFn, &.{ x, succ_y });
    const yplusx = try call(module, addFn, &.{ y, x });
    const yplusz = try call(module, addFn, &.{ y, z });
    const xplus_yplusz = try call(module, addFn, &.{ x, yplusz });
    const xplusy_plusz = try call(module, addFn, &.{ xplusy, z });
    const xsubx = try call(module, subFn, &.{ x, x });
    const xsuby = try call(module, subFn, &.{ x, y });
    const xsuby_plusy = try call(module, addFn, &.{ xsuby, y });
    const xlex = try call(module, leFn, &.{ x, x });
    const ylex = try call(module, leFn, &.{ y, x });

    const specs = [_]struct { name: []const u8, lhs: core.ExprId, rhs: core.ExprId, binders: []const []const u8 }{
        .{ .name = "Nat.add_zero", .lhs = xadd0, .rhs = x, .binders = &.{"x"} },
        .{ .name = "Nat.zero_add", .lhs = zeroAddx, .rhs = x, .binders = &.{"x"} },
        .{ .name = "Nat.add_succ", .lhs = xplus_succ_y, .rhs = succ_xplusy, .binders = &.{ "x", "y" } },
        .{ .name = "Nat.add_comm", .lhs = xplusy, .rhs = yplusx, .binders = &.{ "x", "y" } },
        .{ .name = "Nat.add_assoc", .lhs = xplus_yplusz, .rhs = xplusy_plusz, .binders = &.{ "x", "y", "z" } },
        .{ .name = "Nat.sub_self", .lhs = xsubx, .rhs = zero, .binders = &.{"x"} },
        .{ .name = "Nat.sub_add_cancel", .lhs = xsuby_plusy, .rhs = x, .binders = &.{ "x", "y" } },
        .{ .name = "Nat.le_refl", .lhs = xlex, .rhs = try module.addExpression(.{ .boolean = true }), .binders = &.{"x"} },
    };
    for (specs) |spec| {
        var proposition = try module.addProposition(if (std.mem.startsWith(u8, spec.name, "Nat.le_")) .{ .term_bool = spec.lhs } else .{ .eq = .{ .lhs = spec.lhs, .rhs = spec.rhs } });
        if (std.mem.eql(u8, spec.name, "Nat.sub_add_cancel")) {
            const condition = try module.addProposition(.{ .term_bool = ylex });
            proposition = try module.addProposition(.{ .implies_prop = .{ .lhs = condition, .rhs = proposition } });
        }
        const binders = try module.allocator().alloc(core.Param, spec.binders.len);
        for (spec.binders, 0..) |name, i| binders[i] = .{ .name = try module.intern(name), .ty = nat };
        const name = try module.intern(spec.name);
        try module.addLaw(.{ .name = name, .binders = binders, .proposition = proposition, .role = .prelude });
        const proof = try module.addProof(.qed);
        try module.addProofDecl(.{ .name = name, .body = proof, .role = .prelude });
    }
    const x_le_y = try call(module, leFn, &.{ x, y });
    const x_le_y_plus_z = try call(module, leFn, &.{ x, try call(module, addFn, &.{ y, z }) });
    const le_add_premise = try module.addProposition(.{ .term_bool = x_le_y });
    const le_add_conclusion = try module.addProposition(.{ .term_bool = x_le_y_plus_z });
    const le_add_law = try module.addProposition(.{ .implies_prop = .{ .lhs = le_add_premise, .rhs = le_add_conclusion } });
    try addLaw(module, nat, "Nat.le_add_right", &.{ "x", "y", "z" }, le_add_law);

    const y_plus_z = try call(module, addFn, &.{ y, z });
    const y_plus_z_le_x = try call(module, leFn, &.{ y_plus_z, x });
    const x_sub_z = try call(module, subFn, &.{ x, z });
    const y_le_x_sub_z = try call(module, leFn, &.{ y, x_sub_z });
    const sub_premise = try module.addProposition(.{ .term_bool = y_plus_z_le_x });
    const sub_conclusion = try module.addProposition(.{ .term_bool = y_le_x_sub_z });
    const sub_law = try module.addProposition(.{ .implies_prop = .{ .lhs = sub_premise, .rhs = sub_conclusion } });
    try addLaw(module, nat, "Nat.sub_ge_from_add", &.{ "x", "y", "z" }, sub_law);
}

fn addLaw(module: *core.CoreModule, nat: core.TypeId, name_text: []const u8, binder_names: []const []const u8, proposition: core.PropId) std.mem.Allocator.Error!void {
    const binders = try module.allocator().alloc(core.Param, binder_names.len);
    for (binder_names, 0..) |binder, index| binders[index] = .{ .name = try module.intern(binder), .ty = nat };
    const name = try module.intern(name_text);
    try module.addLaw(.{ .name = name, .binders = binders, .proposition = proposition, .role = .prelude });
    const proof = try module.addProof(.qed);
    try module.addProofDecl(.{ .name = name, .body = proof, .role = .prelude });
}

fn findFn(module: *const core.CoreModule, name: core.SymId) ?core.FnId {
    for (module.signatures.items, 0..) |sig, i| if (sig.name == name) return @enumFromInt(i);
    return null;
}
fn call(module: *core.CoreModule, fn_id: core.FnId, args: []const core.ExprId) std.mem.Allocator.Error!core.ExprId {
    return module.addExpression(.{ .call = .{ .function = fn_id, .args = try module.allocator().dupe(core.ExprId, args) } });
}

test "prelude provides algebraic types operators and nat laws" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    try std.testing.expectEqual(@as(usize, 9), module.type_decls.items.len);
    try std.testing.expect(module.signatures.items.len >= 20);
    try std.testing.expectEqual(@as(usize, 10), module.laws.items.len);
    try std.testing.expectEqual(module.laws.items.len, module.proof_decls.items.len);
    try std.testing.expectEqual(@as(usize, 2), module.type_decls.items[4].constructors.len);
    try std.testing.expectEqual(@as(usize, 2), module.type_decls.items[5].constructors.len);
    try std.testing.expectEqual(@as(usize, 2), module.type_decls.items[6].constructors.len);
    try std.testing.expectEqual(@as(usize, 2), module.type_decls.items[7].constructors.len);
    try std.testing.expectEqualStrings("Nat.zero", module.interner.get(module.type_decls.items[1].constructors[0].name));
    try std.testing.expectEqualStrings("Nat.succ", module.interner.get(module.type_decls.items[1].constructors[1].name));
    const list_tail = module.type_decls.items[5].constructors[1].fields[1].ty;
    const list_application = module.types.items[@intFromEnum(list_tail)];
    try std.testing.expectEqual(core.TypeKind.application, list_application.kind);
    try std.testing.expectEqual(@as(?u32, 5), list_application.decl);
    try std.testing.expectEqual(@as(usize, 1), list_application.type_args.len);

    for (module.laws.items) |law| {
        const name = module.interner.get(law.name);
        if (std.mem.eql(u8, name, "Nat.le_add_right") or std.mem.eql(u8, name, "Nat.sub_ge_from_add")) {
            try std.testing.expectEqual(@as(usize, 3), law.binders.len);
            try std.testing.expect(module.propositions.items[@intFromEnum(law.proposition)] == .implies_prop);
        }
    }

    var saw_accepted_predicate = false;
    var saw_rejected_predicate = false;
    for (module.signatures.items) |sig| {
        const name = module.interner.get(sig.name);
        if (std.mem.eql(u8, name, "StepResult.accepted?") or std.mem.eql(u8, name, "StepResult.rejected?")) {
            try std.testing.expectEqual(@as(usize, 1), sig.type_params.len);
            const arg_ty = module.types.items[@intFromEnum(sig.params[0].ty)];
            try std.testing.expectEqual(core.TypeKind.application, arg_ty.kind);
            try std.testing.expectEqual(@as(usize, 1), arg_ty.type_args.len);
            if (std.mem.eql(u8, name, "StepResult.accepted?")) saw_accepted_predicate = true;
            if (std.mem.eql(u8, name, "StepResult.rejected?")) saw_rejected_predicate = true;
        }
    }
    try std.testing.expect(saw_accepted_predicate and saw_rejected_predicate);
}
