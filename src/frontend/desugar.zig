const std = @import("std");
const ast_mod = @import("ast.zig");
const core = @import("../ir/core.zig");
const diag = @import("../ir/diagnostics.zig");
const invariant_lowering = @import("invariant.zig");

const ANode = ast_mod.Node;
const NodeId = ast_mod.NodeId;
const max_lower_depth = 256;

pub const Desugarer = struct {
    module: *core.CoreModule,
    diagnostics: *diag.DiagnosticBag,
    ast: *const ast_mod.Ast,
    role: core.Role,
    standalone: bool = false,
    types: std.StringHashMap(core.TypeId),
    decls_by_name: std.StringHashMap(u32),
    machines: std.ArrayListUnmanaged(Machine) = .empty,
    functions: std.ArrayListUnmanaged(Function) = .empty,

    const Machine = struct {
        name: []const u8,
        state: core.TypeId,
        action_name: []const u8,
        action_type: core.TypeId,
        world_owner: ?core.SymId = null,
        init_fn: ?core.FnId = null,
        step_fn: ?core.FnId = null,
        actions: std.ArrayListUnmanaged(Action) = .empty,
    };
    const Action = struct { name: []const u8, ctor: core.SymId, params: []const core.Param };
    const Function = struct { node: NodeId, name: []const u8, id: core.FnId, machine: ?[]const u8 = null };

    pub fn init(module: *core.CoreModule, diagnostics: *diag.DiagnosticBag, ast: *const ast_mod.Ast, role: core.Role) Desugarer {
        return .{ .module = module, .diagnostics = diagnostics, .ast = ast, .role = role, .types = std.StringHashMap(core.TypeId).init(module.allocator()), .decls_by_name = std.StringHashMap(u32).init(module.allocator()) };
    }

    pub fn lower(self: *Desugarer) anyerror!void {
        try self.registerTypes();
        try self.registerSignatures();
        try self.registerMachineMetadata();
        try self.registerMonitors();
        try self.lowerDefinitions();
        try self.lowerLawsAndProofs();
    }

    fn registerTypes(self: *Desugarer) anyerror!void {
        const kids = self.ast.childIds(self.ast.root);
        for (kids) |id| {
            const node = self.ast.get(id);
            switch (node.kind) {
                .type_decl => try self.reserveType(node, .sum),
                .record_decl => try self.reserveType(node, .record),
                .machine_decl => {
                    try self.reserveType(node, .record);
                    for (self.ast.childIds(id)) |child_id| {
                        var effect = self.ast.get(child_id);
                        if (effect.kind != .effect_decl) continue;
                        effect.name = try self.effectResultName(node.name, effect.name);
                        try self.reserveType(effect, .record);
                    }
                },
                else => {},
            }
        }
        for (kids) |id| {
            const node = self.ast.get(id);
            switch (node.kind) {
                .type_decl => try self.fillTypeDecl(node, id, .sum),
                .record_decl => try self.fillTypeDecl(node, id, .record),
                .machine_decl => try self.addMachineType(node, id),
                else => {},
            }
        }
    }

    fn reserveType(self: *Desugarer, node: ANode, kind: core.TypeKind) anyerror!void {
        const name = try self.module.intern(node.name);
        if (findTypeDecl(self.module, name)) |_| {
            try self.report(node.span, .trust, "type name shadows an existing declaration");
            return;
        }
        const decl_id = try self.module.addTypeDecl(.{ .name = name, .kind = kind, .role = self.role, .span = node.span });
        const type_id = try self.module.addTypeWithSpan(.{ .name = name, .kind = kind, .decl = decl_id }, node.span);
        try self.types.put(node.name, type_id);
        try self.decls_by_name.put(node.name, decl_id);
    }

    fn fillTypeDecl(self: *Desugarer, node: ANode, id: NodeId, kind: core.TypeKind) anyerror!void {
        const allocator = self.module.allocator();
        const decl_index = self.decls_by_name.get(node.name) orelse return;
        var params: std.ArrayListUnmanaged(core.TypeParam) = .empty;
        var local_params = std.StringHashMap(core.TypeId).init(allocator);
        for (self.ast.childIds(id)) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind != .type_name) break;
            const sym = try self.module.intern(child.name);
            const type_id = try self.module.addTypeWithSpan(.{ .name = sym, .kind = .parameter, .param_index = @intCast(params.items.len) }, child.span);
            try params.append(allocator, .{ .name = sym });
            try local_params.put(child.name, type_id);
        }
        var fields: std.ArrayListUnmanaged(core.Field) = .empty;
        var constructors: std.ArrayListUnmanaged(core.Constructor) = .empty;
        for (self.ast.childIds(id)) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .type_name) continue;
            if (kind == .record) {
                if (child.kind != .param) continue;
                const field_type = self.ast.child(child_id, 0) orelse continue;
                try fields.append(allocator, .{ .name = try self.module.intern(child.name), .ty = try self.resolveType(field_type, &local_params) });
            } else if (child.kind == .variant_decl) {
                var ctor_fields: std.ArrayListUnmanaged(core.Field) = .empty;
                for (self.ast.childIds(child_id)) |param_id| {
                    const param = self.ast.get(param_id);
                    try ctor_fields.append(allocator, .{ .name = try self.module.intern(param.name), .ty = try self.resolveType(self.ast.child(param_id, 0) orelse continue, &local_params) });
                }
                _ = try self.module.intern(child.name);
                const qualified = try std.fmt.allocPrint(allocator, "{s}.{s}", .{ node.name, child.name });
                try constructors.append(allocator, .{ .name = try self.module.intern(qualified), .fields = try ctor_fields.toOwnedSlice(allocator) });
            }
        }
        self.module.type_decls.items[decl_index].params = try params.toOwnedSlice(allocator);
        self.module.type_decls.items[decl_index].fields = try fields.toOwnedSlice(allocator);
        self.module.type_decls.items[decl_index].constructors = try constructors.toOwnedSlice(allocator);
    }

    fn addMachineType(self: *Desugarer, node: ANode, id: NodeId) anyerror!void {
        const allocator = self.module.allocator();
        var fields: std.ArrayListUnmanaged(core.Field) = .empty;
        var action_nodes: std.ArrayListUnmanaged(NodeId) = .empty;
        for (self.ast.childIds(id)) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .param and child.name.len != 0) {
                const type_id = if (self.ast.child(child_id, 0)) |ty| try self.resolveType(ty, null) else @as(core.TypeId, @fromBackingInt(@intCast(0)));
                try fields.append(allocator, .{ .name = try self.module.intern(child.name), .ty = type_id });
            } else if (child.kind == .effect_decl) {
                try self.fillEffectResult(node.name, child_id);
            } else if (child.kind == .action_decl and !std.mem.eql(u8, child.op, "init")) {
                try action_nodes.append(allocator, child_id);
            }
        }
        const state = self.types.get(node.name) orelse return;
        const state_decl = self.decls_by_name.get(node.name) orelse return;
        self.module.type_decls.items[state_decl].fields = try fields.toOwnedSlice(allocator);

        const action_name = try std.fmt.allocPrint(allocator, "{s}Action", .{node.name});
        const action_sym = try self.module.intern(action_name);
        var constructors: std.ArrayListUnmanaged(core.Constructor) = .empty;
        var actions: std.ArrayListUnmanaged(Action) = .empty;
        for (action_nodes.items) |action_id| {
            const action_node = self.ast.get(action_id);
            const ctor_full = try std.fmt.allocPrint(allocator, "{s}.{s}", .{ action_name, action_node.name });
            const ctor_sym = try self.module.intern(ctor_full);
            var ctor_fields: std.ArrayListUnmanaged(core.Field) = .empty;
            var action_params: std.ArrayListUnmanaged(core.Param) = .empty;
            for (self.ast.childIds(action_id)) |param_id| {
                const param = self.ast.get(param_id);
                const param_type = if (self.ast.child(param_id, 0)) |ty| try self.resolveType(ty, null) else @as(core.TypeId, @fromBackingInt(@intCast(0)));
                const param_sym = try self.module.intern(param.name);
                try ctor_fields.append(allocator, .{ .name = param_sym, .ty = param_type });
                try action_params.append(allocator, .{ .name = param_sym, .ty = param_type });
            }
            try constructors.append(allocator, .{ .name = ctor_sym, .fields = try ctor_fields.toOwnedSlice(allocator), .span = action_node.span });
            try actions.append(allocator, .{ .name = action_node.name, .ctor = ctor_sym, .params = try action_params.toOwnedSlice(allocator) });
        }
        const action_decl = try self.module.addTypeDecl(.{ .name = action_sym, .kind = .sum, .constructors = try constructors.toOwnedSlice(allocator), .role = self.role, .span = node.span });
        const action_type = try self.module.addTypeWithSpan(.{ .name = action_sym, .kind = .sum, .decl = action_decl }, node.span);
        try self.types.put(action_name, action_type);
        try self.machines.append(allocator, .{
            .name = node.name,
            .state = state,
            .action_name = action_name,
            .action_type = action_type,
            .world_owner = if (node.op.len != 0) try self.module.intern(node.op) else null,
            .actions = actions,
        });
    }

    fn effectResultName(self: *Desugarer, world_name: []const u8, effect_name: []const u8) ![]const u8 {
        return std.fmt.allocPrint(self.module.allocator(), "{s}_{s}_Effect", .{ world_name, effect_name });
    }

    fn fillEffectResult(self: *Desugarer, world_name: []const u8, id: NodeId) anyerror!void {
        const node = self.ast.get(id);
        const children = self.ast.childIds(id);
        const wrapper = try self.effectResultName(world_name, node.name);
        const declaration = self.decls_by_name.get(wrapper) orelse return;
        const world = self.types.get(world_name) orelse return;
        self.module.type_decls.items[declaration].fields = try self.module.allocator().dupe(core.Field, &.{
            .{ .name = try self.module.intern("world"), .ty = world },
            .{ .name = try self.module.intern("result"), .ty = try self.resolveType(children[children.len - 1], null) },
        });
    }

    fn registerEffect(self: *Desugarer, machine: Machine, id: NodeId) anyerror!void {
        const node = self.ast.get(id);
        const owner = machine.world_owner orelse return;
        const allocator = self.module.allocator();
        const children = self.ast.childIds(id);
        const parameters = try allocator.alloc(core.Param, children.len);
        parameters[0] = .{ .name = try self.module.intern("self"), .ty = machine.state };
        for (children[0 .. children.len - 1], parameters[1..]) |param_id, *param| {
            const declared = self.ast.get(param_id);
            const ty = if (self.ast.child(param_id, 0)) |type_node| try self.resolveType(type_node, null) else missing: {
                try self.report(declared.span, .type_error, "effect arguments require declared types");
                break :missing @as(core.TypeId, @fromBackingInt(@intCast(0)));
            };
            param.* = .{ .name = try self.module.intern(declared.name), .ty = ty };
        }
        const qualified = try std.fmt.allocPrint(allocator, "{s}.{s}", .{ machine.name, node.name });
        const wrapper = try self.effectResultName(machine.name, node.name);
        const result = self.types.get(wrapper) orelse return;
        const function = try self.addSignature(.{
            .name = try self.module.intern(qualified),
            .params = parameters,
            .result = result,
            .role = self.role,
            .span = node.span,
        });
        try self.module.effects.append(allocator, .{
            .owner = owner,
            .name = try self.module.intern(node.name),
            .function = function,
        });
    }

    fn registerSignatures(self: *Desugarer) anyerror!void {
        const kids = self.ast.childIds(self.ast.root);
        for (kids) |id| {
            const node = self.ast.get(id);
            switch (node.kind) {
                .sig_decl => _ = try self.addFunctionSignature(id, node.name, null),
                .def_decl => _ = try self.addFunctionSignature(id, node.name, null),
                .machine_decl => try self.registerMachineFunctions(id),
                .implement_decl => try self.registerImplementationFunctions(id),
                else => {},
            }
        }
    }

    fn registerMachineFunctions(self: *Desugarer, machine_id: NodeId) anyerror!void {
        const machine_node = self.ast.get(machine_id);
        const machine = (try self.findMachine(machine_node.name)) orelse return;
        for (self.ast.childIds(machine_id)) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .def_decl) {
                const full = try std.fmt.allocPrint(self.module.allocator(), "{s}.{s}", .{ machine.name, child.name });
                const fn_id = try self.addFunctionSignature(child_id, full, machine.name);
                try self.functions.append(self.module.allocator(), .{ .node = child_id, .name = full, .id = fn_id, .machine = machine.name });
            } else if (child.kind == .effect_decl) {
                try self.registerEffect(machine, child_id);
            } else if (child.kind == .action_decl and std.mem.eql(u8, child.op, "init")) {
                const full = try std.fmt.allocPrint(self.module.allocator(), "{s}.init", .{machine.name});
                const fn_id = try self.addHeaderSignature(child_id, full, machine.state, machine.name, true);
                self.findMachineMut(machine.name).?.init_fn = fn_id;
            }
        }
        const self_name = try self.module.intern("self");
        const act_name = try self.module.intern("act");
        const result = try self.stepResultType(machine.state);
        const full_step = try std.fmt.allocPrint(self.module.allocator(), "{s}.step", .{machine.name});
        const step_id = try self.addSignature(.{ .name = try self.module.intern(full_step), .params = try self.module.allocator().dupe(core.Param, &.{ .{ .name = self_name, .ty = machine.state }, .{ .name = act_name, .ty = machine.action_type } }), .result = result, .role = self.role });
        self.findMachineMut(machine.name).?.step_fn = step_id;
        for (machine.actions.items) |action| {
            const method_name = try std.fmt.allocPrint(self.module.allocator(), "{s}.{s}", .{ machine.name, action.name });
            const params = try self.module.allocator().alloc(core.Param, action.params.len + 1);
            params[0] = .{ .name = self_name, .ty = machine.state };
            @memcpy(params[1..], action.params);
            _ = try self.addSignature(.{ .name = try self.module.intern(method_name), .params = params, .result = result, .role = self.role });
        }
    }

    fn registerImplementationFunctions(self: *Desugarer, implement_id: NodeId) anyerror!void {
        const impl_node = self.ast.get(implement_id);
        const machine = (try self.findMachine(impl_node.name)) orelse {
            try self.report(impl_node.span, diag.DiagnosticKind.type_error, "implement refers to unknown machine");
            return;
        };
        for (self.ast.childIds(implement_id)) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .def_decl) {
                const full = try std.fmt.allocPrint(self.module.allocator(), "{s}.{s}", .{ machine.name, child.name });
                const fn_id = try self.addFunctionSignature(child_id, full, machine.name);
                try self.functions.append(self.module.allocator(), .{ .node = child_id, .name = full, .id = fn_id, .machine = machine.name });
            }
        }
    }

    fn addFunctionSignature(self: *Desugarer, node_id: NodeId, name: []const u8, machine_name: ?[]const u8) anyerror!core.FnId {
        const node = self.ast.get(node_id);
        const children = self.ast.childIds(node_id);
        var params: std.ArrayListUnmanaged(core.Param) = .empty;
        for (children) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .param) {
                const ty = if (self.ast.child(child_id, 0)) |ty_node| try self.resolveType(ty_node, null) else if (machine_name) |machine_name_value| if (std.mem.eql(u8, child.name, "self")) (try self.findMachine(machine_name_value)).?.state else @as(core.TypeId, @fromBackingInt(@intCast(0))) else @as(core.TypeId, @fromBackingInt(@intCast(0)));
                try params.append(self.module.allocator(), .{ .name = try self.module.intern(child.name), .ty = ty });
            }
        }
        var result_type: core.TypeId = @fromBackingInt(@intCast(0));
        for (children) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .type_name or child.kind == .type_apply) {
                result_type = try self.resolveType(child_id, null);
                break;
            }
        }
        return self.addSignature(.{ .name = try self.module.intern(name), .params = try params.toOwnedSlice(self.module.allocator()), .result = result_type, .role = self.role, .span = node.span });
    }

    fn addHeaderSignature(self: *Desugarer, node_id: NodeId, name: []const u8, state: core.TypeId, machine_name: []const u8, is_init: bool) anyerror!core.FnId {
        _ = state;
        _ = is_init;
        const node = self.ast.get(node_id);
        var params: std.ArrayListUnmanaged(core.Param) = .empty;
        for (self.ast.childIds(node_id)) |param_id| {
            const param = self.ast.get(param_id);
            const ty = if (self.ast.child(param_id, 0)) |ty_node| try self.resolveType(ty_node, null) else @as(core.TypeId, @fromBackingInt(@intCast(0)));
            try params.append(self.module.allocator(), .{ .name = try self.module.intern(param.name), .ty = ty });
        }
        const m = (try self.findMachine(machine_name)).?;
        const result = try self.stepResultType(m.state);
        return self.addSignature(.{ .name = try self.module.intern(name), .params = try params.toOwnedSlice(self.module.allocator()), .result = result, .role = self.role, .span = node.span });
    }

    fn addSignature(self: *Desugarer, sig: core.FnSig) anyerror!core.FnId {
        for (self.module.signatures.items, 0..) |existing, i| {
            if (existing.name != sig.name) continue;
            var matches = existing.params.len == sig.params.len and sameType(self.module, existing.result, sig.result);
            if (matches) for (existing.params, sig.params) |left, right| {
                if (!sameType(self.module, left.ty, right.ty)) {
                    matches = false;
                    break;
                }
            };
            if (!matches) try self.report(sig.span orelse @import("../ir/span.zig").Span.empty(@fromBackingInt(@intCast(0)), 0), .trust, try std.fmt.allocPrint(self.module.allocator(), "function signature conflicts with existing declaration '{s}'", .{self.module.interner.get(sig.name)}));
            return @fromBackingInt(@intCast(i));
        }
        const id = try self.module.addSignature(sig);
        return id;
    }

    fn registerMachineMetadata(self: *Desugarer) anyerror!void {
        for (self.machines.items) |machine| {
            const init_fn = machine.init_fn orelse findFn(self.module, try self.module.intern(try std.fmt.allocPrint(self.module.allocator(), "{s}.init", .{machine.name}))) orelse continue;
            const step_fn = machine.step_fn orelse findFn(self.module, try self.module.intern(try std.fmt.allocPrint(self.module.allocator(), "{s}.step", .{machine.name}))) orelse continue;
            try self.module.machines.append(self.module.allocator(), .{ .name = try self.module.intern(machine.name), .state_type = machine.state, .action_type = machine.action_type, .init_fn = init_fn, .step_fn = step_fn, .world_owner = machine.world_owner });
        }
    }

    fn findEffect(self: *Desugarer, owner: core.SymId, name: []const u8) ?core.Effect {
        const symbol = self.module.interner.find(name) orelse return null;
        for (self.module.effects.items) |effect| {
            if (effect.owner == owner and effect.name == symbol) return effect;
        }
        return null;
    }

    fn registerMonitors(self: *Desugarer) anyerror!void {
        const allocator = self.module.allocator();
        for (self.ast.childIds(self.ast.root)) |id| {
            const decl = self.ast.get(id);
            if (decl.kind != .machine_decl or decl.op.len != 0) continue;
            const machine = (try self.findMachine(decl.name)) orelse continue;
            const step = machine.step_fn orelse continue;
            const owner = try self.module.intern(decl.name);
            for (self.ast.childIds(id)) |child_id| {
                const node = self.ast.get(child_id);
                if (node.kind != .monitor_decl) continue;
                const action = (try self.findAction(decl.name, node.name)) orelse {
                    try self.report(node.span, .type_error, "monitor refers to an unknown service action");
                    continue;
                };
                for (self.module.monitors.items) |monitor| {
                    if (monitor.step == step and monitor.action == action.ctor) {
                        try self.report(node.span, .type_error, "duplicate monitor for service action");
                        break;
                    }
                } else {
                    var required: std.ArrayList(core.SymId) = .empty;
                    for (self.ast.childIds(child_id)) |effect_id| {
                        const ref = self.ast.get(effect_id);
                        const effect = self.findEffect(owner, ref.name) orelse {
                            try self.report(ref.span, .type_error, "monitor requires an undeclared effect");
                            continue;
                        };
                        if (std.mem.indexOfScalar(core.SymId, required.items, effect.name) != null) {
                            try self.report(ref.span, .type_error, "duplicate required effect");
                            continue;
                        }
                        try required.append(allocator, effect.name);
                    }
                    try self.module.monitors.append(allocator, .{
                        .step = step,
                        .action = action.ctor,
                        .required = try required.toOwnedSlice(allocator),
                        .span = node.span,
                    });
                }
            }
        }
    }

    fn lowerDefinitions(self: *Desugarer) anyerror!void {
        const top = self.ast.childIds(self.ast.root);
        for (top) |id| {
            const node = self.ast.get(id);
            if (node.kind == .def_decl) try self.lowerDef(id, node.name, null);
            if (node.kind == .machine_decl) {
                for (self.ast.childIds(id)) |member_id| {
                    const member = self.ast.get(member_id);
                    if (member.kind == .def_decl) {
                        const full = try std.fmt.allocPrint(self.module.allocator(), "{s}.{s}", .{ node.name, member.name });
                        try self.lowerDef(member_id, full, node.name);
                    }
                }
                const machine = (try self.findMachine(node.name)) orelse continue;
                for (machine.actions.items) |action| try self.lowerActionConvenience(machine, action);
            }
            if (node.kind == .implement_decl) try self.lowerImplementation(id);
        }
    }

    fn lowerDef(self: *Desugarer, node_id: NodeId, name: []const u8, machine_name: ?[]const u8) anyerror!void {
        const fn_id = findFn(self.module, try self.module.intern(name)) orelse return;
        const node = self.ast.get(node_id);
        const body_id = self.functionBody(node_id) orelse return;
        var context = ExprContext.init(self, machine_name);
        const sig = self.module.signatures.items[@backingInt(fn_id)];
        try context.bindParams(sig.params);
        const body = try context.lowerBlock(body_id, false, sig.result);
        try self.module.addDefinition(.{ .sig = fn_id, .body = body, .role = self.role, .span = node.span });
    }

    fn lowerActionConvenience(self: *Desugarer, machine: Machine, action: Action) anyerror!void {
        const method_name = try std.fmt.allocPrint(self.module.allocator(), "{s}.{s}", .{ machine.name, action.name });
        const fn_id = findFn(self.module, try self.module.intern(method_name)) orelse return;
        const self_name = try self.module.intern("self");
        const self_expr = try self.module.addExpression(.{ .variable = self_name });
        var ctor_args: std.ArrayListUnmanaged(core.ExprId) = .empty;
        for (action.params) |param| try ctor_args.append(self.module.allocator(), try self.module.addExpression(.{ .variable = param.name }));
        const ctor = try self.module.addExpression(.{ .constructor = .{ .name = action.ctor, .args = try ctor_args.toOwnedSlice(self.module.allocator()) } });
        const step = machine.step_fn orelse return;
        const body = try self.module.addExpression(.{ .call = .{ .function = step, .args = try self.module.allocator().dupe(core.ExprId, &.{ self_expr, ctor }) } });
        try self.module.addDefinition(.{ .sig = fn_id, .body = body, .role = self.role });
    }

    fn lowerImplementation(self: *Desugarer, implement_id: NodeId) anyerror!void {
        const implement = self.ast.get(implement_id);
        const machine = (try self.findMachine(implement.name)) orelse return;
        for (self.ast.childIds(implement_id)) |member_id| {
            const member = self.ast.get(member_id);
            if (member.kind == .def_decl) {
                const full = try std.fmt.allocPrint(self.module.allocator(), "{s}.{s}", .{ machine.name, member.name });
                try self.lowerDef(member_id, full, machine.name);
            }
        }
        const step_fn = machine.step_fn orelse return;
        var arms: std.ArrayListUnmanaged(core.MatchArm) = .empty;
        for (self.ast.childIds(implement_id)) |member_id| {
            const member = self.ast.get(member_id);
            if (member.kind != .on_decl) continue;
            const action = (try self.findAction(machine.name, member.name)) orelse {
                try self.report(member.span, diag.DiagnosticKind.type_error, "handler refers to unknown action");
                continue;
            };
            var branch_context = ExprContext.init(self, machine.name);
            branch_context.allow_choice = self.role == .proof and machine.world_owner == null;
            for (self.module.monitors.items) |monitor| {
                if (monitor.step == step_fn and monitor.action == action.ctor) {
                    branch_context.monitored_owner = try self.module.intern(machine.name);
                    break;
                }
            }
            try branch_context.bindings.append(self.module.allocator(), .{ .name = try self.module.intern("self"), .ty = machine.state });
            const params = self.ast.childIds(member_id);
            const handler_body = params[params.len - 1];
            const handler_params = params[0 .. params.len - 1];
            var binders: std.ArrayListUnmanaged(core.Pattern) = .empty;
            for (handler_params, action.params) |param_id, expected| {
                const name = try self.module.intern(self.ast.get(param_id).name);
                try branch_context.bindings.append(self.module.allocator(), .{ .name = name, .ty = expected.ty });
                try binders.append(self.module.allocator(), .{ .bind = name });
            }
            const action_pattern = core.Pattern{ .constructor = .{ .name = action.ctor, .fields = try binders.toOwnedSlice(self.module.allocator()) } };
            const expr = try branch_context.lowerBlock(handler_body, true, machine.state);
            try arms.append(self.module.allocator(), .{ .pattern = action_pattern, .value = expr, .span = member.span });
        }
        if (machine.world_owner != null and machine.actions.items.len == 0) {
            // A world with fields or effects alone has no environment action
            // values. Retain the verified world step signature without lowering
            // an empty dispatcher.
            const state = try self.module.addExpression(.{ .variable = try self.module.intern("self") });
            const body = try self.module.addExpression(.{ .constructor = .{
                .name = try self.module.intern("StepResult.accepted"),
                .args = try self.module.allocator().dupe(core.ExprId, &.{state}),
            } });
            try self.module.addDefinition(.{ .sig = step_fn, .body = body, .role = self.role, .span = implement.span });
            return;
        }
        const act_sym = try self.module.intern("act");
        const act_expr = try self.module.addExpression(.{ .variable = act_sym });
        const body = try self.module.addExpression(.{ .match_expr = .{ .value = act_expr, .arms = try arms.toOwnedSlice(self.module.allocator()) } });
        try self.module.addDefinition(.{ .sig = step_fn, .body = body, .role = self.role, .span = implement.span });
    }

    fn lowerLawsAndProofs(self: *Desugarer) anyerror!void {
        const top = self.ast.childIds(self.ast.root);
        for (top) |id| {
            const node = self.ast.get(id);
            if (node.kind == .law_decl) try self.lowerLaw(id, null);
            if (node.kind == .proof_decl) try self.lowerProof(id);
            if (node.kind == .machine_decl) {
                const machine = (try self.findMachine(node.name)) orelse continue;
                for (self.ast.childIds(id)) |member_id| {
                    const member = self.ast.get(member_id);
                    if (member.kind == .invariant_decl) try self.lowerInvariant(member_id, machine.name);
                    if (member.kind == .law_decl) try self.lowerLaw(member_id, machine.name);
                }
            }
        }
    }

    fn lowerLaw(self: *Desugarer, law_id: NodeId, machine_name: ?[]const u8) anyerror!void {
        const node = self.ast.get(law_id);
        var context = ExprContext.init(self, machine_name);
        const kids = self.ast.childIds(law_id);
        var binders: std.ArrayListUnmanaged(core.Param) = .empty;
        var body_id: ?NodeId = null;
        for (kids) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .param) {
                const ty = if (self.ast.child(child_id, 0)) |type_node| try self.resolveType(type_node, null) else @as(core.TypeId, @fromBackingInt(@intCast(0)));
                const param = core.Param{ .name = try self.module.intern(child.name), .ty = ty };
                try binders.append(self.module.allocator(), param);
                try context.bindings.append(self.module.allocator(), param);
            } else if (child.kind == .block) body_id = child_id;
        }
        const prop = if (body_id) |body| try context.lowerPropBlock(body) else try self.module.addProposition(.{ .term_bool = try self.module.addExpression(.{ .boolean = true }) });
        try self.module.addLaw(.{ .name = try self.symbolName(node.name), .binders = try binders.toOwnedSlice(self.module.allocator()), .proposition = prop, .machine = if (machine_name) |name| try self.module.intern(name) else null, .role = self.role, .span = node.span });
    }

    fn lowerInvariant(self: *Desugarer, id: NodeId, machine_name: []const u8) anyerror!void {
        const invariant = self.ast.get(id);
        try self.lowerLaw(id, machine_name);
        const machine_name_id = try self.module.intern(machine_name);
        var metadata: ?core.MachineMetadata = null;
        for (self.module.machines.items) |machine| if (machine.name == machine_name_id) {
            metadata = machine;
            break;
        };
        const machine = metadata orelse {
            try self.report(invariant.span, .type_error, "invariant refers to a machine without transition metadata");
            return;
        };
        const law_index = self.module.laws.items.len - 1;
        self.module.laws.items[law_index].invariant = invariant_lowering.lower(self.module, self.module.laws.items[law_index], machine) catch |err| {
            if (err == error.InvalidInvariant) {
                try self.report(invariant.span, .type_error, "invariant law must bind exactly one state value");
                return;
            }
            return err;
        };
    }

    fn lowerProof(self: *Desugarer, id: NodeId) anyerror!void {
        const proof_node = self.ast.get(id);
        if (self.role != .proof and !self.standalone) {
            try self.report(proof_node.span, .trust, "proof declarations belong in PROOF");
            return;
        }
        const name = try self.symbolName(proof_node.name);
        var body: ?core.ProofId = null;
        var init_body: ?core.ProofId = null;
        var step_body: ?core.ProofId = null;
        var init_binders: []const core.SymId = &.{};
        var step_binders: []const core.SymId = &.{};
        const children = self.ast.childIds(id);
        var regular_statements: std.ArrayListUnmanaged(NodeId) = .empty;
        var binders: std.ArrayListUnmanaged(core.Param) = .empty;
        const law_symbol = try self.symbolName(proof_node.name);
        const law = findLaw(self.module, law_symbol);
        var binder_index: usize = 0;
        for (children) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .param) {
                const symbol = try self.module.intern(child.name);
                const explicit_type = self.ast.child(child_id, 0);
                const matching_law_binder = if (law) |law_decl| findBinder(law_decl.binders, symbol) orelse if (binder_index < law_decl.binders.len) binder_index else null else null;
                const ty = if (explicit_type) |type_node|
                    try self.resolveType(type_node, null)
                else if (law) |law_decl|
                    if (matching_law_binder) |index| law_decl.binders[index].ty else @as(core.TypeId, @fromBackingInt(@intCast(0)))
                else
                    @as(core.TypeId, @fromBackingInt(@intCast(0)));
                try binders.append(self.module.allocator(), .{ .name = symbol, .ty = ty });
                binder_index += 1;
            } else if (child.kind == .proof_phase) {
                const phase = try self.lowerProofPhase(child_id);
                if (std.mem.eql(u8, child.name, "init")) {
                    init_body = phase;
                    init_binders = try self.proofPhaseBinders(child_id);
                } else if (std.mem.eql(u8, child.name, "step")) {
                    step_body = phase;
                    step_binders = try self.proofPhaseBinders(child_id);
                }
            } else if (child.kind == .block) {
                for (self.ast.childIds(child_id)) |statement_id| {
                    const statement = self.ast.get(statement_id);
                    const nested_phase = if (statement.kind == .proof_phase)
                        statement_id
                    else if (statement.kind == .expr_stmt and self.ast.child(statement_id, 0) != null and self.ast.get(self.ast.child(statement_id, 0).?).kind == .proof_phase)
                        self.ast.child(statement_id, 0).?
                    else
                        null;
                    if (nested_phase) |phase_id| {
                        const phase_node = self.ast.get(phase_id);
                        const phase = try self.lowerProofPhase(phase_id);
                        if (std.mem.eql(u8, phase_node.name, "init")) {
                            init_body = phase;
                            init_binders = try self.proofPhaseBinders(phase_id);
                        } else if (std.mem.eql(u8, phase_node.name, "step")) {
                            step_body = phase;
                            step_binders = try self.proofPhaseBinders(phase_id);
                        }
                    } else {
                        try regular_statements.append(self.module.allocator(), statement_id);
                    }
                }
            }
        }
        if (regular_statements.items.len != 0) body = try self.lowerProofSequence(regular_statements.items);
        if (findProofDecl(self.module, name)) |_| {
            try self.report(proof_node.span, .trust, "duplicate proof declaration");
            return;
        }
        try self.module.addProofDecl(.{ .name = name, .binders = try binders.toOwnedSlice(self.module.allocator()), .body = body, .init_body = init_body, .step_body = step_body, .init_binders = init_binders, .step_binders = step_binders, .role = .proof, .span = proof_node.span });
    }

    fn lowerProofPhase(self: *Desugarer, id: NodeId) anyerror!core.ProofId {
        const children = self.ast.childIds(id);
        if (children.len == 0) return self.module.addProof(.{ .sequence = &.{} });
        const block = children[children.len - 1];
        return self.lowerProofSequence(self.ast.childIds(block));
    }

    fn proofPhaseBinders(self: *Desugarer, id: NodeId) anyerror![]const core.SymId {
        var binders: std.ArrayListUnmanaged(core.SymId) = .empty;
        for (self.ast.childIds(id)) |child_id| {
            const child = self.ast.get(child_id);
            if (child.kind == .block) break;
            if (child.kind == .param) try binders.append(self.module.allocator(), try self.module.intern(child.name));
        }
        return binders.toOwnedSlice(self.module.allocator());
    }

    fn lowerProofSequence(self: *Desugarer, statements: []const NodeId) anyerror!core.ProofId {
        if (statements.len == 0) return self.module.addProof(.{ .sequence = &.{} });
        const first_id = statements[0];
        const node_id = if (self.ast.get(first_id).kind == .expr_stmt) self.ast.child(first_id, 0).? else first_id;
        const node = self.ast.get(node_id);
        if (node.kind == .have) {
            const proposition = try self.lowerProofProp(self.ast.child(node_id, 0).?);
            const proof = try self.lowerProofNode(self.ast.child(node_id, 1).?);
            const next = try self.lowerProofSequence(statements[1..]);
            return self.module.addProofWithSpan(.{ .have = .{ .name = try self.module.intern(node.name), .proposition = proposition, .proof = proof, .next = next } }, node.span);
        }
        var items: std.ArrayListUnmanaged(core.ProofId) = .empty;
        try items.append(self.module.allocator(), try self.lowerProofNode(first_id));
        if (statements.len > 1) try items.append(self.module.allocator(), try self.lowerProofSequence(statements[1..]));
        return self.module.addProof(.{ .sequence = try items.toOwnedSlice(self.module.allocator()) });
    }

    fn lowerProofProp(self: *Desugarer, id: NodeId) anyerror!core.PropId {
        var context = ExprContext.init(self, null);
        return context.lowerProp(id);
    }

    fn lowerProofNode(self: *Desugarer, id: NodeId) anyerror!core.ProofId {
        const node = self.ast.get(id);
        if (node.kind == .expr_stmt) return self.lowerProofNode(self.ast.child(id, 0).?);
        return switch (node.kind) {
            .qed => self.module.addProofWithSpan(.qed, node.span),
            .refl => self.module.addProofWithSpan(.refl, node.span),
            .rewrite => blk: {
                var context = ExprContext.init(self, null);
                var args: std.ArrayListUnmanaged(core.ExprId) = .empty;
                for (self.ast.childIds(id)) |child_id| try args.append(self.module.allocator(), try context.lowerExpr(child_id, null));
                break :blk self.module.addProofWithSpan(.{ .rewrite = .{ .law = try self.symbolName(node.name), .args = try args.toOwnedSlice(self.module.allocator()) } }, node.span);
            },
            .have => blk: {
                const proposition = try self.lowerProofProp(self.ast.child(id, 0).?);
                const proof = try self.lowerProofNode(self.ast.child(id, 1).?);
                const next = try self.module.addProof(.{ .sequence = &.{} });
                break :blk self.module.addProofWithSpan(.{ .have = .{ .name = try self.module.intern(node.name), .proposition = proposition, .proof = proof, .next = next } }, node.span);
            },
            .induct => blk: {
                var context = ExprContext.init(self, null);
                const value = try self.module.addExpressionWithSpan(.{ .variable = try self.module.intern(node.name) }, node.span);
                var branches: std.ArrayListUnmanaged(core.ProofBranch) = .empty;
                for (self.ast.childIds(id)) |arm_id| try branches.append(self.module.allocator(), try context.lowerProofBranch(arm_id));
                break :blk self.module.addProofWithSpan(.{ .induct = .{ .value = value, .branches = try branches.toOwnedSlice(self.module.allocator()) } }, node.span);
            },
            .case_expr => blk: {
                var context = ExprContext.init(self, null);
                const subject = try context.lowerExpr(self.ast.child(id, 0).?, null);
                var branches: std.ArrayListUnmanaged(core.ProofBranch) = .empty;
                for (self.ast.childIds(id)[1..]) |arm_id| try branches.append(self.module.allocator(), try context.lowerProofBranch(arm_id));
                break :blk self.module.addProofWithSpan(.{ .cases = .{ .value = subject, .branches = try branches.toOwnedSlice(self.module.allocator()) } }, node.span);
            },
            else => self.module.addProofWithSpan(.qed, node.span),
        };
    }

    fn resolveRange(self: *Desugarer, id: NodeId) anyerror!core.TypeId {
        const node = self.ast.get(id);
        const natural = std.mem.eql(u8, node.name, "Nat");
        const fallback: core.TypeId = @fromBackingInt(if (natural) @as(u32, 1) else 2);
        const lower_bound = (try self.rangeEndpoint(self.ast.child(id, 0).?, natural)) orelse return fallback;
        const upper_bound = (try self.rangeEndpoint(self.ast.child(id, 1).?, natural)) orelse return fallback;
        if (lower_bound > upper_bound) {
            try self.report(node.span, .type_error, "integer range lower bound exceeds its upper bound");
            return fallback;
        }
        return self.module.addTypeWithSpan(.{
            .name = self.module.types.items[@backingInt(fallback)].name,
            .kind = .builtin,
            .builtin = if (natural) .nat else .int,
            .bounds = .{ .lower = lower_bound, .upper = upper_bound },
        }, node.span);
    }

    fn rangeEndpoint(self: *Desugarer, id: NodeId, natural: bool) anyerror!?i128 {
        const node = self.ast.get(id);
        const magnitude = std.fmt.parseInt(i128, node.name, 10) catch {
            try self.report(node.span, .type_error, "integer bound is outside the supported endpoint domain");
            return null;
        };
        const value = if (node.op.len == 0) magnitude else -magnitude;
        const valid = if (natural)
            std.math.cast(u64, value) != null
        else
            std.math.cast(i64, value) != null;
        if (!valid) {
            try self.report(node.span, .type_error, if (natural)
                "Nat range endpoint must be between zero and the maximum u64"
            else
                "Int range endpoint must fit in i64");
            return null;
        }
        return value;
    }

    fn resolveType(self: *Desugarer, id: NodeId, params: ?*std.StringHashMap(core.TypeId)) anyerror!core.TypeId {
        const node = self.ast.get(id);
        if (node.kind == .type_range) return self.resolveRange(id);
        if (node.kind == .type_apply) {
            const symbol = try self.module.intern(node.name);
            const decl = findTypeDecl(self.module, symbol) orelse {
                try self.report(node.span, .type_error, "unknown generic type");
                return @as(core.TypeId, @fromBackingInt(@intCast(0)));
            };
            const args = try self.module.allocator().alloc(core.TypeId, self.ast.childIds(id).len);
            for (self.ast.childIds(id), args) |child_id, *arg| arg.* = try self.resolveType(child_id, params);
            return self.module.addTypeWithSpan(.{ .name = symbol, .kind = .application, .decl = decl, .type_args = args }, node.span);
        }
        if (params) |locals| if (locals.get(node.name)) |ty| return ty;
        if (self.types.get(node.name)) |ty| return ty;
        for (self.module.types.items, 0..) |ty, index| {
            if (std.mem.eql(u8, self.module.interner.get(ty.name), node.name) and ty.kind != .application) return @fromBackingInt(@intCast(index));
        }
        try self.report(node.span, .type_error, "unknown type");
        return @as(core.TypeId, @fromBackingInt(@intCast(0)));
    }

    fn resolveTypeName(self: *Desugarer, name: []const u8) ?core.TypeId {
        if (self.types.get(name)) |ty| return ty;
        for (self.module.types.items, 0..) |ty, index| {
            if (std.mem.eql(u8, self.module.interner.get(ty.name), name) and ty.kind != .application) return @fromBackingInt(@intCast(index));
        }
        return null;
    }

    fn stepResultType(self: *Desugarer, state: core.TypeId) anyerror!core.TypeId {
        const name = try self.module.intern("StepResult");
        const decl = findTypeDecl(self.module, name) orelse return @as(core.TypeId, @fromBackingInt(@intCast(0)));
        return self.module.addType(.{ .name = name, .kind = .application, .decl = decl, .type_args = try self.module.allocator().dupe(core.TypeId, &.{state}) });
    }

    fn functionBody(self: *Desugarer, id: NodeId) ?NodeId {
        const kids = self.ast.childIds(id);
        if (kids.len == 0) return null;
        const last = kids[kids.len - 1];
        return if (self.ast.get(last).kind == .block) last else null;
    }

    fn findMachine(self: *Desugarer, name: []const u8) anyerror!?Machine {
        for (self.machines.items) |machine| if (std.mem.eql(u8, machine.name, name)) return machine;
        const machine_id = try self.module.intern(name);
        for (self.module.machines.items) |metadata| {
            if (metadata.name != machine_id) continue;
            const action_name = typeText(self.module, metadata.action_type);
            const action_decl_id = self.module.types.items[@backingInt(metadata.action_type)].decl orelse continue;
            const action_decl = self.module.type_decls.items[action_decl_id];
            var actions: std.ArrayListUnmanaged(Action) = .empty;
            for (action_decl.constructors) |ctor| {
                const full = self.module.interner.get(ctor.name);
                const action_view = if (std.mem.lastIndexOfScalar(u8, full, '.')) |dot| full[dot + 1 ..] else full;
                const action = try self.module.allocator().dupe(u8, action_view);
                const params = try self.module.allocator().alloc(core.Param, ctor.fields.len);
                for (ctor.fields, params) |field, *param| param.* = .{ .name = field.name, .ty = field.ty };
                try actions.append(self.module.allocator(), .{ .name = action, .ctor = ctor.name, .params = params });
            }
            return .{ .name = try self.module.allocator().dupe(u8, self.module.interner.get(metadata.name)), .state = metadata.state_type, .action_name = try self.module.allocator().dupe(u8, action_name), .action_type = metadata.action_type, .init_fn = metadata.init_fn, .step_fn = metadata.step_fn, .world_owner = metadata.world_owner, .actions = actions };
        }
        return null;
    }

    fn findMachineMut(self: *Desugarer, name: []const u8) ?*Machine {
        for (self.machines.items) |*machine| if (std.mem.eql(u8, machine.name, name)) return machine;
        return null;
    }

    fn findAction(self: *Desugarer, machine_name: []const u8, action_name: []const u8) anyerror!?Action {
        const machine = (try self.findMachine(machine_name)) orelse return null;
        for (machine.actions.items) |action| if (std.mem.eql(u8, action.name, action_name)) return action;
        return null;
    }

    fn symbolName(self: *Desugarer, name: []const u8) anyerror!core.SymId {
        const short = if (std.mem.startsWith(u8, name, ":")) name[1..] else name;
        return self.module.intern(short);
    }

    fn report(self: *Desugarer, span: @import("../ir/span.zig").Span, kind: diag.DiagnosticKind, message: []const u8) anyerror!void {
        try self.diagnostics.append(.{ .kind = kind, .span = span, .message = message });
    }

    fn lowerBooleanExpr(self: *Desugarer, node: ANode) anyerror!core.ExprId {
        return self.module.addExpressionWithSpan(.{ .boolean = std.mem.eql(u8, node.name, "true") }, node.span);
    }
};

const ExprContext = struct {
    allow_choice: bool = false,
    monitored_owner: ?core.SymId = null,
    lowerer: *Desugarer,
    machine_name: ?[]const u8,
    bindings: std.ArrayListUnmanaged(core.Param) = .empty,
    depth: usize = 0,

    fn init(lowerer: *Desugarer, machine_name: ?[]const u8) ExprContext {
        return .{ .lowerer = lowerer, .machine_name = machine_name };
    }

    fn bindParams(self: *ExprContext, params: []const core.Param) anyerror!void {
        try self.bindings.appendSlice(self.lowerer.module.allocator(), params);
    }

    fn lowerExpr(self: *ExprContext, id: NodeId, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const module = l.module;
        const allocator = module.allocator();
        if (self.depth >= max_lower_depth) {
            try l.report(node.span, .syntax, "expression nesting exceeds lowering limit");
            return module.addExpressionWithSpan(.{ .boolean = false }, node.span);
        }
        self.depth += 1;
        defer self.depth -= 1;
        switch (node.kind) {
            .identifier => return module.addExpressionWithSpan(.{ .variable = try module.intern(node.name) }, node.span),
            .integer => return self.lowerInteger(node, expected != null and typeName(module, expected.?, "Int"), false),
            .boolean => return module.addExpressionWithSpan(.{ .boolean = std.mem.eql(u8, node.name, "true") }, node.span),
            .symbol => return module.addExpressionWithSpan(.{ .symbol = try l.symbolName(node.name) }, node.span),
            .unary => {
                const operand = l.ast.child(id, 0).?;
                if (std.mem.eql(u8, node.op, "-")) {
                    if (l.ast.get(operand).kind == .integer) return self.lowerInteger(l.ast.get(operand), true, true);
                    const value = try self.lowerExpr(operand, @fromBackingInt(@intCast(2)));
                    const zero = try module.addExpression(.{ .int = 0 });
                    const fn_id = findFn(module, try module.intern("Int.-")) orelse return error.MissingDefinition;
                    return module.addExpressionWithSpan(.{ .call = .{ .function = fn_id, .args = try allocator.dupe(core.ExprId, &.{ zero, value }) } }, node.span);
                }
                const value = try self.lowerExpr(operand, @fromBackingInt(@intCast(0)));
                const fn_id = findFn(module, try module.intern("Bool.not")) orelse return error.MissingDefinition;
                return module.addExpressionWithSpan(.{ .call = .{ .function = fn_id, .args = try allocator.dupe(core.ExprId, &.{value}) } }, node.span);
            },
            .binary => return self.lowerBinaryExpr(id, expected),
            .field_get => {
                const receiver = l.ast.child(id, 0).?;
                const receiver_node = l.ast.get(receiver);
                if (receiver_node.kind == .identifier) {
                    if (try self.namedConstructor(receiver_node.name, node.name)) |ctor| {
                        return module.addExpressionWithSpan(.{ .constructor = .{ .name = ctor, .args = &.{} } }, node.span);
                    }
                }
                const base = try self.lowerExpr(receiver, null);
                return module.addExpressionWithSpan(.{ .field_get = .{ .base = base, .field = try module.intern(node.name) } }, node.span);
            },
            .call => return self.lowerCall(id, expected),
            .method_call => return self.lowerMethodCall(id, expected),
            .record_new => return self.lowerRecordNew(id, expected),
            .record_with => return self.lowerRecordWith(id),
            .if_expr => return self.lowerIf(id, expected, false),
            .case_expr => return self.lowerCase(id, expected, false),
            .choose_expr => return self.invalidChoice(node.span),
            else => {
                try l.report(node.span, .syntax, "expression form is not supported in this context");
                return module.addExpressionWithSpan(.{ .boolean = false }, node.span);
            },
        }
    }

    fn lowerInteger(self: *ExprContext, node: ANode, signed: bool, negative: bool) anyerror!core.ExprId {
        const l = self.lowerer;
        const module = l.module;
        const digits = try module.allocator().alloc(u8, node.name.len + @intFromBool(negative));
        var len: usize = @intFromBool(negative);
        if (negative) digits[0] = '-';
        for (node.name) |character| {
            if (character == '_') continue;
            digits[len] = character;
            len += 1;
        }
        const literal: core.Expr = if (signed)
            .{ .int = std.fmt.parseInt(i64, digits[0..len], 10) catch invalid: {
                try l.report(node.span, .type_error, "integer literal exceeds Int range");
                break :invalid 0;
            } }
        else
            .{ .nat = std.fmt.parseInt(u64, digits[0..len], 10) catch invalid: {
                try l.report(node.span, .type_error, "integer literal exceeds Nat range");
                break :invalid 0;
            } };
        return module.addExpressionWithSpan(literal, node.span);
    }

    fn isInt(self: *ExprContext, optional: ?core.TypeId) bool {
        const ty = optional orelse return false;
        return typeName(self.lowerer.module, ty, "Int");
    }

    fn lowerBinaryExpr(self: *ExprContext, id: NodeId, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const left_id = l.ast.child(id, 0).?;
        const right_id = l.ast.child(id, 1).?;
        if (isLogic(node.op) or std.mem.eql(u8, node.op, "==") or std.mem.eql(u8, node.op, "!=") or std.mem.eql(u8, node.op, "implies")) {
            return l.module.addExpressionWithSpan(.{ .if_expr = .{
                .condition = try self.lowerProp(id),
                .then_expr = try l.module.addExpressionWithSpan(.{ .boolean = true }, node.span),
                .else_expr = try l.module.addExpressionWithSpan(.{ .boolean = false }, node.span),
            } }, node.span);
        }
        const left_type = try self.inferType(left_id);
        const right_type = try self.inferType(right_id);
        const int_id: core.TypeId = @fromBackingInt(@intCast(2));
        const lhs_ty: core.TypeId = if (self.isInt(left_type) or self.isInt(right_type) or self.isInt(expected))
            int_id
        else
            left_type orelse right_type orelse @fromBackingInt(@intCast(1));
        const prefix = if (typeName(l.module, lhs_ty, "Int")) "Int" else "Nat";
        const fn_name = try std.fmt.allocPrint(l.module.allocator(), "{s}.{s}", .{ prefix, node.op });
        const fn_id = findFn(l.module, try l.module.intern(fn_name)) orelse {
            try l.report(node.span, .type_error, "operator has no prelude signature for operand type");
            return l.module.addExpression(.{ .boolean = false });
        };
        const lhs = try self.lowerExpr(left_id, lhs_ty);
        const rhs = try self.lowerExpr(right_id, lhs_ty);
        return l.module.addExpressionWithSpan(.{ .call = .{ .function = fn_id, .args = try l.module.allocator().dupe(core.ExprId, &.{ lhs, rhs }) } }, node.span);
    }

    fn lowerCall(self: *ExprContext, id: NodeId, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const callee_id = l.ast.child(id, 0).?;
        const callee = l.ast.get(callee_id);
        const arg_ids = l.ast.childIds(id)[1..];
        var args: std.ArrayListUnmanaged(core.ExprId) = .empty;
        for (arg_ids) |arg_id| {
            const arg_node = l.ast.get(arg_id);
            try args.append(l.module.allocator(), try self.lowerExpr(if (arg_node.kind == .named_arg) l.ast.child(arg_id, 0).? else arg_id, null));
        }
        if (callee.kind == .identifier) {
            const ctor = try self.resolveCtor(expected, callee.name);
            if (ctor) |symbol| return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = symbol, .args = try args.toOwnedSlice(l.module.allocator()) } }, l.ast.get(id).span);
            const fn_id = findFn(l.module, try l.module.intern(callee.name)) orelse {
                try l.report(callee.span, .type_error, "unknown function or constructor");
                return l.module.addExpression(.{ .boolean = false });
            };
            return l.module.addExpressionWithSpan(.{ .call = .{ .function = fn_id, .args = try args.toOwnedSlice(l.module.allocator()) } }, l.ast.get(id).span);
        }
        if (callee.kind == .method_call) {
            const receiver = l.ast.get(l.ast.child(callee_id, 0).?);
            if (receiver.kind == .identifier) {
                const qualified = try std.fmt.allocPrint(l.module.allocator(), "{s}.{s}", .{ receiver.name, callee.name });
                if (try self.resolveCtor(expected, qualified)) |constructor| {
                    return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = constructor, .args = try args.toOwnedSlice(l.module.allocator()) } }, l.ast.get(id).span);
                }
            }
        }
        if (callee.kind == .method_call and std.mem.eql(u8, callee.name, "accepted")) {
            return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = try l.module.intern("StepResult.accepted"), .args = try args.toOwnedSlice(l.module.allocator()) } }, l.ast.get(id).span);
        }
        try l.report(l.ast.get(id).span, .type_error, "unsupported call target");
        return l.module.addExpression(.{ .boolean = false });
    }

    fn lowerMethodCall(self: *ExprContext, id: NodeId, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const recv_id = l.ast.child(id, 0).?;
        const recv_node = l.ast.get(recv_id);
        const arg_ids = l.ast.childIds(id)[1..];
        if (recv_node.kind == .identifier) {
            if (try self.namedConstructor(recv_node.name, node.name)) |constructor| {
                var args: std.ArrayListUnmanaged(core.ExprId) = .empty;
                for (arg_ids) |arg_id| {
                    const arg = l.ast.get(arg_id);
                    try args.append(l.module.allocator(), try self.lowerExpr(if (arg.kind == .named_arg) l.ast.child(arg_id, 0).? else arg_id, null));
                }
                return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = constructor, .args = try args.toOwnedSlice(l.module.allocator()) } }, node.span);
            }
        }
        const receiver_type_for_predicate = try self.inferType(recv_id);
        const receiver_is_step_result = if (receiver_type_for_predicate) |ty| typeName(l.module, ty, "StepResult") else false;
        if ((recv_node.kind == .identifier and std.mem.eql(u8, recv_node.name, "StepResult")) or (receiver_is_step_result and std.mem.endsWith(u8, node.name, "?"))) {
            var args: std.ArrayListUnmanaged(core.ExprId) = .empty;
            for (arg_ids) |arg_id| try args.append(l.module.allocator(), try self.lowerExpr(arg_id, null));
            const ctor_name = if (std.mem.eql(u8, node.name, "accepted")) "StepResult.accepted" else if (std.mem.eql(u8, node.name, "rejected")) "StepResult.rejected" else null;
            if (ctor_name) |short| return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = try l.module.intern(short), .args = try args.toOwnedSlice(l.module.allocator()) } }, node.span);
            const pred_name = try std.fmt.allocPrint(l.module.allocator(), "StepResult.{s}", .{node.name});
            const fn_id = findFn(l.module, try l.module.intern(pred_name)) orelse return error.MissingDefinition;
            const value = try self.lowerExpr(recv_id, null);
            try args.insert(l.module.allocator(), 0, value);
            return l.module.addExpressionWithSpan(.{ .call = .{ .function = fn_id, .args = try args.toOwnedSlice(l.module.allocator()) } }, node.span);
        }
        if (recv_node.kind == .identifier and std.mem.eql(u8, node.name, "new")) return self.lowerRecordNew(id, expected);
        const receiver_type = (try self.inferType(recv_id)) orelse expected;
        if (receiver_type) |ty| {
            if (core.mapType(l.module, ty)) |map| {
                if (std.mem.eql(u8, node.name, "lookup") or std.mem.eql(u8, node.name, "updated")) {
                    return self.lowerMapCall(id, ty, map);
                }
            }
        }
        const receiver = try self.lowerExpr(recv_id, receiver_type);
        var args: std.ArrayListUnmanaged(core.ExprId) = .empty;
        try args.append(l.module.allocator(), receiver);
        for (arg_ids) |arg_id| {
            const arg_node = l.ast.get(arg_id);
            try args.append(l.module.allocator(), try self.lowerExpr(if (arg_node.kind == .named_arg) l.ast.child(arg_id, 0).? else arg_id, null));
        }
        if (receiver_type) |ty| {
            const machine = try self.machineForType(ty);
            if (machine) |m| {
                if (try l.findAction(m.name, node.name)) |action| {
                    var action_args: std.ArrayListUnmanaged(core.ExprId) = .empty;
                    for (arg_ids) |arg_id| {
                        const arg_node = l.ast.get(arg_id);
                        try action_args.append(l.module.allocator(), try self.lowerExpr(if (arg_node.kind == .named_arg) l.ast.child(arg_id, 0).? else arg_id, null));
                    }
                    const ctor = try l.module.addExpressionWithSpan(.{ .constructor = .{ .name = action.ctor, .args = try action_args.toOwnedSlice(l.module.allocator()) } }, node.span);
                    const step = m.step_fn orelse return error.MissingDefinition;
                    return l.module.addExpressionWithSpan(.{ .call = .{ .function = step, .args = try l.module.allocator().dupe(core.ExprId, &.{ receiver, ctor }) } }, node.span);
                }
            }
            const qualified = try std.fmt.allocPrint(l.module.allocator(), "{s}.{s}", .{ typeText(l.module, ty), node.name });
            if (findFn(l.module, try l.module.intern(qualified))) |fn_id| return l.module.addExpressionWithSpan(.{ .call = .{ .function = fn_id, .args = try args.toOwnedSlice(l.module.allocator()) } }, node.span);
        }
        try l.report(node.span, .type_error, "unknown receiver method");
        return l.module.addExpression(.{ .boolean = false });
    }

    fn lowerMapCall(self: *ExprContext, id: NodeId, ty: core.TypeId, map: core.MapType) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const update = std.mem.eql(u8, node.name, "updated");
        const inputs = l.ast.childIds(id);
        if (inputs.len != (if (update) @as(usize, 3) else 2)) {
            try l.report(node.span, .type_error, if (update) "Map.updated expects a key and a value" else "Map.lookup expects a key");
            return l.module.addExpressionWithSpan(.{ .boolean = false }, node.span);
        }
        const prefix = if (update) core.map_update_prefix else core.map_lookup_prefix;
        const name = try l.module.intern(try std.fmt.allocPrint(l.module.allocator(), "{s}{d}", .{ prefix, @backingInt(ty) }));
        const function = findFn(l.module, name) orelse function: {
            const params = try l.module.allocator().alloc(core.Param, inputs.len);
            params[0] = .{ .name = try l.module.intern("map"), .ty = ty };
            params[1] = .{ .name = try l.module.intern("key"), .ty = map.key };
            if (update) params[2] = .{ .name = try l.module.intern("value"), .ty = map.value };
            break :function try l.module.addSignature(.{
                .name = name,
                .params = params,
                .result = if (update) ty else map.value,
                .role = .prelude,
            });
        };
        const args = try l.module.allocator().alloc(core.ExprId, inputs.len);
        for (inputs, l.module.signatures.items[@backingInt(function)].params, args) |input, param, *arg| {
            arg.* = try self.lowerExpr(input, param.ty);
        }
        return l.module.addExpressionWithSpan(.{ .call = .{ .function = function, .args = args } }, node.span);
    }

    fn lowerRecordNew(self: *ExprContext, id: NodeId, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const recv = l.ast.child(id, 0).?;
        const recv_node = l.ast.get(recv);
        const type_id = type_id: {
            if (std.mem.eql(u8, recv_node.name, "Map")) {
                if (expected) |ty| if (core.mapType(l.module, ty) != null) break :type_id ty;
                try l.report(recv_node.span, .type_error, "Map.new requires an expected Map type");
                return l.module.addExpressionWithSpan(.{ .boolean = false }, node.span);
            }
            break :type_id l.resolveTypeName(recv_node.name) orelse {
                try l.report(recv_node.span, .type_error, "unknown record type in .new call");
                return l.module.addExpression(.{ .boolean = false });
            };
        };
        const map = core.mapType(l.module, type_id);
        const args = l.ast.childIds(id)[1..];
        var fields: std.ArrayListUnmanaged(core.FieldValue) = .empty;
        for (args) |arg_id| {
            const arg = l.ast.get(arg_id);
            if (arg.kind != .named_arg) {
                try l.report(arg.span, .type_error, "record construction requires named fields");
                continue;
            }
            const name = try l.module.intern(arg.name);
            const field_type = if (map) |info| info.value else self.recordFieldType(type_id, name);
            try fields.append(l.module.allocator(), .{
                .name = name,
                .value = try self.lowerExpr(l.ast.child(arg_id, 0).?, field_type),
            });
        }
        return l.module.addExpressionWithSpan(.{ .record_init = .{ .ty = type_id, .fields = try fields.toOwnedSlice(l.module.allocator()) } }, node.span);
    }

    fn recordFieldType(self: *ExprContext, id: core.TypeId, name: core.SymId) ?core.TypeId {
        const module = self.lowerer.module;
        const node = module.types.items[@backingInt(id)];
        const decl_id = node.decl orelse return null;
        for (module.type_decls.items[decl_id].fields) |field| {
            if (field.name == name and (core.mapType(module, field.ty) != null or
                module.types.items[@backingInt(field.ty)].bounds != null)) return field.ty;
        }
        return null;
    }

    fn lowerRecordWith(self: *ExprContext, id: NodeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const base_id = l.ast.child(id, 0).?;
        const base_type = try self.inferType(base_id);
        const base = try self.lowerExpr(base_id, null);
        var fields: std.ArrayListUnmanaged(core.FieldValue) = .empty;
        for (l.ast.childIds(id)[1..]) |arg_id| {
            const arg = l.ast.get(arg_id);
            if (arg.kind != .named_arg) continue;
            const name = try l.module.intern(arg.name);
            const expected = if (base_type) |ty| self.recordFieldType(ty, name) else null;
            try fields.append(l.module.allocator(), .{ .name = name, .value = try self.lowerExpr(l.ast.child(arg_id, 0).?, expected) });
        }
        return l.module.addExpressionWithSpan(.{ .record_with = .{ .base = base, .fields = try fields.toOwnedSlice(l.module.allocator()) } }, node.span);
    }

    fn lowerIf(self: *ExprContext, id: NodeId, expected: ?core.TypeId, wrap_accepted: bool) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const kids = l.ast.childIds(id);
        const condition = try self.lowerProp(kids[0]);
        const then_expr = try self.lowerBlock(kids[1], wrap_accepted, expected);
        var else_expr = try l.module.addExpression(.{ .boolean = false });
        var remaining = kids.len;
        while (remaining > 2) {
            remaining -= 1;
            const arm_id = kids[remaining];
            const arm = l.ast.get(arm_id);
            if (arm.kind == .else_arm) {
                else_expr = try self.lowerBlock(l.ast.child(arm_id, 0).?, wrap_accepted, expected);
            } else if (arm.kind == .elsif_arm) {
                const nested_cond = try self.lowerProp(l.ast.child(arm_id, 0).?);
                const nested_then = try self.lowerBlock(l.ast.child(arm_id, 1).?, wrap_accepted, expected);
                else_expr = try l.module.addExpressionWithSpan(.{ .if_expr = .{ .condition = nested_cond, .then_expr = nested_then, .else_expr = else_expr } }, arm.span);
            }
        }
        return l.module.addExpressionWithSpan(.{ .if_expr = .{ .condition = condition, .then_expr = then_expr, .else_expr = else_expr } }, node.span);
    }

    fn lowerCase(self: *ExprContext, id: NodeId, expected: ?core.TypeId, wrap_accepted: bool) anyerror!core.ExprId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        const subject_id = l.ast.child(id, 0).?;
        const subject = try self.lowerExpr(subject_id, null);
        const subject_type = try self.inferType(subject_id);
        var arms: std.ArrayListUnmanaged(core.MatchArm) = .empty;
        for (l.ast.childIds(id)[1..]) |arm_id| {
            const arm = l.ast.get(arm_id);
            if (arm.kind == .else_arm) {
                const body = try self.lowerBlock(l.ast.child(arm_id, 0).?, wrap_accepted, expected);
                try arms.append(l.module.allocator(), .{ .pattern = .wildcard, .value = body, .span = arm.span });
            } else if (arm.kind == .match_arm) {
                const pattern_id = l.ast.child(arm_id, 0).?;
                const body_id = l.ast.child(arm_id, 1).?;
                const pattern = try self.lowerPattern(pattern_id, subject_type);
                const body = try self.lowerBlock(body_id, wrap_accepted, expected);
                try arms.append(l.module.allocator(), .{ .pattern = pattern, .value = body, .span = arm.span });
            }
        }
        return l.module.addExpressionWithSpan(.{ .match_expr = .{ .value = subject, .arms = try arms.toOwnedSlice(l.module.allocator()) } }, node.span);
    }

    fn lowerPattern(self: *ExprContext, id: NodeId, subject_type: ?core.TypeId) anyerror!core.Pattern {
        const l = self.lowerer;
        const node = l.ast.get(id);
        if (std.mem.eql(u8, node.name, "_")) return .wildcard;
        const kids = l.ast.childIds(id);
        if (kids.len == 0) {
            if (subject_type) |ty| if (try self.resolveCtor(ty, node.name)) |ctor| {
                return .{ .constructor = .{ .name = ctor, .fields = &.{} } };
            };
            return .{ .bind = try l.module.intern(node.name) };
        }
        const ctor = if (subject_type) |ty| (try self.resolveCtor(ty, node.name)) orelse try l.module.intern(node.name) else try l.module.intern(node.name);
        var fields: std.ArrayListUnmanaged(core.Pattern) = .empty;
        for (kids) |child_id| try fields.append(l.module.allocator(), try self.lowerPattern(child_id, null));
        return .{ .constructor = .{ .name = ctor, .fields = try fields.toOwnedSlice(l.module.allocator()) } };
    }

    fn lowerProp(self: *ExprContext, id: NodeId) anyerror!core.PropId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        if (node.kind == .boolean) return l.module.addPropositionWithSpan(.{ .term_bool = try l.lowerBooleanExpr(node) }, node.span);
        if (node.kind == .forall_expr) {
            const kids = l.ast.childIds(id);
            if (kids.len == 0) return l.module.addProposition(.{ .term_bool = try l.module.addExpression(.{ .boolean = true }) });
            const body_id = kids[kids.len - 1];
            const old_len = self.bindings.items.len;
            var binders: std.ArrayListUnmanaged(core.Param) = .empty;
            for (kids[0 .. kids.len - 1]) |binder_id| {
                const binder = l.ast.get(binder_id);
                const ty = if (l.ast.child(binder_id, 0)) |type_node| try l.resolveType(type_node, null) else @as(core.TypeId, @fromBackingInt(@intCast(0)));
                const param = core.Param{ .name = try l.module.intern(binder.name), .ty = ty };
                try self.bindings.append(l.module.allocator(), param);
                try binders.append(l.module.allocator(), param);
            }
            defer self.bindings.shrinkRetainingCapacity(old_len);
            return l.module.addPropositionWithSpan(.{ .forall_prop = .{ .binders = try binders.toOwnedSlice(l.module.allocator()), .body = try self.lowerProp(body_id) } }, node.span);
        }
        if (node.kind == .unary and std.mem.eql(u8, node.op, "not")) return l.module.addPropositionWithSpan(.{ .not_prop = try self.lowerProp(l.ast.child(id, 0).?) }, node.span);
        if (node.kind == .binary) {
            const a = l.ast.child(id, 0).?;
            const b = l.ast.child(id, 1).?;
            if (std.mem.eql(u8, node.op, "and")) return l.module.addPropositionWithSpan(.{ .and_prop = .{ .lhs = try self.lowerProp(a), .rhs = try self.lowerProp(b) } }, node.span);
            if (std.mem.eql(u8, node.op, "or")) return l.module.addPropositionWithSpan(.{ .or_prop = .{ .lhs = try self.lowerProp(a), .rhs = try self.lowerProp(b) } }, node.span);
            if (std.mem.eql(u8, node.op, "implies")) return l.module.addPropositionWithSpan(.{ .implies_prop = .{ .lhs = try self.lowerProp(a), .rhs = try self.lowerProp(b) } }, node.span);
            if (std.mem.eql(u8, node.op, "==") or std.mem.eql(u8, node.op, "!=")) {
                const left_type = try self.inferType(a);
                const right_type = try self.inferType(b);
                const int_type: core.TypeId = @fromBackingInt(@intCast(2));
                const expected = expected: {
                    if (self.isInt(left_type) or self.isInt(right_type)) break :expected int_type;
                    if (left_type) |ty| if (core.mapType(l.module, ty) != null) break :expected ty;
                    if (right_type) |ty| if (core.mapType(l.module, ty) != null) break :expected ty;
                    break :expected null;
                };
                const lhs = try self.lowerExpr(a, expected);
                const rhs = try self.lowerExpr(b, expected);
                if (std.mem.eql(u8, node.op, "==")) return l.module.addPropositionWithSpan(.{ .eq = .{ .lhs = lhs, .rhs = rhs } }, node.span);
                return l.module.addPropositionWithSpan(.{ .neq = .{ .lhs = lhs, .rhs = rhs } }, node.span);
            }
            const expr = try self.lowerBinaryExpr(id, null);
            return l.module.addPropositionWithSpan(.{ .term_bool = expr }, node.span);
        }
        return l.module.addPropositionWithSpan(.{ .term_bool = try self.lowerExpr(id, null) }, node.span);
    }

    fn lowerPropBlock(self: *ExprContext, id: NodeId) anyerror!core.PropId {
        const kids = self.lowerer.ast.childIds(id);
        if (kids.len == 0) return self.lowerer.module.addProposition(.{ .term_bool = try self.lowerer.module.addExpression(.{ .boolean = true }) });
        for (kids[0 .. kids.len - 1]) |discarded| try self.rejectDiscardedTransitionStatements(discarded);
        const last = self.lowerer.ast.get(kids[kids.len - 1]);
        if (last.kind == .expr_stmt) return self.lowerProp(self.lowerer.ast.child(kids[kids.len - 1], 0).?);
        return self.lowerProp(kids[kids.len - 1]);
    }

    fn lowerBlock(self: *ExprContext, id: NodeId, wrap_accepted: bool, expected: ?core.TypeId) anyerror!core.ExprId {
        return self.lowerBlockAt(id, 0, wrap_accepted, expected);
    }

    fn rejectDiscardedTransitionStatements(self: *ExprContext, id: NodeId) anyerror!void {
        const node = self.lowerer.ast.get(id);
        switch (node.kind) {
            .choose_expr => {
                _ = try self.invalidChoice(node.span);
                return;
            },
            .expect_effect_stmt => {
                try self.lowerer.report(node.span, .type_error, "effect expectation is outside a reachable transition");
                return;
            },
            else => {},
        }
        for (self.lowerer.ast.childIds(id)) |child| try self.rejectDiscardedTransitionStatements(child);
    }

    fn invalidChoice(self: *ExprContext, span: @import("../ir/span.zig").Span) anyerror!core.ExprId {
        try self.lowerer.report(span, .type_error, "choose is only allowed in a proof action's transition result");
        return self.lowerer.module.addExpressionWithSpan(.{ .boolean = false }, span);
    }

    fn lowerChoice(self: *ExprContext, id: NodeId, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const alternatives = l.ast.childIds(id);
        const branches = try l.module.allocator().alloc(core.ExprId, alternatives.len);
        for (alternatives, branches) |alternative, *branch| branch.* = try self.lowerBlock(alternative, true, expected);
        return l.module.addExpressionWithSpan(.{ .choose = branches }, l.ast.get(id).span);
    }

    fn lowerBlockAt(self: *ExprContext, id: NodeId, index: usize, wrap_accepted: bool, expected: ?core.TypeId) anyerror!core.ExprId {
        const l = self.lowerer;
        const statements = l.ast.childIds(id);
        if (index >= statements.len) return l.module.addExpression(.{ .boolean = true });
        const stmt_id = statements[index];
        const stmt = l.ast.get(stmt_id);
        if (stmt.kind == .expect_effect_stmt) {
            const next = try self.lowerBlockAt(id, index + 1, wrap_accepted, expected);
            const owner = (if (wrap_accepted) self.monitored_owner else null) orelse {
                try l.report(stmt.span, .type_error, "effect expectations require a monitored service action");
                return next;
            };
            const effect = l.findEffect(owner, stmt.name) orelse {
                try l.report(stmt.span, .type_error, "expectation refers to an undeclared effect");
                return next;
            };
            const args = try l.module.allocator().alloc(core.ExprId, l.ast.childIds(stmt_id).len);
            const params = l.module.signatures.items[@backingInt(effect.function)].params[1..];
            for (l.ast.childIds(stmt_id), args, 0..) |arg, *out, i| {
                out.* = try self.lowerExpr(arg, if (i < params.len) params[i].ty else null);
            }
            const mode = std.meta.stringToEnum(core.EffectMode, stmt.op) orelse unreachable;
            return l.module.addExpressionWithSpan(.{ .expect_effect = .{
                .effect = effect, .args = args, .mode = mode, .next = next,
            } }, stmt.span);
        }
        if (stmt.kind == .guard_stmt) {
            const condition = try self.lowerProp(l.ast.child(stmt_id, 0).?);
            const success = try self.lowerBlockAt(id, index + 1, wrap_accepted, expected);
            const reason = try self.lowerExpr(l.ast.child(stmt_id, 1).?, null);
            const rejected = try l.module.addExpression(.{ .constructor = .{ .name = try l.module.intern("StepResult.rejected"), .args = try l.module.allocator().dupe(core.ExprId, &.{reason}) } });
            return l.module.addExpressionWithSpan(.{ .if_expr = .{ .condition = condition, .then_expr = success, .else_expr = rejected, .is_guard = true } }, stmt.span);
        }
        if (stmt.kind == .reject_stmt) {
            for (statements[index + 1 ..]) |discarded| try self.rejectDiscardedTransitionStatements(discarded);
            const reason = try self.lowerExpr(l.ast.child(stmt_id, 0).?, null);
            if (l.ast.child(stmt_id, 1)) |successor_id| {
                if (!wrap_accepted) {
                    try l.report(stmt.span, .type_error, "a rejected successor is only allowed in an action handler");
                }
                const successor = try self.lowerExpr(successor_id, expected);
                const function = findFn(l.module, try l.module.intern(core.step_reject_successor_fn)) orelse return error.MissingDefinition;
                return l.module.addExpressionWithSpan(.{ .call = .{
                    .function = function,
                    .args = try l.module.allocator().dupe(core.ExprId, &.{ reason, successor }),
                } }, stmt.span);
            }
            return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = try l.module.intern("StepResult.rejected"), .args = try l.module.allocator().dupe(core.ExprId, &.{reason}) } }, stmt.span);
        }
        if (stmt.kind == .let_stmt) {
            const name = try l.module.intern(stmt.name);
            const value = try self.lowerExpr(l.ast.child(stmt_id, 0).?, null);
            const old_len = self.bindings.items.len;
            try self.bindings.append(l.module.allocator(), .{ .name = name, .ty = (try self.inferType(l.ast.child(stmt_id, 0).?)) orelse @as(core.TypeId, @fromBackingInt(@intCast(0))) });
            defer self.bindings.shrinkRetainingCapacity(old_len);
            const body = try self.lowerBlockAt(id, index + 1, wrap_accepted, expected);
            return l.module.addExpressionWithSpan(.{ .let_bind = .{ .name = name, .value = value, .body = body } }, stmt.span);
        }
        if (stmt.kind == .expr_stmt) {
            const value_id = l.ast.child(stmt_id, 0).?;
            const value_kind = l.ast.get(value_id).kind;
            if (index + 1 < statements.len) {
                try self.rejectDiscardedTransitionStatements(value_id);
                return self.lowerBlockAt(id, index + 1, wrap_accepted, expected);
            }
            if (wrap_accepted) switch (value_kind) {
                .choose_expr => if (self.allow_choice) return self.lowerChoice(value_id, expected),
                .if_expr => return self.lowerIf(value_id, expected, true),
                .case_expr => return self.lowerCase(value_id, expected, true),
                else => {},
            };
            const value = try self.lowerExpr(value_id, expected);
            if (wrap_accepted and !isStepResultExpr(l.ast, value_id)) {
                return l.module.addExpressionWithSpan(.{ .constructor = .{ .name = try l.module.intern("StepResult.accepted"), .args = try l.module.allocator().dupe(core.ExprId, &.{value}) } }, stmt.span);
            }
            return value;
        }
        return self.lowerBlockAt(id, index + 1, wrap_accepted, expected);
    }

    fn lowerProofBranch(self: *ExprContext, arm_id: NodeId) anyerror!core.ProofBranch {
        const l = self.lowerer;
        const pattern_id = l.ast.child(arm_id, 0).?;
        const body_id = l.ast.child(arm_id, 1).?;
        const pattern = l.ast.get(pattern_id);
        const lowered_pattern = try self.lowerPattern(pattern_id, null);
        const constructor = if (lowered_pattern == .constructor) lowered_pattern.constructor.name else try l.module.intern(pattern.name);
        var binders: std.ArrayListUnmanaged(core.SymId) = .empty;
        for (l.ast.childIds(pattern_id)) |binder_id| {
            const binder = l.ast.get(binder_id);
            try binders.append(l.module.allocator(), try l.module.intern(binder.name));
        }
        const proof = try l.lowerProofSequence(l.ast.childIds(body_id));
        return .{ .constructor = constructor, .binders = try binders.toOwnedSlice(l.module.allocator()), .proof = proof };
    }

    fn inferType(self: *ExprContext, id: NodeId) anyerror!?core.TypeId {
        const l = self.lowerer;
        const node = l.ast.get(id);
        switch (node.kind) {
            .integer => return @fromBackingInt(@intCast(1)),
            .boolean => return @fromBackingInt(@intCast(0)),
            .unary => return @fromBackingInt(if (std.mem.eql(u8, node.op, "-")) @as(u32, 2) else 0),
            .identifier => {
                const sym = l.module.intern(node.name) catch return null;
                var i = self.bindings.items.len;
                while (i > 0) {
                    i -= 1;
                    if (self.bindings.items[i].name == sym) return self.bindings.items[i].ty;
                }
            },
            .field_get => {
                const base_type = (try self.inferType(l.ast.child(id, 0).?)) orelse return null;
                const decl_index = l.module.types.items[@backingInt(base_type)].decl orelse return null;
                const name = l.module.intern(node.name) catch return null;
                for (l.module.type_decls.items[decl_index].fields) |field| if (field.name == name) return field.ty;
            },
            .record_new => {
                const recv = l.ast.child(id, 0).?;
                return l.resolveTypeName(l.ast.get(recv).name);
            },
            .method_call => {
                const receiver_id = l.ast.child(id, 0).?;
                const receiver_type = (try self.inferType(receiver_id)) orelse return null;
                if (core.mapType(l.module, receiver_type)) |map| {
                    if (std.mem.eql(u8, node.name, "lookup")) return map.value;
                    if (std.mem.eql(u8, node.name, "updated")) return receiver_type;
                }
                if (try self.machineForType(receiver_type)) |machine| {
                    if (try self.lowerer.findAction(machine.name, node.name) != null) {
                        if (machine.step_fn) |fn_id| return l.module.signatures.items[@backingInt(fn_id)].result;
                    }
                    const qualified = std.fmt.allocPrint(l.module.allocator(), "{s}.{s}", .{ machine.name, node.name }) catch return null;
                    const name = l.module.intern(qualified) catch return null;
                    if (findFn(l.module, name)) |fn_id| return l.module.signatures.items[@backingInt(fn_id)].result;
                }
            },
            else => {},
        }
        return null;
    }

    fn namedConstructor(self: *ExprContext, type_name: []const u8, member: []const u8) anyerror!?core.SymId {
        const module = self.lowerer.module;
        const name = try module.intern(type_name);
        const declaration = findTypeDecl(module, name) orelse return null;
        for (module.type_decls.items[declaration].constructors) |ctor| {
            const qualified = module.interner.get(ctor.name);
            const short = if (std.mem.lastIndexOfScalar(u8, qualified, '.')) |dot| qualified[dot + 1 ..] else qualified;
            if (std.mem.eql(u8, short, member)) return ctor.name;
        }
        return null;
    }

    fn resolveCtor(self: *ExprContext, type_id: ?core.TypeId, text: []const u8) anyerror!?core.SymId {
        const l = self.lowerer;
        const short = if (std.mem.lastIndexOfScalar(u8, text, '.')) |dot| text[dot + 1 ..] else text;
        if (type_id) |ty| {
            const type_node = l.module.types.items[@backingInt(ty)];
            if (type_node.decl) |decl_id| {
                const decl = l.module.type_decls.items[decl_id];
                for (decl.constructors) |ctor| {
                    const ctor_text = l.module.interner.get(ctor.name);
                    const ctor_short = if (std.mem.lastIndexOfScalar(u8, ctor_text, '.')) |dot| ctor_text[dot + 1 ..] else ctor_text;
                    if (std.mem.eql(u8, ctor_text, text) or std.mem.eql(u8, ctor_short, short)) return ctor.name;
                }
            }
            if (typeName(l.module, ty, "Nat")) {
                if (std.mem.eql(u8, short, "zero")) return try l.module.intern("Nat.zero");
                if (std.mem.eql(u8, short, "succ")) return try l.module.intern("Nat.succ");
            }
        }
        for (l.module.type_decls.items) |decl| {
            for (decl.constructors) |ctor| {
                const ctor_text = l.module.interner.get(ctor.name);
                const ctor_short = if (std.mem.lastIndexOfScalar(u8, ctor_text, '.')) |dot| ctor_text[dot + 1 ..] else ctor_text;
                if (std.mem.eql(u8, ctor_text, text) or std.mem.eql(u8, ctor_short, short)) return ctor.name;
            }
        }
        return null;
    }

    fn machineForType(self: *ExprContext, ty: core.TypeId) anyerror!?Desugarer.Machine {
        const name = typeText(self.lowerer.module, ty);
        return self.lowerer.findMachine(name);
    }
};

fn isStepResultExpr(ast: *const ast_mod.Ast, id: NodeId) bool {
    const node = ast.get(id);
    if (node.kind == .method_call and (std.mem.eql(u8, node.name, "accepted") or std.mem.eql(u8, node.name, "rejected"))) return true;
    if (node.kind == .call) {
        const callee = ast.get(ast.child(id, 0).?);
        return callee.kind == .method_call and (std.mem.eql(u8, callee.name, "accepted") or std.mem.eql(u8, callee.name, "rejected"));
    }
    return false;
}

fn isLogic(op: []const u8) bool {
    return std.mem.eql(u8, op, "and") or std.mem.eql(u8, op, "or");
}

fn findFn(module: *const core.CoreModule, name: core.SymId) ?core.FnId {
    for (module.signatures.items, 0..) |sig, index| if (sig.name == name) return @fromBackingInt(@intCast(index));
    return null;
}

fn findTypeDecl(module: *const core.CoreModule, name: core.SymId) ?u32 {
    for (module.type_decls.items, 0..) |decl, index| if (decl.name == name) return @intCast(index);
    return null;
}

fn findProofDecl(module: *const core.CoreModule, name: core.SymId) ?usize {
    for (module.proof_decls.items, 0..) |proof, index| if (proof.name == name) return index;
    return null;
}

fn findLaw(module: *const core.CoreModule, name: core.SymId) ?core.LawDecl {
    for (module.laws.items) |law| if (law.name == name) return law;
    return null;
}

fn findBinder(binders: []const core.Param, name: core.SymId) ?usize {
    for (binders, 0..) |binder, index| if (binder.name == name) return index;
    return null;
}

fn typeName(module: *const core.CoreModule, ty: core.TypeId, wanted: []const u8) bool {
    const node = module.types.items[@backingInt(ty)];
    return std.mem.eql(u8, module.interner.get(node.name), wanted);
}

fn sameType(module: *const core.CoreModule, lhs: core.TypeId, rhs: core.TypeId) bool {
    if (lhs == rhs) return true;
    const left = module.types.items[@backingInt(lhs)];
    const right = module.types.items[@backingInt(rhs)];
    if (left.name != right.name or left.kind != right.kind or left.type_args.len != right.type_args.len) return false;
    for (left.type_args, right.type_args) |left_arg, right_arg| if (!sameType(module, left_arg, right_arg)) return false;
    return true;
}

fn typeText(module: *const core.CoreModule, ty: core.TypeId) []const u8 {
    return module.interner.get(module.types.items[@backingInt(ty)].name);
}
