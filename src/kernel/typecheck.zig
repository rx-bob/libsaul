const std = @import("std");
const core = @import("../ir/core.zig");
const diag = @import("../ir/diagnostics.zig");
const ranges = @import("ranges.zig");

const TypeId = core.TypeId;
const SymId = core.SymId;

pub fn check(module: *const core.CoreModule, diagnostics: *diag.DiagnosticBag) std.mem.Allocator.Error!bool {
    var checker = Checker{ .module = module, .diagnostics = diagnostics, .allocator = module.arena.allocator() };
    const start = diagnostics.len();
    for (module.type_decls.items) |decl| try checker.checkTypeDecl(decl);
    for (module.signatures.items) |sig| try checker.checkSignature(sig);
    for (module.definitions.items) |definition| try checker.checkDefinition(definition);
    for (module.laws.items) |law| try checker.checkLaw(law);
    return diagnostics.len() == start;
}

const Binding = struct { name: SymId, ty: TypeId, interval: ?ranges.Interval = null };
const Substitutions = struct { items: []?TypeId, allocator: std.mem.Allocator };

const Checker = struct {
    module: *const core.CoreModule,
    diagnostics: *diag.DiagnosticBag,
    allocator: std.mem.Allocator,
    facts: std.ArrayList(ranges.Fact) = .empty,

    fn errorAt(self: *Checker, span: ?@import("../ir/span.zig").Span, comptime format: []const u8, args: anytype) std.mem.Allocator.Error!void {
        try self.diagnostics.append(.{ .kind = .type_error, .span = span, .message = try std.fmt.allocPrint(self.allocator, format, args) });
    }

    fn symbol(self: *const Checker, id: SymId) []const u8 {
        return self.module.interner.get(id);
    }

    fn checkTypeDecl(self: *Checker, declaration: core.TypeDecl) std.mem.Allocator.Error!void {
        const parameter_count = declaration.params.len;
        for (declaration.fields) |field| try self.checkType(field.ty, parameter_count, declaration.span);
        for (declaration.constructors) |constructor| {
            for (constructor.fields) |field| try self.checkType(field.ty, parameter_count, declaration.span);
        }
        if (declaration.kind == .record and declaration.constructors.len != 0)
            try self.errorAt(declaration.span, "record '{s}' cannot declare sum constructors", .{self.symbol(declaration.name)});
        if (declaration.kind == .sum and declaration.fields.len != 0)
            try self.errorAt(declaration.span, "sum type '{s}' cannot declare record fields", .{self.symbol(declaration.name)});
        for (declaration.params, 0..) |param, i| for (declaration.params[0..i]) |earlier| {
            if (param.name == earlier.name) try self.errorAt(declaration.span, "duplicate type parameter '{s}'", .{self.symbol(param.name)});
        };
    }

    fn checkSignature(self: *Checker, sig: core.FnSig) std.mem.Allocator.Error!void {
        for (sig.params) |param| try self.checkType(param.ty, sig.type_params.len, sig.span);
        try self.checkType(sig.result, sig.type_params.len, sig.span);
        for (sig.type_params, 0..) |param, i| for (sig.type_params[0..i]) |earlier| {
            if (param.name == earlier.name) try self.errorAt(sig.span, "duplicate function type parameter '{s}'", .{self.symbol(param.name)});
        };
    }

    fn checkDefinition(self: *Checker, definition: core.FnDef) std.mem.Allocator.Error!void {
        const sig_index = @backingInt(definition.sig);
        if (sig_index >= self.module.signatures.items.len) {
            try self.errorAt(definition.span, "function definition references invalid signature", .{});
            return;
        }
        const sig = self.module.signatures.items[sig_index];
        if (definition.body) |body| {
            var locals: std.ArrayList(Binding) = .empty;
            for (sig.params) |param| try locals.append(self.allocator, .{ .name = param.name, .ty = param.ty });
            const actual = try self.infer(body, &locals, sig.type_params.len, sig.result);
            if (actual) |ty| if (!self.sameType(ty, sig.result)) try self.typeMismatch(sig.span, sig.result, ty, "function result");
        }
    }

    fn checkLaw(self: *Checker, law: core.LawDecl) std.mem.Allocator.Error!void {
        try self.checkObligation(.{ .binders = law.binders, .proposition = law.proposition }, law.span);
        if (law.invariant) |invariant| {
            try self.checkObligation(invariant.init, law.span);
            try self.checkObligation(invariant.step, law.span);
        }
    }

    fn checkObligation(self: *Checker, goal: core.Obligation, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!void {
        var locals: std.ArrayList(Binding) = .empty;
        for (goal.binders) |param| {
            try self.checkType(param.ty, 0, span);
            try locals.append(self.allocator, .{ .name = param.name, .ty = param.ty });
        }
        try self.checkProp(goal.proposition, &locals, 0);
    }

    fn checkType(self: *Checker, ty: TypeId, parameter_count: usize, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!void {
        const index = @backingInt(ty);
        if (index >= self.module.types.items.len) {
            try self.errorAt(span, "invalid type id {d}", .{index});
            return;
        }
        const node = self.module.types.items[index];
        switch (node.kind) {
            .parameter => {
                const parameter_index = node.param_index orelse {
                    try self.errorAt(span, "type parameter node is missing its parameter index", .{});
                    return;
                };
                if (parameter_index >= parameter_count) try self.errorAt(span, "unbound type parameter '{s}'", .{self.symbol(node.name)});
            },
            .application => {
                const decl_index = node.decl orelse {
                    try self.errorAt(span, "generic type '{s}' has no declaration", .{self.symbol(node.name)});
                    return;
                };
                if (decl_index >= self.module.type_decls.items.len) {
                    try self.errorAt(span, "generic type '{s}' references invalid declaration", .{self.symbol(node.name)});
                    return;
                }
                const declaration = self.module.type_decls.items[decl_index];
                if (node.type_args.len != declaration.params.len)
                    try self.errorAt(span, "generic type '{s}' expects {d} type argument(s), got {d}", .{ self.symbol(node.name), declaration.params.len, node.type_args.len });
                if (core.mapType(self.module, ty)) |map| {
                    if (core.mapKeys(self.module, map.key) == null) {
                        try self.errorAt(span, "Map requires a nonempty payload-free sum key type", .{});
                    }
                }
                for (node.type_args) |arg| try self.checkType(arg, parameter_count, span);
            },
            else => {},
        }
    }

    fn infer(self: *Checker, expr_id: core.ExprId, locals: *std.ArrayList(Binding), type_parameter_count: usize, expected: ?TypeId) std.mem.Allocator.Error!?TypeId {
        const index = @backingInt(expr_id);
        if (index >= self.module.expressions.items.len) {
            try self.errorAt(null, "invalid expression id {d}", .{index});
            return null;
        }
        const expr = self.module.expressions.items[index];
        const span = self.module.expression_spans.items[index];
        const actual: ?TypeId = switch (expr) {
            .variable => |name| self.lookup(locals, name) orelse blk: {
                try self.errorAt(span, "unbound variable '{s}'", .{self.symbol(name)});
                break :blk null;
            },
            .nat => @fromBackingInt(@intCast(1)),
            .int => @fromBackingInt(@intCast(2)),
            .boolean => @fromBackingInt(@intCast(0)),
            .symbol => @fromBackingInt(@intCast(3)),
            .constructor => |constructor| try self.inferConstructor(constructor.name, constructor.args, locals, type_parameter_count, expected, span),
            .record_init => |record| try self.inferRecordInit(record.ty, record.fields, locals, type_parameter_count, span),
            .record_with => |update| try self.inferRecordWith(update.base, update.fields, locals, type_parameter_count, span),
            .field_get => |access| try self.inferField(access.base, access.field, locals, type_parameter_count, span),
            .call => |call| try self.inferCall(call.function, call.args, locals, type_parameter_count, span),
            .let_bind => |binding| blk: {
                const value_type = try self.infer(binding.value, locals, type_parameter_count, null) orelse break :blk null;
                const interval = if (ranges.numericBase(self.module, value_type) != null)
                    ranges.infer(self.module, binding.value, value_type, locals.items, self.facts.items)
                else null;
                try locals.append(self.allocator, .{ .name = binding.name, .ty = value_type, .interval = interval });
                defer locals.items.len -= 1;
                break :blk try self.infer(binding.body, locals, type_parameter_count, expected);
            },
            .if_expr => |conditional| blk: {
                try self.checkProp(conditional.condition, locals, type_parameter_count);
                const before = self.facts.items.len;
                defer self.facts.shrinkRetainingCapacity(before);
                try self.facts.append(self.allocator, .{ .condition = conditional.condition, .taken = true, .locals_len = locals.items.len });
                const then_type = try self.infer(conditional.then_expr, locals, type_parameter_count, expected) orelse break :blk null;
                self.facts.shrinkRetainingCapacity(before);
                try self.facts.append(self.allocator, .{ .condition = conditional.condition, .taken = false, .locals_len = locals.items.len });
                const else_type = try self.infer(conditional.else_expr, locals, type_parameter_count, expected) orelse break :blk null;
                if (self.sameType(then_type, else_type)) break :blk then_type;
                if (ranges.numericCompatible(self.module, then_type, else_type)) {
                    const base = ranges.numericBase(self.module, then_type).?;
                    break :blk @fromBackingInt(if (base == .nat) @as(u32, 1) else 2);
                }
                try self.typeMismatch(span, then_type, else_type, "if branches");
                break :blk then_type;
            },
            .expect_effect => |expectation| blk: {
                const params = self.module.signatures.items[@backingInt(expectation.effect.function)].params[1..];
                if (params.len != expectation.args.len) try self.errorAt(span, "wrong number of expected effect arguments", .{});
                for (expectation.args, 0..) |arg, i| {
                    _ = try self.infer(arg, locals, type_parameter_count, if (i < params.len) params[i].ty else null);
                }
                break :blk try self.infer(expectation.next, locals, type_parameter_count, expected);
            },
            .choose => |alternatives| blk: {
                var result = expected;
                for (alternatives) |alternative| {
                    const actual = try self.infer(alternative, locals, type_parameter_count, result);
                    if (result == null) result = actual;
                }
                break :blk result;
            },
            .match_expr => |match| try self.inferMatch(match.value, match.arms, locals, type_parameter_count, expected, span),
        };
        if (actual) |ty| if (expected) |expected_type| if (!self.sameType(ty, expected_type)) {
            if (ranges.isSubtype(self.module, ty, expected_type)) return expected_type;
            if (ranges.numericCompatible(self.module, ty, expected_type)) {
                if (self.module.types.items[@backingInt(expected_type)].bounds) |bounds| {
                    const interval = ranges.infer(self.module, expr_id, ty, locals.items, self.facts.items);
                    if (interval.within(bounds)) return expected_type;
                    try self.errorAt(span, "cannot prove value is within {s}({d}..{d})", .{
                        self.typeName(expected_type), bounds.lower, bounds.upper,
                    });
                    return null;
                }
            }
            try self.typeMismatch(span, expected_type, ty, "expression");
            return null;
        };
        return actual;
    }

    fn inferConstructor(self: *Checker, name: SymId, args: []const core.ExprId, locals: *std.ArrayList(Binding), type_parameter_count: usize, expected: ?TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const found = self.findConstructor(name) orelse {
            try self.errorAt(span, "unknown constructor '{s}'", .{self.symbol(name)});
            return null;
        };
        const decl = self.module.type_decls.items[found.decl_index];
        const substitutions = try self.allocator.alloc(?TypeId, decl.params.len);
        @memset(substitutions, null);
        if (expected) |expected_type| try self.seedSubstitutions(decl, found.decl_index, expected_type, substitutions, span);
        if (args.len != found.constructor.fields.len) try self.errorAt(span, "constructor '{s}' expects {d} argument(s), got {d}", .{ self.symbol(name), found.constructor.fields.len, args.len });
        for (args, 0..) |arg, i| {
            const expected_arg = if (i < found.constructor.fields.len)
                try self.substitute(found.constructor.fields[i].ty, substitutions, span)
            else null;
            const arg_type = try self.infer(arg, locals, type_parameter_count, expected_arg) orelse continue;
            if (i < found.constructor.fields.len) try self.unify(found.constructor.fields[i].ty, arg_type, substitutions, span);
        }
        if (decl.params.len == 0) return self.typeForDeclaration(found.decl_index);
        for (substitutions, 0..) |replacement, i| if (replacement == null) {
            try self.errorAt(span, "cannot infer type argument '{s}' for constructor '{s}'", .{ self.symbol(decl.params[i].name), self.symbol(name) });
            return null;
        };
        const type_args = try self.allocator.alloc(TypeId, substitutions.len);
        for (substitutions, 0..) |replacement, i| type_args[i] = replacement.?;
        return self.findApplication(found.decl_index, type_args);
    }

    const ConstructorLocation = struct { decl_index: usize, constructor: core.Constructor };
    fn findConstructor(self: *const Checker, name: SymId) ?ConstructorLocation {
        for (self.module.type_decls.items, 0..) |decl, decl_index| for (decl.constructors) |constructor| {
            if (self.sameConstructor(constructor.name, name)) return .{ .decl_index = decl_index, .constructor = constructor };
        };
        return null;
    }

    fn sameConstructor(self: *const Checker, left: SymId, right: SymId) bool {
        if (left == right) return true;
        const left_text = self.symbol(left);
        const right_text = self.symbol(right);
        const left_short = if (std.mem.lastIndexOfScalar(u8, left_text, '.')) |at| left_text[at + 1 ..] else left_text;
        const right_short = if (std.mem.lastIndexOfScalar(u8, right_text, '.')) |at| right_text[at + 1 ..] else right_text;
        return std.mem.eql(u8, left_short, right_short);
    }

    fn seedSubstitutions(self: *Checker, decl: core.TypeDecl, decl_index: usize, expected: TypeId, substitutions: []?TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!void {
        const expected_index = @backingInt(expected);
        if (expected_index >= self.module.types.items.len) return;
        const expected_node = self.module.types.items[expected_index];
        if (expected_node.decl) |expected_decl| {
            if (expected_decl == decl_index and expected_node.type_args.len == substitutions.len) {
                for (expected_node.type_args, 0..) |arg, i| substitutions[i] = arg;
            }
        } else if (decl.params.len != 0) {
            try self.errorAt(span, "expected generic application of '{s}'", .{self.symbol(decl.name)});
        }
    }

    fn unify(self: *Checker, pattern: TypeId, actual: TypeId, substitutions: []?TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!void {
        const pattern_index = @backingInt(pattern);
        if (pattern_index >= self.module.types.items.len) return;
        const node = self.module.types.items[pattern_index];
        if (node.kind == .parameter and node.param_index != null and node.param_index.? < substitutions.len) {
            const slot = &substitutions[node.param_index.?];
            if (slot.*) |prior| {
                if (!self.sameType(prior, actual)) try self.typeMismatch(span, prior, actual, "constructor argument");
            } else slot.* = actual;
            return;
        }
        if (node.kind == .application) {
            const actual_index = @backingInt(actual);
            if (actual_index < self.module.types.items.len) {
                const actual_node = self.module.types.items[actual_index];
                if (actual_node.kind == .application and node.decl != null and node.decl == actual_node.decl and node.type_args.len == actual_node.type_args.len) {
                    for (node.type_args, 0..) |arg, i| try self.unify(arg, actual_node.type_args[i], substitutions, span);
                    return;
                }
            }
        }
        if (!self.sameType(pattern, actual)) try self.typeMismatch(span, pattern, actual, "constructor argument");
    }

    fn inferRecordInit(self: *Checker, record_type: TypeId, values: []const core.FieldValue, locals: *std.ArrayList(Binding), type_parameter_count: usize, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        if (core.mapType(self.module, record_type)) |map| {
            const keys = core.mapKeys(self.module, map.key) orelse {
                try self.errorAt(span, "Map requires a nonempty payload-free sum key type", .{});
                return null;
            };
            for (values, 0..) |value, index| {
                if (self.containsField(values[0..index], value.name)) {
                    try self.errorAt(span, "duplicate map key '{s}'", .{self.symbol(value.name)});
                }
                for (keys) |key| {
                    if (core.mapKeyName(self.module, key.name) == value.name) break;
                } else try self.errorAt(span, "unknown map key '{s}'", .{self.symbol(value.name)});
                _ = try self.infer(value.value, locals, type_parameter_count, map.value);
            }
            for (keys) |key| {
                const name = core.mapKeyName(self.module, key.name) orelse continue;
                if (!self.containsField(values, name)) {
                    try self.errorAt(span, "missing map key '{s}'", .{self.symbol(name)});
                }
            }
            return record_type;
        }
        const type_index = @backingInt(record_type);
        if (type_index >= self.module.types.items.len) {
            try self.errorAt(span, "invalid record type", .{});
            return null;
        }
        const node = self.module.types.items[type_index];
        const decl_index = node.decl orelse {
            try self.errorAt(span, "record initializer uses a type without a declaration", .{});
            return null;
        };
        if (decl_index >= self.module.type_decls.items.len) {
            try self.errorAt(span, "record initializer uses invalid declaration", .{});
            return null;
        }
        const decl = self.module.type_decls.items[decl_index];
        if (decl.kind != .record) {
            try self.errorAt(span, "'{s}' is not a record type", .{self.symbol(decl.name)});
            return null;
        }
        if (node.type_args.len != decl.params.len) try self.errorAt(span, "record '{s}' has wrong generic arity", .{self.symbol(decl.name)});
        if (values.len != decl.fields.len) try self.errorAt(span, "record '{s}' expects {d} field(s), got {d}", .{ self.symbol(decl.name), decl.fields.len, values.len });
        var seen: std.ArrayList(SymId) = .empty;
        for (values) |value| {
            for (seen.items) |previous| if (previous == value.name) try self.errorAt(span, "duplicate record field '{s}'", .{self.symbol(value.name)});
            try seen.append(self.allocator, value.name);
            const field = self.findField(decl.fields, value.name) orelse {
                try self.errorAt(span, "unknown record field '{s}'", .{self.symbol(value.name)});
                _ = try self.infer(value.value, locals, type_parameter_count, null);
                continue;
            };
            const expected = try self.instantiate(field.ty, decl, node.type_args, span);
            _ = try self.infer(value.value, locals, type_parameter_count, expected);
        }
        for (decl.fields) |field| if (!self.containsField(values, field.name)) try self.errorAt(span, "missing record field '{s}'", .{self.symbol(field.name)});
        return record_type;
    }

    fn inferRecordWith(self: *Checker, base: core.ExprId, values: []const core.FieldValue, locals: *std.ArrayList(Binding), type_parameter_count: usize, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const base_type = try self.infer(base, locals, type_parameter_count, null) orelse return null;
        const index = @backingInt(base_type);
        if (index >= self.module.types.items.len) return null;
        const node = self.module.types.items[index];
        const decl_index = node.decl orelse {
            try self.errorAt(span, "record update base is not a record", .{});
            return null;
        };
        if (decl_index >= self.module.type_decls.items.len or self.module.type_decls.items[decl_index].kind != .record) {
            try self.errorAt(span, "record update base is not a record", .{});
            return null;
        }
        const decl = self.module.type_decls.items[decl_index];
        for (values) |value| {
            const field = self.findField(decl.fields, value.name) orelse {
                try self.errorAt(span, "unknown record field '{s}'", .{self.symbol(value.name)});
                _ = try self.infer(value.value, locals, type_parameter_count, null);
                continue;
            };
            const field_type = try self.instantiate(field.ty, decl, node.type_args, span);
            _ = try self.infer(value.value, locals, type_parameter_count, field_type);
        }
        return base_type;
    }

    fn inferField(self: *Checker, base: core.ExprId, field_name: SymId, locals: *std.ArrayList(Binding), type_parameter_count: usize, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const base_type = try self.infer(base, locals, type_parameter_count, null) orelse return null;
        const index = @backingInt(base_type);
        if (index >= self.module.types.items.len) return null;
        const node = self.module.types.items[index];
        const decl_index = node.decl orelse {
            try self.errorAt(span, "field access on a non-record value", .{});
            return null;
        };
        if (decl_index >= self.module.type_decls.items.len) return null;
        const decl = self.module.type_decls.items[decl_index];
        if (decl.kind != .record) {
            try self.errorAt(span, "field access on a non-record value", .{});
            return null;
        }
        const field = self.findField(decl.fields, field_name) orelse {
            try self.errorAt(span, "record '{s}' has no field '{s}'", .{ self.symbol(decl.name), self.symbol(field_name) });
            return null;
        };
        return self.instantiate(field.ty, decl, node.type_args, span);
    }

    fn inferCall(self: *Checker, fn_id: core.FnId, args: []const core.ExprId, locals: *std.ArrayList(Binding), type_parameter_count: usize, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const index = @backingInt(fn_id);
        if (index >= self.module.signatures.items.len) {
            try self.errorAt(span, "call references invalid function signature", .{});
            return null;
        }
        const sig = self.module.signatures.items[index];
        if (args.len != sig.params.len) try self.errorAt(span, "function '{s}' expects {d} argument(s), got {d}", .{ self.symbol(sig.name), sig.params.len, args.len });
        const substitutions = try self.allocator.alloc(?TypeId, sig.type_params.len);
        @memset(substitutions, null);
        const name = self.symbol(sig.name);
        const map_call = std.mem.startsWith(u8, name, core.map_lookup_prefix) or std.mem.startsWith(u8, name, core.map_update_prefix);
        for (args, 0..) |arg, i| {
            const expected = if (i < sig.params.len and (map_call or ranges.numericBase(self.module, sig.params[i].ty) != null))
                sig.params[i].ty
            else null;
            const actual = try self.infer(arg, locals, type_parameter_count, expected) orelse continue;
            if (i < sig.params.len and expected == null) try self.unifyFunction(sig.params[i].ty, actual, substitutions, span);
        }
        for (substitutions, 0..) |replacement, i| if (replacement == null) {
            try self.errorAt(span, "cannot infer type argument '{s}' for function '{s}'", .{ self.symbol(sig.type_params[i].name), self.symbol(sig.name) });
            return null;
        };
        return self.substitute(sig.result, substitutions, span);
    }

    fn unifyFunction(self: *Checker, pattern: TypeId, actual: TypeId, substitutions: []?TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!void {
        const index = @backingInt(pattern);
        if (index >= self.module.types.items.len) return;
        const node = self.module.types.items[index];
        if (node.kind == .parameter and node.param_index != null and node.param_index.? < substitutions.len) {
            const slot = &substitutions[node.param_index.?];
            if (slot.*) |prior| {
                if (!self.sameType(prior, actual)) try self.typeMismatch(span, prior, actual, "function argument");
            } else slot.* = actual;
            return;
        }
        if (node.kind == .application) {
            const actual_index = @backingInt(actual);
            if (actual_index < self.module.types.items.len) {
                const actual_node = self.module.types.items[actual_index];
                if (actual_node.kind == .application and node.decl != null and node.decl == actual_node.decl and node.type_args.len == actual_node.type_args.len) {
                    for (node.type_args, 0..) |arg, i| try self.unifyFunction(arg, actual_node.type_args[i], substitutions, span);
                    return;
                }
            }
        }
        if (!self.sameType(pattern, actual)) try self.typeMismatch(span, pattern, actual, "function argument");
    }

    fn substitute(self: *Checker, ty: TypeId, substitutions: []?TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const index = @backingInt(ty);
        if (index >= self.module.types.items.len) return null;
        const node = self.module.types.items[index];
        if (node.kind == .parameter and node.param_index != null and node.param_index.? < substitutions.len) return substitutions[node.param_index.?];
        if (node.kind != .application) return ty;
        const args = try self.allocator.alloc(TypeId, node.type_args.len);
        for (node.type_args, 0..) |arg, i| args[i] = try self.substitute(arg, substitutions, span) orelse return null;
        return self.findApplication(node.decl orelse return null, args);
    }

    fn inferMatch(self: *Checker, value: core.ExprId, arms: []const core.MatchArm, locals: *std.ArrayList(Binding), type_parameter_count: usize, expected: ?TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const scrutinee_type = try self.infer(value, locals, type_parameter_count, null) orelse return null;
        const type_index = @backingInt(scrutinee_type);
        if (type_index >= self.module.types.items.len) return null;
        const type_node = self.module.types.items[type_index];
        const decl_index = type_node.decl orelse {
            try self.errorAt(span, "cannot exhaustively match this type", .{});
            return null;
        };
        if (decl_index >= self.module.type_decls.items.len) return null;
        const decl = self.module.type_decls.items[decl_index];
        var branch_type: ?TypeId = null;
        for (arms) |arm| {
            const before = locals.items.len;
            try self.checkPattern(arm.pattern, scrutinee_type, locals, type_parameter_count, span);
            const this_type = try self.infer(arm.value, locals, type_parameter_count, expected);
            locals.items.len = before;
            if (this_type) |ty| {
                if (branch_type) |prior| {
                    if (!self.sameType(prior, ty)) try self.typeMismatch(span, prior, ty, "match branches");
                } else branch_type = ty;
            }
        }
        if (arms.len == 0) {
            try self.errorAt(span, "empty match is not exhaustive", .{});
        } else {
            const rows = try self.allocator.alloc([]const core.Pattern, arms.len);
            for (arms, 0..) |arm, i| rows[i] = try self.allocator.dupe(core.Pattern, &.{arm.pattern});
            if (!try self.isExhaustive(&.{scrutinee_type}, rows, 0)) {
                if (self.uncoveredTopConstructor(decl, decl_index, arms)) |missing|
                    if (self.hasRootConstructor(decl_index, missing, arms))
                        try self.errorAt(span, "non-exhaustive match: nested patterns under '{s}' leave cases uncovered", .{self.symbol(missing)})
                    else
                        try self.errorAt(span, "non-exhaustive match: missing constructor '{s}'", .{self.symbol(missing)})
                else if (decl.constructors.len != 0)
                    try self.errorAt(span, "non-exhaustive match: nested constructor patterns do not cover all cases of '{s}'", .{self.symbol(decl.name)})
                else
                    try self.errorAt(span, "non-exhaustive match: add a wildcard or variable pattern", .{});
            }
        }
        return branch_type;
    }

    fn checkPattern(self: *Checker, pattern: core.Pattern, expected_type: TypeId, locals: *std.ArrayList(Binding), type_parameter_count: usize, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!void {
        switch (pattern) {
            .wildcard => {},
            .bind => |name| try locals.append(self.allocator, .{ .name = name, .ty = expected_type }),
            .constructor => |constructor_pattern| {
                const found = self.findConstructor(constructor_pattern.name) orelse {
                    try self.errorAt(span, "unknown pattern constructor '{s}'", .{self.symbol(constructor_pattern.name)});
                    return;
                };
                const type_index = @backingInt(expected_type);
                if (type_index >= self.module.types.items.len) return;
                const expected_node = self.module.types.items[type_index];
                if (expected_node.decl == null or expected_node.decl.? != found.decl_index) {
                    try self.errorAt(span, "pattern constructor '{s}' does not match scrutinee type", .{self.symbol(constructor_pattern.name)});
                    return;
                }
                if (constructor_pattern.fields.len != found.constructor.fields.len) try self.errorAt(span, "pattern '{s}' expects {d} field binder(s), got {d}", .{ self.symbol(constructor_pattern.name), found.constructor.fields.len, constructor_pattern.fields.len });
                const decl = self.module.type_decls.items[found.decl_index];
                for (constructor_pattern.fields, 0..) |field_pattern, i| if (i < found.constructor.fields.len) {
                    const field_type = try self.instantiate(found.constructor.fields[i].ty, decl, expected_node.type_args, span) orelse continue;
                    try self.checkPattern(field_pattern, field_type, locals, type_parameter_count, span);
                };
            },
        }
    }

    fn isExhaustive(self: *Checker, types: []const TypeId, rows: []const []const core.Pattern, depth: usize) std.mem.Allocator.Error!bool {
        if (rows.len == 0) return false;
        if (types.len == 0) {
            for (rows) |row| if (row.len == 0) return true;
            return false;
        }
        for (rows) |row| {
            if (row.len != types.len) continue;
            var covers_all = true;
            for (row) |pattern| if (!isIrrefutable(pattern)) {
                covers_all = false;
                break;
            };
            if (covers_all) return true;
        }
        if (depth > 128) return false;
        const type_index = @backingInt(types[0]);
        if (type_index >= self.module.types.items.len) return false;
        const type_node = self.module.types.items[type_index];
        const decl_index = type_node.decl orelse return self.isExhaustiveOnInfiniteType(types[1..], rows, depth);
        if (decl_index >= self.module.type_decls.items.len) return false;
        const decl = self.module.type_decls.items[decl_index];
        if (decl.constructors.len == 0) return self.isExhaustiveOnInfiniteType(types[1..], rows, depth);

        for (decl.constructors) |constructor| {
            var specialized: std.ArrayList([]const core.Pattern) = .empty;
            var field_types: std.ArrayList(TypeId) = .empty;
            for (constructor.fields) |field| {
                const field_type = try self.instantiate(field.ty, decl, type_node.type_args, null) orelse return false;
                try field_types.append(self.allocator, field_type);
            }
            for (rows) |row| {
                if (row.len == 0) continue;
                var prefix: []const core.Pattern = &.{};
                switch (row[0]) {
                    .wildcard, .bind => {
                        prefix = try self.allocator.alloc(core.Pattern, constructor.fields.len);
                        @memset(@constCast(prefix), .wildcard);
                    },
                    .constructor => |pattern| {
                        const found = self.findConstructor(pattern.name) orelse continue;
                        if (found.decl_index != decl_index or !self.sameConstructor(found.constructor.name, constructor.name)) continue;
                        if (pattern.fields.len != constructor.fields.len) continue;
                        prefix = pattern.fields;
                    },
                }
                try specialized.append(self.allocator, try self.concatPatterns(prefix, row[1..]));
            }
            if (specialized.items.len == 0) return false;
            var next_types: std.ArrayList(TypeId) = .empty;
            try next_types.appendSlice(self.allocator, field_types.items);
            try next_types.appendSlice(self.allocator, types[1..]);
            if (!try self.isExhaustive(next_types.items, specialized.items, depth + 1)) return false;
        }
        return true;
    }

    fn isIrrefutable(pattern: core.Pattern) bool {
        return switch (pattern) {
            .wildcard, .bind => true,
            .constructor => false,
        };
    }

    fn isExhaustiveOnInfiniteType(self: *Checker, rest_types: []const TypeId, rows: []const []const core.Pattern, depth: usize) std.mem.Allocator.Error!bool {
        var defaults: std.ArrayList([]const core.Pattern) = .empty;
        for (rows) |row| {
            if (row.len == 0) continue;
            switch (row[0]) {
                .wildcard, .bind => try defaults.append(self.allocator, row[1..]),
                .constructor => {},
            }
        }
        return self.isExhaustive(rest_types, defaults.items, depth + 1);
    }

    fn concatPatterns(self: *Checker, lhs: []const core.Pattern, rhs: []const core.Pattern) std.mem.Allocator.Error![]const core.Pattern {
        const result = try self.allocator.alloc(core.Pattern, lhs.len + rhs.len);
        @memcpy(result[0..lhs.len], lhs);
        @memcpy(result[lhs.len..], rhs);
        return result;
    }

    fn uncoveredTopConstructor(self: *Checker, decl: core.TypeDecl, decl_index: usize, arms: []const core.MatchArm) ?SymId {
        for (decl.constructors) |constructor| {
            var fully_covered = false;
            for (arms) |arm| switch (arm.pattern) {
                .wildcard, .bind => {
                    fully_covered = true;
                    break;
                },
                .constructor => |pattern| {
                    const found = self.findConstructor(pattern.name) orelse continue;
                    if (found.decl_index == decl_index and self.sameConstructor(found.constructor.name, constructor.name) and pattern.fields.len == 0) {
                        fully_covered = true;
                        break;
                    }
                },
            };
            if (!fully_covered) return constructor.name;
        }
        return null;
    }

    fn hasRootConstructor(self: *Checker, decl_index: usize, name: SymId, arms: []const core.MatchArm) bool {
        for (arms) |arm| switch (arm.pattern) {
            .wildcard, .bind => return true,
            .constructor => |pattern| {
                const found = self.findConstructor(pattern.name) orelse continue;
                if (found.decl_index == decl_index and self.sameConstructor(found.constructor.name, name)) return true;
            },
        };
        return false;
    }

    fn isEmptyOption(self: *Checker, id: core.ExprId) bool {
        if (@backingInt(id) >= self.module.expressions.items.len) return false;
        return switch (self.module.expressions.items[@backingInt(id)]) {
            .constructor => |ctor| ctor.args.len == 0 and std.mem.eql(u8, self.symbol(ctor.name), "Option.none"),
            else => false,
        };
    }

    fn checkProp(self: *Checker, prop_id: core.PropId, locals: *std.ArrayList(Binding), type_parameter_count: usize) std.mem.Allocator.Error!void {
        const index = @backingInt(prop_id);
        if (index >= self.module.propositions.items.len) {
            try self.errorAt(null, "invalid proposition id {d}", .{index});
            return;
        }
        const prop = self.module.propositions.items[index];
        const span = self.module.proposition_spans.items[index];
        switch (prop) {
            inline .eq, .neq => |equality| {
                // A nullary Option constructor needs the other operand's element type.
                const flipped = self.isEmptyOption(equality.lhs);
                const first = if (flipped) equality.rhs else equality.lhs;
                const second = if (flipped) equality.lhs else equality.rhs;
                const before = self.diagnostics.len();
                const first_ty = try self.infer(first, locals, type_parameter_count, null);
                const second_ty = try self.infer(second, locals, type_parameter_count, if (self.isEmptyOption(second)) first_ty else null);
                if (first_ty == null or second_ty == null) {
                    if (self.diagnostics.len() == before) try self.errorAt(span, "cannot determine compatible operand types for equality", .{});
                }
                if (first_ty) |a| if (second_ty) |b| if (!self.sameType(a, b) and !ranges.numericCompatible(self.module, a, b)) try self.typeMismatch(span, a, b, "equality");
            },
            .and_prop => |binary| {
                try self.checkProp(binary.lhs, locals, type_parameter_count);
                try self.checkProp(binary.rhs, locals, type_parameter_count);
            },
            .or_prop => |binary| {
                try self.checkProp(binary.lhs, locals, type_parameter_count);
                try self.checkProp(binary.rhs, locals, type_parameter_count);
            },
            .implies_prop => |binary| {
                try self.checkProp(binary.lhs, locals, type_parameter_count);
                const before = self.facts.items.len;
                defer self.facts.shrinkRetainingCapacity(before);
                try self.facts.append(self.allocator, .{ .condition = binary.lhs, .taken = true, .locals_len = locals.items.len });
                try self.checkProp(binary.rhs, locals, type_parameter_count);
            },
            .not_prop => |child| try self.checkProp(child, locals, type_parameter_count),
            .forall_prop => |quantifier| {
                const before = locals.items.len;
                for (quantifier.binders) |binder| {
                    try self.checkType(binder.ty, 0, span);
                    try locals.append(self.allocator, .{ .name = binder.name, .ty = binder.ty });
                }
                try self.checkProp(quantifier.body, locals, type_parameter_count);
                locals.items.len = before;
            },
            .term_bool => |expression| {
                const actual = try self.infer(expression, locals, type_parameter_count, null);
                if (actual) |ty| if (!self.sameType(ty, @fromBackingInt(@intCast(0)))) try self.typeMismatch(span, @fromBackingInt(@intCast(0)), ty, "boolean proposition");
            },
        }
    }

    fn instantiate(self: *Checker, ty: TypeId, decl: core.TypeDecl, args: []const TypeId, span: ?@import("../ir/span.zig").Span) std.mem.Allocator.Error!?TypeId {
        const index = @backingInt(ty);
        if (index >= self.module.types.items.len) return null;
        const node = self.module.types.items[index];
        if (node.kind == .parameter and node.param_index != null and node.param_index.? < args.len) return args[node.param_index.?];
        if (node.kind != .application) return ty;
        const nested_args = try self.allocator.alloc(TypeId, node.type_args.len);
        for (node.type_args, 0..) |arg, i| nested_args[i] = try self.instantiate(arg, decl, args, span) orelse return null;
        const nested_decl = node.decl orelse return null;
        return self.findApplication(nested_decl, nested_args);
    }

    fn findApplication(self: *const Checker, decl_index: usize, args: []const TypeId) ?TypeId {
        for (self.module.types.items, 0..) |node, i| {
            if (node.kind != .application or node.decl == null or node.decl.? != decl_index or node.type_args.len != args.len) continue;
            var matches = true;
            for (node.type_args, 0..) |arg, j| if (!self.sameType(arg, args[j])) {
                matches = false;
                break;
            };
            if (matches) return @fromBackingInt(@intCast(i));
        }
        return null;
    }

    fn typeForDeclaration(self: *const Checker, decl_index: usize) ?TypeId {
        for (self.module.types.items, 0..) |node, i| if (node.decl != null and node.decl.? == decl_index and node.type_args.len == 0) return @fromBackingInt(@intCast(i));
        return null;
    }

    fn lookup(self: *const Checker, locals: *const std.ArrayList(Binding), name: SymId) ?TypeId {
        var i = locals.items.len;
        while (i > 0) {
            i -= 1;
            if (locals.items[i].name == name) return locals.items[i].ty;
        }
        _ = self;
        return null;
    }

    fn findField(_: *const Checker, fields: []const core.Field, name: SymId) ?core.Field {
        for (fields) |field| if (field.name == name) return field;
        return null;
    }
    fn containsField(_: *const Checker, fields: []const core.FieldValue, name: SymId) bool {
        for (fields) |field| if (field.name == name) return true;
        return false;
    }
    fn sameType(self: *const Checker, lhs: TypeId, rhs: TypeId) bool {
        return self.sameTypeDepth(lhs, rhs, 0);
    }
    fn sameTypeDepth(self: *const Checker, lhs: TypeId, rhs: TypeId, depth: usize) bool {
        if (lhs == rhs) return true;
        if (depth >= 64) return false;
        const left_index = @backingInt(lhs);
        const right_index = @backingInt(rhs);
        if (left_index >= self.module.types.items.len or right_index >= self.module.types.items.len) return false;
        const left = self.module.types.items[left_index];
        const right = self.module.types.items[right_index];
        if (left.kind != right.kind) return false;
        switch (left.kind) {
            .builtin => return left.builtin != null and left.builtin == right.builtin and std.meta.eql(left.bounds, right.bounds),
            .parameter => return left.param_index != null and left.param_index == right.param_index,
            .application => {
                if (left.decl == null or right.decl == null or left.decl.? != right.decl.? or left.type_args.len != right.type_args.len) return false;
                for (left.type_args, 0..) |arg, i| if (!self.sameTypeDepth(arg, right.type_args[i], depth + 1)) return false;
                return true;
            },
            else => return left.decl != null and left.decl == right.decl,
        }
    }

    fn typeName(self: *const Checker, ty: TypeId) []const u8 {
        const index = @backingInt(ty);
        if (index >= self.module.types.items.len) return "<invalid>";
        const node = self.module.types.items[index];
        if (node.kind == .application and node.type_args.len != 0) return self.symbol(node.name);
        return self.symbol(node.name);
    }
    fn typeMismatch(self: *Checker, span: ?@import("../ir/span.zig").Span, expected: TypeId, actual: TypeId, context: []const u8) std.mem.Allocator.Error!void {
        try self.errorAt(span, "{s} has type '{s}', expected '{s}'", .{ context, self.typeName(actual), self.typeName(expected) });
    }
};

test "typechecker accepts typed record access and reports branch mismatch" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const balance = try module.intern("balance");
    const account = try module.intern("Account");
    const account_decl = try module.addTypeDecl(.{ .name = account, .kind = .record, .fields = try module.allocator().dupe(core.Field, &.{.{ .name = balance, .ty = @fromBackingInt(@intCast(1)) }}) });
    const account_type = try module.addType(.{ .name = account, .kind = .record, .decl = account_decl });
    const value = try module.intern("value");
    const signature = try module.addSignature(.{ .name = try module.intern("bad"), .params = try module.allocator().dupe(core.Param, &.{.{ .name = value, .ty = account_type }}), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const variable = try module.addExpression(.{ .variable = value });
    const bad_field = try module.addExpression(.{ .field_get = .{ .base = variable, .field = try module.intern("missing") } });
    try module.addDefinition(.{ .sig = signature, .body = bad_field, .role = .laws });
    try std.testing.expect(!try check(&module, &diagnostics));
    try std.testing.expect(diagnostics.len() > 0);
}

test "typechecker infers generic constructors and rejects non-exhaustive matches" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    var option_decl: ?u32 = null;
    for (module.type_decls.items, 0..) |declaration, i| if (std.mem.eql(u8, module.interner.get(declaration.name), "Option")) {
        option_decl = @intCast(i);
        break;
    };
    const option_name = try module.intern("Option");
    const option_app = try module.addType(.{ .name = option_name, .kind = .application, .decl = option_decl, .type_args = try module.allocator().dupe(TypeId, &.{@fromBackingInt(@intCast(1))}) });
    const some = try module.addExpression(.{ .constructor = .{ .name = try module.intern("some"), .args = try module.allocator().dupe(core.ExprId, &.{try module.addExpression(.{ .nat = 3 })}) } });
    const wrapped = try module.addSignature(.{ .name = try module.intern("wrapped"), .params = &.{}, .result = option_app, .role = .laws });
    try module.addDefinition(.{ .sig = wrapped, .body = some, .role = .laws });

    const bool_arg = try module.intern("flag");
    const true_ctor = try module.intern("true");
    const false_ctor = try module.intern("false");
    const value = try module.addExpression(.{ .variable = bool_arg });
    const yes = try module.addExpression(.{ .boolean = true });
    const no = try module.addExpression(.{ .boolean = false });
    const arms = try module.allocator().dupe(core.MatchArm, &.{.{ .pattern = .{ .constructor = .{ .name = true_ctor, .fields = &.{} } }, .value = yes }});
    _ = false_ctor;
    const match = try module.addExpression(.{ .match_expr = .{ .value = value, .arms = arms } });
    const matcher = try module.addSignature(.{ .name = try module.intern("only_true"), .params = try module.allocator().dupe(core.Param, &.{.{ .name = bool_arg, .ty = @fromBackingInt(@intCast(0)) }}), .result = @fromBackingInt(@intCast(0)), .role = .laws });
    try module.addDefinition(.{ .sig = matcher, .body = match, .role = .laws });
    _ = no;

    const natural = try module.intern("natural");
    const nat_sig = try module.addSignature(.{ .name = try module.intern("nested_nat"), .params = try module.allocator().dupe(core.Param, &.{.{ .name = natural, .ty = @fromBackingInt(@intCast(1)) }}), .result = @fromBackingInt(@intCast(1)), .role = .laws });
    const nat_value = try module.addExpression(.{ .variable = natural });
    const nat_zero = try module.addExpression(.{ .nat = 0 });
    const nested_arm = core.MatchArm{
        .pattern = .{ .constructor = .{ .name = try module.intern("Nat.succ"), .fields = try module.allocator().dupe(core.Pattern, &.{.{ .constructor = .{ .name = try module.intern("Nat.zero"), .fields = &.{} } }}) } },
        .value = nat_zero,
    };
    const zero_arm = core.MatchArm{ .pattern = .{ .constructor = .{ .name = try module.intern("Nat.zero"), .fields = &.{} } }, .value = nat_zero };
    const nat_match = try module.addExpression(.{ .match_expr = .{ .value = nat_value, .arms = try module.allocator().dupe(core.MatchArm, &.{ zero_arm, nested_arm }) } });
    try module.addDefinition(.{ .sig = nat_sig, .body = nat_match, .role = .laws });

    try std.testing.expect(!try check(&module, &diagnostics));
    var saw_missing_variant = false;
    var saw_nested_gap = false;
    for (diagnostics.slice()) |entry| {
        if (std.mem.indexOf(u8, entry.message, "missing constructor") != null) saw_missing_variant = true;
        if (std.mem.indexOf(u8, entry.message, "nested patterns") != null) saw_nested_gap = true;
    }
    try std.testing.expect(saw_missing_variant);
    try std.testing.expect(saw_nested_gap);
}

test "record with updates check replacement field type" {
    var module = try core.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    var diagnostics = diag.DiagnosticBag.init(module.allocator());
    const name = try module.intern("Account");
    const balance = try module.intern("balance");
    const decl = try module.addTypeDecl(.{ .name = name, .kind = .record, .fields = try module.allocator().dupe(core.Field, &.{.{ .name = balance, .ty = @fromBackingInt(@intCast(1)) }}) });
    const account = try module.addType(.{ .name = name, .kind = .record, .decl = decl });
    const input_name = try module.intern("account");
    const input = try module.addExpression(.{ .variable = input_name });
    const wrong = try module.addExpression(.{ .int = -1 });
    const update = try module.addExpression(.{ .record_with = .{ .base = input, .fields = try module.allocator().dupe(core.FieldValue, &.{.{ .name = balance, .value = wrong }}) } });
    const sig = try module.addSignature(.{ .name = try module.intern("bad_update"), .params = try module.allocator().dupe(core.Param, &.{.{ .name = input_name, .ty = account }}), .result = account, .role = .laws });
    try module.addDefinition(.{ .sig = sig, .body = update, .role = .laws });
    try std.testing.expect(!try check(&module, &diagnostics));
}
