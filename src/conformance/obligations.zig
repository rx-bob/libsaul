const std = @import("std");
const ir = @import("../ir/core.zig");
const Span = @import("../ir/span.zig").Span;
const Source = @import("../frontend/bundle.zig").Source;
const codec = @import("json_codec.zig");

pub const version: u32 = 1;

const Json = std.json.Value;
const Error = std.mem.Allocator.Error || error{UnsupportedObligation};
const Diagnostic = struct { node: []const u8, span: ?Span };

/// Translate the verified module into an acyclic, deterministic expression profile.
/// Verification and ownership of the returned bytes belong to the caller.
pub fn write(
    module: *const ir.CoreModule,
    machine: ir.MachineMetadata,
    sources: []const Source,
    allocator: std.mem.Allocator,
    writer: *std.Io.Writer,
) !void {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const identity = @import("coverage.zig").contractId(sources);
    var export_ir: Export = .{
        .contract_id = &identity,
        .allocator = arena.allocator(),
        .module = module,
        .machine = machine,
    };
    const value = export_ir.document() catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.UnsupportedObligation => {
            const problem = export_ir.diagnostic;
            const source = if (problem.span) |span|
                @import("../cli/render_json.zig").sourceFor(sources, span)
            else
                null;
            const location = if (source) |file| file.lines.location(problem.span.?.start) else null;
            return std.json.Stringify.value(.{
                .ok = false,
                .@"error" = "UnsupportedObligation",
                .node = problem.node,
                .file = if (source) |file| file.name else null,
                .line = if (location) |at| at.line else null,
                .column = if (location) |at| at.column else null,
            }, .{ .emit_null_optional_fields = false }, writer);
        },
    };
    try std.json.Stringify.value(value, .{}, writer);
}

const Export = struct {
    allocator: std.mem.Allocator,
    module: *const ir.CoreModule,
    machine: ir.MachineMetadata,
    contract_id: []const u8,
    diagnostic: Diagnostic = undefined,
    functions: std.json.ObjectMap = .empty,
    active: std.AutoHashMapUnmanaged(ir.FnId, void) = .empty,

    fn document(self: *Export) Error!Json {
        const machine_name = self.name(self.machine.name);
        // Inspect transition bodies first so an effect reports the statement that uses it.
        const init = try self.function(self.machine.init_fn, null);
        const step = try self.function(self.machine.step_fn, null);
        if (codec.world(self.module, self.machine)) |world| {
            const node = self.module.types.items[@backingInt(world.state_type)];
            return self.unsupported("world", self.module.type_decls.items[node.decl.?].span);
        }
        const state = self.module.types.items[@backingInt(self.machine.state_type)];
        const declaration = self.module.type_decls.items[state.decl.?];
        const fields = try self.members(declaration.fields, true, declaration.span);
        const action_type = self.module.types.items[@backingInt(self.machine.action_type)];
        const action_decl = self.module.type_decls.items[action_type.decl.?];
        const actions = try self.allocator.alloc(Json, action_decl.constructors.len);
        for (actions, action_decl.constructors) |*output, action| {
            const qualified = self.name(action.name);
            output.* = try self.object(.{
                .name = str(codec.shortName(qualified)),
                .constructor = str(qualified),
                .params = try self.members(action.fields, true, action.span orelse action_decl.span),
            });
        }
        const signature = self.module.signatures.items[@backingInt(self.machine.init_fn)];
        _ = try self.members(signature.params, true, signature.span);
        var invariants: std.json.Array = .init(self.allocator);
        for (self.module.laws.items) |law| {
            if (law.machine != self.machine.name) continue;
            const invariant = law.invariant orelse continue;
            try invariants.append(try self.object(.{
                .name = str(self.name(law.name)),
                .params = try self.members(law.binders, false, law.span),
                .body = try self.proposition(invariant.preservation_hypothesis, law.span),
            }));
        }
        return self.object(.{
            .ok = Json{ .bool = true },
            .version = Json{ .integer = version },
            .contract_id = str(self.contract_id),
            .machine = str(machine_name),
            .state = fields,
            .init = init,
            .step = step,
            .actions = Json{ .array = .fromOwnedSlice(self.allocator, actions) },
            .invariants = Json{ .array = invariants },
            .functions = Json{ .object = self.functions },
        });
    }

    fn object(self: *Export, fields: anytype) Error!Json {
        var result: std.json.ObjectMap = .empty;
        inline for (@typeInfo(@TypeOf(fields)).@"struct".field_names) |key| {
            try result.put(self.allocator, key, @field(fields, key));
        }
        return .{ .object = result };
    }

    fn str(value: []const u8) Json {
        return .{ .string = value };
    }

    fn name(self: *const Export, id: ir.SymId) []const u8 {
        return self.module.interner.get(id);
    }

    fn decimal(self: *Export, value: anytype) Error!Json {
        return str(try std.fmt.allocPrint(self.allocator, "{d}", .{value}));
    }

    fn unsupported(self: *Export, node: []const u8, span: ?Span) error{UnsupportedObligation} {
        self.diagnostic = .{ .node = node, .span = span };
        return error.UnsupportedObligation;
    }

    fn valueType(self: *Export, id: ir.TypeId, scalar_only: bool, fallback: ?Span) Error!Json {
        const index = @backingInt(id);
        const node = self.module.types.items[index];
        const kind = if (node.builtin) |scalar| switch (scalar) {
            .bool => "bool",
            .nat => "nat",
            .int => "int",
            .symbol => if (scalar_only) return self.unsupported("Symbol", fallback) else "symbol",
        } else if (scalar_only)
            return self.unsupported(self.name(node.name), self.module.type_spans.items[index] orelse fallback)
        else if (id == self.machine.state_type)
            "record"
        else if (id == self.machine.action_type)
            "action"
        else if (std.mem.eql(u8, self.name(node.name), "StepResult") and node.type_args.len == 1 and node.type_args[0] == self.machine.state_type)
            "result"
        else
            return self.unsupported(self.name(node.name), self.module.type_spans.items[index] orelse fallback);
        if (node.bounds) |bounds| return self.object(.{
            .kind = str(kind),
            .lower = try self.decimal(bounds.lower),
            .upper = try self.decimal(bounds.upper),
        });
        return self.object(.{ .kind = str(kind) });
    }

    fn members(self: *Export, entries: anytype, scalar_only: bool, fallback: ?Span) Error!Json {
        const output = try self.allocator.alloc(Json, entries.len);
        for (output, entries) |*value, entry| {
            value.* = try self.object(.{
                .name = str(self.name(entry.name)),
                .type = try self.valueType(entry.ty, scalar_only, fallback),
            });
        }
        return .{ .array = .fromOwnedSlice(self.allocator, output) };
    }

    fn function(self: *Export, id: ir.FnId, span: ?Span) Error!Json {
        const signature = self.module.signatures.items[@backingInt(id)];
        const function_name = self.name(signature.name);
        if (self.functions.get(function_name)) |cached| return cached;
        if (self.active.contains(id)) return self.unsupported("recursive call", span orelse signature.span);
        if (signature.type_params.len != 0) return self.unsupported("generic call", span orelse signature.span);
        try self.active.put(self.allocator, id, {});
        defer _ = self.active.remove(id);
        for (self.module.definitions.items) |definition| {
            if (definition.sig != id) continue;
            const body = definition.body orelse continue;
            const fallback = definition.span orelse signature.span orelse span;
            const translated = try self.expression(body, fallback);
            return self.object(.{
                .params = try self.members(signature.params, false, fallback),
                .result = try self.valueType(signature.result, false, fallback),
                .body = translated,
            });
        }
        return self.unsupported(function_name, span orelse signature.span);
    }

    fn call(self: *Export, id: ir.FnId, args: []const ir.ExprId, span: ?Span) Error!Json {
        const signature = self.module.signatures.items[@backingInt(id)];
        const function_name = self.name(signature.name);
        for (self.module.effects.items) |effect| {
            if (effect.function == id) return self.unsupported("effect call", span);
        }
        if (signature.role == .prelude) {
            const builtins = [_][]const u8{
                "Nat.+",    "Nat.-",   "Nat.*",                "Nat.==",               "Nat.<",                     "Nat.<=", "Nat.>",  "Nat.>=",
                "Int.+",    "Int.-",   "Int.*",                "Int.<",                "Int.<=",                    "Int.>",  "Int.>=", "Bool.not",
                "Bool.and", "Bool.or", "StepResult.accepted?", "StepResult.rejected?", ir.step_reject_successor_fn,
            };
            for (builtins) |builtin| {
                if (std.mem.eql(u8, function_name, builtin)) break;
            } else return self.unsupported(function_name, span);
        } else {
            const body = try self.function(id, span);
            try self.functions.put(self.allocator, function_name, body);
        }
        return self.object(.{
            .op = str("call"),
            .name = str(function_name),
            .args = try self.arguments(args, span),
        });
    }

    fn constructorName(self: *Export, id: ir.SymId, span: ?Span) Error!Json {
        const full = self.name(id);
        for ([_][]const u8{ "true", "false", "Nat.zero", "Nat.succ", "StepResult.accepted", "StepResult.rejected" }) |builtin| {
            if (std.mem.eql(u8, full, builtin)) return str(full);
        }
        const action = self.module.types.items[@backingInt(self.machine.action_type)];
        for (self.module.type_decls.items[action.decl.?].constructors) |ctor| {
            if (id == ctor.name) return str(full);
        }
        return self.unsupported(full, span);
    }

    fn pattern(self: *Export, node: ir.Pattern, span: ?Span) Error!Json {
        return switch (node) {
            .wildcard => self.object(.{ .op = str("wildcard") }),
            .bind => |id| self.object(.{ .op = str("bind"), .name = str(self.name(id)) }),
            .constructor => |ctor| blk: {
                const args = try self.allocator.alloc(Json, ctor.fields.len);
                for (args, ctor.fields) |*out, arg| out.* = try self.pattern(arg, span);
                break :blk self.object(.{
                    .op = str("construct"),
                    .name = try self.constructorName(ctor.name, span),
                    .args = Json{ .array = .fromOwnedSlice(self.allocator, args) },
                });
            },
        };
    }

    fn arguments(self: *Export, ids: []const ir.ExprId, span: ?Span) Error!Json {
        const values = try self.allocator.alloc(Json, ids.len);
        for (values, ids) |*out, id| out.* = try self.expression(id, span);
        return .{ .array = .fromOwnedSlice(self.allocator, values) };
    }

    fn fieldValues(self: *Export, fields: []const ir.FieldValue, span: ?Span) Error!Json {
        var values: std.json.ObjectMap = .empty;
        for (fields) |field| {
            try values.put(self.allocator, self.name(field.name), try self.expression(field.value, span));
        }
        return .{ .object = values };
    }

    fn expression(self: *Export, id: ir.ExprId, fallback: ?Span) Error!Json {
        const index = @backingInt(id);
        const span = self.module.expression_spans.items[index] orelse fallback;
        return switch (self.module.expressions.items[index]) {
            .variable => |symbol| self.object(.{ .op = str("var"), .name = str(self.name(symbol)) }),
            .nat => |value| self.object(.{ .op = str("nat"), .value = try self.decimal(value) }),
            .int => |value| self.object(.{ .op = str("int"), .value = try self.decimal(value) }),
            .boolean => |value| self.object(.{ .op = str("bool"), .value = Json{ .bool = value } }),
            .symbol => |value| self.object(.{ .op = str("symbol"), .value = str(self.name(value)) }),
            .constructor => |node| self.object(.{
                .op = str("construct"),
                .name = try self.constructorName(node.name, span),
                .args = try self.arguments(node.args, span),
            }),
            .record_init => |node| if (node.ty == self.machine.state_type)
                self.object(.{ .op = str("record"), .fields = try self.fieldValues(node.fields, span) })
            else
                self.unsupported("record", span),
            .record_with => |node| self.object(.{
                .op = str("with"),
                .base = try self.expression(node.base, span),
                .fields = try self.fieldValues(node.fields, span),
            }),
            .field_get => |node| self.object(.{
                .op = str("field"),
                .base = try self.expression(node.base, span),
                .name = str(self.name(node.field)),
            }),
            .call => |node| self.call(node.function, node.args, span),
            .let_bind => |node| self.object(.{
                .op = str("let"),
                .name = str(self.name(node.name)),
                .value = try self.expression(node.value, span),
                .body = try self.expression(node.body, span),
            }),
            .if_expr => |node| self.object(.{
                .op = str("if"),
                .condition = try self.proposition(node.condition, span),
                .then = try self.expression(node.then_expr, span),
                .@"else" = try self.expression(node.else_expr, span),
            }),
            .match_expr => |node| blk: {
                const arms = try self.allocator.alloc(Json, node.arms.len);
                for (arms, node.arms) |*out, arm| {
                    const at = arm.span orelse span;
                    out.* = try self.object(.{
                        .pattern = try self.pattern(arm.pattern, at),
                        .body = try self.expression(arm.value, at),
                    });
                }
                break :blk self.object(.{
                    .op = str("match"),
                    .value = try self.expression(node.value, span),
                    .arms = Json{ .array = .fromOwnedSlice(self.allocator, arms) },
                });
            },
            .choose => self.unsupported("choose", span),
            .expect_effect => self.unsupported("expect_effect", span),
        };
    }

    fn proposition(self: *Export, id: ir.PropId, fallback: ?Span) Error!Json {
        const index = @backingInt(id);
        const span = self.module.proposition_spans.items[index] orelse fallback;
        return switch (self.module.propositions.items[index]) {
            inline .eq, .neq => |node, tag| self.object(.{
                .op = str(@tagName(tag)),
                .lhs = try self.expression(node.lhs, span),
                .rhs = try self.expression(node.rhs, span),
            }),
            inline .and_prop, .or_prop, .implies_prop => |node, tag| self.object(.{
                .op = str(@tagName(tag)[0 .. @tagName(tag).len - "_prop".len]),
                .lhs = try self.proposition(node.lhs, span),
                .rhs = try self.proposition(node.rhs, span),
            }),
            .not_prop => |node| self.object(.{ .op = str("not"), .value = try self.proposition(node, span) }),
            .term_bool => |node| self.expression(node, span),
            .forall_prop => self.unsupported("forall", span),
        };
    }
};
