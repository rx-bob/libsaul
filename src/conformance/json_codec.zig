const std = @import("std");
const ir = @import("../ir/core.zig");
const eval = @import("../kernel/eval.zig");
const runtime = @import("../kernel/value.zig");
pub const Value = runtime.Value;

pub const Outcome = union(enum) {
    accepted: Value,
    rejected: struct { reason: ir.SymId, successor: ?Value = null },

    pub fn successor(self: Outcome) ?Value {
        return switch (self) {
            .accepted => |state| state,
            .rejected => |rejection| rejection.successor,
        };
    }
};
pub const Step = struct { action: Value, expected: Outcome, environment: bool = false };
pub const Trace = struct { init_args: []const Value, init_result: Outcome, steps: []const Step };
pub const Error = eval.Error || error{ InvalidJson, UnknownMachine, InvalidValue, InvalidOutcome, LiveWorldRequired, MissingMapKey, UnknownMapKey, WriteFailed };

pub fn machine(module: *const ir.CoreModule, name: []const u8) Error!ir.MachineMetadata {
    for (module.machines.items) |entry| {
        if (entry.world_owner == null and std.mem.eql(u8, module.interner.get(entry.name), name)) return entry;
    }
    return error.UnknownMachine;
}

pub fn world(module: *const ir.CoreModule, service: ir.MachineMetadata) ?ir.MachineMetadata {
    for (module.machines.items) |entry| {
        if (entry.world_owner == service.name) return entry;
    }
    return null;
}

pub fn initWorld(module: *const ir.CoreModule, evaluator: *eval.Evaluator, info: ir.MachineMetadata) Error!Value {
    const initial = try outcome(module, try evaluator.call(info.init_fn, &.{}));
    return switch (initial) {
        .accepted => |value| value,
        .rejected => error.InvalidOutcome,
    };
}

pub fn actionConstructors(module: *const ir.CoreModule, info: ir.MachineMetadata) Error![]const ir.Constructor {
    const node = module.types.items[@backingInt(info.action_type)];
    return module.type_decls.items[node.decl orelse return error.InvalidValue].constructors;
}

/// A trailing world field of the associated world type belongs to the model,
/// so public action inputs cannot supply or override its value.
pub fn wireFields(module: *const ir.CoreModule, info: ir.MachineMetadata, fields: []const ir.Field) []const ir.Field {
    if (fields.len == 0) return fields;
    const trailing = fields[fields.len - 1];
    if (!std.mem.eql(u8, module.interner.get(trailing.name), "world")) return fields;
    const associated = world(module, info) orelse return fields;
    return if (trailing.ty == associated.state_type) fields[0 .. fields.len - 1] else fields;
}

pub fn bindWorld(module: *const ir.CoreModule, allocator: std.mem.Allocator, info: ir.MachineMetadata, action: Value, world_state: ?Value) Error!Value {
    if (world(module, info) == null) return action;
    if (action != .variant) return error.InvalidValue;
    for (try actionConstructors(module, info)) |constructor| {
        if (constructor.name != action.variant.name) continue;
        if (wireFields(module, info, constructor.fields).len == constructor.fields.len) return action;
        const projection = world_state orelse return error.LiveWorldRequired;
        const args = try std.mem.concat(allocator, Value, &.{ action.variant.args, &.{projection} });
        return .{ .variant = .{ .name = action.variant.name, .args = args } };
    }
    return error.InvalidValue;
}

const SchemaMember = struct { name: []const u8, type: usize };
const SchemaEffect = struct { name: []const u8, parameters: []const SchemaMember, result_type: usize };
const SchemaConstructor = struct { name: []const u8, arguments: []const SchemaMember };
const SchemaType = struct {
    id: usize,
    kind: enum { scalar, record, sum, application, parameter, map },
    name: ?[]const u8 = null,
    parameters: ?[]const []const u8 = null,
    fields: ?[]const SchemaMember = null,
    constructors: ?[]const SchemaConstructor = null,
    declaration: ?usize = null,
    type_arguments: ?[]const usize = null,
    key_type: ?usize = null,
    value_type: ?usize = null,
    bounds: ?ir.Bounds = null,
    prelude: ?[]const u8 = null,
    index: ?u16 = null,
};

const MachineSchema = struct {
    allocator: std.mem.Allocator,
    module: *const ir.CoreModule,
    machine_info: ir.MachineMetadata,
    types: std.ArrayList(SchemaType) = .empty,
    declarations: std.AutoArrayHashMapUnmanaged(u32, usize) = .empty,

    fn declaration(self: *MachineSchema, decl: u32) Error!usize {
        if (self.declarations.get(decl)) |id| return id;
        const definition = self.module.type_decls.items[decl];
        const id = self.types.items.len;
        const name = self.module.interner.get(definition.name);
        const prelude = if (definition.role == .prelude and
            (std.mem.eql(u8, name, "Option") or std.mem.eql(u8, name, "Result"))) name else null;
        try self.types.append(self.allocator, .{
            .id = id,
            .kind = switch (definition.kind) {
                .record => .record,
                .sum => .sum,
                else => return error.InvalidValue,
            },
            .name = name,
            .prelude = prelude,
        });
        try self.declarations.put(self.allocator, decl, id);
        return id;
    }

    fn typeRef(self: *MachineSchema, ty: ir.TypeId, owner: ?usize) Error!usize {
        const node = self.module.types.items[@backingInt(ty)];
        const next_id = self.types.items.len;
        const entry: SchemaType = switch (node.kind) {
            .record, .sum => return self.declaration(node.decl orelse return error.InvalidValue),
            .builtin => .{ .id = next_id, .kind = .scalar, .name = self.module.interner.get(node.name), .bounds = node.bounds },
            .parameter => .{
                .id = next_id,
                .kind = .parameter,
                .declaration = owner orelse return error.InvalidValue,
                .index = node.param_index orelse return error.InvalidValue,
            },
            .application => entry: {
                if (ir.mapType(self.module, ty)) |map| {
                    const key = try self.typeRef(map.key, owner);
                    const value = try self.typeRef(map.value, owner);
                    break :entry .{
                        .id = self.types.items.len,
                        .kind = .map,
                        .key_type = key,
                        .value_type = value,
                    };
                }
                const decl = try self.declaration(node.decl orelse return error.InvalidValue);
                const args = try self.allocator.alloc(usize, node.type_args.len);
                for (node.type_args, args) |arg, *id| id.* = try self.typeRef(arg, owner);
                break :entry .{
                    .id = self.types.items.len,
                    .kind = .application,
                    .declaration = decl,
                    .type_arguments = args,
                };
            },
        };
        for (self.types.items) |existing| {
            if (existing.kind != entry.kind or existing.declaration != entry.declaration or existing.index != entry.index or
                existing.key_type != entry.key_type or existing.value_type != entry.value_type or
                !std.meta.eql(existing.bounds, entry.bounds)) continue;
            if (!std.mem.eql(u8, existing.name orelse "", entry.name orelse "")) continue;
            if (!std.mem.eql(usize, existing.type_arguments orelse &.{}, entry.type_arguments orelse &.{})) continue;
            if (entry.type_arguments) |args| self.allocator.free(args);
            return existing.id;
        }
        try self.types.append(self.allocator, entry);
        return entry.id;
    }

    fn members(self: *MachineSchema, items: anytype, owner: ?usize) Error![]const SchemaMember {
        const result = try self.allocator.alloc(SchemaMember, items.len);
        for (items, result) |item, *member| {
            member.* = .{ .name = self.module.interner.get(item.name), .type = try self.typeRef(item.ty, owner) };
        }
        return result;
    }

    fn effects(self: *MachineSchema) Error![]const SchemaEffect {
        var result: std.ArrayList(SchemaEffect) = .empty;
        const result_name = self.module.interner.find("result");
        for (self.module.effects.items) |effect| {
            if (effect.owner != self.machine_info.name) continue;
            const signature = self.module.signatures.items[@backingInt(effect.function)];
            const wrapper_type = self.module.types.items[@backingInt(signature.result)];
            const wrapper = self.module.type_decls.items[wrapper_type.decl orelse return error.InvalidValue];
            const reply = for (wrapper.fields) |member| {
                if (member.name == result_name) break member.ty;
            } else return error.InvalidValue;
            try result.append(self.allocator, .{
                .name = self.module.interner.get(effect.name),
                .parameters = try self.members(signature.params[1..], null),
                .result_type = try self.typeRef(reply, null),
            });
        }
        return result.items;
    }

    fn completeDeclarations(self: *MachineSchema) Error!void {
        var index: usize = 0;
        while (index < self.declarations.count()) : (index += 1) {
            const decl_index = self.declarations.keys()[index];
            const decl = self.module.type_decls.items[decl_index];
            const id = self.declarations.values()[index];
            const params = try self.allocator.alloc([]const u8, decl.params.len);
            for (decl.params, params) |param, *name| name.* = self.module.interner.get(param.name);
            self.types.items[id].parameters = params;
            switch (decl.kind) {
                .record => {
                    const fields = try self.members(decl.fields, id);
                    self.types.items[id].fields = fields;
                },
                .sum => {
                    const constructors = try self.allocator.alloc(SchemaConstructor, decl.constructors.len);
                    const action_type = self.module.types.items[@backingInt(self.machine_info.action_type)];
                    for (decl.constructors, constructors) |ctor, *dest| {
                        const fields = if (action_type.decl == decl_index)
                            wireFields(self.module, self.machine_info, ctor.fields)
                        else
                            ctor.fields;
                        dest.* = .{
                            .name = shortName(self.module.interner.get(ctor.name)),
                            .arguments = try self.members(fields, id),
                        };
                    }
                    self.types.items[id].constructors = constructors;
                },
                else => unreachable,
            }
        }
    }
};

pub fn describeMachineJson(module: *const ir.CoreModule, allocator: std.mem.Allocator, name: []const u8, writer: *std.Io.Writer) Error!void {
    const info = try machine(module, name);
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    var schema = MachineSchema{ .allocator = arena.allocator(), .module = module, .machine_info = info };
    const init = try schema.members(module.signatures.items[@backingInt(info.init_fn)].params, null);
    const state_id = try schema.typeRef(info.state_type, null);
    const action_id = try schema.typeRef(info.action_type, null);
    const world_id = if (world(module, info)) |associated| try schema.typeRef(associated.state_type, null) else null;
    const effects = try schema.effects();
    const action_type = module.types.items[@backingInt(info.action_type)];
    const actions = module.type_decls.items[action_type.decl orelse return error.InvalidValue].constructors;
    const targets = try @import("premise.zig").compile(module, arena.allocator(), info, actions);
    const target_names = try arena.allocator().alloc([]const u8, targets.len);
    for (targets, target_names) |target, *target_name| target_name.* = module.interner.get(target.law.name);
    try schema.completeDeclarations();
    std.json.Stringify.value(.{
        .ok = true,
        .schema_version = .{ .major = @as(u32, 1), .minor = @as(u32, 7) },
        .has_choice = info.has_choice,
        .machine = module.interner.get(info.name),
        .init = init,
        .state_type = state_id,
        .action_type = action_id,
        .world_type = world_id,
        .effects = effects,
        .coverage_targets = target_names,
        .types = schema.types.items,
    }, .{ .emit_null_optional_fields = false }, writer) catch return error.WriteFailed;
}

pub fn shortName(name: []const u8) []const u8 {
    return if (std.mem.lastIndexOfScalar(u8, name, '.')) |dot| name[dot + 1 ..] else name;
}

pub fn outcome(module: *const ir.CoreModule, value: Value) Error!Outcome {
    if (value != .variant) return error.InvalidOutcome;
    const variant = shortName(module.interner.get(value.variant.name));
    const args = value.variant.args;
    if (std.mem.eql(u8, variant, "accepted") and args.len == 1) return .{ .accepted = args[0] };
    if (std.mem.eql(u8, variant, "rejected") and (args.len == 1 or args.len == 2) and args[0] == .symbol)
        return .{ .rejected = .{ .reason = args[0].symbol, .successor = if (args.len == 2) args[1] else null } };
    return error.InvalidOutcome;
}

pub fn writeValue(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: std.mem.Allocator, value: Value) Error!void {
    switch (value) {
        .nat => |n| try json.write(n),
        .int => |n| try json.write(n),
        .big_nat, .big_int => |n| {
            const number = try n.toStringAlloc(allocator, 10, .lower);
            defer allocator.free(number);
            try json.beginWriteRaw();
            try json.writer.writeAll(number);
            json.endWriteRaw();
        },
        .boolean => |flag| try json.write(flag),
        .symbol => |id| {
            try json.beginObject();
            try json.objectField("$sym");
            try json.write(module.interner.get(id));
            try json.endObject();
        },
        .record => |fields| {
            try json.beginObject();
            for (fields) |entry| {
                try json.objectField(module.interner.get(entry.name));
                try writeValue(json, module, allocator, entry.value);
            }
            try json.endObject();
        },
        .variant => |variant| {
            try json.beginObject();
            try json.objectField("$variant");
            try json.write(shortName(module.interner.get(variant.name)));
            try json.objectField("$args");
            try writeValues(json, module, allocator, variant.args);
            try json.endObject();
        },
    }
}

pub fn writeValues(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: std.mem.Allocator, values: []const Value) Error!void {
    try json.beginArray();
    for (values) |value| try writeValue(json, module, allocator, value);
    try json.endArray();
}

fn writeOutcome(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: std.mem.Allocator, result: Outcome) Error!void {
    try json.beginObject();
    try json.objectField("status");
    try json.write(@tagName(result));
    switch (result) {
        .accepted => |state| {
            try json.objectField("state");
            try writeValue(json, module, allocator, state);
        },
        .rejected => |rejection| {
            try json.objectField("reason");
            try json.write(module.interner.get(rejection.reason));
            if (rejection.successor) |state| {
                try json.objectField("state");
                try writeValue(json, module, allocator, state);
            }
        },
    }
    try json.endObject();
}

pub fn writeAction(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: std.mem.Allocator, action: Value) Error!void {
    if (action != .variant) return error.InvalidValue;
    try json.beginObject();
    try json.objectField("name");
    try json.write(shortName(module.interner.get(action.variant.name)));
    try json.objectField("args");
    try writeValues(json, module, allocator, action.variant.args);
    try json.endObject();
}

pub fn writeTrace(json: *std.json.Stringify, module: *const ir.CoreModule, allocator: std.mem.Allocator, trace: Trace) Error!void {
    try json.beginObject();
    try json.objectField("init_args");
    try writeValues(json, module, allocator, trace.init_args);
    try json.objectField("init_result");
    try writeOutcome(json, module, allocator, trace.init_result);
    try json.objectField("steps");
    try json.beginArray();
    for (trace.steps) |step| {
        try json.beginObject();
        try json.objectField("action");
        try writeAction(json, module, allocator, step.action);
        if (step.environment) {
            try json.objectField("environment");
            try json.write(true);
        }
        try json.objectField("expected");
        try writeOutcome(json, module, allocator, step.expected);
        try json.endObject();
    }
    try json.endArray();
    try json.endObject();
}

pub fn encodeTrace(allocator: std.mem.Allocator, module: *const ir.CoreModule, trace: Trace) Error![]u8 {
    var output: std.Io.Writer.Allocating = .init(allocator);
    errdefer output.deinit();
    var json: std.json.Stringify = .{ .writer = &output.writer };
    try writeTrace(&json, module, allocator, trace);
    return output.toOwnedSlice();
}

pub const Parameters = struct { args: []const ir.TypeId, parent: ?*const Parameters };
pub const TypeReference = struct { id: ir.TypeId, parameters: ?*const Parameters = null };

pub fn parse(allocator: std.mem.Allocator, input: []const u8) Error!std.json.Value {
    return std.json.parseFromSliceLeaky(std.json.Value, allocator, input, .{
        .parse_numbers = false,
        .duplicate_field_behavior = .@"error",
    }) catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.InvalidJson,
    };
}

pub fn decodeValue(module: *ir.CoreModule, allocator: std.mem.Allocator, id: ir.TypeId, json: std.json.Value) Error!Value {
    return decode(module, allocator, .{ .id = id }, json, 0);
}

fn decode(module: *ir.CoreModule, allocator: std.mem.Allocator, ref: TypeReference, json: std.json.Value, depth: usize) Error!Value {
    if (depth >= 256 or @backingInt(ref.id) >= module.types.items.len) return error.InvalidValue;
    const ty = module.types.items[@backingInt(ref.id)];
    if (ty.kind == .parameter) {
        const scope = ref.parameters orelse return error.InvalidValue;
        const index = ty.param_index orelse return error.InvalidValue;
        if (index >= scope.args.len) return error.InvalidValue;
        return decode(module, allocator, .{ .id = scope.args[index], .parameters = scope.parent }, json, depth + 1);
    }
    if (ty.builtin) |builtin| {
        const value: Value = switch (builtin) {
            .bool => if (json == .bool) .{ .boolean = json.bool } else return error.InvalidValue,
            .nat => try parseNumber(json, true, allocator),
            .int => try parseNumber(json, false, allocator),
            .symbol => blk: {
                const symbol = try field(json, "$sym");
                if (symbol != .string or json.object.count() != 1) return error.InvalidValue;
                break :blk .{ .symbol = try module.intern(symbol.string) };
            },
        };
        if (ty.bounds) |bounds| if (!value.fitsBounds(bounds)) return error.NumericOutOfBounds;
        return value;
    }
    if (ir.mapType(module, ref.id)) |map| {
        const keys = ir.mapKeys(module, map.key) orelse return error.InvalidValue;
        if (json != .object) return error.InvalidValue;
        var known: usize = 0;
        for (keys) |key| {
            const name = ir.mapKeyName(module, key.name) orelse return error.InvalidValue;
            if (json.object.contains(module.interner.get(name))) known += 1;
        }
        if (known != json.object.count()) return error.UnknownMapKey;
        if (known != keys.len) return error.MissingMapKey;
        const fields = try allocator.alloc(runtime.Field, keys.len);
        for (keys, fields) |key, *entry| {
            const name = ir.mapKeyName(module, key.name) orelse return error.InvalidValue;
            const input = json.object.get(module.interner.get(name)).?;
            entry.* = .{
                .name = name,
                .value = try decode(module, allocator, .{ .id = map.value, .parameters = ref.parameters }, input, depth + 1),
            };
        }
        return .{ .record = fields };
    }
    const declaration_id = ty.decl orelse return error.InvalidValue;
    if (declaration_id >= module.type_decls.items.len) return error.InvalidValue;
    const declaration = module.type_decls.items[declaration_id];
    const scope: Parameters = .{ .args = ty.type_args, .parent = ref.parameters };
    const parameters = if (ty.kind == .application) &scope else ref.parameters;
    return switch (declaration.kind) {
        .record => blk: {
            if (json != .object or json.object.count() != declaration.fields.len) break :blk error.InvalidValue;
            const fields = try allocator.alloc(runtime.Field, declaration.fields.len);
            for (declaration.fields, fields) |entry, *out| {
                const item = try field(json, module.interner.get(entry.name));
                out.* = .{ .name = entry.name, .value = try decode(module, allocator, .{ .id = entry.ty, .parameters = parameters }, item, depth + 1) };
            }
            break :blk .{ .record = fields };
        },
        .sum => variant: {
            if (json != .object or json.object.count() != 2) break :variant error.InvalidValue;
            break :variant decodeVariant(module, allocator, declaration, parameters, try field(json, "$variant"), try field(json, "$args"), depth);
        },
        else => error.InvalidValue,
    };
}

fn decodeVariant(module: *ir.CoreModule, allocator: std.mem.Allocator, declaration: ir.TypeDecl, parameters: ?*const Parameters, name: std.json.Value, args: std.json.Value, depth: usize) Error!Value {
    if (name != .string or args != .array) return error.InvalidValue;
    for (declaration.constructors) |ctor| {
        if (!std.mem.eql(u8, name.string, shortName(module.interner.get(ctor.name)))) continue;
        const inputs = args.array.items;
        const has_successor = std.mem.eql(u8, module.interner.get(ctor.name), "StepResult.rejected") and inputs.len == 2;
        if (!has_successor and inputs.len != ctor.fields.len) return error.InvalidValue;
        const values = try allocator.alloc(Value, inputs.len);
        for (ctor.fields, inputs[0..ctor.fields.len], values[0..ctor.fields.len]) |entry, input, *out| {
            out.* = try decode(module, allocator, .{ .id = entry.ty, .parameters = parameters }, input, depth + 1);
        }
        if (has_successor) {
            const scope = parameters orelse return error.InvalidValue;
            if (scope.args.len != 1) return error.InvalidValue;
            values[1] = try decode(module, allocator, .{ .id = scope.args[0], .parameters = scope.parent }, inputs[1], depth + 1);
        }
        return .{ .variant = .{ .name = ctor.name, .args = values } };
    }
    return error.InvalidValue;
}

fn parseNumber(json: std.json.Value, natural: bool, allocator: std.mem.Allocator) Error!Value {
    if (json == .integer) {
        if (!natural) return .{ .int = json.integer };
        return .{ .nat = std.math.cast(u64, json.integer) orelse return error.InvalidValue };
    }
    if (json != .number_string) return error.InvalidValue;
    const text = json.number_string;
    const digits = if (text.len != 0 and text[0] == '-') text[1..] else text;
    if (digits.len == 0) return error.InvalidValue;
    for (digits) |digit| if (!std.ascii.isDigit(digit)) return error.InvalidValue;
    if (natural) {
        if (std.fmt.parseUnsigned(u64, text, 10)) |n| return .{ .nat = n } else |err| {
            if (err != error.Overflow) return error.InvalidValue;
        }
    } else {
        if (std.fmt.parseInt(i64, text, 10)) |n| return .{ .int = n } else |err| {
            if (err != error.Overflow) return error.InvalidValue;
        }
    }
    var number = try std.math.big.int.Managed.init(allocator);
    errdefer number.deinit();
    number.setString(10, text) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.InvalidValue,
    };
    return if (natural) .{ .big_nat = number.toConst() } else .{ .big_int = number.toConst() };
}

pub const Observation = union(enum) {
    accepted: Value,
    rejected: struct { reason: ?[]const u8, state: ?Value },
    host_crash,
};

pub fn decodeObservation(module: *ir.CoreModule, allocator: std.mem.Allocator, info: ir.MachineMetadata, json: std.json.Value, action: bool) Error!Observation {
    const status = try field(json, "status");
    if (status != .string) return error.InvalidValue;
    if (std.mem.eql(u8, status.string, "accepted")) {
        if (json.object.count() != 2) return error.InvalidValue;
        return .{ .accepted = try decodeValue(module, allocator, info.state_type, try field(json, "state")) };
    }
    if (std.mem.eql(u8, status.string, "host_crash")) {
        return if (json.object.count() == 1) .host_crash else error.InvalidValue;
    }
    if (std.mem.eql(u8, status.string, "rejected")) {
        const reason = json.object.get("reason");
        const state = json.object.get("state");
        if ((state != null) != action) return error.InvalidValue;
        const expected_count: usize = 1 + @as(usize, @intFromBool(reason != null)) + @as(usize, @intFromBool(action));
        if (json.object.count() != expected_count) return error.InvalidValue;
        return .{ .rejected = .{
            .reason = if (reason) |value| if (value == .string) value.string else return error.InvalidValue else null,
            .state = if (state) |value| try decodeValue(module, allocator, info.state_type, value) else null,
        } };
    }
    return error.InvalidValue;
}

pub fn stringArray(allocator: std.mem.Allocator, json: std.json.Value) Error![]const []const u8 {
    if (json != .array) return error.InvalidValue;
    const values = try allocator.alloc([]const u8, json.array.items.len);
    for (json.array.items, values) |entry, *value| {
        if (entry != .string) return error.InvalidValue;
        value.* = entry.string;
    }
    return values;
}

pub fn unsigned(json: std.json.Value) Error!u32 {
    if (json != .number_string) return error.InvalidValue;
    for (json.number_string) |digit| if (!std.ascii.isDigit(digit)) return error.InvalidValue;
    return std.fmt.parseUnsigned(u32, json.number_string, 10) catch error.InvalidValue;
}

pub fn field(json: std.json.Value, key: []const u8) Error!std.json.Value {
    if (json != .object) return error.InvalidValue;
    return json.object.get(key) orelse error.InvalidValue;
}

pub fn decodeArgs(module: *ir.CoreModule, allocator: std.mem.Allocator, machine_info: ir.MachineMetadata, json: std.json.Value) Error![]const Value {
    const params = module.signatures.items[@backingInt(machine_info.init_fn)].params;
    if (json != .array or json.array.items.len != params.len) return error.InvalidValue;
    const values = try allocator.alloc(Value, params.len);
    for (params, json.array.items, values) |parameter, item, *result| {
        result.* = try decodeValue(module, allocator, parameter.ty, item);
    }
    return values;
}

pub fn decodeAction(module: *ir.CoreModule, allocator: std.mem.Allocator, machine_info: ir.MachineMetadata, json: std.json.Value) Error!Value {
    const name = try field(json, "name");
    const args = try field(json, "args");
    if (json.object.count() != 2 or name != .string or args != .array) return error.InvalidValue;
    for (try actionConstructors(module, machine_info)) |constructor| {
        if (!std.mem.eql(u8, shortName(module.interner.get(constructor.name)), name.string)) continue;
        const fields = wireFields(module, machine_info, constructor.fields);
        if (args.array.items.len != fields.len) return error.InvalidValue;
        const values = try allocator.alloc(Value, fields.len);
        for (fields, args.array.items, values) |parameter, item, *value| {
            value.* = try decodeValue(module, allocator, parameter.ty, item);
        }
        return .{ .variant = .{ .name = constructor.name, .args = values } };
    }
    return error.InvalidValue;
}

pub fn validateTraceInputs(module: *ir.CoreModule, allocator: std.mem.Allocator, name: []const u8, input: []const u8, writer: *std.Io.Writer) Error!void {
    const service = try machine(module, name);
    const trace = try parse(allocator, input);
    const init = try field(trace, "init_args");
    const steps = try field(trace, "steps");
    if (steps != .array) return error.InvalidValue;
    _ = decodeArgs(module, allocator, service, init) catch |err| return writeTraceInputError(writer, err, 0);
    for (steps.array.items, 1..) |step, index| {
        const action = field(step, "action") catch |err| return writeTraceInputError(writer, err, index);
        const info = if (step.object.get("environment")) |environment| machine_info: {
            if (environment != .bool or !environment.bool) return writeTraceInputError(writer, error.InvalidValue, index);
            break :machine_info world(module, service) orelse return writeTraceInputError(writer, error.InvalidValue, index);
        } else service;
        _ = decodeAction(module, allocator, info, action) catch |err| return writeTraceInputError(writer, err, index);
    }
    writer.writeAll("{\"ok\":true}") catch return error.WriteFailed;
}

fn writeTraceInputError(writer: *std.Io.Writer, err: Error, step: usize) Error!void {
    std.json.Stringify.value(.{ .ok = false, .@"error" = @errorName(err), .step = step }, .{}, writer) catch return error.WriteFailed;
}

pub fn evalMachineInitJson(module: *ir.CoreModule, allocator: std.mem.Allocator, name: []const u8, input: []const u8, writer: *std.Io.Writer) Error!void {
    const info = try machine(module, name);
    const args = try decodeArgs(module, allocator, info, try parse(allocator, input));
    var evaluator = eval.Evaluator.init(module, allocator);
    const result = try outcome(module, try evaluator.call(info.init_fn, args));
    var json: std.json.Stringify = .{ .writer = writer };
    try writeOutcome(&json, module, allocator, result);
}

pub fn evalMachineStepJson(module: *ir.CoreModule, allocator: std.mem.Allocator, name: []const u8, state_input: []const u8, action_input: []const u8, writer: *std.Io.Writer) Error!void {
    const info = try machine(module, name);
    const state = try decodeValue(module, allocator, info.state_type, try parse(allocator, state_input));
    const input = try decodeAction(module, allocator, info, try parse(allocator, action_input));
    const action = try bindWorld(module, allocator, info, input, null);
    var evaluator = eval.Evaluator.init(module, allocator);
    const result = try outcome(module, try evaluator.call(info.step_fn, &.{ state, action }));
    var json: std.json.Stringify = .{ .writer = writer };
    try writeOutcome(&json, module, allocator, result);
}

test "canonical JSON preserves full Nat range and wider intermediates" {
    var memory = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer memory.deinit();
    var module = try ir.CoreModule.init(std.testing.allocator);
    defer module.deinit();
    const allocator = memory.allocator();
    for ([_][]const u8{ "0", "18446744073709551615", "18446744073709551616" }) |literal| {
        var output: std.Io.Writer.Allocating = .init(allocator);
        var json: std.json.Stringify = .{ .writer = &output.writer };
        const value = try decodeValue(&module, allocator, @fromBackingInt(@intCast(1)), try parse(allocator, literal));
        try writeValue(&json, &module, allocator, value);
        try std.testing.expectEqualStrings(literal, output.written());
    }
    try std.testing.expectError(error.InvalidJson, parse(allocator, "[broken]"));
}
