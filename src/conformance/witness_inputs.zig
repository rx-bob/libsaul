const std = @import("std");
const ir = @import("../ir/core.zig");
const codec = @import("json_codec.zig");
const runtime = @import("../kernel/value.zig");
const Value = runtime.Value;
const Allocator = std.mem.Allocator;

/// Deterministic bounded Cartesian enumeration in declaration order.
pub const Inputs = struct {
    module: *const ir.CoreModule,
    allocator: Allocator,
    limit: usize,
    edges: []const Value,

    pub const Product = struct {
        domains: []const []const Value,
        count: usize,

        pub fn at(self: Product, allocator: Allocator, index: usize) Allocator.Error![]const Value {
            const tuple = try allocator.alloc(Value, self.domains.len);
            var position = self.domains.len;
            var ordinal = index;
            while (position > 0) {
                position -= 1;
                const domain = self.domains[position];
                tuple[position] = domain[ordinal % domain.len];
                ordinal /= domain.len;
            }
            return tuple;
        }
    };

    pub fn product(self: Inputs, fields: anytype, scope: ?*const codec.Parameters, depth: usize) Allocator.Error!Product {
        const domains = try self.allocator.alloc([]const Value, fields.len);
        var count: usize = @min(self.limit, 1);
        for (fields, domains) |field, *domain| {
            domain.* = try self.values(.{ .id = field.ty, .parameters = scope }, depth + 1);
            count = @min(self.limit, count *| domain.len);
        }
        return .{ .domains = domains, .count = count };
    }

    pub fn tuples(self: Inputs, fields: anytype, scope: ?*const codec.Parameters, depth: usize) Allocator.Error![]const []const Value {
        const combinations = try self.product(fields, scope, depth);
        const result = try self.allocator.alloc([]const Value, combinations.count);
        for (result, 0..) |*tuple, index| tuple.* = try combinations.at(self.allocator, index);
        return result;
    }

    fn values(self: Inputs, reference: codec.TypeReference, depth: usize) Allocator.Error![]const Value {
        if (depth >= 8 or self.limit == 0) return &.{};
        const ty = self.module.types.items[@backingInt(reference.id)];
        if (ty.kind == .parameter) {
            const scope = reference.parameters orelse return &.{};
            const index = ty.param_index orelse return &.{};
            if (index >= scope.args.len) return &.{};
            return self.values(.{ .id = scope.args[index], .parameters = scope.parent }, depth + 1);
        }
        var result: std.ArrayList(Value) = .empty;
        if (ty.builtin) |scalar| {
            switch (scalar) {
                .bool => {
                    try self.push(&result, .{ .boolean = false });
                    try self.push(&result, .{ .boolean = true });
                },
                .nat => {
                    try self.push(&result, .{ .nat = 0 });
                    try self.push(&result, .{ .nat = 1 });
                    for (self.edges) |edge| if (edge == .nat) {
                        try self.push(&result, edge);
                        try self.push(&result, .{ .nat = edge.nat -| 1 });
                        try self.push(&result, .{ .nat = edge.nat +| 1 });
                    };
                    for (self.module.expressions.items) |expr| if (expr == .nat) {
                        try self.push(&result, .{ .nat = expr.nat });
                    };
                    try self.push(&result, .{ .nat = 2 });
                    try self.push(&result, .{ .nat = std.math.maxInt(u64) });
                },
                .int => {
                    for ([_]i64{ 0, 1, -1 }) |number| try self.push(&result, .{ .int = number });
                    for (self.edges) |edge| if (edge == .int) {
                        try self.push(&result, edge);
                        try self.push(&result, .{ .int = edge.int -| 1 });
                        try self.push(&result, .{ .int = edge.int +| 1 });
                    };
                    for (self.module.expressions.items) |expr| if (expr == .int) {
                        try self.push(&result, .{ .int = expr.int });
                    };
                    try self.push(&result, .{ .int = std.math.minInt(i64) });
                    try self.push(&result, .{ .int = std.math.maxInt(i64) });
                },
                .symbol => {
                    for (self.module.expressions.items) |expr| if (expr == .symbol)
                        try self.push(&result, .{ .symbol = expr.symbol });
                    if (result.items.len == 0) try self.push(&result, .{ .symbol = self.module.interner.find("Symbol").? });
                },
            }
            return result.items;
        }

        if (ir.mapType(self.module, reference.id)) |map| {
            const keys = ir.mapKeys(self.module, map.key) orelse return &.{};
            const fields = try self.allocator.alloc(ir.Field, keys.len);
            for (fields, keys) |*field, key| {
                field.* = .{ .name = ir.mapKeyName(self.module, key.name) orelse return &.{}, .ty = map.value };
            }
            return self.records(fields, reference.parameters, depth);
        }

        const declaration = self.module.type_decls.items[ty.decl orelse return &.{}];
        const scope: codec.Parameters = .{ .args = ty.type_args, .parent = reference.parameters };
        const parameters = if (ty.kind == .application) &scope else reference.parameters;
        switch (declaration.kind) {
            .record => return self.records(declaration.fields, parameters, depth),
            .sum => outer: for (declaration.constructors) |constructor| {
                for (try self.tuples(constructor.fields, parameters, depth)) |arguments| {
                    try result.append(self.allocator, .{ .variant = .{ .name = constructor.name, .args = arguments } });
                    if (result.items.len == self.limit) break :outer;
                }
            },
            else => {},
        }
        return result.items;
    }

    fn records(self: Inputs, definitions: []const ir.Field, scope: ?*const codec.Parameters, depth: usize) Allocator.Error![]const Value {
        const combinations = try self.product(definitions, scope, depth);
        const result = try self.allocator.alloc(Value, combinations.count);
        for (result, 0..) |*value, index| {
            const members = try combinations.at(self.allocator, index);
            const fields = try self.allocator.alloc(runtime.Field, definitions.len);
            for (fields, definitions, members) |*field, definition, member|
                field.* = .{ .name = definition.name, .value = member };
            value.* = .{ .record = fields };
        }
        return result;
    }

    fn push(self: Inputs, values_list: *std.ArrayList(Value), value: Value) Allocator.Error!void {
        if (values_list.items.len == self.limit) return;
        for (values_list.items) |previous| if (previous.eql(value)) return;
        try values_list.append(self.allocator, value);
    }
};
