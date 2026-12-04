const std = @import("std");
const ir = @import("../ir/core.zig");

pub const Field = struct { name: ir.SymId, value: Value };
pub const Variant = struct { name: ir.SymId, args: []const Value };
pub const Big = std.math.big.int.Const;

pub const Value = union(enum) {
    nat: u64,
    int: i64,
    /// Arithmetic outside the unboxed ranges remains exact inside the evaluator.
    big_nat: Big,
    big_int: Big,
    boolean: bool,
    symbol: ir.SymId,
    record: []const Field,
    variant: Variant,

    /// Copies all backing storage into the supplied value arena.
    pub fn clone(value: Value, arena: *std.heap.ArenaAllocator) std.mem.Allocator.Error!Value {
        const allocator = arena.allocator();
        return switch (value) {
            .record => |fields| record: {
                const copy = try allocator.alloc(Field, fields.len);
                for (fields, copy) |entry, *out| {
                    out.* = .{ .name = entry.name, .value = try entry.value.clone(arena) };
                }
                break :record .{ .record = copy };
            },
            .variant => |variant| variant: {
                const copy = try allocator.alloc(Value, variant.args.len);
                for (variant.args, copy) |arg, *out| out.* = try arg.clone(arena);
                break :variant .{ .variant = .{ .name = variant.name, .args = copy } };
            },
            .big_nat, .big_int => |number| number: {
                var copy = number;
                copy.limbs = try allocator.dupe(std.math.big.Limb, number.limbs);
                break :number if (value == .big_nat) .{ .big_nat = copy } else .{ .big_int = copy };
            },
            else => value,
        };
    }

    pub fn fitsBounds(self: Value, bounds: ir.Bounds) bool {
        const value: i128 = switch (self) {
            .nat => |number| number,
            .int => |number| number,
            .big_nat, .big_int => |number| number.toInt(i128) catch return false,
            else => return false,
        };
        return bounds.contains(value);
    }

    pub fn field(self: Value, name: ir.SymId) ?Value {
        if (self != .record) return null;
        for (self.record) |entry| if (entry.name == name) return entry.value;
        return null;
    }

    pub fn eql(a: Value, b: Value) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .nat => |n| n == b.nat,
            .int => |n| n == b.int,
            .big_nat => |n| Big.order(n, b.big_nat) == .eq,
            .big_int => |n| Big.order(n, b.big_int) == .eq,
            .boolean => |value| value == b.boolean,
            .symbol => |value| value == b.symbol,
            .variant => |variant| blk: {
                if (variant.name != b.variant.name or variant.args.len != b.variant.args.len) break :blk false;
                for (variant.args, b.variant.args) |left, right| {
                    if (!left.eql(right)) break :blk false;
                }
                break :blk true;
            },
            .record => |fields| blk: {
                if (fields.len != b.record.len) break :blk false;
                for (fields) |entry| {
                    if (!entry.value.eql(b.field(entry.name) orelse break :blk false)) break :blk false;
                }
                break :blk true;
            },
        };
    }
};
