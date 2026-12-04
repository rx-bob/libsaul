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
