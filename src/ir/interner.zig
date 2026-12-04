const std = @import("std");

pub const SymId = enum(u32) { _ };

const StringRange = struct { start: u32, len: u32 };
const Bucket = std.ArrayList(SymId);

/// Wyhash-indexed identifier table. Text lives once in a contiguous byte pool;
/// bucket comparisons resolve 64-bit hash collisions before returning an id.
pub const Interner = struct {
    allocator: std.mem.Allocator,
    text: std.ArrayList(u8) = .empty,
    ranges: std.ArrayList(StringRange) = .empty,
    buckets: std.AutoHashMap(u64, Bucket),

    pub fn init(allocator: std.mem.Allocator) Interner {
        return .{ .allocator = allocator, .buckets = std.AutoHashMap(u64, Bucket).init(allocator) };
    }

    pub fn intern(self: *Interner, value: []const u8) std.mem.Allocator.Error!SymId {
        return self.internHashed(value, std.hash.Wyhash.hash(0, value));
    }

    pub fn find(self: *const Interner, value: []const u8) ?SymId {
        return self.findHashed(value, std.hash.Wyhash.hash(0, value));
    }

    fn findHashed(self: *const Interner, value: []const u8, hash: u64) ?SymId {
        const bucket = self.buckets.get(hash) orelse return null;
        for (bucket.items) |id| if (std.mem.eql(u8, self.get(id), value)) return id;
        return null;
    }

    fn internHashed(self: *Interner, value: []const u8, hash: u64) std.mem.Allocator.Error!SymId {
        if (self.findHashed(value, hash)) |id| return id;
        if (self.ranges.items.len > std.math.maxInt(u32) or value.len > std.math.maxInt(u32) or self.text.items.len > std.math.maxInt(u32) - value.len) return error.OutOfMemory;
        const id: SymId = @enumFromInt(self.ranges.items.len);
        const start: u32 = @intCast(self.text.items.len);
        try self.text.appendSlice(self.allocator, value);
        try self.ranges.append(self.allocator, .{ .start = start, .len = @intCast(value.len) });
        const result = try self.buckets.getOrPut(hash);
        if (!result.found_existing) result.value_ptr.* = .empty;
        try result.value_ptr.append(self.allocator, id);
        return id;
    }

    pub fn get(self: *const Interner, id: SymId) []const u8 {
        const index = @intFromEnum(id);
        if (index >= self.ranges.items.len) return "";
        const range = self.ranges.items[index];
        return self.text.items[range.start..][0..range.len];
    }

    pub fn count(self: *const Interner) usize { return self.ranges.items.len; }
};

test "interning deduplicates and resolves values" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var interner = Interner.init(arena.allocator());
    const first = try interner.intern("balance");
    const same = try interner.intern("balance");
    const second = try interner.intern("frozen");
    try std.testing.expectEqual(first, same);
    try std.testing.expect(first != second);
    try std.testing.expectEqualStrings("balance", interner.get(first));
    try std.testing.expectEqualStrings("frozen", interner.get(second));
}

test "hash collisions are resolved by string comparison" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var interner = Interner.init(arena.allocator());
    const alpha = try interner.internHashed("alpha", 7);
    const beta = try interner.internHashed("beta", 7);
    const alpha_again = try interner.internHashed("alpha", 7);
    try std.testing.expect(alpha != beta);
    try std.testing.expectEqual(alpha, alpha_again);
    try std.testing.expectEqualStrings("alpha", interner.get(alpha));
    try std.testing.expectEqualStrings("beta", interner.get(beta));
}
