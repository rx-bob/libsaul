const std = @import("std");

pub const SourceId = enum(u32) { _ };

pub const Span = struct {
    source: SourceId,
    start: u32,
    end: u32,

    pub fn empty(source: SourceId, offset: u32) Span {
        return .{ .source = source, .start = offset, .end = offset };
    }
};

pub const Location = struct { line: u32, column: u32 };

/// Newline byte offsets for a source. Coordinates are 1-based and columns count
/// UTF-8 bytes, matching Span's byte-offset representation.
pub const LineMap = struct {
    source: SourceId,
    source_len: u32,
    line_starts: []u32,

    pub fn init(allocator: std.mem.Allocator, source: SourceId, bytes: []const u8) std.mem.Allocator.Error!LineMap {
        var starts = std.ArrayList(u32).empty;
        try starts.append(allocator, 0);
        for (bytes, 0..) |byte, index| {
            if (byte == '\n' and index + 1 <= std.math.maxInt(u32)) try starts.append(allocator, @intCast(index + 1));
        }
        return .{ .source = source, .source_len = @intCast(@min(bytes.len, std.math.maxInt(u32))), .line_starts = try starts.toOwnedSlice(allocator) };
    }

    pub fn location(self: LineMap, byte_offset: u32) ?Location {
        if (byte_offset > self.source_len or self.line_starts.len == 0) return null;
        var low: usize = 0;
        var high: usize = self.line_starts.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (self.line_starts[mid] <= byte_offset) low = mid + 1 else high = mid;
        }
        const index = low - 1;
        return .{ .line = @intCast(index + 1), .column = byte_offset - self.line_starts[index] + 1 };
    }
};

test "line map maps byte offsets across lines and utf8" {
    const map = try LineMap.init(std.testing.allocator, @enumFromInt(0), "a\né\nx");
    defer std.testing.allocator.free(map.line_starts);
    try std.testing.expectEqual(Location{ .line = 1, .column = 2 }, map.location(1).?);
    try std.testing.expectEqual(Location{ .line = 2, .column = 3 }, map.location(4).?);
    try std.testing.expectEqual(Location{ .line = 3, .column = 2 }, map.location(6).?);
    try std.testing.expect(map.location(7) == null);
}
