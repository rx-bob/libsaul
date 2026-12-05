//! Host-independent breadth-first frontier. The host owns domain enumeration and
//! concrete execution; byte identities represent a complete model/host state pair.
const std = @import("std");

pub const Node = struct {
    parent: ?usize,
    input: []const u8,
    depth: usize,
};

pub const Visit = union(enum) { inserted: usize, duplicate: usize, limit };

pub const Frontier = struct {
    arena: std.heap.ArenaAllocator,
    nodes: std.ArrayList(Node) = .empty,
    visited: std.StringHashMapUnmanaged(usize) = .empty,
    next_node: usize = 0,
    max_states: usize,
    max_work: u64,
    work: u64 = 0,

    pub fn init(allocator: std.mem.Allocator, max_states: usize, max_work: u64) Frontier {
        return .{ .arena = std.heap.ArenaAllocator.init(allocator), .max_states = max_states, .max_work = max_work };
    }

    pub fn deinit(self: *Frontier) void { self.arena.deinit(); }

    pub fn reserve(self: *Frontier, amount: u64) bool {
        if (amount > self.max_work - self.work) return false;
        self.work += amount;
        return true;
    }

    /// Bytes are copied; pair equality compares both full byte strings, not hashes.
    pub fn visit(self: *Frontier, parent: ?usize, input: []const u8, model: []const u8, host: []const u8) !Visit {
        if (parent) |id| if (id >= self.nodes.items.len) return error.InvalidParent;
        const a = self.arena.allocator();
        const len = std.math.add(usize, 8, model.len) catch return error.OutOfMemory;
        const size = std.math.add(usize, len, host.len) catch return error.OutOfMemory;
        const key = try self.arena.child_allocator.alloc(u8, size);
        defer self.arena.child_allocator.free(key);
        std.mem.writeInt(u64, key[0..8], model.len, .little);
        @memcpy(key[8..len], model);
        @memcpy(key[len..], host);
        if (self.visited.get(key)) |index| return .{ .duplicate = index };
        if (self.nodes.items.len >= self.max_states) return .limit;
        const incoming = try a.dupe(u8, input);
        const index = self.nodes.items.len;
        try self.nodes.append(a, .{ .parent = parent, .input = incoming, .depth = if (parent) |id| self.nodes.items[id].depth + 1 else 0 });
        errdefer _ = self.nodes.pop();
        try self.visited.put(a, try a.dupe(u8, key), index);
        return .{ .inserted = index };
    }

    pub fn next(self: *Frontier) ?usize {
        if (self.next_node == self.nodes.items.len) return null;
        defer self.next_node += 1;
        return self.next_node;
    }

    /// Input fragments are in root-to-node order; caller owns the returned slice.
    pub fn path(self: *const Frontier, allocator: std.mem.Allocator, id: usize) ![][]const u8 {
        if (id >= self.nodes.items.len) return error.InvalidNode;
        const fragments = try allocator.alloc([]const u8, self.nodes.items[id].depth + 1);
        var cursor: ?usize = id;
        var pos = fragments.len;
        while (cursor) |index| {
            pos -= 1;
            fragments[pos] = self.nodes.items[index].input;
            cursor = self.nodes.items[index].parent;
        }
        return fragments;
    }
};

test "frontier visits roots before successors and compares complete state pairs" {
    var f = Frontier.init(std.testing.allocator, 3, 5);
    defer f.deinit();
    const root = (try f.visit(null, "r0", "m", "h")).inserted;
    _ = try f.visit(null, "r1", "m", "other");
    try std.testing.expectEqual(@as(?usize, root), f.next());
    const child = (try f.visit(root, "take", "m2", "h2")).inserted;
    try std.testing.expectEqual(@as(usize, 0), (try f.visit(child, "cycle", "m", "h")).duplicate);
    try std.testing.expect((try f.visit(child, "new", "m3", "h3")) == .limit);
    try std.testing.expectEqual(@as(?usize, 1), f.next());
    try std.testing.expectEqual(@as(?usize, child), f.next());
    const path = try f.path(std.testing.allocator, child);
    defer std.testing.allocator.free(path);
    try std.testing.expectEqualStrings("r0", path[0]);
    try std.testing.expectEqualStrings("take", path[1]);
    try std.testing.expect(f.reserve(5));
    try std.testing.expect(!f.reserve(1));
}

const BigInt = std.math.big.int.Managed;
const Digit = struct {
    minimum: BigInt,
    maximum: BigInt,
    value: BigInt,
    boolean: bool,
};

/// Lazy Cartesian product over exact signed decimal integers and booleans.
pub const Tuples = struct {
    arena: *std.heap.ArenaAllocator,
    allocator: std.mem.Allocator,
    digits: []Digit,
    exhausted: bool = false,

    pub fn init(allocator: std.mem.Allocator, json: []const u8) !Tuples {
        var parsed = try std.json.parseFromSlice(std.json.Value, allocator, json, .{ .parse_numbers = false });
        defer parsed.deinit();
        if (parsed.value != .array) return error.InvalidDomain;
        const arena = try allocator.create(std.heap.ArenaAllocator);
        arena.* = std.heap.ArenaAllocator.init(allocator);
        errdefer { arena.deinit(); allocator.destroy(arena); }
        const a = arena.allocator();
        const digits = try a.alloc(Digit, parsed.value.array.items.len);
        for (parsed.value.array.items, digits) |item, *digit| {
            if (item != .object) return error.InvalidDomain;
            const typ = item.object.get("type") orelse return error.InvalidDomain;
            const min = item.object.get("min") orelse return error.InvalidDomain;
            const max = item.object.get("max") orelse return error.InvalidDomain;
            if (typ != .string) return error.InvalidDomain;
            const boolean = std.mem.eql(u8, typ.string, "bool");
            if (!boolean and !std.mem.eql(u8, typ.string, "int")) return error.InvalidDomain;
            var minimum = try BigInt.init(a);
            var maximum = try BigInt.init(a);
            if (boolean) {
                if (min != .bool or max != .bool) return error.InvalidDomain;
                try minimum.set(@intFromBool(min.bool));
                try maximum.set(@intFromBool(max.bool));
            } else {
                if (min != .string or max != .string) return error.InvalidDomain;
                try validateDecimal(min.string);
                try validateDecimal(max.string);
                try minimum.setString(10, min.string);
                try maximum.setString(10, max.string);
            }
            if (minimum.order(maximum) == .gt) return error.InvalidDomain;
            digit.* = .{ .minimum = minimum, .maximum = maximum, .value = try minimum.clone(), .boolean = boolean };
        }
        return .{ .arena = arena, .allocator = allocator, .digits = digits };
    }

    fn validateDecimal(value: []const u8) !void {
        if (value.len == 0) return error.InvalidDomain;
        const start: usize = if (value[0] == '-') 1 else 0;
        if (start == value.len) return error.InvalidDomain;
        if (value[start] == '0' and (value.len - start > 1 or start != 0)) return error.InvalidDomain;
        for (value[start..]) |char| if (char < '0' or char > '9') { return error.InvalidDomain; };
    }

    pub fn deinit(self: *Tuples) void { self.arena.deinit(); self.allocator.destroy(self.arena); }

    /// Returns one allocated JSON response. A zero-dimensional product has one tuple.
    pub fn next(self: *Tuples, allocator: std.mem.Allocator) ![]u8 {
        if (self.exhausted) return allocator.dupe(u8, "{\"ok\":true,\"done\":true}");
        var out: std.Io.Writer.Allocating = .init(allocator);
        defer out.deinit();
        try out.writer.writeAll("{\"ok\":true,\"done\":false,\"values\":[");
        for (self.digits, 0..) |digit, i| {
            if (i != 0) try out.writer.writeByte(',');
            if (digit.boolean) {
                try out.writer.writeAll(if (digit.value.toConst().orderAgainstScalar(0) == .eq) "false" else "true");
            } else {
                const value = try digit.value.toString(allocator, 10, .lower);
                defer allocator.free(value);
                try out.writer.writeAll(value);
            }
        }
        try out.writer.writeAll("]}");
        var index = self.digits.len;
        while (index > 0) {
            index -= 1;
            const digit = &self.digits[index];
            if (digit.value.order(digit.maximum) != .eq) {
                try digit.value.addScalar(&digit.value, 1);
                return out.toOwnedSlice();
            }
            try digit.value.copy(digit.minimum.toConst());
        }
        self.exhausted = true;
        return out.toOwnedSlice();
    }
};

test "lazy tuple products cross machine integer boundaries" {
    var t = try Tuples.init(std.testing.allocator,
        \\[ {"type":"int","min":"-18446744073709551616","max":"-18446744073709551615"}, {"type":"bool","min":false,"max":true} ]
    );
    defer t.deinit();
    const expected = [_][]const u8{
        "{\"ok\":true,\"done\":false,\"values\":[-18446744073709551616,false]}",
        "{\"ok\":true,\"done\":false,\"values\":[-18446744073709551616,true]}",
        "{\"ok\":true,\"done\":false,\"values\":[-18446744073709551615,false]}",
        "{\"ok\":true,\"done\":false,\"values\":[-18446744073709551615,true]}",
        "{\"ok\":true,\"done\":true}",
    };
    for (expected) |want| {
        const actual = try t.next(std.testing.allocator);
        defer std.testing.allocator.free(actual);
        try std.testing.expectEqualStrings(want, actual);
    }
}
