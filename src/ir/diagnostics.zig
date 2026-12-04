const std = @import("std");
const Span = @import("span.zig").Span;
const core = @import("core.zig");

pub const DiagnosticSeverity = enum { note, warning, @"error" };
pub const DiagnosticKind = enum { syntax, type_error, trust, termination, proof_failure, counterexample, internal };
pub const Counterexample = struct {
    bindings: []const core.FieldValue = &.{},
    summary: ?[]const u8 = null,
    bindings_json: ?[]const u8 = null,
};
pub const Diagnostic = struct {
    severity: DiagnosticSeverity = .@"error",
    kind: DiagnosticKind,
    span: ?Span = null,
    message: []const u8,
    goal: ?core.PropId = null,
    hypotheses: []const core.PropId = &.{},
    normalized_goal: ?[]const u8 = null,
    normalized_hypotheses: []const []const u8 = &.{},
    failed_law: ?usize = null,
    counterexample: ?Counterexample = null,
};

pub const DiagnosticBag = struct {
    allocator: std.mem.Allocator,
    items: std.ArrayList(Diagnostic) = .empty,

    pub fn init(allocator: std.mem.Allocator) DiagnosticBag {
        return .{ .allocator = allocator };
    }
    pub fn deinit(self: *DiagnosticBag) void {
        self.items.deinit(self.allocator);
    }
    pub fn append(self: *DiagnosticBag, diagnostic: Diagnostic) std.mem.Allocator.Error!void {
        try self.items.append(self.allocator, diagnostic);
    }
    pub fn slice(self: *const DiagnosticBag) []const Diagnostic {
        return self.items.items;
    }
    pub fn len(self: *const DiagnosticBag) usize {
        return self.items.items.len;
    }
};

test "diagnostic bag preserves structured verification context" {
    var bag = DiagnosticBag.init(std.testing.allocator);
    defer bag.deinit();
    try bag.append(.{
        .kind = .proof_failure,
        .message = "goal remains",
        .normalized_goal = "x == x",
        .normalized_hypotheses = &.{"x == x"},
    });
    try std.testing.expectEqual(@as(usize, 1), bag.len());
    try std.testing.expectEqualStrings("x == x", bag.slice()[0].normalized_goal.?);
    try std.testing.expectEqualStrings("x == x", bag.slice()[0].normalized_hypotheses[0]);
}
