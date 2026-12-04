const std = @import("std");
const span_mod = @import("../ir/span.zig");

pub const NodeId = u32;
pub const Span = span_mod.Span;

pub const Kind = enum {
    file,
    require_decl,
    type_decl,
    variant_decl,
    record_decl,
    field_decl,
    sig_decl,
    def_decl,
    param,
    law_decl,
    proof_decl,
    machine_decl,
    action_decl,
    effect_decl,
    monitor_decl,
    invariant_decl,
    implement_decl,
    on_decl,
    block,
    guard_stmt,
    expect_effect_stmt,
    reject_stmt,
    let_stmt,
    expr_stmt,
    type_name,
    type_apply,
    type_range,
    identifier,
    integer,
    boolean,
    symbol,
    unary,
    binary,
    call,
    method_call,
    field_get,
    record_new,
    record_with,
    named_arg,
    if_expr,
    elsif_arm,
    else_arm,
    case_expr,
    choose_expr,
    forall_expr,
    match_arm,
    pattern,
    lambda,
    induct,
    rewrite,
    have,
    refl,
    qed,
    proof_phase,
};

pub const ChildRange = struct { start: u32 = 0, len: u32 = 0 };

pub const Node = struct {
    kind: Kind,
    span: Span,
    name: []const u8 = "",
    op: []const u8 = "",
    children: ChildRange = .{},
};

pub const ParseError = struct {
    span: Span,
    message: []const u8,
};

pub const Ast = struct {
    allocator: std.mem.Allocator,
    nodes: std.ArrayListUnmanaged(Node) = .empty,
    children: std.ArrayListUnmanaged(NodeId) = .empty,
    errors: std.ArrayListUnmanaged(ParseError) = .empty,
    root: NodeId = 0,

    pub fn init(allocator: std.mem.Allocator) Ast {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *Ast) void {
        self.nodes.deinit(self.allocator);
        self.children.deinit(self.allocator);
        self.errors.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn add(self: *Ast, kind: Kind, span: Span, name: []const u8, op: []const u8, kids: []const NodeId) !NodeId {
        const start: u32 = @intCast(self.children.items.len);
        try self.children.appendSlice(self.allocator, kids);
        const id: NodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{
            .kind = kind,
            .span = span,
            .name = name,
            .op = op,
            .children = .{ .start = start, .len = @intCast(kids.len) },
        });
        return id;
    }

    pub fn childIds(self: *const Ast, id: NodeId) []const NodeId {
        const node = self.nodes.items[id];
        return self.children.items[node.children.start..][0..node.children.len];
    }

    pub fn child(self: *const Ast, id: NodeId, index: usize) ?NodeId {
        const kids = self.childIds(id);
        return if (index < kids.len) kids[index] else null;
    }

    pub fn get(self: *const Ast, id: NodeId) Node {
        return self.nodes.items[id];
    }
};
