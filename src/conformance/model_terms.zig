//! Shared typed Saul primitive semantics for symbolic consumers. The caller
//! supplies already translated subterms; this module handles only composition.
const std = @import("std");

const Scalar = struct { sort: []const u8, term: []const u8 };
const Request = struct { dialect: []const u8, op: []const u8, args: []const Scalar };
const Reply = struct { ok: bool = true, sort: []const u8, term: []const u8 };

pub fn render(allocator: std.mem.Allocator, json: []const u8) ![]u8 {
    var parsed = std.json.parseFromSlice(Request, allocator, json, .{ .ignore_unknown_fields = false }) catch return error.InvalidModelTerm;
    defer parsed.deinit();
    const request = parsed.value;
    const is_c = std.mem.eql(u8, request.dialect, "c");
    if (!is_c and !std.mem.eql(u8, request.dialect, "smt")) return error.InvalidModelDialect;
    const op = request.op;
    const args = request.args;
    if (std.mem.eql(u8, op, "ite")) {
        if (args.len != 3) return error.InvalidModelArity;
        if (!std.mem.eql(u8, args[0].sort, "bool") or !std.mem.eql(u8, args[1].sort, args[2].sort) or
            (!std.mem.eql(u8, args[1].sort, "int") and !std.mem.eql(u8, args[1].sort, "bool"))) return error.InvalidModelSort;
        for (args) |arg| if (arg.term.len == 0) { return error.InvalidModelTerm; };
        const term = if (is_c) try std.fmt.allocPrint(allocator, "(({s}) ? ({s}) : ({s}))", .{ args[0].term, args[1].term, args[2].term }) else try std.fmt.allocPrint(allocator, "(ite {s} {s} {s})", .{ args[0].term, args[1].term, args[2].term });
        defer allocator.free(term);
        return std.json.Stringify.valueAlloc(allocator, Reply{ .sort = args[1].sort, .term = term }, .{});
    }
    const unary = std.mem.eql(u8, op, "not") or std.mem.eql(u8, op, "Bool.not");
    if (args.len != @as(usize, if (unary) 1 else 2)) return error.InvalidModelArity;
    for (args) |arg| {
        if ((!std.mem.eql(u8, arg.sort, "int") and !std.mem.eql(u8, arg.sort, "bool")) or arg.term.len == 0) return error.InvalidModelTerm;
    }
    var result_sort: []const u8 = undefined;
    var operand_sort: []const u8 = undefined;
    var token: []const u8 = undefined;
    var saturation = false;
    if (unary) {
        result_sort = "bool"; operand_sort = "bool"; token = if (is_c) "!" else "not";
    } else if (std.mem.eql(u8, op, "and") or std.mem.eql(u8, op, "Bool.and")) {
        result_sort = "bool"; operand_sort = "bool"; token = if (is_c) "&&" else "and";
    } else if (std.mem.eql(u8, op, "or") or std.mem.eql(u8, op, "Bool.or")) {
        result_sort = "bool"; operand_sort = "bool"; token = if (is_c) "||" else "or";
    } else if (std.mem.eql(u8, op, "implies")) {
        result_sort = "bool"; operand_sort = "bool"; token = if (is_c) "implies" else "=>";
    } else if (std.mem.eql(u8, op, "eq") or std.mem.eql(u8, op, "neq")) {
        result_sort = "bool"; operand_sort = args[0].sort;
        token = if (std.mem.eql(u8, op, "eq")) (if (is_c) "==" else "=") else (if (is_c) "!=" else "distinct");
    } else if (std.mem.startsWith(u8, op, "Nat.") or std.mem.startsWith(u8, op, "Int.")) {
        operand_sort = "int";
        const sym = op[4..];
        if (std.mem.eql(u8, sym, "+") or std.mem.eql(u8, sym, "-") or std.mem.eql(u8, sym, "*")) {
            result_sort = "int"; token = sym;
            saturation = std.mem.eql(u8, op, "Nat.-");
        } else if (std.mem.eql(u8, sym, "<") or std.mem.eql(u8, sym, "<=") or std.mem.eql(u8, sym, ">") or std.mem.eql(u8, sym, ">=") or std.mem.eql(u8, sym, "==") or std.mem.eql(u8, sym, "!=")) {
            result_sort = "bool";
            token = if (is_c) sym else if (std.mem.eql(u8, sym, "==")) "=" else if (std.mem.eql(u8, sym, "!=")) "distinct" else sym;
        } else return error.UnsupportedModelOperation;
    } else return error.UnsupportedModelOperation;
    for (args) |arg| if (!std.mem.eql(u8, arg.sort, operand_sort)) { return error.InvalidModelSort; };
    const a = args[0].term;
    const b = if (args.len == 2) args[1].term else "";
    const term = if (unary)
        if (is_c) try std.fmt.allocPrint(allocator, "(!({s}))", .{a}) else try std.fmt.allocPrint(allocator, "(not {s})", .{a})
    else if (saturation)
        if (is_c) try std.fmt.allocPrint(allocator, "((({s}) < ({s})) ? ((sg_model_int)0) : (({s}) - ({s})))", .{ a, b, a, b }) else try std.fmt.allocPrint(allocator, "(ite (< {s} {s}) 0 (- {s} {s}))", .{ a, b, a, b })
    else if (is_c and std.mem.eql(u8, op, "implies"))
        try std.fmt.allocPrint(allocator, "((!({s})) || ({s}))", .{ a, b })
    else if (is_c)
        try std.fmt.allocPrint(allocator, "(({s}) {s} ({s}))", .{ a, token, b })
    else
        try std.fmt.allocPrint(allocator, "({s} {s} {s})", .{ token, a, b });
    defer allocator.free(term);
    return std.json.Stringify.valueAlloc(allocator, Reply{ .sort = result_sort, .term = term }, .{});
}

test "both solver dialects share saturating natural subtraction" {
    const a = std.testing.allocator;
    const c = try render(a, \\{"dialect":"c","op":"Nat.-","args":[{"sort":"int","term":"x"},{"sort":"int","term":"y"}]}
    );
    defer a.free(c);
    try std.testing.expect(std.mem.indexOf(u8, c, "sg_model_int") != null);
    const smt = try render(a, \\{"dialect":"smt","op":"Nat.-","args":[{"sort":"int","term":"x"},{"sort":"int","term":"y"}]}
    );
    defer a.free(smt);
    try std.testing.expect(std.mem.indexOf(u8, smt, "(ite (< x y) 0 (- x y))") != null);
}
