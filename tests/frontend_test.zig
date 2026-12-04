const std = @import("std");
const libsaul = @import("libsaul");
const lexer = libsaul.frontend.lexer;
const parser_mod = libsaul.frontend.parser;
const ast_mod = libsaul.frontend.ast;
const token = libsaul.frontend.token;
const diagnostics = libsaul.ir.diagnostics;

const source_id: libsaul.ir.span.SourceId = @fromBackingInt(@intCast(0));

test "lexer handles symbols predicates comments and separated integers" {
    var lex = lexer.Lexer.init(source_id, "solvent? :always_solvent 10_000 # trailing comment\n:ok");
    const expected = [_]token.Kind{ .identifier, .symbol, .integer, .newline, .symbol, .eof };
    for (expected) |kind| try std.testing.expectEqual(kind, lex.next().kind);
}

test "lexer reports malformed integer and invalid utf8 as invalid tokens" {
    const bytes = [_]u8{ '1', '_', '_', '2', ' ', 0xff };
    var lex = lexer.Lexer.init(source_id, &bytes);
    try std.testing.expectEqual(token.Kind.invalid, lex.next().kind);
    try std.testing.expectEqual(token.Kind.invalid, lex.next().kind);
}

test "parser recovers from malformed syntax and emits span diagnostics" {
    const source = "def broken(x: Nat\n  x +\nend\ndef good() : Bool\n  true\nend\n";
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
    const ast = try parser.parse();
    try std.testing.expect(ast.errors.items.len > 0);
    var bag = diagnostics.DiagnosticBag.init(arena.allocator());
    try parser.appendDiagnostics(&bag);
    try std.testing.expectEqual(ast.errors.items.len, bag.len());
    try std.testing.expectEqual(diagnostics.DiagnosticKind.syntax, bag.slice()[0].kind);
    try std.testing.expectEqual(source_id, bag.slice()[0].span.?.source);
}

test "Flavor A declarations and precedence parse into flat AST" {
    const source =
        \\type Nat
        \\  zero
        \\  succ(pred: Nat)
        \\end
        \\
        \\def sample(x: Nat) : Bool
        \\  not x + 2 * 3 == 8 and true or false implies true
        \\end
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
    const ast = try parser.parse();
    try std.testing.expectEqual(@as(usize, 0), ast.errors.items.len);
    try std.testing.expectEqual(ast_mod.Kind.file, ast.get(ast.root).kind);
    try std.testing.expectEqual(@as(usize, 2), ast.childIds(ast.root).len);
    const type_decl = ast.get(ast.child(ast.root, 0).?);
    try std.testing.expectEqual(ast_mod.Kind.type_decl, type_decl.kind);
    try std.testing.expectEqualStrings("Nat", type_decl.name);
    try std.testing.expectEqual(@as(usize, 2), type_decl.children.len);
    const def_id = ast.child(ast.root, 1).?;
    const def_node = ast.get(def_id);
    try std.testing.expectEqual(ast_mod.Kind.def_decl, def_node.kind);
    const body_id = ast.child(def_id, def_node.children.len - 1).?;
    const body = ast.get(body_id);
    const stmt_id = ast.child(body_id, 0).?;
    const stmt = ast.get(stmt_id);
    try std.testing.expectEqual(ast_mod.Kind.block, body.kind);
    try std.testing.expectEqual(ast_mod.Kind.expr_stmt, stmt.kind);
    var expression_id = ast.child(stmt_id, 0).?;
    const expected_ops = [_][]const u8{ "implies", "or", "and" };
    for (expected_ops) |expected_op| {
        const expr = ast.get(expression_id);
        try std.testing.expectEqual(ast_mod.Kind.binary, expr.kind);
        try std.testing.expectEqualStrings(expected_op, expr.op);
        expression_id = ast.child(expression_id, 0).?;
    }
    const negated = ast.get(expression_id);
    try std.testing.expectEqual(ast_mod.Kind.unary, negated.kind);
    try std.testing.expectEqualStrings("not", negated.op);
    const comparison_id = ast.child(expression_id, 0).?;
    const comparison = ast.get(comparison_id);
    try std.testing.expectEqual(ast_mod.Kind.binary, comparison.kind);
    try std.testing.expectEqualStrings("==", comparison.op);
    const addition = ast.get(ast.child(comparison_id, 0).?);
    try std.testing.expectEqual(ast_mod.Kind.binary, addition.kind);
    try std.testing.expectEqualStrings("+", addition.op);
    const multiplication = ast.get(ast.child(ast.child(comparison_id, 0).?, 1).?);
    try std.testing.expectEqual(ast_mod.Kind.binary, multiplication.kind);
    try std.testing.expectEqualStrings("*", multiplication.op);
}

test "Flavor B machine and implementation parse receiver calls guards and with updates" {
    const source =
        \\machine Account
        \\  field balance: Nat
        \\  field min_balance: Nat
        \\  field frozen: Bool
        \\  init(initial: Nat, min: Nat)
        \\  action withdraw(amount: Nat)
        \\  def solvent?(self) : Bool
        \\    self.balance >= self.min_balance
        \\  end
        \\  invariant :always_solvent do |acc: Account|
        \\    acc.solvent?
        \\  end
        \\end
        \\
        \\implement Account
        \\  def init(initial: Nat, min: Nat) : StepResult(Account)
        \\    guard initial >= min, :below_minimum
        \\    StepResult.accepted(Account.new(balance: initial, min_balance: min, frozen: false))
        \\  end
        \\  on withdraw(amount: Nat) do
        \\    guard not self.frozen, :account_frozen
        \\    guard self.balance >= self.min_balance + amount, :insufficient_funds
        \\    self.with(balance: self.balance - amount)
        \\  end
        \\end
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
    const ast = try parser.parse();
    if (ast.errors.items.len != 0) {
        for (ast.errors.items) |err| std.debug.print("parse error at {d}: {s}\n", .{ err.span.start, err.message });
    }
    try std.testing.expectEqual(@as(usize, 0), ast.errors.items.len);
    try std.testing.expectEqual(@as(usize, 2), ast.childIds(ast.root).len);
    try std.testing.expectEqual(ast_mod.Kind.machine_decl, ast.get(ast.child(ast.root, 0).?).kind);
    try std.testing.expectEqual(ast_mod.Kind.implement_decl, ast.get(ast.child(ast.root, 1).?).kind);
}

test "call argument newlines preserve argument grouping and statement boundaries" {
    const source =
        \\def sample() : Bool
        \\  outer(
        \\    empty(
        \\    )
        \\    ,
        \\    named: Record.new(
        \\      value: true,
        \\    )
        \\  )
        \\  false; true
        \\end
        \\def next() : Bool
        \\  true
        \\end
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
    const ast = try parser.parse();
    try std.testing.expectEqual(@as(usize, 0), ast.errors.items.len);
    try std.testing.expectEqual(@as(usize, 2), ast.childIds(ast.root).len);

    const definition = ast.child(ast.root, 0).?;
    const body = ast.childIds(definition)[ast.childIds(definition).len - 1];
    try std.testing.expectEqual(@as(usize, 3), ast.childIds(body).len);
    const outer = ast.child(ast.child(body, 0).?, 0).?;
    try std.testing.expectEqual(ast_mod.Kind.call, ast.get(outer).kind);
    try std.testing.expectEqual(@as(usize, 3), ast.childIds(outer).len);
    const empty = ast.child(outer, 1).?;
    try std.testing.expectEqual(ast_mod.Kind.call, ast.get(empty).kind);
    try std.testing.expectEqual(@as(usize, 1), ast.childIds(empty).len);
    const named = ast.child(outer, 2).?;
    try std.testing.expectEqual(ast_mod.Kind.named_arg, ast.get(named).kind);
    try std.testing.expectEqualStrings("named", ast.get(named).name);
    const nested = ast.child(named, 0).?;
    try std.testing.expectEqual(ast_mod.Kind.record_new, ast.get(nested).kind);
    try std.testing.expectEqual(@as(usize, 2), ast.childIds(nested).len);
}

test "call argument newlines diagnose missing delimiters and reject semicolons" {
    const cases = [_]struct { body: []const u8, offending: []const u8 }{
        .{ .body = "call(\n  1\n  omitted_comma: 2\n)\nend\n", .offending = "omitted_comma" },
        .{ .body = "call(\n  1;\n  2\n)\nend\n", .offending = ";" },
        .{ .body = "call(\n  1\nend\n", .offending = "end" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const prefix = "def sample() : Bool\n  ";
        const source = try std.mem.concat(arena.allocator(), u8, &.{ prefix, case.body });
        var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
        const ast = try parser.parse();
        try std.testing.expect(ast.errors.items.len > 0);
        const diagnostic = ast.errors.items[0];
        try std.testing.expectEqualStrings("expected ')' after arguments", diagnostic.message);
        try std.testing.expectEqualStrings(case.offending, source[diagnostic.span.start..diagnostic.span.end]);
    }
}

test "prefix implies keeps premise order and ends before the next statement" {
    const source =
        \\def sample() : Bool
        \\  implies first,
        \\    implies second,
        \\      case result
        \\      when yes then true
        \\      else false
        \\      end
        \\  true
        \\end
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
    const ast = try parser.parse();
    try std.testing.expectEqual(@as(usize, 0), ast.errors.items.len);
    const definition = ast.child(ast.root, 0).?;
    const children = ast.childIds(definition);
    const body = children[children.len - 1];
    try std.testing.expectEqual(@as(usize, 2), ast.childIds(body).len);

    var expr = ast.child(ast.child(body, 0).?, 0).?;
    for ([_][]const u8{ "first", "second" }) |premise| {
        try std.testing.expectEqual(ast_mod.Kind.binary, ast.get(expr).kind);
        try std.testing.expectEqualStrings("implies", ast.get(expr).op);
        try std.testing.expectEqualStrings(premise, ast.get(ast.child(expr, 0).?).name);
        expr = ast.child(expr, 1).?;
    }
    try std.testing.expectEqual(ast_mod.Kind.case_expr, ast.get(expr).kind);
}

test "prefix implies requires its separator and a consequent" {
    const cases = [_]struct { body: []const u8, message: []const u8, offending: []const u8 }{
        .{ .body = "implies first second\nend\n", .message = "expected ',' after implies premise", .offending = "second" },
        .{ .body = "implies first,\nend\n", .message = "expected expression", .offending = "end" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const source = try std.mem.concat(arena.allocator(), u8, &.{ "def sample() : Bool\n  ", case.body });
        var parser = parser_mod.Parser.init(arena.allocator(), source_id, source);
        const ast = try parser.parse();
        try std.testing.expect(ast.errors.items.len > 0);
        const diagnostic = ast.errors.items[0];
        try std.testing.expectEqualStrings(case.message, diagnostic.message);
        try std.testing.expectEqualStrings(case.offending, source[diagnostic.span.start..diagnostic.span.end]);
    }
}
