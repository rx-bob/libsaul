const std = @import("std");
const span_mod = @import("../ir/span.zig");
const diagnostics_mod = @import("../ir/diagnostics.zig");
const ast_mod = @import("ast.zig");
const lexer_mod = @import("lexer.zig");
const token_mod = @import("token.zig");

const Kind = token_mod.Kind;
const NodeId = ast_mod.NodeId;

pub const Parser = struct {
    allocator: std.mem.Allocator,
    source: []const u8,
    lexer: lexer_mod.Lexer,
    current: token_mod.Token,
    lookahead: token_mod.Token,
    ast: ast_mod.Ast,
    expression_depth: usize = 0,
    world_declaration: ?NodeId = null,
    pub const max_expression_depth = 256;

    pub fn init(allocator: std.mem.Allocator, source_id: span_mod.SourceId, source: []const u8) Parser {
        var lexer = lexer_mod.Lexer.init(source_id, source);
        const current = lexer.next();
        const lookahead = lexer.next();
        return .{ .allocator = allocator, .source = source, .lexer = lexer, .current = current, .lookahead = lookahead, .ast = ast_mod.Ast.init(allocator) };
    }

    pub fn parse(self: *Parser) !ast_mod.Ast {
        var declarations: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .eof) {
            self.skipSeparators();
            if (self.current.kind == .eof) break;
            const before = self.current.span.start;
            const decl = self.parseTopLevel() catch {
                try self.errorAt(self.current.span, "expected declaration");
                self.recoverTopLevel();
                if (self.current.span.start == before and self.current.kind != .eof) _ = self.advance();
                continue;
            };
            try declarations.append(self.allocator, decl);
            if (self.world_declaration) |world| {
                try declarations.append(self.allocator, world);
                self.world_declaration = null;
            }
            self.skipSeparators();
        }
        const span: span_mod.Span = if (declarations.items.len == 0) self.current.span else .{
            .source = self.current.span.source,
            .start = self.ast.get(declarations.items[0]).span.start,
            .end = self.ast.get(declarations.items[declarations.items.len - 1]).span.end,
        };
        self.ast.root = try self.node(.file, span, "", "", declarations.items);
        return self.ast;
    }

    /// Copy parser errors into the shared structured diagnostic bag. A caller
    /// can use the Span with `ir.span.LineMap` to render 1-based coordinates.
    pub fn appendDiagnostics(self: *const Parser, bag: *diagnostics_mod.DiagnosticBag) !void {
        for (self.ast.errors.items) |parse_error| {
            try bag.append(.{ .kind = .syntax, .span = parse_error.span, .message = parse_error.message });
        }
    }

    fn parseTopLevel(self: *Parser) anyerror!NodeId {
        return switch (self.current.kind) {
            .kw_require => self.parseRequire(),
            .kw_type => self.parseTypeDecl(),
            .kw_record => self.parseRecordDecl(),
            .kw_sig => self.parseSig(),
            .kw_def => self.parseDef(),
            .kw_law => self.parseLawOrProof(false),
            .kw_proof => self.parseLawOrProof(true),
            .kw_machine => self.parseMachine(),
            .kw_implement => self.parseImplement(),
            else => error.ExpectedDeclaration,
        };
    }

    fn parseRequire(self: *Parser) !NodeId {
        const start = self.advance();
        var path: []const u8 = "";
        if (self.current.kind != .string) {
            try self.errorAt(self.current.span, "expected quoted require path");
        } else {
            const string = self.advance();
            path = if (string.lexeme.len >= 2) string.lexeme[1 .. string.lexeme.len - 1] else "";
        }
        return self.node(.require_decl, self.join(start.span, self.previousSpan()), "", path, &.{});
    }

    fn parseTypeDecl(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected type name");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        try self.parseGenericParams(&kids);
        self.skipSeparators();
        while (self.current.kind != .kw_end and self.current.kind != .eof) {
            const variant = try self.parseVariant();
            try kids.append(self.allocator, variant);
            self.skipSeparators();
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.type_decl, self.join(start.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseVariant(self: *Parser) !NodeId {
        const name = try self.expectIdentifier("expected variant name");
        var params: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try self.parseParams(&params);
        return self.node(.variant_decl, self.join(name.span, self.previousSpan()), name.lexeme, "", params.items);
    }

    fn parseRecordDecl(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected record name");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        try self.parseGenericParams(&kids);
        self.skipSeparators();
        while (self.current.kind != .kw_end and self.current.kind != .eof) {
            if (self.current.kind == .kw_field) _ = self.advance();
            const field = try self.parseParam("expected record field");
            try kids.append(self.allocator, field);
            self.skipSeparators();
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.record_decl, self.join(start.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseGenericParams(self: *Parser, into: *std.ArrayListUnmanaged(NodeId)) !void {
        if (self.current.kind != .l_paren) return;
        _ = self.advance();
        while (self.current.kind != .r_paren and self.current.kind != .eof) {
            const tok = try self.expectIdentifier("expected generic type variable");
            try into.append(self.allocator, try self.node(.type_name, tok.span, tok.lexeme, "", &.{}));
            if (self.current.kind != .comma) break;
            _ = self.advance();
        }
        _ = try self.expect(.r_paren, "expected ')' after generic parameters");
    }

    fn parseSig(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected signature name");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try self.parseParams(&kids);
        var result: ?NodeId = null;
        if (self.current.kind == .colon) {
            _ = self.advance();
            result = try self.parseTypeExpr();
            try kids.append(self.allocator, result.?);
        }
        return self.node(.sig_decl, self.join(start.span, self.previousSpan()), name.lexeme, "", kids.items);
    }

    fn parseDef(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected function name");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try self.parseParams(&kids);
        if (self.current.kind == .colon) {
            _ = self.advance();
            try kids.append(self.allocator, try self.parseTypeExpr());
        }
        if (self.current.kind == .kw_do) _ = self.advance();
        self.skipSeparators();
        const body = try self.parseBlock(&.{.kw_end});
        try kids.append(self.allocator, body);
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.def_decl, self.join(start.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseLawOrProof(self: *Parser, is_proof: bool) !NodeId {
        const start = self.advance();
        const symbol = self.current;
        if (symbol.kind == .symbol) _ = self.advance() else try self.errorAt(symbol.span, "expected law or proof name symbol");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .kw_do) {
            _ = self.advance();
            if (self.current.kind == .pipe) try kids.appendSlice(self.allocator, try self.parseLambdaParams());
        }
        self.skipSeparators();
        const body = try self.parseBlock(&.{.kw_end});
        try kids.append(self.allocator, body);
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(if (is_proof) .proof_decl else .law_decl, self.join(start.span, end.span), symbol.lexeme, "", kids.items);
    }

    fn parseMachine(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected machine name");
        self.skipSeparators();
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        var world: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .kw_end and self.current.kind != .eof) {
            const before = self.current.span.start;
            if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "world")) {
                _ = self.advance();
                try world.append(self.allocator, try self.parseParam("expected world field name"));
                self.skipSeparators();
                continue;
            }
            if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "effect")) {
                try world.append(self.allocator, try self.parseEffect());
                self.skipSeparators();
                continue;
            }
            if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "env")) {
                _ = self.advance();
                if (self.current.kind != .kw_action) {
                    try self.errorAt(self.current.span, "expected 'action' after 'env'");
                    return error.ExpectedDeclaration;
                }
                try world.append(self.allocator, try self.parseActionHeader());
                self.skipSeparators();
                continue;
            }
            if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "monitor")) {
                try kids.append(self.allocator, try self.parseMonitor());
                self.skipSeparators();
                continue;
            }
            const item = switch (self.current.kind) {
                .kw_field => blk: {
                    _ = self.advance();
                    break :blk try self.parseParam("expected field name");
                },
                .kw_init => self.parseHeader() catch null,
                .kw_action => self.parseActionHeader() catch null,
                .kw_def => self.parseDef() catch null,
                .kw_law => self.parseLawOrProof(false) catch null,
                .kw_invariant => self.parseInvariant() catch null,
                else => null,
            };
            if (item) |parsed_node| try kids.append(self.allocator, parsed_node) else {
                try self.errorAt(self.current.span, "expected machine field, init, action, def, law, or invariant");
                self.recoverBlock();
                if (self.current.span.start == before) break;
            }
            self.skipSeparators();
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        const span = self.join(start.span, end.span);
        const machine = try self.node(.machine_decl, span, name.lexeme, "", kids.items);
        if (world.items.len != 0) {
            const world_name = try std.fmt.allocPrint(self.allocator, "{s}World", .{name.lexeme});
            try world.append(self.allocator, try self.node(.action_decl, name.span, "init", "init", &.{}));
            self.world_declaration = try self.node(.machine_decl, span, world_name, name.lexeme, world.items);
        }
        return machine;
    }

    fn parseHeader(self: *Parser) !NodeId {
        const start = self.advance();
        const name = start;
        var params: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try self.parseParams(&params);
        return self.node(.action_decl, self.join(start.span, self.previousSpan()), name.lexeme, "init", params.items);
    }

    fn parseActionHeader(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected action name");
        var params: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try self.parseParams(&params);
        return self.node(.action_decl, self.join(start.span, self.previousSpan()), name.lexeme, "action", params.items);
    }

    fn parseMonitor(self: *Parser) !NodeId {
        const start = self.advance();
        const action = try self.expectIdentifier("expected monitored action name");
        var effects: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "requires")) {
            _ = self.advance();
            while (true) {
                const effect = try self.expectIdentifier("expected required effect name");
                try effects.append(self.allocator, try self.node(.identifier, effect.span, effect.lexeme, "", &.{}));
                if (self.current.kind != .comma) break;
                _ = self.advance();
            }
        }
        return self.node(.monitor_decl, self.join(start.span, self.previousSpan()), action.lexeme, "", effects.items);
    }

    fn parseEffect(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected effect name");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        try self.parseParams(&kids);
        _ = try self.expect(.colon, "expected effect result type");
        try kids.append(self.allocator, try self.parseTypeExpr());
        return self.node(.effect_decl, self.join(start.span, self.previousSpan()), name.lexeme, "", kids.items);
    }

    fn parseInvariant(self: *Parser) !NodeId {
        const start = self.advance();
        const name = self.current;
        if (name.kind == .symbol) _ = self.advance() else try self.errorAt(name.span, "expected invariant symbol");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .kw_do) {
            _ = self.advance();
            if (self.current.kind == .pipe) try kids.appendSlice(self.allocator, try self.parseLambdaParams());
        }
        self.skipSeparators();
        try kids.append(self.allocator, try self.parseBlock(&.{.kw_end}));
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.invariant_decl, self.join(start.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseImplement(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected machine name after implement");
        if (self.current.kind == .kw_do) _ = self.advance();
        self.skipSeparators();
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .kw_end and self.current.kind != .eof) {
            const before = self.current.span.start;
            const item = switch (self.current.kind) {
                .kw_def => self.parseDef() catch null,
                .kw_on => self.parseOn() catch null,
                else => null,
            };
            if (item) |parsed_node| try kids.append(self.allocator, parsed_node) else {
                try self.errorAt(self.current.span, "expected def or on implementation");
                self.recoverBlock();
                if (self.current.span.start == before) break;
            }
            self.skipSeparators();
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.implement_decl, self.join(start.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseOn(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected action after on");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try self.parseParams(&kids);
        if (self.current.kind == .kw_do) _ = self.advance();
        self.skipSeparators();
        try kids.append(self.allocator, try self.parseBlock(&.{.kw_end}));
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.on_decl, self.join(start.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseParams(self: *Parser, into: *std.ArrayListUnmanaged(NodeId)) !void {
        _ = try self.expect(.l_paren, "expected '('");
        while (self.current.kind != .r_paren and self.current.kind != .eof) {
            try into.append(self.allocator, try self.parseParam("expected parameter"));
            if (self.current.kind != .comma) break;
            _ = self.advance();
        }
        _ = try self.expect(.r_paren, "expected ')' after parameters");
    }

    fn parseParam(self: *Parser, message: []const u8) !NodeId {
        const name = try self.expectIdentifier(message);
        var kids: [1]NodeId = undefined;
        var len: usize = 0;
        if (self.current.kind == .colon) {
            _ = self.advance();
            kids[0] = try self.parseTypeExpr();
            len = 1;
        }
        return self.node(.param, self.join(name.span, self.previousSpan()), name.lexeme, "", kids[0..len]);
    }

    fn parseTypeExpr(self: *Parser) !NodeId {
        const name = try self.expectIdentifier("expected type name");
        if (self.current.kind != .l_paren) return self.node(.type_name, name.span, name.lexeme, "", &.{});
        _ = self.advance();
        if (std.mem.eql(u8, name.lexeme, "Nat") or std.mem.eql(u8, name.lexeme, "Int")) {
            const lower = try self.parseRangeEndpoint();
            _ = try self.expect(.dot, "expected '..' between bounds");
            _ = try self.expect(.dot, "expected '..' between bounds");
            const upper = try self.parseRangeEndpoint();
            const end = try self.expect(.r_paren, "expected ')' after integer bounds");
            return self.node(.type_range, self.join(name.span, end.span), name.lexeme, "", &.{ lower, upper });
        }
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .r_paren and self.current.kind != .eof) {
            try kids.append(self.allocator, try self.parseTypeExpr());
            if (self.current.kind != .comma) break;
            _ = self.advance();
        }
        const end = try self.expect(.r_paren, "expected ')' in type application");
        return self.node(.type_apply, self.join(name.span, end.span), name.lexeme, "", kids.items);
    }

    fn parseRangeEndpoint(self: *Parser) !NodeId {
        const start = self.current;
        const negative = start.kind == .minus;
        if (negative) _ = self.advance();
        const value = try self.expect(.integer, "expected integer bound");
        return self.node(.integer, self.join(start.span, value.span), value.lexeme, if (negative) "-" else "", &.{});
    }

    fn parseBlock(self: *Parser, stops: []const Kind) !NodeId {
        var statements: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .eof and !contains(stops, self.current.kind)) {
            self.skipSeparators();
            if (self.current.kind == .eof or contains(stops, self.current.kind)) break;
            const before = self.current.span.start;
            const stmt = self.parseStatement() catch {
                try self.errorAt(self.current.span, "invalid statement");
                self.recoverBlock();
                if (self.current.span.start == before and self.current.kind != .eof) _ = self.advance();
                continue;
            };
            try statements.append(self.allocator, stmt);
            if (self.current.kind != .newline and self.current.kind != .semicolon and !contains(stops, self.current.kind) and self.current.kind != .eof) {
                try self.errorAt(self.current.span, "expected statement separator");
                self.recoverBlock();
            }
            self.skipSeparators();
        }
        const span = if (statements.items.len == 0) self.current.span else self.join(self.ast.get(statements.items[0]).span, self.ast.get(statements.items[statements.items.len - 1]).span);
        return self.node(.block, span, "", "", statements.items);
    }

    fn parseStatement(self: *Parser) !NodeId {
        if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "expect") and self.lookahead.kind == .identifier) {
            const start = self.advance();
            var mode: []const u8 = "required";
            if (self.lookahead.kind == .identifier) {
                const candidate = self.current.lexeme;
                if (std.mem.eql(u8, candidate, "optional") or std.mem.eql(u8, candidate, "forbidden") or
                    std.mem.eql(u8, candidate, "ordered"))
                {
                    mode = self.advance().lexeme;
                }
            }
            const effect = try self.expectIdentifier("expected effect name after 'expect'");
            if (self.current.kind != .l_paren) return error.ExpectedToken;
            const args = try self.parseArguments();
            return self.node(.expect_effect_stmt, self.join(start.span, self.previousSpan()), effect.lexeme, mode, args);
        }
        if (self.current.kind == .kw_guard) {
            const start = self.advance();
            const condition = try self.parseExpression(0);
            _ = try self.expect(.comma, "expected ',' before guard rejection reason");
            const reason = try self.parseExpression(0);
            return self.node(.guard_stmt, self.join(start.span, self.ast.get(reason).span), "", "", &.{ condition, reason });
        }
        if (self.current.kind == .kw_reject) {
            const start = self.advance();
            const reason = try self.parseExpression(0);
            if (self.current.kind == .comma) {
                _ = self.advance();
                const successor = try self.parseExpression(0);
                return self.node(.reject_stmt, self.join(start.span, self.ast.get(successor).span), "", "", &.{ reason, successor });
            }
            return self.node(.reject_stmt, self.join(start.span, self.ast.get(reason).span), "", "", &.{reason});
        }
        if (self.current.kind == .identifier and self.lookahead.kind == .assign) {
            const name = self.advance();
            _ = self.advance();
            const expr = try self.parseExpression(0);
            return self.node(.let_stmt, self.join(name.span, self.ast.get(expr).span), name.lexeme, "", &.{expr});
        }
        if (self.current.kind == .identifier and std.mem.eql(u8, self.current.lexeme, "choose") and
            (self.lookahead.kind == .newline or self.lookahead.kind == .semicolon))
        {
            // Keep a bare identifier named choose usable at the end of a block.
            var lexer = self.lexer;
            var next = lexer.next();
            while (next.kind == .newline or next.kind == .semicolon) next = lexer.next();
            if (!contains(&.{ .kw_end, .kw_or, .kw_else, .kw_elsif, .kw_when, .eof }, next.kind)) {
                const choice = try self.parseChoose();
                return self.node(.expr_stmt, self.ast.get(choice).span, "", "", &.{choice});
            }
        }

        const expr = try self.parseExpression(0);
        return self.node(.expr_stmt, self.ast.get(expr).span, "", "", &.{expr});
    }

    fn enterExpression(self: *Parser) !void {
        if (self.expression_depth >= max_expression_depth) {
            try self.errorAt(self.current.span, "expression nesting exceeds parser limit");
            return error.ExpressionNestingTooDeep;
        }
        self.expression_depth += 1;
    }

    fn parseExpression(self: *Parser, min_prec: u8) anyerror!NodeId {
        try self.enterExpression();
        defer self.expression_depth -= 1;
        var lhs = try self.parsePrefix();
        while (true) {
            if (self.current.kind == .l_paren) {
                const args = try self.parseArguments();
                const callee = self.ast.get(lhs);
                lhs = try self.node(.call, self.join(callee.span, self.previousSpan()), "", "", try self.prepend(lhs, args));
                continue;
            }
            if (self.current.kind == .dot) {
                _ = self.advance();
                const member = try self.expectIdentifier("expected member name after '.'");
                if (self.current.kind == .l_paren) {
                    const args = try self.parseArguments();
                    const base = self.ast.get(lhs);
                    const kind: ast_mod.Kind = if (std.mem.eql(u8, member.lexeme, "new")) .record_new else if (std.mem.eql(u8, member.lexeme, "with")) .record_with else .method_call;
                    lhs = try self.node(kind, self.join(base.span, self.previousSpan()), member.lexeme, "", try self.prepend(lhs, args));
                } else {
                    const base = self.ast.get(lhs);
                    if (std.mem.endsWith(u8, member.lexeme, "?")) {
                        lhs = try self.node(.method_call, self.join(base.span, member.span), member.lexeme, "", &.{lhs});
                    } else {
                        lhs = try self.node(.field_get, self.join(base.span, member.span), member.lexeme, "", &.{lhs});
                    }
                }
                continue;
            }
            const prec = precedence(self.current.kind) orelse break;
            if (prec < min_prec) break;
            const op = self.advance();
            const next_min: u8 = prec + (if (op.kind == .kw_implies) @as(u8, 0) else 1);
            const rhs = try self.parseExpression(next_min);
            const span = self.join(self.ast.get(lhs).span, self.ast.get(rhs).span);
            lhs = try self.node(.binary, span, "", op.lexeme, &.{ lhs, rhs });
        }
        return lhs;
    }

    fn parsePrefix(self: *Parser) anyerror!NodeId {
        const tok = self.current;
        switch (tok.kind) {
            .identifier => {
                _ = self.advance();
                return self.node(.identifier, tok.span, tok.lexeme, "", &.{});
            },
            .integer => {
                _ = self.advance();
                return self.node(.integer, tok.span, tok.lexeme, "", &.{});
            },
            .kw_true, .kw_false => {
                _ = self.advance();
                return self.node(.boolean, tok.span, tok.lexeme, "", &.{});
            },
            .symbol => {
                _ = self.advance();
                return self.node(.symbol, tok.span, tok.lexeme, "", &.{});
            },
            .minus, .kw_not => {
                _ = self.advance();
                const operand = try self.parseExpression(if (tok.kind == .kw_not) 4 else 8);
                return self.node(.unary, self.join(tok.span, self.ast.get(operand).span), "", tok.lexeme, &.{operand});
            },
            .l_paren => {
                _ = self.advance();
                const expr = try self.parseExpression(0);
                _ = try self.expect(.r_paren, "expected ')' after expression");
                return expr;
            },
            .kw_if => return self.parseIf(),
            .kw_case => return self.parseCase(),
            .kw_implies => return self.parsePrefixImplies(),
            .kw_forall => return self.parseForall(),
            .kw_induct => return self.parseInduct(),
            .kw_init, .kw_step => return self.parseProofPhase(),
            .kw_rewrite => return self.parseRewrite(),
            .kw_have => return self.parseHave(),
            .kw_refl, .kw_qed => {
                _ = self.advance();
                return self.node(if (tok.kind == .kw_refl) .refl else .qed, tok.span, "", tok.lexeme, &.{});
            },
            else => {
                try self.errorAt(tok.span, "expected expression");
                if (tok.kind != .eof) _ = self.advance();
                return self.node(.identifier, tok.span, "<error>", "", &.{});
            },
        }
    }

    fn parseArguments(self: *Parser) ![]const NodeId {
        _ = self.advance();
        self.skipNewlines();
        var args: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .r_paren and self.current.kind != .eof) {
            if (self.current.kind == .identifier and self.lookahead.kind == .colon) {
                const name = self.advance();
                _ = self.advance();
                const value = try self.parseExpression(0);
                try args.append(self.allocator, try self.node(.named_arg, self.join(name.span, self.ast.get(value).span), name.lexeme, "", &.{value}));
            } else try args.append(self.allocator, try self.parseExpression(0));
            self.skipNewlines();
            if (self.current.kind != .comma) break;
            _ = self.advance();
            self.skipNewlines();
        }
        _ = try self.expect(.r_paren, "expected ')' after arguments");
        return args.items;
    }

    fn parseIf(self: *Parser) !NodeId {
        const start = self.advance();
        const cond = try self.parseExpression(0);
        if (self.current.kind == .kw_then) _ = self.advance();
        self.skipSeparators();
        const then_body = try self.parseBlock(&.{ .kw_elsif, .kw_else, .kw_end });
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        try kids.append(self.allocator, cond);
        try kids.append(self.allocator, then_body);
        while (self.current.kind == .kw_elsif) {
            const arm_start = self.advance();
            const arm_cond = try self.parseExpression(0);
            if (self.current.kind == .kw_then) _ = self.advance();
            self.skipSeparators();
            const arm_body = try self.parseBlock(&.{ .kw_elsif, .kw_else, .kw_end });
            try kids.append(self.allocator, try self.node(.elsif_arm, self.join(arm_start.span, self.ast.get(arm_body).span), "", "", &.{ arm_cond, arm_body }));
        }
        if (self.current.kind == .kw_else) {
            const else_tok = self.advance();
            if (self.current.kind == .kw_then) _ = self.advance();
            self.skipSeparators();
            const body = try self.parseBlock(&.{.kw_end});
            try kids.append(self.allocator, try self.node(.else_arm, self.join(else_tok.span, self.ast.get(body).span), "", "", &.{body}));
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.if_expr, self.join(start.span, end.span), "", "", kids.items);
    }

    fn parseChoose(self: *Parser) anyerror!NodeId {
        try self.enterExpression();
        defer self.expression_depth -= 1;
        const start = self.advance();
        var alternatives: std.ArrayListUnmanaged(NodeId) = .empty;
        try alternatives.append(self.allocator, try self.parseBlock(&.{ .kw_or, .kw_end }));
        while (self.current.kind == .kw_or) {
            _ = self.advance();
            try alternatives.append(self.allocator, try self.parseBlock(&.{ .kw_or, .kw_end }));
        }
        const end = try self.expect(.kw_end, "expected 'end' after choose alternatives");
        if (alternatives.items.len < 2) try self.errorAt(start.span, "choose requires at least two alternatives");
        for (alternatives.items) |alternative| if (self.ast.childIds(alternative).len == 0) {
            try self.errorAt(self.ast.get(alternative).span, "empty choose alternative");
        };
        return self.node(.choose_expr, self.join(start.span, end.span), "", "", alternatives.items);
    }

    fn parseCase(self: *Parser) !NodeId {
        const start = self.advance();
        const subject = try self.parseExpression(0);
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        try kids.append(self.allocator, subject);
        self.skipSeparators();
        while (self.current.kind == .kw_when) {
            const arm_start = self.advance();
            const pattern = try self.parsePattern();
            if (self.current.kind == .kw_then) _ = self.advance();
            self.skipSeparators();
            const body = try self.parseBlock(&.{ .kw_when, .kw_else, .kw_end });
            try kids.append(self.allocator, try self.node(.match_arm, self.join(arm_start.span, self.ast.get(body).span), "", "", &.{ pattern, body }));
            self.skipSeparators();
        }
        if (self.current.kind == .kw_else) {
            const else_tok = self.advance();
            self.skipSeparators();
            const body = try self.parseBlock(&.{.kw_end});
            try kids.append(self.allocator, try self.node(.else_arm, self.join(else_tok.span, self.ast.get(body).span), "", "", &.{body}));
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.case_expr, self.join(start.span, end.span), "", "", kids.items);
    }

    fn parsePattern(self: *Parser) !NodeId {
        const tok = self.current;
        if (tok.kind == .identifier or tok.kind == .symbol or tok.kind == .integer) {
            _ = self.advance();
            var name = tok.lexeme;
            while (tok.kind == .identifier and self.current.kind == .dot) {
                _ = self.advance();
                const member = try self.expectIdentifier("expected qualified constructor component");
                name = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ name, member.lexeme });
            }
            const args = if (tok.kind == .identifier and self.current.kind == .l_paren) try self.parseArguments() else &.{};
            return self.node(.pattern, self.join(tok.span, self.previousSpan()), name, "", args);
        }
        try self.errorAt(tok.span, "expected case pattern");
        return self.node(.pattern, tok.span, "<error>", "", &.{});
    }

    fn parseLambdaParams(self: *Parser) ![]const NodeId {
        _ = self.advance(); // |
        var params: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind != .pipe and self.current.kind != .eof) {
            try params.append(self.allocator, try self.parseParam("expected lambda parameter"));
            if (self.current.kind != .comma) break;
            _ = self.advance();
        }
        _ = try self.expect(.pipe, "expected closing '|' in block parameters");
        return params.items;
    }

    fn parseInduct(self: *Parser) !NodeId {
        const start = self.advance();
        const target = try self.expectIdentifier("expected induction variable");
        if (self.current.kind == .kw_do) _ = self.advance();
        self.skipSeparators();
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        while (self.current.kind == .kw_when) {
            const arm_start = self.advance();
            const pattern = try self.parsePattern();
            self.skipSeparators();
            const body = try self.parseBlock(&.{ .kw_when, .kw_end });
            try kids.append(self.allocator, try self.node(.match_arm, self.join(arm_start.span, self.ast.get(body).span), "", "", &.{ pattern, body }));
            self.skipSeparators();
        }
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.induct, self.join(start.span, end.span), target.lexeme, "", kids.items);
    }

    fn parseRewrite(self: *Parser) !NodeId {
        const start = self.advance();
        const lemma = try self.expectIdentifier("expected rewrite lemma");
        var lemma_name = lemma.lexeme;
        while (self.current.kind == .dot) {
            _ = self.advance();
            const member = try self.expectIdentifier("expected qualified lemma component");
            lemma_name = try std.fmt.allocPrint(self.allocator, "{s}.{s}", .{ lemma_name, member.lexeme });
        }
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .l_paren) try kids.appendSlice(self.allocator, try self.parseArguments());
        return self.node(.rewrite, self.join(start.span, self.previousSpan()), lemma_name, "", kids.items);
    }

    fn parseHave(self: *Parser) !NodeId {
        const start = self.advance();
        const name = try self.expectIdentifier("expected hypothesis name");
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .colon) {
            _ = self.advance();
            try kids.append(self.allocator, try self.parseExpression(0));
        }
        if (self.current.kind == .assign) {
            _ = self.advance();
            try kids.append(self.allocator, try self.parseExpression(0));
        }
        return self.node(.have, self.join(start.span, self.previousSpan()), name.lexeme, "", kids.items);
    }

    fn parseProofPhase(self: *Parser) !NodeId {
        const start = self.advance();
        const phase_name = start.lexeme;
        var kids: std.ArrayListUnmanaged(NodeId) = .empty;
        if (self.current.kind == .kw_do) {
            _ = self.advance();
            if (self.current.kind == .pipe) try kids.appendSlice(self.allocator, try self.parseLambdaParams());
        }
        self.skipSeparators();
        try kids.append(self.allocator, try self.parseBlock(&.{.kw_end}));
        const end = if (self.current.kind == .kw_end) self.advance() else self.current;
        return self.node(.proof_phase, self.join(start.span, end.span), phase_name, "", kids.items);
    }

    fn parsePrefixImplies(self: *Parser) !NodeId {
        const start = self.advance();
        const lhs = try self.parseExpression(2);
        if (self.current.kind == .comma) _ = self.advance() else try self.errorAt(self.current.span, "expected ',' after implies premise");
        const rhs = try self.parseExpression(1);
        return self.node(.binary, self.join(start.span, self.ast.get(rhs).span), "", "implies", &.{ lhs, rhs });
    }

    fn parseForall(self: *Parser) !NodeId {
        const start = self.advance();
        var binders: std.ArrayListUnmanaged(NodeId) = .empty;
        var body_separator_consumed = false;
        while (self.current.kind == .identifier) {
            try binders.append(self.allocator, try self.parseParam("expected forall binder"));
            if (self.current.kind != .comma) break;
            _ = self.advance();
            if (self.current.kind == .identifier and self.lookahead.kind == .colon) continue;
            body_separator_consumed = true;
            break;
        }
        if (!body_separator_consumed) {
            if (self.current.kind == .comma) _ = self.advance() else try self.errorAt(self.current.span, "expected ',' before forall body");
        }
        const body = try self.parseExpression(0);
        try binders.append(self.allocator, body);
        return self.node(.forall_expr, self.join(start.span, self.ast.get(body).span), "", "", binders.items);
    }

    fn precedence(kind: Kind) ?u8 {
        return switch (kind) {
            .kw_implies => 1,
            .kw_or => 2,
            .kw_and => 3,
            .eq_eq, .bang_eq, .less, .less_eq, .greater, .greater_eq => 5,
            .plus, .minus => 6,
            .star => 7,
            else => null,
        };
    }

    fn prepend(self: *Parser, first: NodeId, rest: []const NodeId) ![]const NodeId {
        const out = try self.allocator.alloc(NodeId, rest.len + 1);
        out[0] = first;
        @memcpy(out[1..], rest);
        return out;
    }

    fn node(self: *Parser, kind: ast_mod.Kind, span: span_mod.Span, name: []const u8, op: []const u8, kids: []const NodeId) !NodeId {
        return self.ast.add(kind, span, name, op, kids);
    }

    fn advance(self: *Parser) token_mod.Token {
        const old = self.current;
        self.current = self.lookahead;
        self.lookahead = self.lexer.next();
        return old;
    }

    fn expect(self: *Parser, kind: Kind, message: []const u8) !token_mod.Token {
        if (self.current.kind == kind) return self.advance();
        try self.errorAt(self.current.span, message);
        return error.ExpectedToken;
    }

    fn expectIdentifier(self: *Parser, message: []const u8) !token_mod.Token {
        if (self.current.kind == .identifier or self.current.kind == .kw_init) return self.advance();
        try self.errorAt(self.current.span, message);
        return error.ExpectedIdentifier;
    }

    fn errorAt(self: *Parser, span: span_mod.Span, message: []const u8) !void {
        try self.ast.errors.append(self.allocator, .{ .span = span, .message = message });
    }

    fn skipSeparators(self: *Parser) void {
        while (self.current.kind == .newline or self.current.kind == .semicolon) _ = self.advance();
    }

    fn skipNewlines(self: *Parser) void {
        while (self.current.kind == .newline) _ = self.advance();
    }

    fn recoverTopLevel(self: *Parser) void {
        while (self.current.kind != .eof and self.current.kind != .newline and !isTopLevel(self.current.kind)) _ = self.advance();
        self.skipSeparators();
    }

    fn recoverBlock(self: *Parser) void {
        while (self.current.kind != .eof and self.current.kind != .newline and self.current.kind != .semicolon and self.current.kind != .kw_end and self.current.kind != .kw_when and !isTopLevel(self.current.kind)) _ = self.advance();
        self.skipSeparators();
    }

    fn previousSpan(self: *const Parser) span_mod.Span {
        return .{ .source = self.current.span.source, .start = self.current.span.start, .end = self.current.span.start };
    }

    fn join(_: *Parser, a: span_mod.Span, b: span_mod.Span) span_mod.Span {
        return .{ .source = a.source, .start = a.start, .end = @max(a.end, b.end) };
    }

    fn sourceSlice(self: *const Parser, start: u32, end: u32) []const u8 {
        return self.source[start..end];
    }
};

fn contains(items: []const Kind, kind: Kind) bool {
    for (items) |item| if (item == kind) return true;
    return false;
}
fn isTopLevel(kind: Kind) bool {
    return switch (kind) {
        .kw_require, .kw_type, .kw_record, .kw_sig, .kw_def, .kw_law, .kw_proof, .kw_machine, .kw_implement => true,
        else => false,
    };
}
