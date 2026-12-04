const std = @import("std");
const span_mod = @import("../ir/span.zig");
const token_mod = @import("token.zig");

pub const Lexer = struct {
    source: []const u8,
    source_id: span_mod.SourceId,
    offset: usize = 0,

    pub fn init(source_id: span_mod.SourceId, source: []const u8) Lexer {
        return .{ .source = source, .source_id = source_id };
    }

    pub fn next(self: *Lexer) token_mod.Token {
        self.skipHorizontalSpaceAndComments();
        const start = self.offset;
        if (start >= self.source.len) return self.make(.eof, start, start);

        const c = self.source[self.offset];
        if (c == '\n' or c == '\r') {
            self.offset += 1;
            if (c == '\r' and self.offset < self.source.len and self.source[self.offset] == '\n') self.offset += 1;
            return self.make(.newline, start, self.offset);
        }

        if (isIdentStart(c)) {
            self.offset += 1;
            while (self.offset < self.source.len and isIdentContinue(self.source[self.offset])) : (self.offset += 1) {}
            if (self.offset < self.source.len and self.source[self.offset] == '?') self.offset += 1;
            return self.make(keyword(self.source[start..self.offset]), start, self.offset);
        }
        if (isDigit(c)) {
            self.offset += 1;
            while (self.offset < self.source.len and (isDigit(self.source[self.offset]) or self.source[self.offset] == '_')) : (self.offset += 1) {}
            const raw = self.source[start..self.offset];
            if (!validInteger(raw)) return self.make(.invalid, start, self.offset);
            return self.make(.integer, start, self.offset);
        }
        if (c == '"') {
            self.offset += 1;
            while (self.offset < self.source.len and self.source[self.offset] != '"' and self.source[self.offset] != '\n' and self.source[self.offset] != '\r') {
                if (self.source[self.offset] == '\\' and self.offset + 1 < self.source.len) self.offset += 1;
                self.offset += 1;
            }
            if (self.offset < self.source.len and self.source[self.offset] == '"') {
                self.offset += 1;
                return self.make(.string, start, self.offset);
            }
            return self.make(.invalid, start, self.offset);
        }
        if (c == ':' and self.offset + 1 < self.source.len and isIdentStart(self.source[self.offset + 1])) {
            self.offset += 2;
            while (self.offset < self.source.len and isIdentContinue(self.source[self.offset])) : (self.offset += 1) {}
            if (self.offset < self.source.len and self.source[self.offset] == '?') self.offset += 1;
            return self.make(.symbol, start, self.offset);
        }

        self.offset += 1;
        const kind: token_mod.Kind = switch (c) {
            '(' => .l_paren,
            ')' => .r_paren,
            '{' => .l_brace,
            '}' => .r_brace,
            ',' => .comma,
            ':' => .colon,
            '.' => .dot,
            '|' => .pipe,
            ';' => .semicolon,
            '+' => .plus,
            '*' => .star,
            '-' => if (self.consume('>')) .arrow else .minus,
            '=' => if (self.consume('=')) .eq_eq else if (self.consume('>')) .arrow else .assign,
            '!' => if (self.consume('=')) .bang_eq else .invalid,
            '<' => if (self.consume('=')) .less_eq else .less,
            '>' => if (self.consume('=')) .greater_eq else .greater,
            else => .invalid,
        };
        return self.make(kind, start, self.offset);
    }

    fn skipHorizontalSpaceAndComments(self: *Lexer) void {
        while (self.offset < self.source.len) {
            switch (self.source[self.offset]) {
                ' ', '\t', '\x0b', '\x0c' => self.offset += 1,
                '#' => {
                    while (self.offset < self.source.len and self.source[self.offset] != '\n' and self.source[self.offset] != '\r') : (self.offset += 1) {}
                },
                else => return,
            }
        }
    }

    fn consume(self: *Lexer, expected: u8) bool {
        if (self.offset < self.source.len and self.source[self.offset] == expected) {
            self.offset += 1;
            return true;
        }
        return false;
    }

    fn make(self: *const Lexer, kind: token_mod.Kind, start: usize, end: usize) token_mod.Token {
        return .{
            .kind = kind,
            .span = .{ .source = self.source_id, .start = @intCast(start), .end = @intCast(end) },
            .lexeme = self.source[start..end],
        };
    }
};

fn isIdentStart(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_';
}
fn isIdentContinue(c: u8) bool {
    return isIdentStart(c) or isDigit(c);
}
fn isDigit(c: u8) bool {
    return c >= '0' and c <= '9';
}
fn validInteger(raw: []const u8) bool {
    if (raw.len == 0 or raw[0] == '_' or raw[raw.len - 1] == '_') return false;
    for (raw, 0..) |c, i| {
        if (c == '_' and (i == 0 or raw[i - 1] == '_')) return false;
        if (c != '_' and !isDigit(c)) return false;
    }
    return true;
}

fn keyword(word: []const u8) token_mod.Kind {
    const Pair = struct { []const u8, token_mod.Kind };
    const pairs = [_]Pair{
        .{ "require", .kw_require },     .{ "type", .kw_type },       .{ "record", .kw_record }, .{ "sig", .kw_sig },
        .{ "def", .kw_def },             .{ "law", .kw_law },         .{ "proof", .kw_proof },   .{ "machine", .kw_machine },
        .{ "implement", .kw_implement }, .{ "field", .kw_field },     .{ "init", .kw_init },     .{ "action", .kw_action },
        .{ "invariant", .kw_invariant }, .{ "on", .kw_on },           .{ "do", .kw_do },         .{ "end", .kw_end },
        .{ "when", .kw_when },           .{ "then", .kw_then },       .{ "elsif", .kw_elsif },   .{ "else", .kw_else },
        .{ "case", .kw_case },           .{ "if", .kw_if },           .{ "guard", .kw_guard },   .{ "reject", .kw_reject },
        .{ "induct", .kw_induct },       .{ "rewrite", .kw_rewrite }, .{ "have", .kw_have },     .{ "refl", .kw_refl },
        .{ "qed", .kw_qed },             .{ "step", .kw_step },       .{ "forall", .kw_forall }, .{ "implies", .kw_implies },
        .{ "and", .kw_and },             .{ "or", .kw_or },           .{ "not", .kw_not },       .{ "true", .kw_true },
        .{ "false", .kw_false },
    };
    for (pairs) |pair| if (std.mem.eql(u8, word, pair[0])) return pair[1];
    return .identifier;
}
