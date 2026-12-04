const std = @import("std");
const diagnostics = @import("../ir/diagnostics.zig");
const json = @import("render_json.zig");

pub fn render(writer: *std.Io.Writer, sources: []const json.Source, entries: []const diagnostics.Diagnostic) std.Io.Writer.Error!void {
    if (entries.len == 0) {
        try writer.writeAll("Verification passed.\n");
        return;
    }
    for (entries) |entry| {
        var location_label: ?struct { source: json.Source, line: u32, column: u32 } = null;
        if (entry.span) |at| {
            if (json.sourceFor(sources, at)) |source| {
                if (source.lines.location(at.start)) |location| {
                    location_label = .{ .source = source, .line = location.line, .column = location.column };
                    try writer.print("{s}:{d}:{d}: ", .{ source.name, location.line, location.column });
                }
            }
        }
        try writer.print("{s}[{s}]: {s}\n", .{ @tagName(entry.severity), @tagName(entry.kind), entry.message });
        if (location_label) |label| {
            const start = label.source.lines.line_starts[label.line - 1];
            const tail = label.source.text[start..];
            const end = std.mem.indexOfScalar(u8, tail, '\n') orelse tail.len;
            try writer.print("{d: >4} | {s}\n", .{ label.line, std.mem.trimEnd(u8, tail[0..end], "\r") });
            try writer.writeAll("     | ");
            const indent = @min(label.column - 1, end);
            for (tail[0..indent]) |byte| {
                try writer.writeByte(if (byte == '\t') '\t' else ' ');
            }
            const at = entry.span.?;
            const length = @max(1, @min(at.end -| at.start, end - indent));
            try writer.splatByteAll('^', length);
            try writer.writeByte('\n');
        }
        if (entry.normalized_goal) |goal| try writer.print("Goal: {s}\n", .{goal});
        for (entry.normalized_hypotheses) |hypothesis| try writer.print("Given: {s}\n", .{hypothesis});
        if (entry.counterexample) |counterexample| {
            try writer.writeAll("Counterexample found — implementation violates law!\n");
            if (counterexample.summary) |summary| try writer.print("{s}\n", .{summary});
        }
    }
}
