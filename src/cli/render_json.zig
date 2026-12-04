const std = @import("std");
const diagnostics = @import("../ir/diagnostics.zig");
const span = @import("../ir/span.zig");

pub const Source = @import("../frontend/bundle.zig").Source;

pub fn sourceFor(sources: []const Source, at: span.Span) ?Source {
    for (sources) |source| {
        if (source.lines.source == at.source) return source;
    }
    return null;
}

pub fn render(writer: *std.Io.Writer, sources: []const Source, entries: []const diagnostics.Diagnostic) std.Io.Writer.Error!void {
    var ok = true;
    for (entries) |entry| {
        if (entry.severity == .@"error") ok = false;
    }
    var json: std.json.Stringify = .{ .writer = writer };
    try json.beginObject();
    try json.objectField("ok");
    try json.write(ok);
    try json.objectField("diagnostics");
    try json.beginArray();
    for (entries) |entry| {
        try json.beginObject();
        try json.objectField("severity");
        try json.write(@tagName(entry.severity));
        try json.objectField("kind");
        try json.write(@tagName(entry.kind));
        try json.objectField("message");
        try json.write(entry.message);
        if (entry.span) |at| {
            if (sourceFor(sources, at)) |source| {
                if (source.lines.location(at.start)) |location| {
                    try json.objectField("file");
                    try json.write(source.name);
                    try json.objectField("line");
                    try json.write(location.line);
                    try json.objectField("column");
                    try json.write(location.column);
                }
            }
        }
        if (entry.normalized_goal) |goal| {
            try json.objectField("goal");
            try json.write(goal);
        }
        if (entry.normalized_hypotheses.len != 0) {
            try json.objectField("hypotheses");
            try json.write(entry.normalized_hypotheses);
        }
        if (entry.counterexample) |counterexample| {
            try json.objectField("counterexample");
            if (counterexample.bindings_json) |bindings| {
                try json.beginWriteRaw();
                try json.writer.writeAll(bindings);
                json.endWriteRaw();
            } else {
                try json.write(counterexample.summary);
            }
        }
        try json.endObject();
    }
    try json.endArray();
    try json.endObject();
}
