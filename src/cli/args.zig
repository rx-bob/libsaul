const std = @import("std");

pub const usage =
    \\Usage:
    \\  saul check <laws.saul> [proof.saul] [--format pretty|json] [--json]
    \\  saul traces <laws.saul> [proof.saul] --machine <name>
    \\              [--count N] [--max-steps N] [--seed N]
    \\
;

pub const Options = struct {
    command: enum { check, traces, help },
    laws: ?[]const u8 = null,
    proof: ?[]const u8 = null,
    machine: ?[]const u8 = null,
    format: enum { pretty, json } = .pretty,
    count: u32 = 100,
    max_steps: u32 = 20,
    seed: u64 = 0,
};

pub fn parse(arguments: []const []const u8) error{InvalidArguments}!Options {
    if (arguments.len == 0) return error.InvalidArguments;
    if (eql(arguments[0], "--help")) return .{ .command = .help };
    var result: Options = .{
        .command = if (eql(arguments[0], "check"))
            .check
        else if (eql(arguments[0], "traces"))
            .traces
        else
            return error.InvalidArguments,
    };
    var index: usize = 1;
    while (index < arguments.len) : (index += 1) {
        const arg = arguments[index];
        if (eql(arg, "--help")) return .{ .command = .help };
        if (eql(arg, "--json") and result.command == .check) {
            result.format = .json;
            continue;
        }
        if (!std.mem.startsWith(u8, arg, "-")) {
            if (arg.len == 0) return error.InvalidArguments;
            if (result.laws == null) {
                result.laws = arg;
            } else if (result.proof == null) {
                result.proof = arg;
            } else return error.InvalidArguments;
            continue;
        }
        index += 1;
        if (index >= arguments.len) return error.InvalidArguments;
        const value = arguments[index];
        if (value.len == 0 or std.mem.startsWith(u8, value, "-")) return error.InvalidArguments;
        switch (result.command) {
            .check => {
                if (!eql(arg, "--format")) return error.InvalidArguments;
                result.format = if (eql(value, "pretty"))
                    .pretty
                else if (eql(value, "json"))
                    .json
                else
                    return error.InvalidArguments;
            },
            .traces => {
                if (eql(arg, "--machine")) {
                    result.machine = value;
                } else if (eql(arg, "--count")) {
                    result.count = std.fmt.parseUnsigned(u32, value, 10) catch return error.InvalidArguments;
                } else if (eql(arg, "--max-steps")) {
                    result.max_steps = std.fmt.parseUnsigned(u32, value, 10) catch return error.InvalidArguments;
                } else if (eql(arg, "--seed")) {
                    result.seed = std.fmt.parseUnsigned(u64, value, 10) catch return error.InvalidArguments;
                } else return error.InvalidArguments;
            },
            .help => unreachable,
        }
    }
    if (result.laws == null or (result.command == .traces and result.machine == null))
        return error.InvalidArguments;
    return result;
}

fn eql(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

test "parse standalone and two-file checks" {
    const standalone = try parse(&.{ "check", "standalone.saul" });
    try std.testing.expectEqualStrings("standalone.saul", standalone.laws.?);
    try std.testing.expectEqual(null, standalone.proof);
    try std.testing.expectEqual(.pretty, standalone.format);

    const strict = try parse(&.{ "check", "LAWS.saul", "PROOF.saul", "--json" });
    try std.testing.expectEqualStrings("PROOF.saul", strict.proof.?);
    try std.testing.expectEqual(.json, strict.format);
    try std.testing.expectEqual(.help, (try parse(&.{ "traces", "--help" })).command);
}

test "parse trace options and reject malformed usage" {
    const options = try parse(&.{
        "traces",      "LAWS.saul", "--machine", "Account",              "--count", "10",
        "--max-steps", "2",         "--seed",    "18446744073709551615",
    });
    try std.testing.expectEqualStrings("Account", options.machine.?);
    try std.testing.expectEqual(@as(u32, 10), options.count);
    try std.testing.expectEqual(@as(u32, 2), options.max_steps);
    try std.testing.expectEqual(std.math.maxInt(u64), options.seed);
    try std.testing.expectError(error.InvalidArguments, parse(&.{ "traces", "LAWS.saul" }));
    try std.testing.expectError(error.InvalidArguments, parse(&.{ "check", "LAWS.saul", "--format", "yaml" }));
    try std.testing.expectError(error.InvalidArguments, parse(&.{ "traces", "LAWS.saul", "--machine", "Account", "--count", "4294967296" }));
}
