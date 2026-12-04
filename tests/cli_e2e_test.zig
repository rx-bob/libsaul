const std = @import("std");
const testing = std.testing;
const saul = @import("cli_options").saul_path;

const laws =
    \\machine Counter
    \\  field value: Nat
    \\  init(value: Nat)
    \\  action bump()
    \\end
    \\law :identity do |n: Nat|
    \\  n == n
    \\end
    \\
;
const proof =
    \\require "LAWS"
    \\implement Counter
    \\  def init(value: Nat) : StepResult(Counter)
    \\    StepResult.accepted(Counter.new(value: value))
    \\  end
    \\  on bump() do
    \\    self.with(value: self.value + 1)
    \\  end
    \\end
    \\proof :identity do |n|
    \\  refl
    \\end
    \\
;

test "CLI check renders verdicts, trust diagnostics, and usage exit codes" {
    var files = testing.tmpDir(.{});
    defer files.cleanup();
    const io = testing.io;
    try files.dir.writeFile(io, .{ .sub_path = "LAWS.saul", .data = laws });
    try files.dir.writeFile(io, .{ .sub_path = "PROOF.saul", .data = proof });
    const good = try cli(files.dir, &.{ "check", "LAWS.saul", "PROOF.saul", "--json" });
    defer free(good);
    try expectExit(good, 0);
    try testing.expect(std.mem.indexOf(u8, good.stdout, "\"ok\":true") != null);

    try files.dir.writeFile(io, .{
        .sub_path = "PROOF.saul",
        .data = proof ++ "record Counter\n  field value: Nat\nend\n",
    });
    const bad = try cli(files.dir, &.{ "check", "LAWS.saul", "PROOF.saul" });
    defer free(bad);
    try expectExit(bad, 1);
    try testing.expect(std.mem.indexOf(u8, bad.stderr, "PROOF.saul:") != null);
    try testing.expect(std.mem.indexOf(u8, bad.stderr, "trust") != null);

    const missing = try cli(files.dir, &.{ "check", "missing.saul" });
    defer free(missing);
    try expectExit(missing, 2);
}

test "CLI traces outputs deterministic JSON" {
    var files = testing.tmpDir(.{});
    defer files.cleanup();
    try files.dir.writeFile(testing.io, .{ .sub_path = "LAWS.saul", .data = laws });
    try files.dir.writeFile(testing.io, .{ .sub_path = "PROOF.saul", .data = proof });
    const arguments = &.{ "traces", "LAWS.saul", "PROOF.saul", "--machine", "Counter", "--count", "4", "--seed", "7" };
    const first = try cli(files.dir, arguments);
    defer free(first);
    const second = try cli(files.dir, arguments);
    defer free(second);
    try expectExit(first, 0);
    try expectExit(second, 0);
    try testing.expectEqualStrings(first.stdout, second.stdout);
    try testing.expect(std.mem.indexOf(u8, first.stdout, "\"name\":\"bump\"") != null);
}

fn cli(directory: std.Io.Dir, arguments: []const []const u8) !std.process.RunResult {
    const executable = if (std.fs.path.isAbsolute(saul))
        try std.Io.Dir.realPathFileAbsoluteAlloc(testing.io, saul, testing.allocator)
    else
        try std.Io.Dir.cwd().realPathFileAlloc(testing.io, saul, testing.allocator);
    defer testing.allocator.free(executable);
    const argv = try std.mem.concat(testing.allocator, []const u8, &.{ &.{executable}, arguments });
    defer testing.allocator.free(argv);
    return std.process.run(testing.allocator, testing.io, .{ .argv = argv, .cwd = .{ .dir = directory } });
}

fn expectExit(result: std.process.RunResult, code: u8) !void {
    errdefer std.debug.print("stdout: {s}\nstderr: {s}\n", .{ result.stdout, result.stderr });
    try testing.expectEqual(std.process.Child.Term{ .exited = code }, result.term);
}

fn free(result: std.process.RunResult) void {
    testing.allocator.free(result.stdout);
    testing.allocator.free(result.stderr);
}
