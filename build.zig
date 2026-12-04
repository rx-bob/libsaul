const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.graph.host;
    const optimize = b.standardOptimizeOption(.{});

    const saul_module = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    const saul = b.addExecutable(.{ .name = "saul", .root_module = saul_module });
    b.installArtifact(saul);

    const lib_module = b.createModule(.{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
    });
    const tests = b.addTest(.{ .root_module = lib_module });
    const run_tests = b.addRunArtifact(tests);
    const test_step = b.step("test", "Run libsaul unit tests");
    test_step.dependOn(&run_tests.step);
    for ([_][]const u8{
        "tests/frontend_test.zig",
        "tests/desugar_test.zig",
        "tests/kernel_test.zig",
        "tests/conformance_test.zig",
    }) |source| {
        const frontend_tests = b.addTest(.{ .root_module = b.createModule(.{
            .root_source_file = b.path(source),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "libsaul", .module = lib_module }},
        }) });
        test_step.dependOn(&b.addRunArtifact(frontend_tests).step);
    }
}
