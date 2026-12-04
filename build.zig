const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const saul = b.addExecutable(.{
        .name = "saul",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    b.installArtifact(saul);

    const lib_module = b.addModule("libsaul", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
    });
    const static = b.addLibrary(.{
        .name = "saul",
        .linkage = .static,
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/c_api.zig"),
            .target = target,
            .optimize = optimize,
            .pic = true,
        }),
    });
    const shared = b.addLibrary(.{
        .name = "saul",
        .linkage = .dynamic,
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/c_api.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    b.installArtifact(static);
    b.installArtifact(shared);
    b.getInstallStep().dependOn(&b.addInstallHeaderFile(b.path("include/libsaul.h"), "libsaul.h").step);

    const test_step = b.step("test", "Run libsaul unit and integration tests");
    const tests = b.addTest(.{ .root_module = lib_module });
    test_step.dependOn(&b.addRunArtifact(tests).step);
    const imports: []const std.Build.Module.Import = &.{.{ .name = "libsaul", .module = lib_module }};
    for ([_][]const u8{
        "tests/frontend_test.zig",
        "tests/desugar_test.zig",
        "tests/kernel_test.zig",
        "tests/conformance_test.zig",
    }) |source| {
        const unit = b.addTest(.{ .root_module = b.createModule(.{
            .root_source_file = b.path(source),
            .target = target,
            .optimize = optimize,
            .imports = imports,
        }) });
        test_step.dependOn(&b.addRunArtifact(unit).step);
    }

    const consumer_module = b.createModule(.{
        .root_source_file = b.path("tests/c_api_consumer_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    consumer_module.addIncludePath(b.path("include"));
    consumer_module.addCSourceFile(.{
        .file = b.path("tests/c_api_consumer.c"),
        .flags = &.{ "-std=c11", "-UNDEBUG" },
    });
    consumer_module.linkLibrary(static);
    test_step.dependOn(&b.addRunArtifact(b.addTest(.{ .root_module = consumer_module })).step);

    const cli_options = b.addOptions();
    cli_options.addOptionPath("saul_path", saul.getEmittedBin());
    const cli_module = b.createModule(.{
        .root_source_file = b.path("tests/cli_e2e_test.zig"),
        .target = target,
        .optimize = optimize,
    });
    cli_module.addOptions("cli_options", cli_options);
    test_step.dependOn(&b.addRunArtifact(b.addTest(.{ .root_module = cli_module })).step);
}
