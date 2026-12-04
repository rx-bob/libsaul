const std = @import("std");
const args = @import("cli/args.zig");
const render_json = @import("cli/render_json.zig");
const render_pretty = @import("cli/render_pretty.zig");
const Bundle = @import("frontend/bundle.zig").Bundle;
const generator = @import("conformance/generator.zig");
const verify = @import("verification.zig");

pub fn main(init: std.process.Init) void {
    var stdout_buffer: [8192]u8 = undefined;
    var stderr_buffer: [2048]u8 = undefined;
    var stdout = std.Io.File.stdout().writerStreaming(init.io, &stdout_buffer);
    var stderr = std.Io.File.stderr().writerStreaming(init.io, &stderr_buffer);

    var exit_code = run(init, &stdout.interface, &stderr.interface) catch |err| failed: {
        stderr.interface.print("saul: {s}\n", .{@errorName(err)}) catch {};
        break :failed @as(u8, 2);
    };
    stdout.interface.flush() catch {
        exit_code = 2;
    };
    stderr.interface.flush() catch {
        exit_code = 2;
    };
    if (exit_code != 0) std.process.exit(exit_code);
}

fn run(init: std.process.Init, stdout: *std.Io.Writer, stderr: *std.Io.Writer) !u8 {
    const argv = try init.minimal.args.toSlice(init.arena.allocator());
    const options = args.parse(argv[1..]) catch {
        try stderr.writeAll(args.usage);
        return 2;
    };
    if (options.command == .help) {
        try stdout.writeAll(args.usage);
        return 0;
    }

    var bundle = Bundle.compileFiles(init.gpa, init.io, options.laws.?, options.proof) catch |err| {
        try stderr.print("saul: cannot load {s}: {s}\n", .{ options.laws.?, @errorName(err) });
        return 2;
    };
    defer bundle.deinit();
    const ok = try verify.run(&bundle, init.io);

    switch (options.command) {
        .check => {
            const diagnostics = bundle.diagnostics.slice();
            if (options.format == .json) {
                try render_json.render(stdout, bundle.sources, diagnostics);
                try stdout.writeByte('\n');
            } else {
                try render_pretty.render(if (ok) stdout else stderr, bundle.sources, diagnostics);
            }
            return if (ok) 0 else 1;
        },
        .traces => {
            if (!ok) {
                try render_pretty.render(stderr, bundle.sources, bundle.diagnostics.slice());
                return 1;
            }
            try generator.generateTraces(&bundle.module, init.gpa, options.machine.?, options.seed, options.count, options.max_steps, stdout);
            try stdout.writeByte('\n');
            return 0;
        },
        .help => unreachable,
    }
}
