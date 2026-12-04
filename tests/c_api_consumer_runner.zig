const std = @import("std");

extern fn saul_c_consumer_test() void;

test "strict C11 consumer exercises the libsaul ABI" {
    saul_c_consumer_test();
}

const Bytes = extern struct {
    ptr: [*]const u8,
    len: usize,

    fn from(slice: []const u8) Bytes {
        return .{ .ptr = slice.ptr, .len = slice.len };
    }

    fn json(allocator: std.mem.Allocator, value: anytype) !Bytes {
        return from(try std.json.Stringify.valueAlloc(allocator, value, .{}));
    }
};

const ReplayEffect = extern struct { request: Bytes, expected_reply: Bytes };
const ReplayStep = extern struct {
    index: usize,
    environment: bool,
    action: Bytes,
    effects: [*]const ReplayEffect,
    effect_count: usize,
    observation: Bytes,
    expected_verdict: Bytes,
};
const ReplayFixture = extern struct {
    machine: Bytes,
    expected_coverage: Bytes,
    init_args: Bytes,
    init_observation: Bytes,
    expected_init_verdict: Bytes,
    steps: [*]const ReplayStep,
    step_count: usize,
};

extern fn saul_c_consumer_replay(
    laws: Bytes,
    proof: Bytes,
    fixture: *const ReplayFixture,
    check: *const fn (Bytes, Bytes) callconv(.c) bool,
) void;

const Json = std.json.Value;
const Capture = struct {
    version: u32,
    machine: []const u8,
    contract_id: []const u8,
    init: struct { args: Json, observation: Json, verdict: Json },
    steps: []Step,

    const Step = struct {
        step: usize,
        action: Json,
        environment: bool = false,
        effects: []const Effect = &.{},
        observation: ?Json = null,
        observed_choice: ?Json = null,
        verdict: Json,
    };
    const Effect = struct { name: []const u8, args: Json, result: Json };
};

test "C replays the captured Java router observation and a one-field repair" {
    var memory = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer memory.deinit();
    const allocator = memory.allocator();
    const source = @embedFile("fixtures/router_observations.json");
    const capture = try std.json.parseFromSliceLeaky(Capture, allocator, source, .{ .parse_numbers = false });
    try std.testing.expectEqual(1, capture.version);
    try std.testing.expectEqualStrings("ProviderQuotaRouter", capture.machine);
    try std.testing.expect(std.mem.indexOf(u8, source, "dev.saul4j") == null);
    try std.testing.expect(std.mem.indexOf(u8, source, "java.lang") == null);

    try expectVerdict(capture.init.verdict, "init", "matched");
    const steps = try allocator.alloc(ReplayStep, capture.steps.len);
    var saw_choice = false;
    for (capture.steps, steps, 1..) |step, *encoded, index| {
        try std.testing.expectEqual(index, step.step);
        try std.testing.expectEqual(!step.environment, step.observation != null);
        if (step.environment) {
            try std.testing.expectEqualStrings("accepted", step.verdict.object.get("status").?.string);
        } else {
            const action = step.action.object.get("name").?.string;
            try expectVerdict(step.verdict, action, if (index == steps.len) "field_mismatch" else "matched");
        }
        if (step.observed_choice) |choice| {
            const topic = step.action.object.get("args").?.array.items[0].object.get("$variant").?.string;
            const state = step.observation.?.object.get("state").?;
            const account = state.object.get("primary").?.object.get(topic).?;
            try std.testing.expect(eqlJson(choice, account));
            saw_choice = true;
        }
        const effects = try allocator.alloc(ReplayEffect, step.effects.len);
        for (step.effects, effects) |effect, *out| {
            out.* = .{
                .request = try Bytes.json(allocator, .{ .name = effect.name, .args = effect.args }),
                .expected_reply = try Bytes.json(allocator, .{ .ok = true, .result = effect.result }),
            };
        }
        encoded.* = .{
            .index = index,
            .environment = step.environment,
            .action = try Bytes.json(allocator, step.action),
            .effects = effects.ptr,
            .effect_count = effects.len,
            .observation = try Bytes.json(allocator, step.observation),
            .expected_verdict = try Bytes.json(allocator, step.verdict),
        };
    }
    try std.testing.expect(saw_choice);
    try std.testing.expect(steps.len >= 2);
    const fixture: ReplayFixture = .{
        .machine = .from(capture.machine),
        .expected_coverage = try Bytes.json(allocator, .{ .ok = true, .contract_id = capture.contract_id }),
        .init_args = try Bytes.json(allocator, capture.init.args),
        .init_observation = try Bytes.json(allocator, capture.init.observation),
        .expected_init_verdict = try Bytes.json(allocator, capture.init.verdict),
        .steps = steps.ptr,
        .step_count = steps.len,
    };
    const laws: Bytes = .from(@embedFile("fixtures/ProviderQuotaRouter.laws.saul"));
    const proof: Bytes = .from(@embedFile("fixtures/ProviderQuotaRouter.proof.saul"));
    saul_c_consumer_replay(laws, proof, &fixture, checkProjection);

    const last = steps.len - 1;
    const final = capture.steps[last];
    const terminal = final.verdict.object;
    try std.testing.expectEqualStrings("field_mismatch", terminal.get("kind").?.string);
    const path = terminal.get("field_path").?.array.items;
    var observation = final.observation.?;
    var field = observation.object.getPtr("state").?;
    for (path) |part| field = field.object.getPtr(part.string) orelse return error.MissingObservedField;
    try std.testing.expect(eqlJson(field.*, terminal.get("actual").?));
    field.* = terminal.get("expected").?;
    steps[last].observation = try Bytes.json(allocator, observation);
    steps[last].expected_verdict = try Bytes.json(allocator, .{
        .ok = true,
        .kind = "matched",
        .action = terminal.get("action").?.string,
        .field_path = @as([]const Json, &.{}),
        .expected = @as(?Json, null),
        .actual = @as(?Json, null),
    });
    saul_c_consumer_replay(laws, proof, &fixture, checkProjection);
}

fn expectVerdict(verdict: Json, action: []const u8, kind: []const u8) !void {
    try std.testing.expect(verdict == .object);
    try std.testing.expectEqual(6, verdict.object.count());
    for ([_][]const u8{ "ok", "kind", "action", "field_path", "expected", "actual" }) |key| {
        try std.testing.expect(verdict.object.contains(key));
    }
    try std.testing.expect(verdict.object.get("ok").?.bool);
    try std.testing.expectEqualStrings(action, verdict.object.get("action").?.string);
    try std.testing.expectEqualStrings(kind, verdict.object.get("kind").?.string);
}

fn checkProjection(expected_bytes: Bytes, actual_bytes: Bytes) callconv(.c) bool {
    var memory = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer memory.deinit();
    const allocator = memory.allocator();
    const expected = std.json.parseFromSliceLeaky(Json, allocator, expected_bytes.ptr[0..expected_bytes.len], .{ .parse_numbers = false }) catch return false;
    const actual = std.json.parseFromSliceLeaky(Json, allocator, actual_bytes.ptr[0..actual_bytes.len], .{ .parse_numbers = false }) catch return false;
    if (expected != .object or actual != .object) return false;
    for (expected.object.keys(), expected.object.values()) |key, value| {
        if (actual.object.get(key)) |entry| {
            if (eqlJson(value, entry)) continue;
        }
        std.debug.print("C replay field {s} differs: expected {s}, actual {s}\n", .{
            key, expected_bytes.ptr[0..expected_bytes.len], actual_bytes.ptr[0..actual_bytes.len],
        });
        return false;
    }
    return true;
}

fn eqlJson(left: Json, right: Json) bool {
    if (std.meta.activeTag(left) != std.meta.activeTag(right)) return false;
    return switch (left) {
        .null => true,
        .bool => left.bool == right.bool,
        .integer => left.integer == right.integer,
        .float => left.float == right.float,
        .number_string => std.mem.eql(u8, left.number_string, right.number_string),
        .string => std.mem.eql(u8, left.string, right.string),
        .array => same: {
            if (left.array.items.len != right.array.items.len) break :same false;
            for (left.array.items, right.array.items) |a, b| if (!eqlJson(a, b)) break :same false;
            break :same true;
        },
        .object => same: {
            if (left.object.count() != right.object.count()) break :same false;
            for (left.object.keys(), left.object.values()) |key, a| {
                const b = right.object.get(key) orelse break :same false;
                if (!eqlJson(a, b)) break :same false;
            }
            break :same true;
        },
    };
}
