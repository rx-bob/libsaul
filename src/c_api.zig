const std = @import("std");
const Bundle = @import("frontend/bundle.zig").Bundle;
const codec = @import("conformance/json_codec.zig");
const obligations = @import("conformance/obligations.zig");
const witness = @import("conformance/witness.zig");
const replay = @import("conformance/replay.zig");
const coverage = @import("conformance/coverage.zig");
const generator = @import("conformance/generator.zig");
const ShrinkSession = @import("conformance/shrinker.zig").ShrinkSession;
const render = @import("cli/render_json.zig");
const verify = @import("verification.zig");

const allocator = std.heap.smp_allocator;

pub const SaulBytes = extern struct {
    ptr: ?[*]const u8,
    len: usize,

    fn from(bytes: []const u8) SaulBytes {
        return .{ .ptr = bytes.ptr, .len = bytes.len };
    }

    fn slice(self: SaulBytes) ?[]const u8 {
        if (self.ptr) |ptr| return ptr[0..self.len];
        if (self.len == 0) return "";
        return null;
    }
};
const empty_bytes: SaulBytes = .{ .ptr = null, .len = 0 };

const SaulBundle = struct {
    bundle: Bundle,
    lock: std.atomic.Mutex = .unlocked,
    refs: std.atomic.Value(usize) = .init(1),
    verified: ?bool = null,
    obligation_exports: std.AutoHashMapUnmanaged(@import("ir/core.zig").SymId, []const u8) = .empty,

    fn acquire(self: *SaulBundle) void {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
    }

    fn ensureVerified(self: *SaulBundle) !bool {
        if (self.verified) |ok| return ok;
        const ok = try verify.run(&self.bundle, std.Io.Threaded.global_single_threaded.io());
        self.verified = ok;
        return ok;
    }
};
const SaulCoverage = struct {
    owner: *SaulBundle,
    run: coverage.Run,
    refs: std.atomic.Value(usize) = .init(1),
};
const SaulReplay = struct {
    owner: *SaulBundle,
    session: replay.Session,
    run: ?*SaulCoverage,
};
const SaulShrinker = struct {
    owner: *SaulBundle,
    session: ShrinkSession,
    failure: ?anyerror = null,
};

fn owned(slice: []const u8) SaulBytes {
    if (slice.len == 0) return empty_bytes;
    return SaulBytes.from(allocator.dupe(u8, slice) catch return empty_bytes);
}

fn diagnostic(err: anyerror) SaulBytes {
    const message = std.fmt.allocPrint(allocator, "{{\"ok\":false,\"error\":\"{s}\"}}", .{@errorName(err)}) catch return empty_bytes;
    return SaulBytes.from(message);
}

export fn saul_bundle_compile(laws_name: SaulBytes, laws_source: SaulBytes, proof_name: SaulBytes, proof_source: SaulBytes) callconv(.c) ?*SaulBundle {
    const name = laws_name.slice() orelse return null;
    const source = laws_source.slice() orelse return null;
    const companion_name = proof_name.slice() orelse return null;
    const companion_source = proof_source.slice() orelse return null;
    const handle = allocator.create(SaulBundle) catch return null;
    const bundle = Bundle.compile(
        allocator,
        if (std.unicode.utf8ValidateSlice(name)) name else "LAWS",
        source,
        if (proof_source.ptr != null) if (std.unicode.utf8ValidateSlice(companion_name)) companion_name else "PROOF" else null,
        if (proof_source.ptr != null) companion_source else null,
    ) catch {
        allocator.destroy(handle);
        return null;
    };
    handle.* = .{ .bundle = bundle };
    return handle;
}

export fn saul_bundle_verify(bundle_ptr: ?*SaulBundle) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    handle.acquire();
    defer handle.lock.unlock();
    _ = handle.ensureVerified() catch |err| return diagnostic(err);
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    render.render(&out.writer, handle.bundle.sources, handle.bundle.diagnostics.slice()) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_machine_describe(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    const name = machine_name.slice() orelse return diagnostic(error.InvalidBytes);
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch |err| return diagnostic(err))) return diagnostic(error.UnverifiedBundle);
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    codec.describeMachineJson(&handle.bundle.module, allocator, name, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_machine_export_obligations(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes, version: u32) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    const name = machine_name.slice() orelse return diagnostic(error.InvalidBytes);
    if (version != obligations.version) return diagnostic(error.UnsupportedObligationVersion);
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch |err| return diagnostic(err))) return diagnostic(error.UnverifiedBundle);
    const machine = codec.machine(&handle.bundle.module, name) catch |err| return diagnostic(err);
    if (handle.obligation_exports.get(machine.name)) |cached| return owned(cached);
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    obligations.write(&handle.bundle.module, machine, handle.bundle.sources, allocator, &out.writer) catch |err| return diagnostic(err);
    const result = out.toOwnedSlice() catch |err| return diagnostic(err);
    handle.obligation_exports.put(allocator, machine.name, result) catch |err| {
        allocator.free(result);
        return diagnostic(err);
    };
    return owned(result);
}

export fn saul_machine_init(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes, args_json: SaulBytes) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    const name = machine_name.slice() orelse return diagnostic(error.InvalidBytes);
    const args = args_json.slice() orelse return diagnostic(error.InvalidBytes);
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch |err| return diagnostic(err))) return diagnostic(error.UnverifiedBundle);
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    codec.evalMachineInitJson(&handle.bundle.module, scratch.allocator(), name, args, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_machine_step(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes, state_json: SaulBytes, action_json: SaulBytes) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    const name = machine_name.slice() orelse return diagnostic(error.InvalidBytes);
    const state = state_json.slice() orelse return diagnostic(error.InvalidBytes);
    const action = action_json.slice() orelse return diagnostic(error.InvalidBytes);
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch |err| return diagnostic(err))) return diagnostic(error.UnverifiedBundle);
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    codec.evalMachineStepJson(&handle.bundle.module, scratch.allocator(), name, state, action, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_machine_validate_trace(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes, trace_json: SaulBytes) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    const name = machine_name.slice() orelse return diagnostic(error.InvalidBytes);
    const trace = trace_json.slice() orelse return diagnostic(error.InvalidBytes);
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch |err| return diagnostic(err))) return diagnostic(error.UnverifiedBundle);
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    codec.validateTraceInputs(&handle.bundle.module, scratch.allocator(), name, trace, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_machine_generate_traces(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes, seed: u64, count: u32, max_steps: u32) callconv(.c) SaulBytes {
    const handle = bundle_ptr orelse return diagnostic(error.InvalidBundle);
    const name = machine_name.slice() orelse return diagnostic(error.InvalidBytes);
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch |err| return diagnostic(err))) return diagnostic(error.UnverifiedBundle);
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    generator.generateTraces(&handle.bundle.module, allocator, name, seed, count, max_steps, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_replay_start(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes) callconv(.c) ?*SaulReplay {
    const handle = bundle_ptr orelse return null;
    const name = machine_name.slice() orelse return null;
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch return null)) return null;
    const session = replay.Session.start(&handle.bundle.module, allocator, name) catch return null;
    return newReplay(handle, session, null);
}

export fn saul_coverage_start(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes) callconv(.c) ?*SaulCoverage {
    const handle = bundle_ptr orelse return null;
    const name = machine_name.slice() orelse return null;
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch return null)) return null;

    const run_handle = allocator.create(SaulCoverage) catch return null;
    const run = coverage.Run.init(&handle.bundle.module, allocator, name) catch {
        allocator.destroy(run_handle);
        return null;
    };
    run_handle.* = .{ .owner = handle, .run = run };
    _ = handle.refs.fetchAdd(1, .monotonic);
    return run_handle;
}

export fn saul_replay_start_covered(run_ptr: ?*SaulCoverage, purpose_id: u32) callconv(.c) ?*SaulReplay {
    const run = run_ptr orelse return null;
    const purpose: coverage.Purpose = switch (purpose_id) {
        0 => .normal,
        1 => .witness,
        2 => .shrink,
        3 => .setup,
        else => return null,
    };
    const handle = run.owner;
    handle.acquire();
    defer handle.lock.unlock();
    const session = replay.Session.startCovered(&handle.bundle.module, allocator, &run.run, purpose) catch return null;
    return newReplay(handle, session, run);
}

fn newReplay(owner: *SaulBundle, session: replay.Session, run: ?*SaulCoverage) ?*SaulReplay {
    const playback = allocator.create(SaulReplay) catch {
        var abandoned = session;
        abandoned.deinit();
        return null;
    };
    playback.* = .{ .owner = owner, .session = session, .run = run };
    _ = owner.refs.fetchAdd(1, .monotonic);
    if (run) |handle| _ = handle.refs.fetchAdd(1, .monotonic);
    return playback;
}

export fn saul_coverage_report(run_ptr: ?*SaulCoverage) callconv(.c) SaulBytes {
    const run = run_ptr orelse return diagnostic(error.InvalidCoverage);
    const handle = run.owner;
    handle.acquire();
    defer handle.lock.unlock();
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    run.run.writeReport(handle.bundle.sources, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_coverage_report_required(run_ptr: ?*SaulCoverage, required_json: SaulBytes) callconv(.c) SaulBytes {
    const run = run_ptr orelse return diagnostic(error.InvalidCoverage);
    const input = required_json.slice() orelse return diagnostic(error.InvalidBytes);
    const handle = run.owner;
    handle.acquire();
    defer handle.lock.unlock();
    var memory = std.heap.ArenaAllocator.init(allocator);
    defer memory.deinit();
    const scratch = memory.allocator();
    const requirements = codec.parse(scratch, input) catch |err| return diagnostic(err);
    const names = codec.stringArray(scratch, requirements) catch |err| return diagnostic(err);
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    run.run.writeReportRequired(handle.bundle.sources, names, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

export fn saul_coverage_search(run_ptr: ?*SaulCoverage, search_json: SaulBytes) callconv(.c) SaulBytes {
    const run = run_ptr orelse return diagnostic(error.InvalidCoverage);
    const input = search_json.slice() orelse return diagnostic(error.InvalidBytes);
    const handle = run.owner;
    handle.acquire();
    defer handle.lock.unlock();
    var memory = std.heap.ArenaAllocator.init(allocator);
    defer memory.deinit();
    const scratch = memory.allocator();
    const request = codec.parse(scratch, input) catch |err| return diagnostic(err);
    if (request != .object or request.object.count() != 4) return diagnostic(error.InvalidValue);
    const names = codec.stringArray(scratch, codec.field(request, "targets") catch |err| return diagnostic(err)) catch |err| return diagnostic(err);
    const limits = decodeWitnessLimits(request) catch |err| return diagnostic(err);
    var out: std.Io.Writer.Allocating = .init(allocator);
    defer out.deinit();
    witness.writeSearch(&run.run, handle.bundle.sources, allocator, names, limits, &out.writer) catch |err| return diagnostic(err);
    return SaulBytes.from(out.toOwnedSlice() catch |err| return diagnostic(err));
}

fn decodeWitnessLimits(request: std.json.Value) codec.Error!witness.Limits {
    return .{
        .depth = try codec.unsigned(try codec.field(request, "depth")),
        .states = try codec.unsigned(try codec.field(request, "states")),
        .inputs = try codec.unsigned(try codec.field(request, "inputs")),
    };
}

export fn saul_coverage_free(run_ptr: ?*SaulCoverage) callconv(.c) void {
    const run = run_ptr orelse return;
    if (run.refs.fetchSub(1, .acq_rel) == 1) {
        const owner = run.owner;
        run.run.deinit();
        allocator.destroy(run);
        saul_bundle_free(owner);
    }
}

export fn saul_replay_begin_init(playback: ?*SaulReplay, args_json: SaulBytes) callconv(.c) SaulBytes {
    return replayBegin(playback, .init, args_json);
}

export fn saul_replay_finish_init(playback: ?*SaulReplay, observation_json: SaulBytes) callconv(.c) SaulBytes {
    return replayFinish(playback, .init, observation_json);
}

export fn saul_replay_begin_action(playback: ?*SaulReplay, action_json: SaulBytes) callconv(.c) SaulBytes {
    return replayBegin(playback, .action, action_json);
}

export fn saul_replay_finish_action(playback: ?*SaulReplay, observation_json: SaulBytes) callconv(.c) SaulBytes {
    return replayFinish(playback, .action, observation_json);
}

export fn saul_replay_world_read(playback_ptr: ?*SaulReplay, field_name: SaulBytes) callconv(.c) SaulBytes {
    const playback = playback_ptr orelse return diagnostic(error.InvalidReplay);
    const name = field_name.slice() orelse return diagnostic(error.InvalidBytes);
    playback.owner.acquire();
    defer playback.owner.lock.unlock();
    return SaulBytes.from(playback.session.readWorld(name) catch |err| return diagnostic(err));
}

export fn saul_replay_apply_environment(playback_ptr: ?*SaulReplay, action_json: SaulBytes) callconv(.c) SaulBytes {
    const playback = playback_ptr orelse return diagnostic(error.InvalidReplay);
    const input = action_json.slice() orelse return diagnostic(error.InvalidBytes);
    playback.owner.acquire();
    defer playback.owner.lock.unlock();
    return SaulBytes.from(playback.session.applyEnvironment(input) catch |err| return diagnostic(err));
}

export fn saul_replay_call_effect(playback_ptr: ?*SaulReplay, effect_json: SaulBytes) callconv(.c) SaulBytes {
    const playback = playback_ptr orelse return diagnostic(error.InvalidReplay);
    const input = effect_json.slice() orelse return diagnostic(error.InvalidBytes);
    playback.owner.acquire();
    defer playback.owner.lock.unlock();
    return SaulBytes.from(playback.session.callEffect(input) catch |err| return diagnostic(err));
}

export fn saul_replay_next_action(playback_ptr: ?*SaulReplay, seed: u64) callconv(.c) SaulBytes {
    const playback = playback_ptr orelse return diagnostic(error.InvalidReplay);
    playback.owner.acquire();
    defer playback.owner.lock.unlock();
    return SaulBytes.from(playback.session.nextAction(seed) catch |err| return diagnostic(err));
}

fn replayBegin(playback_ptr: ?*SaulReplay, operation: replay.Operation, bytes: SaulBytes) SaulBytes {
    const playback = playback_ptr orelse return diagnostic(error.InvalidReplay);
    const input = bytes.slice() orelse return diagnostic(error.InvalidBytes);
    playback.owner.acquire();
    defer playback.owner.lock.unlock();
    const response = SaulBytes.from(playback.session.beginReply(operation) catch |err| return diagnostic(err));
    playback.session.begin(operation, input) catch |err| {
        saul_bytes_free(response);
        return diagnostic(err);
    };
    return response;
}

fn replayFinish(playback_ptr: ?*SaulReplay, operation: replay.Operation, bytes: SaulBytes) SaulBytes {
    const playback = playback_ptr orelse return diagnostic(error.InvalidReplay);
    const input = bytes.slice() orelse return diagnostic(error.InvalidBytes);
    playback.owner.acquire();
    defer playback.owner.lock.unlock();
    const response = playback.session.finish(operation, input) catch |err| return diagnostic(err);
    return SaulBytes.from(response);
}

export fn saul_replay_free(playback_ptr: ?*SaulReplay) callconv(.c) void {
    const playback = playback_ptr orelse return;
    const owner = playback.owner;
    const run = playback.run;
    playback.session.deinit();
    allocator.destroy(playback);
    saul_coverage_free(run);
    saul_bundle_free(owner);
}

export fn saul_shrinker_start(bundle_ptr: ?*SaulBundle, machine_name: SaulBytes, failing_trace_json: SaulBytes) callconv(.c) ?*SaulShrinker {
    const handle = bundle_ptr orelse return null;
    const name = machine_name.slice() orelse return null;
    const failing_trace = failing_trace_json.slice() orelse return null;
    handle.acquire();
    defer handle.lock.unlock();
    if (!(handle.ensureVerified() catch return null)) return null;
    const shrinker = allocator.create(SaulShrinker) catch return null;
    const session = ShrinkSession.start(&handle.bundle.module, allocator, name, failing_trace) catch {
        allocator.destroy(shrinker);
        return null;
    };
    _ = handle.refs.fetchAdd(1, .monotonic);
    shrinker.* = .{ .owner = handle, .session = session };
    return shrinker;
}

export fn saul_shrinker_next(shrinker_ptr: ?*SaulShrinker) callconv(.c) SaulBytes {
    const shrinker = shrinker_ptr orelse return diagnostic(error.InvalidShrinker);
    shrinker.owner.acquire();
    defer shrinker.owner.lock.unlock();
    if (shrinker.failure) |failure| return diagnostic(failure);
    const candidate = shrinker.session.next() catch |err| return diagnostic(err);
    return if (candidate) |bytes| owned(bytes) else empty_bytes;
}

export fn saul_shrinker_report(shrinker_ptr: ?*SaulShrinker, still_failing: bool) callconv(.c) void {
    const shrinker = shrinker_ptr orelse return;
    shrinker.owner.acquire();
    defer shrinker.owner.lock.unlock();
    shrinker.session.report(still_failing) catch |err| {
        shrinker.failure = err;
    };
}

export fn saul_shrinker_best(shrinker_ptr: ?*SaulShrinker) callconv(.c) SaulBytes {
    const shrinker = shrinker_ptr orelse return diagnostic(error.InvalidShrinker);
    shrinker.owner.acquire();
    defer shrinker.owner.lock.unlock();
    return owned(shrinker.session.best());
}

export fn saul_shrinker_free(shrinker_ptr: ?*SaulShrinker) callconv(.c) void {
    const shrinker = shrinker_ptr orelse return;
    const owner = shrinker.owner;
    shrinker.session.deinit();
    allocator.destroy(shrinker);
    saul_bundle_free(owner);
}

export fn saul_bytes_free(bytes: SaulBytes) callconv(.c) void {
    if (bytes.len == 0) return;
    if (bytes.slice()) |slice| allocator.free(slice);
}

export fn saul_bundle_free(bundle_ptr: ?*SaulBundle) callconv(.c) void {
    const handle = bundle_ptr orelse return;
    if (handle.refs.fetchSub(1, .acq_rel) == 1) {
        var exports = handle.obligation_exports.valueIterator();
        while (exports.next()) |entry| allocator.free(entry.*);
        handle.obligation_exports.deinit(allocator);
        handle.bundle.deinit();
        allocator.destroy(handle);
    }
}

const Frontier = @import("conformance/finite.zig").Frontier;
const SaulFrontier = struct {
    session: Frontier,
    roots_closed: bool = false,
    active_node: ?usize = null,
};

export fn saul_frontier_start(max_states: u32, max_work: u64) callconv(.c) ?*SaulFrontier {
    const handle = allocator.create(SaulFrontier) catch return null;
    handle.* = .{ .session = Frontier.init(allocator, max_states, max_work) };
    return handle;
}

export fn saul_frontier_reserve(handle: ?*SaulFrontier, amount: u64) callconv(.c) bool {
    return if (handle) |frontier| frontier.session.reserve(amount) else false;
}

export fn saul_frontier_visit(handle: ?*SaulFrontier, parent: i64, input: SaulBytes, model: SaulBytes, host: SaulBytes) callconv(.c) SaulBytes {
    const frontier = handle orelse return diagnostic(error.InvalidFrontier);
    if (parent < -1) return diagnostic(error.InvalidParent);
    if (parent == -1 and frontier.roots_closed) return diagnostic(error.RootsClosed);
    const input_json = input.slice() orelse return diagnostic(error.InvalidBytes);
    const model_key = model.slice() orelse return diagnostic(error.InvalidBytes);
    const host_key = host.slice() orelse return diagnostic(error.InvalidBytes);
    var parsed = std.json.parseFromSlice(std.json.Value, allocator, input_json, .{ .parse_numbers = false }) catch return diagnostic(error.InvalidJson);
    parsed.deinit();
    const node: ?usize = if (parent == -1) null else std.math.cast(usize, parent) orelse return diagnostic(error.InvalidParent);
    if (node) |id| {
        if (frontier.active_node == null or frontier.active_node.? != id) return diagnostic(error.InvalidParentOrder);
    }
    const result = frontier.session.visit(node, input_json, model_key, host_key) catch |err| return diagnostic(err);
    const reply = switch (result) {
        .inserted => |id| std.fmt.allocPrint(allocator, "{{\"ok\":true,\"kind\":\"inserted\",\"id\":{d}}}", .{id}),
        .duplicate => |id| std.fmt.allocPrint(allocator, "{{\"ok\":true,\"kind\":\"duplicate\",\"id\":{d}}}", .{id}),
        .limit => allocator.dupe(u8, "{\"ok\":true,\"kind\":\"limit\"}"),
    } catch return empty_bytes;
    return SaulBytes.from(reply);
}

export fn saul_frontier_next(handle: ?*SaulFrontier) callconv(.c) i64 {
    const frontier = handle orelse return -1;
    frontier.roots_closed = true;
    const id = frontier.session.next() orelse { frontier.active_node = null; return -1; };
    frontier.active_node = id;
    return std.math.cast(i64, id) orelse -1;
}

export fn saul_frontier_path(handle: ?*SaulFrontier, id: u64) callconv(.c) SaulBytes {
    const frontier = handle orelse return diagnostic(error.InvalidFrontier);
    const index = std.math.cast(usize, id) orelse return diagnostic(error.InvalidNode);
    const fragments = frontier.session.path(allocator, index) catch |err| return diagnostic(err);
    defer allocator.free(fragments);
    var output: std.Io.Writer.Allocating = .init(allocator);
    defer output.deinit();
    output.writer.writeByte('[') catch return empty_bytes;
    for (fragments, 0..) |fragment, i| {
        if (i != 0) output.writer.writeByte(',') catch return empty_bytes;
        output.writer.writeAll(fragment) catch return empty_bytes;
    }
    output.writer.writeByte(']') catch return empty_bytes;
    return SaulBytes.from(output.toOwnedSlice() catch return empty_bytes);
}

export fn saul_frontier_free(handle: ?*SaulFrontier) callconv(.c) void {
    const frontier = handle orelse return;
    frontier.session.deinit();
    allocator.destroy(frontier);
}

const SaulFiniteTuples = struct { tuples: @import("conformance/finite.zig").Tuples };

export fn saul_finite_tuples_start(input: SaulBytes) callconv(.c) ?*SaulFiniteTuples {
    const json = input.slice() orelse return null;
    const tuples = @import("conformance/finite.zig").Tuples.init(allocator, json) catch return null;
    const handle = allocator.create(SaulFiniteTuples) catch {
        var cleanup = tuples;
        cleanup.deinit();
        return null;
    };
    handle.* = .{ .tuples = tuples };
    return handle;
}

export fn saul_finite_tuples_next(handle: ?*SaulFiniteTuples) callconv(.c) SaulBytes {
    const tuples = handle orelse return diagnostic(error.InvalidTuples);
    return SaulBytes.from(tuples.tuples.next(allocator) catch |err| return diagnostic(err));
}

export fn saul_finite_tuples_free(handle: ?*SaulFiniteTuples) callconv(.c) void {
    const tuples = handle orelse return;
    tuples.tuples.deinit();
    allocator.destroy(tuples);
}

export fn saul_model_render(input: SaulBytes) callconv(.c) SaulBytes {
    const request = input.slice() orelse return diagnostic(error.InvalidBytes);
    const result = @import("conformance/model_terms.zig").render(allocator, request) catch |err| return diagnostic(err);
    return SaulBytes.from(result);
}
