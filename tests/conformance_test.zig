const std = @import("std");
const saul = @import("libsaul");
const testing = std.testing;
const Bundle = saul.frontend.bundle.Bundle;
const codec = saul.conformance.json_codec;
const generator = saul.conformance.generator;
const ShrinkSession = saul.conformance.shrinker.ShrinkSession;

const laws =
    \\machine Account
    \\  field balance: Nat
    \\  field min_balance: Nat
    \\  field frozen: Bool
    \\  init(initial: Nat, min: Nat)
    \\  action deposit(amount: Nat)
    \\  action withdraw(amount: Nat)
    \\  action freeze()
    \\end
    \\
;
const proof =
    \\require "LAWS"
    \\implement Account
    \\  def init(initial: Nat, min: Nat) : StepResult(Account)
    \\    guard initial >= min, :below_minimum
    \\    StepResult.accepted(Account.new(balance: initial, min_balance: min, frozen: false))
    \\  end
    \\  on deposit(amount: Nat) do
    \\    guard not self.frozen, :account_frozen
    \\    guard amount > 0, :zero_deposit
    \\    self.with(balance: self.balance + amount)
    \\  end
    \\  on withdraw(amount: Nat) do
    \\    guard not self.frozen, :account_frozen
    \\    guard self.balance >= self.min_balance + amount, :insufficient_funds
    \\    self.with(balance: self.balance - amount)
    \\  end
    \\  on freeze() do
    \\    self.with(frozen: true)
    \\  end
    \\end
    \\
;

test "seeded trace batches cover exact withdrawal and off-by-one guard edges" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    var first: std.Io.Writer.Allocating = .init(testing.allocator);
    defer first.deinit();
    var second: std.Io.Writer.Allocating = .init(testing.allocator);
    defer second.deinit();
    try generator.generateTraces(&bundle.module, testing.allocator, "Account", 42, 50, 25, &first.writer);
    try generator.generateTraces(&bundle.module, testing.allocator, "Account", 42, 50, 25, &second.writer);
    try testing.expectEqualStrings(first.written(), second.written());

    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    const batch = try codec.parse(scratch.allocator(), first.written());
    var accepted_init: usize = 0;
    var exact = false;
    var over = false;
    var accepted_deposit = false;
    var accepted_freeze = false;
    var zero_deposit = false;
    var frozen_rejection = false;
    for ((try codec.field(batch, "traces")).array.items) |trace| {
        const init = try codec.field(trace, "init_result");
        if (!(try status(init, "accepted"))) continue;
        accepted_init += 1;
        var state = try codec.field(init, "state");
        for ((try codec.field(trace, "steps")).array.items) |step| {
            const action = try codec.field(step, "action");
            const expected = try codec.field(step, "expected");
            const accepted = try status(expected, "accepted");
            const action_name = (try codec.field(action, "name")).string;
            const frozen = (try codec.field(state, "frozen")).bool;
            if (std.mem.eql(u8, action_name, "deposit")) {
                if (accepted) accepted_deposit = true else if (frozen and
                    std.mem.eql(u8, (try codec.field(expected, "reason")).string, "account_frozen")) frozen_rejection = true;
                if (!accepted and std.mem.eql(u8, (try codec.field(expected, "reason")).string, "zero_deposit")) zero_deposit = true;
            }
            if (std.mem.eql(u8, action_name, "freeze") and accepted) accepted_freeze = true;
            if (std.mem.eql(u8, action_name, "withdraw")) {
                if (frozen and !accepted and std.mem.eql(u8, (try codec.field(expected, "reason")).string, "account_frozen")) frozen_rejection = true;
                const balance = try nat(try codec.field(state, "balance"));
                const min = try nat(try codec.field(state, "min_balance"));
                const args = (try codec.field(action, "args")).array.items;
                const amount = try nat(args[0]);
                if (accepted and balance >= min and amount == balance - min) exact = true;
                if (!accepted and balance >= min and amount == balance - min + 1 and
                    std.mem.eql(u8, (try codec.field(expected, "reason")).string, "insufficient_funds")) over = true;
            }
            if (accepted) state = try codec.field(expected, "state");
        }
    }
    try testing.expect(accepted_init >= 40);
    try testing.expect(exact and over);
    try testing.expect(accepted_deposit and accepted_freeze);
    try testing.expect(zero_deposit and frozen_rejection);
}

test "canonical JSON round trips nested ADTs, symbols, and i64 boundaries" {
    var memory = std.heap.ArenaAllocator.init(testing.allocator);
    defer memory.deinit();
    var module = try saul.ir.core.CoreModule.init(testing.allocator);
    defer module.deinit();
    const allocator = memory.allocator();
    const result_decl = findTypeDecl(&module, "Result").?;
    const result_ty = try module.addType(.{
        .name = try module.intern("Result"),
        .kind = .application,
        .decl = result_decl,
        .type_args = try allocator.dupe(saul.ir.core.TypeId, &.{ builtin(&module, .nat).?, builtin(&module, .symbol).? }),
    });
    const option_decl = findTypeDecl(&module, "Option").?;
    const list_decl = findTypeDecl(&module, "List").?;
    const option_ty = try module.addType(.{
        .name = try module.intern("Option"),
        .kind = .application,
        .decl = option_decl,
        .type_args = try allocator.dupe(saul.ir.core.TypeId, &.{result_ty}),
    });
    const list_ty = try module.addType(.{
        .name = try module.intern("List"),
        .kind = .application,
        .decl = list_decl,
        .type_args = try allocator.dupe(saul.ir.core.TypeId, &.{option_ty}),
    });
    const tag = try module.intern("odd\"symbol\n");
    const tag_value = codec.Value{ .symbol = tag };
    const error_value = codec.Value{ .variant = .{ .name = try module.intern("err"), .args = try allocator.dupe(codec.Value, &.{tag_value}) } };
    const some_value = codec.Value{ .variant = .{ .name = try module.intern("some"), .args = try allocator.dupe(codec.Value, &.{error_value}) } };
    const nil_value = codec.Value{ .variant = .{ .name = try module.intern("nil"), .args = &.{} } };
    const nested = codec.Value{ .variant = .{ .name = try module.intern("cons"), .args = try allocator.dupe(codec.Value, &.{ some_value, nil_value }) } };
    var encoded: std.Io.Writer.Allocating = .init(allocator);
    var writer: std.json.Stringify = .{ .writer = &encoded.writer };
    try codec.writeValue(&writer, &module, allocator, nested);
    const parsed = try codec.parse(allocator, encoded.written());
    const decoded = try codec.decodeValue(&module, allocator, list_ty, parsed);
    var roundtrip: std.Io.Writer.Allocating = .init(allocator);
    var second_writer: std.json.Stringify = .{ .writer = &roundtrip.writer };
    try codec.writeValue(&second_writer, &module, allocator, decoded);
    try testing.expectEqualStrings(encoded.written(), roundtrip.written());

    for ([_][]const u8{ "-9223372036854775808", "9223372036854775807" }) |literal| {
        const integer = try codec.decodeValue(&module, allocator, builtin(&module, .int).?, try codec.parse(allocator, literal));
        var int_json: std.Io.Writer.Allocating = .init(allocator);
        var int_writer: std.json.Stringify = .{ .writer = &int_json.writer };
        try codec.writeValue(&int_writer, &module, allocator, integer);
        try testing.expectEqualStrings(literal, int_json.written());
    }
}

fn findTypeDecl(module: *const saul.ir.core.CoreModule, name: []const u8) ?u32 {
    for (module.type_decls.items, 0..) |declaration, index| {
        if (std.mem.eql(u8, module.interner.get(declaration.name), name)) return @intCast(index);
    }
    return null;
}

fn builtin(module: *const saul.ir.core.CoreModule, kind: saul.ir.core.BuiltinType) ?saul.ir.core.TypeId {
    for (module.types.items, 0..) |ty, index| {
        if (ty.builtin == kind) return @fromBackingInt(@intCast(index));
    }
    return null;
}

fn findApplication(module: *const saul.ir.core.CoreModule, name: []const u8, args: []const saul.ir.core.TypeId) ?saul.ir.core.TypeId {
    for (module.types.items, 0..) |ty, index| {
        if (ty.kind != .application or ty.type_args.len != args.len or !std.mem.eql(u8, module.interner.get(ty.name), name)) continue;
        var matches = true;
        for (ty.type_args, args) |actual, expected| if (actual != expected) {
            matches = false;
            break;
        };
        if (matches) return @fromBackingInt(@intCast(index));
    }
    return null;
}

test "pull shrinker minimizes a frozen withdrawal from a 15-step trace" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    const allocator = scratch.allocator();
    const machine = try codec.machine(&bundle.module, "Account");
    const deposit = try codec.decodeAction(&bundle.module, allocator, machine, try codec.parse(allocator, "{\"name\":\"deposit\",\"args\":[15]}"));
    const freeze = try codec.decodeAction(&bundle.module, allocator, machine, try codec.parse(allocator, "{\"name\":\"freeze\",\"args\":[]}"));
    const withdraw = try codec.decodeAction(&bundle.module, allocator, machine, try codec.parse(allocator, "{\"name\":\"withdraw\",\"args\":[120]}"));
    var actions: [15]codec.Value = undefined;
    @memset(&actions, deposit);
    actions[6] = freeze;
    actions[12] = withdraw;
    const init = [_]codec.Value{ .{ .nat = 100 }, .{ .nat = 20 } };
    const trace = try generator.simulate(&bundle.module, allocator, machine, &init, &actions);
    const encoded = try codec.encodeTrace(allocator, &bundle.module, trace);
    var session = try ShrinkSession.start(&bundle.module, testing.allocator, "Account", encoded);
    defer session.deinit();
    var count: usize = 0;
    while (try session.next()) |candidate| {
        count += 1;
        try testing.expect(count < 300);
        const snapshot = try codec.parse(allocator, candidate);
        try session.report(try hasFrozenWithdrawal(snapshot));
    }
    const best = try codec.parse(allocator, session.best());
    try testing.expect(try hasFrozenWithdrawal(best));
    const steps = (try codec.field(best, "steps")).array.items;
    try testing.expectEqual(@as(usize, 2), steps.len);
    const first_action = try codec.field(steps[0], "action");
    try testing.expectEqualStrings("freeze", (try codec.field(first_action, "name")).string);
    try testing.expect(try status(try codec.field(steps[0], "expected"), "accepted"));
    const last_expected = try codec.field(steps[1], "expected");
    try testing.expect(try status(last_expected, "rejected"));
    try testing.expectEqualStrings("account_frozen", (try codec.field(last_expected, "reason")).string);
    const action = try codec.field(steps[1], "action");
    try testing.expectEqualStrings("withdraw", (try codec.field(action, "name")).string);
    try testing.expectEqual(@as(u64, 0), try nat((try codec.field(action, "args")).array.items[0]));
}

fn hasFrozenWithdrawal(trace: std.json.Value) !bool {
    for ((try codec.field(trace, "steps")).array.items) |step| {
        const expected = try codec.field(step, "expected");
        if (try status(expected, "accepted")) continue;
        const action = try codec.field(step, "action");
        if (std.mem.eql(u8, (try codec.field(action, "name")).string, "withdraw") and
            std.mem.eql(u8, (try codec.field(expected, "reason")).string, "account_frozen")) return true;
    }
    return false;
}

fn status(result: std.json.Value, expected: []const u8) !bool {
    return std.mem.eql(u8, (try codec.field(result, "status")).string, expected);
}

fn nat(value: std.json.Value) !u64 {
    return std.fmt.parseUnsigned(u64, value.number_string, 10);
}

fn expectCompiled(bundle: *const Bundle) !void {
    for (bundle.diagnostics.slice()) |entry| {
        std.debug.print("{s}: {s}\n", .{ @tagName(entry.kind), entry.message });
    }
    try testing.expectEqual(@as(usize, 0), bundle.diagnostics.len());
}

test "counterexample search distinguishes a false law from an unclosed true law" {
    const core = saul.ir.core;
    var module = try core.CoreModule.init(testing.allocator);
    defer module.deinit();
    const name = try module.intern("n");
    const variable = try module.addExpression(.{ .variable = name });
    const zero = try module.addExpression(.{ .nat = 0 });
    const false_goal = try module.addProposition(.{ .eq = .{ .lhs = variable, .rhs = zero } });
    const true_goal = try module.addProposition(.{ .eq = .{ .lhs = variable, .rhs = variable } });
    const params = [_]core.Param{.{ .name = name, .ty = @fromBackingInt(@intCast(1)) }};
    const allocator = module.allocator();
    const witness = try saul.conformance.counterexample.find(testing.io, &module, allocator, false_goal, &params, .universal);
    try testing.expectEqualStrings("{\"n\":1}", witness.?);
    try testing.expectEqual(null, try saul.conformance.counterexample.find(testing.io, &module, allocator, true_goal, &params, .universal));
}

test "replay handles keep protocol state and exact integers independent" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    const Replay = saul.conformance.replay.Session;
    var left = try Replay.start(&bundle.module, testing.allocator, "Account");
    defer left.deinit();
    var right = try Replay.start(&bundle.module, testing.allocator, "Account");
    defer right.deinit();

    const deposit = "{\"name\":\"deposit\",\"args\":[1]}";
    const zero = "{\"name\":\"deposit\",\"args\":[0]}";
    const initial = "{\"status\":\"accepted\",\"state\":{\"frozen\":false,\"min_balance\":0,\"balance\":18446744073709551615}}";
    try testing.expectError(error.InvalidReplayOrder, left.begin(.action, deposit));
    try testing.expectError(error.InvalidReplayOrder, left.finish(.init, initial));
    try testing.expectError(error.InvalidJson, left.begin(.init, "["));
    try left.begin(.init, "[18446744073709551615,0]");
    try right.begin(.init, "[0,0]");
    try testing.expectError(error.InvalidReplayOrder, left.begin(.init, "[0,0]"));
    try testing.expectError(error.InvalidReplayOrder, left.finish(.action, initial));
    try testing.expectError(error.InvalidValue, left.finish(.init, "{\"status\":\"accepted\",\"state\":{\"balance\":1}}"));
    try expectReplayKind(&left, .init, initial, "matched");
    try expectReplayKind(&right, .init, "{\"status\":\"accepted\",\"state\":{\"balance\":0,\"frozen\":false,\"min_balance\":0}}", "matched");

    try left.begin(.action, deposit);
    try right.begin(.action, zero);
    try expectReplayKind(&right, .action, "{\"status\":\"rejected\",\"reason\":\"zero_deposit\",\"state\":{\"balance\":0,\"frozen\":false,\"min_balance\":0}}", "matched");
    try expectReplayKind(&left, .action, "{\"status\":\"accepted\",\"state\":{\"balance\":18446744073709551616,\"min_balance\":0,\"frozen\":false}}", "matched");
    try testing.expectError(error.InvalidReplayOrder, right.finish(.action, initial));
    try right.begin(.action, deposit);
    try expectReplayKind(&right, .action, "{\"status\":\"accepted\",\"state\":{\"balance\":1,\"frozen\":false,\"min_balance\":0}}", "matched");

    try left.begin(.action, deposit);
    // Another decoder may grow the bundle interner during the host action.
    var long_symbol: [32768]u8 = undefined;
    @memset(&long_symbol, 'x');
    _ = try bundle.module.intern(&long_symbol);
    const verdict = try left.finish(.action, "{\"status\":\"accepted\",\"state\":{\"balance\":18446744073709551618,\"min_balance\":0,\"frozen\":false}}");
    defer testing.allocator.free(verdict);
    try testing.expectEqualStrings(
        "{\"ok\":true,\"kind\":\"field_mismatch\",\"action\":\"deposit\",\"field_path\":[\"balance\"],\"expected\":18446744073709551617,\"actual\":18446744073709551618}",
        verdict,
    );
    try testing.expectError(error.ReplayTerminated, left.begin(.action, deposit));
    try right.begin(.action, zero);
    try expectReplayKind(&right, .action, "{\"status\":\"host_crash\"}", "host_crash");
    try testing.expectError(error.ReplayTerminated, right.begin(.action, zero));
}

fn expectReplayKind(session: *saul.conformance.replay.Session, operation: saul.conformance.replay.Operation, observation: []const u8, kind: []const u8) !void {
    const bytes = try session.finish(operation, observation);
    defer testing.allocator.free(bytes);
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    const verdict = try codec.parse(scratch.allocator(), bytes);
    try testing.expectEqualStrings(kind, (try codec.field(verdict, "kind")).string);
}

test "replay reports status and reason divergence separately" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    const Replay = saul.conformance.replay.Session;
    const cases = [_]struct { observation: []const u8, reply: []const u8 }{
        .{
            .observation = "{\"status\":\"accepted\",\"state\":{\"balance\":1,\"min_balance\":1,\"frozen\":false}}",
            .reply = "{\"ok\":true,\"kind\":\"status_mismatch\",\"action\":\"init\",\"field_path\":[\"status\"],\"expected\":\"rejected\",\"actual\":\"accepted\"}",
        },
        .{
            .observation = "{\"status\":\"rejected\",\"reason\":\"bad_input\"}",
            .reply = "{\"ok\":true,\"kind\":\"reason_mismatch\",\"action\":\"init\",\"field_path\":[\"reason\"],\"expected\":\"below_minimum\",\"actual\":\"bad_input\"}",
        },
        .{
            .observation = "{\"status\":\"rejected\"}",
            .reply = "{\"ok\":true,\"kind\":\"reason_mismatch\",\"action\":\"init\",\"field_path\":[\"reason\"],\"expected\":\"below_minimum\",\"actual\":null}",
        },
    };
    for (cases) |case| {
        var replay = try Replay.start(&bundle.module, testing.allocator, "Account");
        defer replay.deinit();
        try replay.begin(.init, "[0,1]");
        const verdict = try replay.finish(.init, case.observation);
        defer testing.allocator.free(verdict);
        try testing.expectEqualStrings(case.reply, verdict);
        try testing.expectError(error.ReplayTerminated, replay.begin(.init, "[1,1]"));
    }
}

const SchemaMember = struct { name: []const u8, type: usize };
const SchemaType = struct {
    id: usize,
    kind: enum { scalar, record, sum, application, parameter },
    name: ?[]const u8 = null,
    parameters: ?[]const []const u8 = null,
    fields: ?[]const SchemaMember = null,
    constructors: ?[]const struct { name: []const u8, arguments: []const SchemaMember } = null,
    declaration: ?usize = null,
    type_arguments: ?[]const usize = null,
    index: ?usize = null,
};
const MachineDescription = struct {
    ok: bool,
    schema_version: struct { major: u32, minor: u32 },
    machine: []const u8,
    init: []const SchemaMember,
    state_type: usize,
    action_type: usize,
    types: []const SchemaType,

    fn read(allocator: std.mem.Allocator, json: []const u8) !MachineDescription {
        const description = try std.json.parseFromSliceLeaky(MachineDescription, allocator, json, .{ .ignore_unknown_fields = true });
        if (description.schema_version.major != 1) return error.UnsupportedMajorVersion;
        return description;
    }

    fn expectReferences(self: MachineDescription) !void {
        try testing.expect(self.ok);
        try testing.expectEqual(.record, self.types[self.state_type].kind);
        try testing.expectEqual(.sum, self.types[self.action_type].kind);
        try self.expectMembers(self.init);
        for (self.types, 0..) |ty, index| {
            try testing.expectEqual(index, ty.id);
            switch (ty.kind) {
                .scalar => try testing.expect(ty.name != null),
                .record => try self.expectMembers(ty.fields.?),
                .sum => for (ty.constructors.?) |ctor| try self.expectMembers(ctor.arguments),
                .application, .parameter => {
                    const decl = try self.resolve(ty.declaration.?);
                    const params = decl.parameters.?;
                    if (ty.kind == .application) {
                        try testing.expectEqual(params.len, ty.type_arguments.?.len);
                        for (ty.type_arguments.?) |arg| _ = try self.resolve(arg);
                    } else {
                        try testing.expect(ty.index.? < params.len);
                    }
                },
            }
        }
    }

    fn expectMembers(self: MachineDescription, items: []const SchemaMember) !void {
        for (items) |item| _ = try self.resolve(item.type);
    }

    fn resolve(self: MachineDescription, id: usize) !SchemaType {
        if (id >= self.types.len) return error.UndefinedType;
        return self.types[id];
    }
};

test "Account machine metadata round trips with declared names and types" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var buffer: std.Io.Writer.Allocating = .init(testing.allocator);
    defer buffer.deinit();
    try codec.describeMachineJson(&bundle.module, testing.allocator, "Account", &buffer.writer);
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const schema = try MachineDescription.read(arena.allocator(), buffer.written());
    try schema.expectReferences();
    try testing.expectEqualStrings("Account", schema.machine);
    try testing.expectEqual(2, schema.init.len);
    try testing.expectEqualStrings("initial", schema.init[0].name);
    try testing.expectEqualStrings("min", schema.init[1].name);
    try testing.expectEqualStrings("Nat", schema.types[schema.init[0].type].name.?);
    try testing.expectEqual(schema.init[0].type, schema.init[1].type);
    const fields = schema.types[schema.state_type].fields.?;
    try testing.expectEqual(3, fields.len);
    try testing.expectEqualStrings("min_balance", fields[1].name);
    try testing.expectEqualStrings("Bool", schema.types[fields[2].type].name.?);
    const actions = schema.types[schema.action_type].constructors.?;
    try testing.expectEqual(3, actions.len);
    try testing.expectEqualStrings("deposit", actions[0].name);
    try testing.expectEqualStrings("amount", actions[0].arguments[0].name);
    try testing.expectEqual(schema.init[0].type, actions[0].arguments[0].type);
    try testing.expectEqual(0, actions[2].arguments.len);
}

test "metadata shares generic declarations and closes recursive type references" {
    const generic_laws =
        \\type Tree(T)
        \\  leaf(value: T)
        \\  branch(left: Tree(T), right: Tree(T))
        \\end
        \\record Envelope(V)
        \\  field tree: Tree(V)
        \\end
        \\machine Generic
        \\  init(start: Envelope(Nat))
        \\  action load(maybe: Option(Envelope(Nat)))
        \\end
    ;
    const generic_proof =
        \\require "LAWS"
        \\implement Generic
        \\  def init(start: Envelope(Nat)) : StepResult(Generic)
        \\    StepResult.accepted(Generic.new())
        \\  end
        \\  on load(maybe: Option(Envelope(Nat))) do
        \\    self
        \\  end
        \\end
    ;
    var bundle = try Bundle.compile(testing.allocator, "LAWS", generic_laws, "PROOF", generic_proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    try testing.expect(try saul.verify(&bundle, testing.io));
    var buffer: std.Io.Writer.Allocating = .init(testing.allocator);
    defer buffer.deinit();
    try codec.describeMachineJson(&bundle.module, testing.allocator, "Generic", &buffer.writer);
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const schema = try MachineDescription.read(arena.allocator(), buffer.written());
    try schema.expectReferences();
    try testing.expectEqual(0, schema.types[schema.state_type].fields.?.len);
    const envelope_app = schema.types[schema.init[0].type];
    const action = schema.types[schema.action_type].constructors.?[0];
    const option_app = schema.types[action.arguments[0].type];
    try testing.expectEqual(envelope_app.id, option_app.type_arguments.?[0]);
    const envelope = schema.types[envelope_app.declaration.?];
    try testing.expectEqualStrings("Envelope", envelope.name.?);
    try testing.expectEqualStrings("V", envelope.parameters.?[0]);
    const tree = schema.types[schema.types[envelope.fields.?[0].type].declaration.?];
    try testing.expectEqualStrings("Tree", tree.name.?);
    const branch = tree.constructors.?[1];
    try testing.expectEqual(branch.arguments[0].type, branch.arguments[1].type);
    const recursive_app = schema.types[branch.arguments[0].type];
    try testing.expectEqual(tree.id, recursive_app.declaration.?);
    const parameter = schema.types[recursive_app.type_arguments.?[0]];
    try testing.expectEqual(tree.id, parameter.declaration.?);
    try testing.expectEqual(0, parameter.index.?);

    const incompatible = try std.mem.replaceOwned(u8, arena.allocator(), buffer.written(), "\"major\":1", "\"major\":2");
    try testing.expectError(error.UnsupportedMajorVersion, MachineDescription.read(arena.allocator(), incompatible));
    const malformed = try std.mem.replaceOwned(u8, arena.allocator(), buffer.written(), "\"fields\":[]", "\"fields\":{}");
    try testing.expectError(error.UnexpectedToken, MachineDescription.read(arena.allocator(), malformed));
}

test "only finished normal replay actions credit coverage and field variation" {
    const Replay = saul.conformance.replay.Session;
    const Run = saul.conformance.coverage.Run;
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));

    var coverage = try Run.init(&bundle.module, testing.allocator, "Account");
    defer coverage.deinit();
    var independent = try Run.init(&bundle.module, testing.allocator, "Account");
    defer independent.deinit();
    var batch: std.Io.Writer.Allocating = .init(testing.allocator);
    defer batch.deinit();
    try generator.generateTraces(&bundle.module, testing.allocator, "Account", 42, 4, 8, &batch.writer);
    try testing.expectEqualSlices(u64, &.{ 0, 0, 0 }, coverage.action_counts);
    try testing.expectEqual(0, coverage.branches.count());

    const zero = "{\"name\":\"deposit\",\"args\":[0]}";
    const deposit = "{\"name\":\"deposit\",\"args\":[1]}";
    const freeze = "{\"name\":\"freeze\",\"args\":[]}";
    const ten = "{\"status\":\"accepted\",\"state\":{\"balance\":10,\"min_balance\":0,\"frozen\":false}}";
    const eleven = "{\"status\":\"accepted\",\"state\":{\"balance\":11,\"min_balance\":0,\"frozen\":false}}";
    const twenty = "{\"status\":\"accepted\",\"state\":{\"balance\":20,\"min_balance\":0,\"frozen\":false}}";
    const twenty_one = "{\"status\":\"accepted\",\"state\":{\"balance\":21,\"min_balance\":0,\"frozen\":false}}";

    var normal = try Replay.startCovered(&bundle.module, testing.allocator, &coverage, .normal);
    defer normal.deinit();
    var other = try Replay.startCovered(&bundle.module, testing.allocator, &independent, .normal);
    defer other.deinit();
    try normal.begin(.init, "[10,0]");
    try other.begin(.init, "[10,0]");
    try expectReplayKind(&normal, .init, ten, "matched");
    try expectReplayKind(&other, .init, ten, "matched");
    try testing.expectEqual(0, coverage.snapshots);

    try normal.begin(.action, zero);
    try other.begin(.action, freeze);
    try testing.expectEqual(0, coverage.branches.count());
    try testing.expectError(error.InvalidValue, normal.finish(.action, "{\"status\":\"accepted\",\"state\":{}}"));
    try testing.expectEqual(0, coverage.branches.count());
    try expectReplayKind(&normal, .action, "{\"status\":\"rejected\",\"reason\":\"zero_deposit\",\"state\":{\"balance\":10,\"min_balance\":0,\"frozen\":false}}", "matched");
    try testing.expectEqualSlices(u64, &.{ 1, 0, 0 }, coverage.action_counts);
    try testing.expectEqual(1, coverage.snapshots);
    try testing.expectEqual(0, independent.branches.count());
    try testing.expectEqualSlices(u64, &.{ 0, 0, 0 }, independent.action_counts);

    try normal.begin(.action, deposit);
    try expectReplayKind(&normal, .action, eleven, "matched");
    try normal.begin(.action, deposit);
    try expectReplayKind(&normal, .action, eleven, "field_mismatch");
    try testing.expectError(error.ReplayTerminated, normal.begin(.action, freeze));
    try testing.expectEqualSlices(u64, &.{ 3, 0, 0 }, coverage.action_counts);
    try testing.expectEqual(3, coverage.snapshots);
    try testing.expect(coverage.fields[0].varied);

    {
        var replay = try Replay.startCovered(&bundle.module, testing.allocator, &coverage, .normal);
        defer replay.deinit();
        try replay.begin(.init, "[20,0]");
        try expectReplayKind(&replay, .init, twenty, "matched");
        try replay.begin(.action, deposit);
        try expectReplayKind(&replay, .action, twenty_one, "matched");
        // The second action was evaluated but never executed by the host.
        try replay.begin(.action, freeze);
    }
    for ([_]saul.conformance.coverage.Purpose{ .shrink, .witness, .setup }) |purpose| {
        var replay = try Replay.startCovered(&bundle.module, testing.allocator, &coverage, purpose);
        defer replay.deinit();
        try replay.begin(.init, "[10,0]");
        try expectReplayKind(&replay, .init, ten, "matched");
        try replay.begin(.action, freeze);
        try expectReplayKind(&replay, .action, "{\"status\":\"accepted\",\"state\":{\"balance\":10,\"min_balance\":0,\"frozen\":true}}", "matched");
    }
    try testing.expectEqualSlices(u64, &.{ 4, 0, 0 }, coverage.action_counts);
    try testing.expectEqual(4, coverage.snapshots);
    try testing.expect(coverage.fields[0].varied);
    try testing.expect(!coverage.fields[2].varied);

    var output: std.Io.Writer.Allocating = .init(testing.allocator);
    defer output.deinit();
    try coverage.writeReport(bundle.sources, &output.writer);
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const report = try codec.parse(arena.allocator(), output.written());
    const branches = (try codec.field(report, "branches")).array.items;
    var failures: usize = 0;
    var matched_arms: usize = 0;
    for (branches) |branch| {
        try testing.expectEqualStrings("deposit", (try codec.field(branch, "action")).string);
        try testing.expectEqualStrings("Account.step", (try codec.field(branch, "declaration")).string);
        const span = try codec.field(branch, "span");
        try testing.expectEqualStrings("PROOF", (try codec.field(span, "source")).string);
        const offset = try std.fmt.parseInt(usize, (try codec.field(span, "start")).number_string, 10);
        const kind = (try codec.field(branch, "kind")).string;
        if (std.mem.eql(u8, kind, "guard") and std.mem.eql(u8, (try codec.field(branch, "outcome")).number_string, "0")) {
            try testing.expect(std.mem.startsWith(u8, proof[offset..], "guard amount > 0"));
            try testing.expectEqualStrings("1", (try codec.field(branch, "count")).number_string);
            failures += 1;
        }
        if (std.mem.eql(u8, kind, "match_arm")) {
            try testing.expect(std.mem.startsWith(u8, proof[offset..], "on deposit"));
            try testing.expectEqualStrings("4", (try codec.field(branch, "count")).number_string);
            matched_arms += 1;
        }
    }
    try testing.expectEqual(1, failures);
    try testing.expectEqual(1, matched_arms);
}

test "replay and trace simulation advance through rejected cleanup" {
    const Replay = saul.conformance.replay.Session;
    const source = @embedFile("fixtures/rejected_successor.saul");
    var bundle = try Bundle.compileSingle(testing.allocator, "assignment.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));

    const fallback = "{\"name\":\"fallback\",\"args\":[]}";
    const assign = "{\"name\":\"assign\",\"args\":[]}";
    const initialized = "{\"status\":\"accepted\",\"state\":{\"primary\":true,\"reverse\":true}}";
    const cleaned = "{\"status\":\"rejected\",\"reason\":\"exhausted\",\"state\":{\"primary\":false,\"reverse\":false}}";
    const stale = "{\"status\":\"rejected\",\"reason\":\"stale\"}";
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const info = try codec.machine(&bundle.module, "Assignment");
    const actions = [_]codec.Value{
        try codec.decodeAction(&bundle.module, scratch, info, try codec.parse(scratch, fallback)),
        try codec.decodeAction(&bundle.module, scratch, info, try codec.parse(scratch, assign)),
    };
    const trace = try generator.simulate(&bundle.module, scratch, info, &.{}, &actions);
    const encoded = try codec.encodeTrace(scratch, &bundle.module, trace);
    try expectContains(encoded, cleaned);
    try expectContains(encoded, initialized);
    try testing.expectEqual(.accepted, std.meta.activeTag(trace.steps[1].expected));
    const without_cleanup = try generator.simulate(&bundle.module, scratch, info, &.{}, actions[1..]);
    try expectContains(try codec.encodeTrace(scratch, &bundle.module, without_cleanup), stale);

    var batch: std.Io.Writer.Allocating = .init(scratch);
    try generator.generateTraces(&bundle.module, scratch, "Assignment", 42, 16, 8, &batch.writer);
    const generated = (try codec.field(try codec.parse(scratch, batch.written()), "traces")).array.items;
    var saw_assign_after_cleanup = false;
    for (generated) |entry| {
        var cleaned_previous = false;
        for ((try codec.field(entry, "steps")).array.items) |step| {
            const action_name = (try codec.field(try codec.field(step, "action"), "name")).string;
            const expected = try codec.field(step, "expected");
            if (cleaned_previous and std.mem.eql(u8, action_name, "assign")) {
                try testing.expect(try status(expected, "accepted"));
                saw_assign_after_cleanup = true;
            }
            cleaned_previous = std.mem.eql(u8, action_name, "fallback") and expected.object.contains("state");
        }
    }
    try testing.expect(saw_assign_after_cleanup);

    var shrinker = try ShrinkSession.start(&bundle.module, testing.allocator, "Assignment", encoded);
    defer shrinker.deinit();
    try testing.expectEqualStrings(encoded, shrinker.best());
    try testing.expect((try shrinker.next()) != null);
    try shrinker.report(false);
    try expectContains((try shrinker.next()).?, stale);

    const actuals = [_]struct { observation: []const u8, path: ?[]const u8 }{
        .{ .observation = cleaned, .path = null },
        .{ .observation = "{\"status\":\"rejected\",\"reason\":\"exhausted\",\"state\":{\"primary\":true,\"reverse\":false}}", .path = "primary" },
        .{ .observation = "{\"status\":\"rejected\",\"reason\":\"exhausted\",\"state\":{\"primary\":false,\"reverse\":true}}", .path = "reverse" },
    };
    for (actuals) |case| {
        var replay = try Replay.start(&bundle.module, testing.allocator, "Assignment");
        defer replay.deinit();
        try replay.begin(.init, "[]");
        try expectReplayKind(&replay, .init, initialized, "matched");
        try replay.begin(.action, fallback);
        if (case.path) |path| {
            const bytes = try replay.finish(.action, case.observation);
            defer testing.allocator.free(bytes);
            const verdict = try codec.parse(scratch, bytes);
            try testing.expectEqualStrings("field_mismatch", (try codec.field(verdict, "kind")).string);
            const field_path = (try codec.field(verdict, "field_path")).array.items;
            try testing.expectEqual(1, field_path.len);
            try testing.expectEqualStrings(path, field_path[0].string);
            try testing.expectEqual(false, (try codec.field(verdict, "expected")).bool);
            try testing.expectEqual(true, (try codec.field(verdict, "actual")).bool);
        } else {
            try expectReplayKind(&replay, .action, case.observation, "matched");
            try replay.begin(.action, assign);
            try expectReplayKind(&replay, .action, initialized, "matched");
        }
    }
}

fn expectContains(input: []const u8, expected: []const u8) !void {
    try testing.expect(std.mem.find(u8, input, expected) != null);
}

test "replay owns the cleanup state of a matched later choice" {
    const fixture = @embedFile("fixtures/rejected_successor.saul");
    const implement = std.mem.indexOf(u8, fixture, "implement Assignment").?;
    const law = std.mem.indexOf(u8, fixture, "law :fallback_reason").?;
    const law_proof = std.mem.indexOf(u8, fixture, "proof :fallback_reason").?;
    const declared = try std.mem.concat(testing.allocator, u8, &.{ fixture[0..implement], fixture[law..law_proof] });
    defer testing.allocator.free(declared);
    const cleanup = "reject :exhausted, self.with(primary: false, reverse: false)";
    const choice = "choose\n        reject :exhausted\n      or\n        " ++ cleanup ++ "\n      end";
    const implementation = try std.mem.replaceOwned(u8, testing.allocator, fixture[implement..law], cleanup, choice);
    defer testing.allocator.free(implementation);
    const proved = try std.mem.concat(testing.allocator, u8, &.{ "require \"LAWS\"\n", implementation, fixture[law_proof..] });
    defer testing.allocator.free(proved);
    var bundle = try Bundle.compile(testing.allocator, "LAWS", declared, "PROOF", proved);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));

    var replay = try saul.conformance.replay.Session.start(&bundle.module, testing.allocator, "Assignment");
    defer replay.deinit();
    const initialized = "{\"status\":\"accepted\",\"state\":{\"primary\":true,\"reverse\":true}}";
    try replay.begin(.init, "[]");
    try expectReplayKind(&replay, .init, initialized, "matched");
    try replay.begin(.action, "{\"name\":\"fallback\",\"args\":[]}");
    try expectReplayKind(&replay, .action, "{\"status\":\"rejected\",\"reason\":\"exhausted\",\"state\":{\"primary\":false,\"reverse\":false}}", "matched");
    try replay.begin(.action, "{\"name\":\"assign\",\"args\":[]}");
    try expectReplayKind(&replay, .action, initialized, "matched");
}

test "typed nested rejection results round-trip the hidden successor" {
    const source =
        "record Envelope(T)\n" ++
        "  result: StepResult(T)\n" ++
        "end\n" ++
        "record Sample\n" ++
        "  wrapped: Envelope(Nat)\n" ++
        "end\n";
    var bundle = try Bundle.compileSingle(testing.allocator, "outcome.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    const type_id = for (bundle.module.types.items, 0..) |ty, index| {
        if (std.mem.eql(u8, bundle.module.interner.get(ty.name), "Sample"))
            break @as(saul.ir.core.TypeId, @fromBackingInt(@intCast(index)));
    } else return error.MissingSample;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const wire = "{\"wrapped\":{\"result\":{\"$variant\":\"rejected\",\"$args\":[{\"$sym\":\"exhausted\"},12]}}}";
    const decoded = try codec.decodeValue(&bundle.module, scratch, type_id, try codec.parse(scratch, wire));
    var output: std.Io.Writer.Allocating = .init(scratch);
    var json: std.json.Stringify = .{ .writer = &output.writer };
    try codec.writeValue(&json, &bundle.module, scratch, decoded);
    try testing.expectEqualStrings(wire, output.written());
}

test "coverage requires the complete premise and the same action arguments" {
    const source =
        "machine Cover\n" ++
        "  field frozen: Bool\n" ++
        "  init()\n" ++
        "  action freeze()\n" ++
        "  action withdraw(from: Nat, to: Nat)\n" ++
        "  law :nested do |acc: Cover, amt: Nat|\n" ++
        "    implies acc.frozen, implies amt > 0, acc.withdraw(amt, amt).rejected?\n" ++
        "  end\n" ++
        "  law :fixed_topic do |acc: Cover|\n" ++
        "    implies acc.frozen, acc.withdraw(1, 1).rejected?\n" ++
        "  end\n" ++
        "  law :ungrounded do |acc: Cover, extra: Bool|\n" ++
        "    implies extra, acc.withdraw(1, 1).rejected?\n" ++
        "  end\n" ++
        "end\n" ++
        "implement Cover\n" ++
        "  def init() : StepResult(Cover)\n" ++
        "    StepResult.accepted(Cover.new(frozen: false))\n" ++
        "  end\n" ++
        "  on freeze() do\n" ++
        "    self.with(frozen: true)\n" ++
        "  end\n" ++
        "  on withdraw(from: Nat, to: Nat) do\n" ++
        "    reject :declined\n" ++
        "  end\n" ++
        "end\n" ++
        "proof :nested do |acc, amt|\n  qed\nend\n" ++
        "proof :fixed_topic do |acc|\n  qed\nend\n" ++
        "proof :ungrounded do |acc, extra|\n  qed\nend\n";
    var bundle = try Bundle.compileSingle(testing.allocator, "coverage.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var run = try saul.conformance.coverage.Run.init(&bundle.module, testing.allocator, "Cover");
    defer run.deinit();
    var replay = try saul.conformance.replay.Session.startCovered(&bundle.module, testing.allocator, &run, .normal);
    defer replay.deinit();
    const unfrozen = "{\"status\":\"accepted\",\"state\":{\"frozen\":false}}";
    const frozen = "{\"status\":\"accepted\",\"state\":{\"frozen\":true}}";
    const rejected = "{\"status\":\"rejected\",\"reason\":\"declined\",\"state\":{\"frozen\":true}}";
    try replay.begin(.init, "[]");
    try expectReplayKind(&replay, .init, unfrozen, "matched");
    try replay.begin(.action, "{\"name\":\"freeze\",\"args\":[]}");
    try expectReplayKind(&replay, .action, frozen, "matched");

    for ([_][]const u8{
        "{\"name\":\"withdraw\",\"args\":[1,2]}",
        "{\"name\":\"withdraw\",\"args\":[0,0]}",
    }) |action| {
        try replay.begin(.action, action);
        try expectReplayKind(&replay, .action, rejected, "matched");
    }
    try testing.expectEqual(0, run.targets[0].count);
    try testing.expectEqual(0, run.targets[1].count);
    try replay.begin(.action, "{\"name\":\"withdraw\",\"args\":[2,2]}");
    try expectReplayKind(&replay, .action, rejected, "matched");
    try testing.expectEqual(1, run.targets[0].count);
    try testing.expectEqual(0, run.targets[1].count);
    try replay.begin(.action, "{\"name\":\"withdraw\",\"args\":[1,1]}");
    try expectReplayKind(&replay, .action, rejected, "matched");
    try testing.expectEqual(2, run.targets[0].count);
    try testing.expectEqual(1, run.targets[1].count);
    try testing.expectEqual(.ungrounded_binder, run.targets[2].unsupported);
    try testing.expect(!run.fields[0].varied);

    var output: std.Io.Writer.Allocating = .init(testing.allocator);
    defer output.deinit();
    try run.writeReportRequired(bundle.sources, &.{ "nested", "ungrounded", "missing" }, &output.writer);
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const report = try codec.parse(arena.allocator(), output.written());
    const requirements = (try codec.field(report, "requirements")).array.items;
    try testing.expectEqualStrings("hit", (try codec.field(requirements[0], "status")).string);
    try testing.expectEqualStrings("coverage.saul", (try codec.field(try codec.field(requirements[0], "span"), "source")).string);
    try testing.expectEqualStrings("unsupported", (try codec.field(requirements[1], "status")).string);
    try testing.expectEqualStrings("unknown", (try codec.field(requirements[2], "status")).string);
    try testing.expectEqual(false, (try codec.field(report, "requirements_met")).bool);

    const targets = &.{"nested"};
    var shallow: std.Io.Writer.Allocating = .init(testing.allocator);
    defer shallow.deinit();
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, targets, .{ .depth = 1, .states = 8, .inputs = 8 }, &shallow.writer);
    try expectContains(shallow.written(), "\"status\":\"no_witness\"");
    var exhausted: std.Io.Writer.Allocating = .init(testing.allocator);
    defer exhausted.deinit();
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, targets, .{ .depth = 2, .states = 1, .inputs = 8 }, &exhausted.writer);
    try expectContains(exhausted.written(), "\"explored_states\":1");
    try expectContains(exhausted.written(), "\"status\":\"no_witness\"");

    var first: std.Io.Writer.Allocating = .init(testing.allocator);
    defer first.deinit();
    var second: std.Io.Writer.Allocating = .init(testing.allocator);
    defer second.deinit();
    const bounds: saul.conformance.witness.Limits = .{ .depth = 2, .states = 8, .inputs = 8 };
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, targets, bounds, &first.writer);
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, targets, bounds, &second.writer);
    try testing.expectEqualStrings(first.written(), second.written());
    try expectContains(first.written(), "\"status\":\"found\"");
    try expectContains(first.written(), "\"steps\":[{\"action\":{\"name\":\"freeze\",\"args\":[]}},{\"action\":{\"name\":\"withdraw\",\"args\":[1,1]}}]");
    try testing.expectEqual(2, run.targets[0].count);
}

const monitored_laws =
    \\machine Monitored
    \\  field index: Bool
    \\  world ttl: Nat
    \\  init()
    \\  action route(account: Nat)
    \\  action cached()
    \\  action empty()
    \\  action independent()
    \\  action ordered()
    \\  action fallback()
    \\  action shuffled()
    \\  monitor route requires provider_query
    \\  monitor cached
    \\  monitor empty
    \\  monitor independent requires provider_query, audit
    \\  monitor ordered requires provider_query, audit
    \\  monitor fallback requires provider_query
    \\  monitor shuffled requires provider_query
    \\  effect provider_query(account: Nat): Bool
    \\  effect audit(): Bool
    \\end
;

const monitored_proof =
    \\require "LAWS"
    \\implement Monitored
    \\  def init() : StepResult(Monitored)
    \\    StepResult.accepted(Monitored.new(index: true))
    \\  end
    \\  on route(account: Nat) do
    \\    expect provider_query(account)
    \\    self
    \\  end
    \\  on cached() do
    \\    expect optional provider_query(1)
    \\    self
    \\  end
    \\  on empty() do
    \\    expect forbidden provider_query(1)
    \\    self
    \\  end
    \\  on independent() do
    \\    expect provider_query(1)
    \\    expect audit()
    \\    self
    \\  end
    \\  on ordered() do
    \\    expect ordered provider_query(1)
    \\    expect ordered audit()
    \\    self
    \\  end
    \\  on fallback() do
    \\    expect provider_query(1)
    \\    reject :declined, self.with(index: false)
    \\  end
    \\  on shuffled() do
    \\    choose
    \\      expect provider_query(1)
    \\      self.with(index: true)
    \\    or
    \\      expect provider_query(2)
    \\      self.with(index: false)
    \\    end
    \\  end
    \\end
    \\implement MonitoredWorld
    \\  def init() : StepResult(MonitoredWorld)
    \\    StepResult.accepted(MonitoredWorld.new(ttl: 7))
    \\  end
    \\  def provider_query(self, account: Nat) : MonitoredWorld_provider_query_Effect
    \\    MonitoredWorld_provider_query_Effect.new(world: self, result: true)
    \\  end
    \\  def audit(self) : MonitoredWorld_audit_Effect
    \\    MonitoredWorld_audit_Effect.new(world: self, result: true)
    \\  end
    \\end
;

test "monitored effects match counts, arguments, order and service outcome together" {
    const Replay = saul.conformance.replay.Session;
    const init = "{\"status\":\"accepted\",\"state\":{\"index\":true}}";
    const removed = "{\"status\":\"accepted\",\"state\":{\"index\":false}}";
    const rejected = "{\"status\":\"rejected\",\"reason\":\"declined\",\"state\":{\"index\":false}}";
    const query = "{\"name\":\"provider_query\",\"args\":[1]}";
    const wrong_account = "{\"name\":\"provider_query\",\"args\":[2]}";
    const audit = "{\"name\":\"audit\",\"args\":[]}";
    const route = "{\"name\":\"route\",\"args\":[1]}";
    const cached = "{\"name\":\"cached\",\"args\":[]}";
    const empty = "{\"name\":\"empty\",\"args\":[]}";
    const independent = "{\"name\":\"independent\",\"args\":[]}";
    const ordered = "{\"name\":\"ordered\",\"args\":[]}";
    const fallback = "{\"name\":\"fallback\",\"args\":[]}";
    const shuffled = "{\"name\":\"shuffled\",\"args\":[]}";

    var bundle = try Bundle.compile(testing.allocator, "LAWS", monitored_laws, "PROOF", monitored_proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    const verified = try saul.verify(&bundle, testing.io);
    try expectCompiled(&bundle);
    try testing.expect(verified);
    for ([_]struct {
        action: []const u8,
        calls: []const []const u8,
        response: []const u8 = init,
        kind: []const u8 = "matched",
    }{
        .{ .action = route, .calls = &.{query} },
        .{ .action = route, .calls = &.{}, .kind = "effect_missing" },
        .{ .action = route, .calls = &.{ query, query }, .kind = "effect_extra" },
        .{ .action = route, .calls = &.{wrong_account}, .kind = "effect_arguments" },
        .{ .action = cached, .calls = &.{} },
        .{ .action = cached, .calls = &.{query} },
        .{ .action = cached, .calls = &.{ query, query }, .kind = "effect_extra" },
        .{ .action = empty, .calls = &.{} },
        .{ .action = empty, .calls = &.{query}, .kind = "effect_forbidden" },
        .{ .action = independent, .calls = &.{ audit, query } },
        .{ .action = ordered, .calls = &.{ query, audit } },
        .{ .action = ordered, .calls = &.{ audit, query }, .kind = "effect_order" },
        .{ .action = fallback, .calls = &.{query}, .response = rejected },
        .{ .action = fallback, .calls = &.{}, .response = rejected, .kind = "effect_missing" },
        .{ .action = shuffled, .calls = &.{wrong_account}, .response = removed },
        .{ .action = shuffled, .calls = &.{query}, .response = removed, .kind = "field_mismatch" },
    }) |case| {
        var replay = try Replay.start(&bundle.module, testing.allocator, "Monitored");
        defer replay.deinit();
        try replay.begin(.init, "[]");
        try expectReplayKind(&replay, .init, init, "matched");
        try replay.begin(.action, case.action);
        for (case.calls) |call| {
            const response = try replay.callEffect(call);
            defer testing.allocator.free(response);
            try testing.expectEqualStrings("{\"ok\":true,\"result\":true}", response);
        }
        const ttl = try replay.readWorld("ttl");
        defer testing.allocator.free(ttl);
        try testing.expectEqualStrings("{\"ok\":true,\"value\":7}", ttl);
        const verdict = try replay.finish(.action, case.response);
        defer testing.allocator.free(verdict);
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const json = try codec.parse(arena.allocator(), verdict);
        try testing.expectEqualStrings(case.kind, (try codec.field(json, "kind")).string);
        if (std.mem.startsWith(u8, case.kind, "effect_")) {
            const difference = try codec.field(json, "effect_difference");
            const operation = if (std.mem.eql(u8, case.kind, "effect_order")) "audit" else "provider_query";
            try testing.expectEqualStrings(operation, (try codec.field(difference, "operation")).string);
            const path = (try codec.field(json, "field_path")).array.items;
            try testing.expectEqualStrings("effects", path[0].string);
            try testing.expectEqualStrings(operation, path[1].string);
        }
    }
}

test "proof verification rejects a branch that omits its declared required effect" {
    const broken = try std.mem.replaceOwned(u8, testing.allocator, monitored_proof, "      expect provider_query(2)\n", "");
    defer testing.allocator.free(broken);
    var bundle = try Bundle.compile(testing.allocator, "LAWS", monitored_laws, "PROOF", broken);
    defer bundle.deinit();
    try testing.expect(!try saul.verify(&bundle, testing.io));
    const diagnostic = bundle.diagnostics.slice()[0];
    try testing.expectEqual(.proof_failure, diagnostic.kind);
    try testing.expect(std.mem.indexOf(u8, diagnostic.message, "omits the required effect 'provider_query'") != null);
}

const map_laws = @embedFile("fixtures/FiniteTopicRouter.laws.saul");
const map_proof = @embedFile("fixtures/FiniteTopicRouter.proof.saul");
const map_init_args = "[{\"t3\":4,\"t1\":9,\"t2\":17}]";
const map_none = "{\"$variant\":\"none\",\"$args\":[]}";
const map_some = "{\"$variant\":\"some\",\"$args\":[{\"$variant\":\"first\",\"$args\":[]}]}";
const map_init_state = "{\"routing\":{\"t2\":" ++ map_none ++ ",\"t1\":" ++ map_none ++ ",\"t3\":" ++ map_none ++ "}," ++
    "\"reverse_index\":{\"t2\":" ++ map_none ++ ",\"t1\":" ++ map_none ++ ",\"t3\":" ++ map_none ++ "}," ++
    "\"priorities\":{\"t2\":17,\"t1\":9,\"t3\":4}}";
const map_route = "{\"name\":\"route\",\"args\":[{\"$variant\":\"t3\",\"$args\":[]},{\"$variant\":\"first\",\"$args\":[]}]}";
const map_route_state = "{\"routing\":{\"t3\":" ++ map_some ++ ",\"t1\":" ++ map_none ++ ",\"t2\":" ++ map_none ++ "}," ++
    "\"reverse_index\":{\"t1\":" ++ map_none ++ ",\"t3\":" ++ map_some ++ ",\"t2\":" ++ map_none ++ "}," ++
    "\"priorities\":{\"t1\":9,\"t3\":4,\"t2\":17}}";

test "finite maps verify reads after writes and reject false unaffected-key laws" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", map_laws, "PROOF", map_proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    try testing.expect(try saul.verify(&bundle, testing.io));

    const false_law = try std.mem.replaceOwned(u8, testing.allocator, map_laws, "table.updated(Topic.t1, amount).lookup(Topic.t2) == table.lookup(Topic.t2)", "table.updated(Topic.t1, amount).lookup(Topic.t2) != table.lookup(Topic.t2)");
    defer testing.allocator.free(false_law);
    var invalid = try Bundle.compile(testing.allocator, "LAWS", false_law, "PROOF", map_proof);
    defer invalid.deinit();
    try expectCompiled(&invalid);
    try testing.expect(!try saul.kernel.proofcheck.check(&invalid.module, &invalid.diagnostics));

    const equality_law = map_laws ++
        \\
        \\law :all_maps_equal do |first: Map(Topic, Nat), second: Map(Topic, Nat)|
        \\  first == second
        \\end
    ;
    const equality_proof = map_proof ++
        \\
        \\proof :all_maps_equal do |first, second|
        \\  qed
        \\end
    ;
    var invalid_equality = try Bundle.compile(testing.allocator, "LAWS", equality_law, "PROOF", equality_proof);
    defer invalid_equality.deinit();
    try expectCompiled(&invalid_equality);
    try testing.expect(!try saul.kernel.proofcheck.check(&invalid_equality.module, &invalid_equality.diagnostics));
    try testing.expectEqual(.proof_failure, invalid_equality.diagnostics.slice()[0].kind);
}

test "finite map literals require every named key exactly once" {
    for ([_]struct { initializer: []const u8, message: []const u8 }{
        .{ .initializer = "Map.new(t1: Option.none, t2: Option.none)", .message = "missing map key 't3'" },
        .{ .initializer = "Map.new(t1: Option.none, t1: Option.none, t2: Option.none, t3: Option.none)", .message = "duplicate map key 't1'" },
        .{ .initializer = "Map.new(t1: Option.none, t2: Option.none, t4: Option.none)", .message = "unknown map key 't4'" },
    }) |item| {
        const source = try std.mem.replaceOwned(u8, testing.allocator, map_proof, "Map.new(t1: Option.none, t2: Option.none, t3: Option.none)", item.initializer);
        defer testing.allocator.free(source);
        var bundle = try Bundle.compile(testing.allocator, "LAWS", map_laws, "PROOF", source);
        defer bundle.deinit();
        try testing.expect(!try saul.verify(&bundle, testing.io));
        for (bundle.diagnostics.slice()) |diagnostic| {
            if (std.mem.indexOf(u8, diagnostic.message, item.message) != null) break;
        } else return error.MissingExpectedMapDiagnostic;
    }

    const bad_keys = try std.mem.replaceOwned(u8, testing.allocator, map_laws, "  t3\n", "  t3(value: Nat)\n");
    defer testing.allocator.free(bad_keys);
    var invalid = try Bundle.compile(testing.allocator, "LAWS", bad_keys, "PROOF", map_proof);
    defer invalid.deinit();
    try testing.expect(!try saul.verify(&invalid, testing.io));
    for (invalid.diagnostics.slice()) |diagnostic| {
        if (std.mem.indexOf(u8, diagnostic.message, "Map requires a nonempty payload-free sum key type") != null) break;
    } else return error.MissingExpectedMapDiagnostic;
}

test "map metadata and replay codecs enforce totality and match a third-topic update" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", map_laws, "PROOF", map_proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    var description: std.Io.Writer.Allocating = .init(allocator);
    try codec.describeMachineJson(&bundle.module, allocator, "FiniteTopicRouter", &description.writer);
    const schema = try codec.parse(allocator, description.written());
    const types = (try codec.field(schema, "types")).array.items;
    var maps: usize = 0;
    for (types) |ty| {
        if (!std.mem.eql(u8, "map", (try codec.field(ty, "kind")).string)) continue;
        const key = types[try nat(try codec.field(ty, "key_type"))];
        const value = types[try nat(try codec.field(ty, "value_type"))];
        try testing.expectEqualStrings("Topic", (try codec.field(key, "name")).string);
        try testing.expect(value == .object);
        maps += 1;
    }
    try testing.expectEqual(2, maps);

    const Replay = saul.conformance.replay.Session;
    var replay = try Replay.start(&bundle.module, testing.allocator, "FiniteTopicRouter");
    defer replay.deinit();
    try testing.expectError(error.MissingMapKey, replay.begin(.init, "[{\"t1\":9,\"t2\":17}]"));
    try testing.expectError(error.InvalidJson, replay.begin(.init, "[{\"t1\":9,\"t1\":0,\"t2\":17,\"t3\":4}]"));
    try testing.expectError(error.UnknownMapKey, replay.begin(.init, "[{\"t1\":9,\"t2\":17,\"t3\":4,\"t4\":0}]"));
    try testing.expectError(error.UnknownMapKey, replay.begin(.init, "[{\"t1\":9,\"t2\":17,\"t4\":0}]"));
    try replay.begin(.init, map_init_args);
    try expectReplayKind(&replay, .init, "{\"status\":\"accepted\",\"state\":" ++ map_init_state ++ "}", "matched");
    try testing.expectError(error.MissingMapKey, replay.begin(.action, "{\"name\":\"prioritize\",\"args\":[{\"t1\":9,\"t2\":17}]}"));
    try replay.begin(.action, map_route);
    const partial_state = try std.mem.replaceOwned(u8, allocator, map_route_state, ",\"t3\":4", "");
    var partial: std.Io.Writer.Allocating = .init(allocator);
    try partial.writer.print("{{\"status\":\"rejected\",\"reason\":\"denied\",\"state\":{s}}}", .{partial_state});
    try testing.expectError(error.MissingMapKey, replay.finish(.action, partial.written()));
    try expectReplayKind(&replay, .action, "{\"status\":\"accepted\",\"state\":" ++ map_route_state ++ "}", "matched");
}

test "map generation and shrinking retain every key in declaration order" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", map_laws, "PROOF", map_proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    var storage: std.Io.Writer.Allocating = .init(allocator);
    try generator.generateTraces(&bundle.module, allocator, "FiniteTopicRouter", 42, 4, 3, &storage.writer);
    const response = try codec.parse(allocator, storage.written());
    for ((try codec.field(response, "traces")).array.items) |trace| try expectTotalMapArgs(trace);
    var shrinker = try ShrinkSession.start(&bundle.module, testing.allocator, "FiniteTopicRouter", "{\"init_args\":" ++ map_init_args ++ ",\"steps\":[]}");
    defer shrinker.deinit();
    const proposal = (try shrinker.next()).?;
    const trace = try codec.parse(allocator, proposal);
    try expectTotalMapArgs(trace);
    const values = (try codec.field(trace, "init_args")).array.items[0];
    try testing.expectEqual(0, try nat(try codec.field(values, "t2")));
    try testing.expectEqual(9, try nat(try codec.field(values, "t1")));
    try testing.expectEqual(4, try nat(try codec.field(values, "t3")));
    try shrinker.report(true);
    try expectTotalMapArgs(try codec.parse(allocator, shrinker.best()));
}

fn expectTotalMapArgs(trace: std.json.Value) !void {
    const values = (try codec.field(trace, "init_args")).array.items[0].object;
    try testing.expectEqualSlices(u8, "t2", values.keys()[0]);
    try testing.expectEqualSlices(u8, "t1", values.keys()[1]);
    try testing.expectEqualSlices(u8, "t3", values.keys()[2]);
    try testing.expectEqual(3, values.count());
}

test "witness state deduplication retains distinct worlds" {
    const laws_source =
        "machine WorldCover\n" ++
        "  field ready: Bool\n" ++
        "  world ttl: Nat\n" ++
        "  init()\n" ++
        "  action probe()\n" ++
        "  env action advance()\n" ++
        "  law :ready_probe do |service: WorldCover|\n" ++
        "    implies service.ready, service.probe().accepted?\n" ++
        "  end\n" ++
        "end\n";
    const proof_source =
        "require \"LAWS\"\n" ++
        "implement WorldCover\n" ++
        "  def init() : StepResult(WorldCover)\n" ++
        "    StepResult.accepted(WorldCover.new(ready: false))\n" ++
        "  end\n" ++
        "  on probe() do\n    self\n  end\n" ++
        "end\n" ++
        "implement WorldCoverWorld\n" ++
        "  def init() : StepResult(WorldCoverWorld)\n" ++
        "    StepResult.accepted(WorldCoverWorld.new(ttl: 2))\n" ++
        "  end\n" ++
        "  on advance() do\n    self.with(ttl: self.ttl - 1)\n  end\n" ++
        "end\n" ++
        "proof :ready_probe do |service|\n  qed\nend\n";
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws_source, "PROOF", proof_source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var run = try saul.conformance.coverage.Run.init(&bundle.module, testing.allocator, "WorldCover");
    defer run.deinit();
    var output: std.Io.Writer.Allocating = .init(testing.allocator);
    defer output.deinit();
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, &.{"ready_probe"}, .{ .depth = 4, .states = 8, .inputs = 2 }, &output.writer);
    try expectContains(output.written(), "\"explored_states\":3");
    try expectContains(output.written(), "\"status\":\"no_witness\"");
}

test "witness enumeration supplies every finite key in map inputs" {
    const source =
        "type Key\n  a\n  b\nend\n" ++
        "machine MapCover\n" ++
        "  field ready: Bool\n" ++
        "  init(flags: Map(Key, Bool))\n" ++
        "  action probe(flags: Map(Key, Bool))\n" ++
        "  law :specific_flags do |service: MapCover, flags: Map(Key, Bool)|\n" ++
        "    implies flags.lookup(Key.a) and not flags.lookup(Key.b), service.probe(flags).accepted?\n" ++
        "  end\n" ++
        "end\n" ++
        "implement MapCover\n" ++
        "  def init(flags: Map(Key, Bool)) : StepResult(MapCover)\n" ++
        "    StepResult.accepted(MapCover.new(ready: flags.lookup(Key.b)))\n" ++
        "  end\n" ++
        "  on probe(flags: Map(Key, Bool)) do\n    self\n  end\n" ++
        "end\n" ++
        "proof :specific_flags do |service, flags|\n  qed\nend\n";
    var bundle = try Bundle.compileSingle(testing.allocator, "map-witness.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var run = try saul.conformance.coverage.Run.init(&bundle.module, testing.allocator, "MapCover");
    defer run.deinit();
    var output: std.Io.Writer.Allocating = .init(testing.allocator);
    defer output.deinit();
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, &.{"specific_flags"}, .{ .depth = 1, .states = 8, .inputs = 4 }, &output.writer);
    try expectContains(output.written(), "\"status\":\"found\"");
    try expectContains(output.written(), "\"init_args\":[{\"a\":false,\"b\":false}]");
    try expectContains(output.written(), "\"args\":[{\"a\":true,\"b\":false}]");
}

test "finite replay samples from the observed choice and preserves ambiguous paths without guessing coverage" {
    const local_laws =
        \\machine Choice
        \\  field account: Nat
        \\  init()
        \\  action pick()
        \\  action use(amount: Nat)
        \\  action ambiguous()
        \\end
        \\law :use_on_b do |state: Choice|
        \\  state.account == 700 implies (case state.use(7) when StepResult.accepted(_) then true
        \\  when StepResult.rejected(_) then false
        \\  end)
        \\end
    ;
    const local_proof =
        \\require "LAWS"
        \\implement Choice
        \\  def init() : StepResult(Choice)
        \\    StepResult.accepted(Choice.new(account: 0))
        \\  end
        \\  on pick() do
        \\    choose
        \\      self.with(account: 500)
        \\    or
        \\      self.with(account: 700)
        \\    end
        \\  end
        \\  on use(amount: Nat) do
        \\    self
        \\  end
        \\  on ambiguous() do
        \\    choose
        \\      self
        \\    or
        \\      self
        \\    end
        \\  end
        \\end
        \\proof :use_on_b do |state|
        \\  qed
        \\end
    ;
    const Replay = saul.conformance.replay.Session;
    const Run = saul.conformance.coverage.Run;
    var bundle = try Bundle.compile(testing.allocator, "LAWS", local_laws, "PROOF", local_proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var description: std.Io.Writer.Allocating = .init(testing.allocator);
    defer description.deinit();
    try codec.describeMachineJson(&bundle.module, testing.allocator, "Choice", &description.writer);
    try expectContains(description.written(), "\"has_choice\":true");
    var batch: std.Io.Writer.Allocating = .init(testing.allocator);
    defer batch.deinit();
    try generator.generateTraces(&bundle.module, testing.allocator, "Choice", 5, 2, 8, &batch.writer);
    try testing.expect(std.mem.indexOf(u8, batch.written(), "\"incremental\":true") != null);
    try testing.expect(std.mem.indexOf(u8, batch.written(), "\"steps\":[]") != null);

    var coverage = try Run.init(&bundle.module, testing.allocator, "Choice");
    defer coverage.deinit();
    var left = try Replay.startCovered(&bundle.module, testing.allocator, &coverage, .normal);
    defer left.deinit();
    var right = try Replay.startCovered(&bundle.module, testing.allocator, &coverage, .normal);
    defer right.deinit();
    const initial = "{\"status\":\"accepted\",\"state\":{\"account\":0}}";
    const left_state = "{\"status\":\"accepted\",\"state\":{\"account\":500}}";
    const right_state = "{\"status\":\"accepted\",\"state\":{\"account\":700}}";
    for ([_]*Replay{ &left, &right }, [_][]const u8{ left_state, right_state }) |replay, observation| {
        try replay.begin(.init, "[]");
        try expectReplayKind(replay, .init, initial, "matched");
        try replay.begin(.action, "{\"name\":\"pick\",\"args\":[]}");
        try expectReplayKind(replay, .action, observation, "matched");
    }

    var used_successors = false;
    for (0..200) |seed| {
        const one = try left.nextAction(seed);
        defer testing.allocator.free(one);
        const two = try right.nextAction(seed);
        defer testing.allocator.free(two);
        if (std.mem.indexOf(u8, one, "\"args\":[500]") != null and
            std.mem.indexOf(u8, two, "\"args\":[700]") != null)
        {
            used_successors = true;
            break;
        }
    }
    try testing.expect(used_successors);
    try left.begin(.action, "{\"name\":\"ambiguous\",\"args\":[]}");
    const ambiguous = try left.finish(.action, left_state);
    defer testing.allocator.free(ambiguous);
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const verdict = try codec.parse(arena.allocator(), ambiguous);
    try testing.expectEqual(2, (try codec.field(verdict, "choice_paths")).array.items.len);

    var report: std.Io.Writer.Allocating = .init(testing.allocator);
    defer report.deinit();
    try coverage.writeReport(bundle.sources, &report.writer);
    const parsed_report = try codec.parse(arena.allocator(), report.written());
    var observed_choice_count: usize = 0;
    for ((try codec.field(parsed_report, "branches")).array.items) |branch| {
        if (!std.mem.eql(u8, (try codec.field(branch, "kind")).string, "choice")) continue;
        try testing.expectEqualStrings("pick", (try codec.field(branch, "action")).string);
        observed_choice_count += 1;
    }
    try testing.expectEqual(2, observed_choice_count);

    var witness: std.Io.Writer.Allocating = .init(testing.allocator);
    defer witness.deinit();
    try saul.conformance.witness.writeSearch(&coverage, bundle.sources, testing.allocator, &.{"use_on_b"}, .{ .depth = 2, .states = 40, .inputs = 20 }, &witness.writer);
    const search = try codec.parse(arena.allocator(), witness.written());
    const target = (try codec.field(search, "targets")).array.items[0];
    try testing.expectEqualStrings("found", (try codec.field(target, "status")).string);
    const plan = try codec.field(target, "witness");
    const steps = (try codec.field(plan, "steps")).array.items;
    try testing.expectEqual(2, steps.len);
    try testing.expectEqualStrings("pick", (try codec.field(try codec.field(steps[0], "action"), "name")).string);
    try testing.expectEqualStrings("7", (try codec.field(try codec.field(steps[1], "action"), "args")).array.items[0].number_string);
    for ([_][]const u8{ left_state, right_state }, 0..) |observed, expected_count| {
        var replay = try Replay.startCovered(&bundle.module, testing.allocator, &coverage, .witness);
        defer replay.deinit();
        try replay.begin(.init, "[]");
        try expectReplayKind(&replay, .init, initial, "matched");
        try replay.begin(.action, "{\"name\":\"pick\",\"args\":[]}");
        try expectReplayKind(&replay, .action, observed, "matched");
        try replay.begin(.action, "{\"name\":\"use\",\"args\":[7]}");
        try expectReplayKind(&replay, .action, observed, "matched");
        try testing.expectEqual(expected_count, coverage.targets[0].count);
    }

    var shrinker = try ShrinkSession.start(&bundle.module, testing.allocator, "Choice", "{\"init_args\":[],\"steps\":[{\"action\":{\"name\":\"pick\",\"args\":[]}}]}");
    defer shrinker.deinit();
    try testing.expect(std.mem.indexOf(u8, shrinker.best(), "\"incremental\":true") != null);
    try testing.expect(std.mem.indexOf(u8, shrinker.best(), "\"expected\"") == null);
}

test "world effect cannot derive a synchronous reply from an unresolved service choice" {
    const local_laws =
        \\machine Choice
        \\  field account: Nat
        \\  world ttl: Nat
        \\  init()
        \\  action pick()
        \\  effect query(snapshot: Choice): StepResult(Choice)
        \\end
    ;
    const local_proof =
        \\require "LAWS"
        \\implement Choice
        \\  def init() : StepResult(Choice)
        \\    StepResult.accepted(Choice.new(account: 0))
        \\  end
        \\  on pick() do
        \\    choose
        \\      self.with(account: 1)
        \\    or
        \\      self.with(account: 2)
        \\    end
        \\  end
        \\end
        \\implement ChoiceWorld
        \\  def init() : StepResult(ChoiceWorld)
        \\    StepResult.accepted(ChoiceWorld.new(ttl: 7))
        \\  end
        \\  def query(self, snapshot: Choice) : ChoiceWorld_query_Effect
        \\    ChoiceWorld_query_Effect.new(world: self, result: snapshot.pick())
        \\  end
        \\end
    ;
    var bundle = try Bundle.compile(testing.allocator, "LAWS", local_laws, "PROOF", local_proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    try testing.expect(!try saul.verify(&bundle, testing.io));
    const diagnostic = bundle.diagnostics.slice()[0];
    try testing.expectEqual(.termination, diagnostic.kind);
    try testing.expect(std.mem.indexOf(u8, diagnostic.message, "ChoiceWorld.query") != null);
}

const bounded_laws = @embedFile("fixtures/BoundedQuota.laws.saul");
const bounded_proof = @embedFile("fixtures/BoundedQuota.proof.saul");
const bounded_max_state = "{\"capacity\":30,\"ttl\":7,\"window\":7,\"credit\":4,\"debt\":-8,\"singleton\":7}";
const bounded_init = "[30,7,4,-8,7]";

test "bounded destinations require a proof and account for guard scope" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", bounded_laws, "PROOF", bounded_proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));

    for ([_][]const u8{
        "    self.with(capacity: raw)",
        "    guard raw <= 30, :capacity_out_of_range\n    raw = 31\n    self.with(capacity: raw)",
        "    guard raw <= 30, :capacity_out_of_range\n    self.with(capacity: raw + 1)",
    }) |body| {
        const source = try std.mem.replaceOwned(u8, testing.allocator, bounded_proof, "    guard raw <= 30, :capacity_out_of_range\n    self.with(capacity: raw)", body);
        defer testing.allocator.free(source);
        var invalid = try Bundle.compile(testing.allocator, "LAWS", bounded_laws, "PROOF", source);
        defer invalid.deinit();
        try expectCompiled(&invalid);
        try testing.expect(!try saul.verify(&invalid, testing.io));
        try expectBoundDiagnostic(&invalid, "cannot prove value is within Nat(0..30)");
    }

    const inverted = try std.mem.replaceOwned(u8, testing.allocator, bounded_laws, "Nat(0..30)", "Nat(30..0)");
    defer testing.allocator.free(inverted);
    var invalid = try Bundle.compile(testing.allocator, "LAWS", inverted, "PROOF", bounded_proof);
    defer invalid.deinit();
    try testing.expect(!try saul.verify(&invalid, testing.io));
    try expectBoundDiagnostic(&invalid, "lower bound exceeds its upper bound");
}

fn expectBoundDiagnostic(bundle: *const Bundle, message: []const u8) !void {
    for (bundle.diagnostics.slice()) |diagnostic| {
        if (diagnostic.kind == .type_error and std.mem.indexOf(u8, diagnostic.message, message) != null) return;
    }
    return error.MissingExpectedBoundsDiagnostic;
}

test "bounded metadata and wire checks preserve endpoints and distinguish raw input" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", bounded_laws, "PROOF", bounded_proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    var description: std.Io.Writer.Allocating = .init(allocator);
    try codec.describeMachineJson(&bundle.module, allocator, "BoundedQuota", &description.writer);
    const schema = try codec.parse(allocator, description.written());
    const types = (try codec.field(schema, "types")).array.items;
    const init = (try codec.field(schema, "init")).array.items;
    const debt = types[try nat(try codec.field(init[3], "type"))];
    const bounds = try codec.field(debt, "bounds");
    try testing.expectEqual(-8, try boundedNumber(try codec.field(bounds, "lower")));
    try testing.expectEqual(-2, try boundedNumber(try codec.field(bounds, "upper")));

    const Replay = saul.conformance.replay.Session;
    var replay = try Replay.start(&bundle.module, testing.allocator, "BoundedQuota");
    defer replay.deinit();
    try testing.expectError(error.NumericOutOfBounds, replay.begin(.init, "[31,7,4,-8,7]"));
    try testing.expectError(error.NumericOutOfBounds, replay.begin(.init, "[30,1,4,-8,7]"));
    try testing.expectError(error.NumericOutOfBounds, replay.begin(.init, "[30,7,-4,-8,7]"));
    try testing.expectError(error.NumericOutOfBounds, replay.begin(.init, "[30,7,4,-1,7]"));
    try replay.begin(.init, bounded_init);
    try expectReplayKind(&replay, .init, "{\"status\":\"accepted\",\"state\":" ++ bounded_max_state ++ "}", "matched");
    try replay.begin(.action, "{\"name\":\"set_capacity\",\"args\":[30]}");
    const invalid = try std.mem.replaceOwned(u8, allocator, bounded_max_state, "\"capacity\":30", "\"capacity\":31");
    var observation: std.Io.Writer.Allocating = .init(allocator);
    try observation.writer.print("{{\"status\":\"accepted\",\"state\":{s}}}", .{invalid});
    try testing.expectError(error.NumericOutOfBounds, replay.finish(.action, observation.written()));
    try expectReplayKind(&replay, .action, "{\"status\":\"accepted\",\"state\":" ++ bounded_max_state ++ "}", "matched");
    try replay.begin(.action, "{\"name\":\"set_capacity\",\"args\":[31]}");
    try expectReplayKind(&replay, .action, "{\"status\":\"rejected\",\"reason\":\"capacity_out_of_range\",\"state\":" ++ bounded_max_state ++ "}", "matched");
}

test "bounded trace sampling favors endpoints and shrinking stays inside lower bounds" {
    var bundle = try Bundle.compile(testing.allocator, "LAWS", bounded_laws, "PROOF", bounded_proof);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    var storage: std.Io.Writer.Allocating = .init(allocator);
    try generator.generateTraces(&bundle.module, allocator, "BoundedQuota", 42, 48, 0, &storage.writer);
    const response = try codec.parse(allocator, storage.written());
    const limits = [_][2]i128{ .{ 0, 30 }, .{ 2, 7 }, .{ -3, 4 }, .{ -8, -2 }, .{ 7, 7 } };
    var lower: [limits.len]bool = @splat(false);
    var upper: [limits.len]bool = @splat(false);
    for ((try codec.field(response, "traces")).array.items) |trace| {
        const args = (try codec.field(trace, "init_args")).array.items;
        for (args, limits, 0..) |arg, interval, i| {
            const value = try boundedNumber(arg);
            try testing.expect(value >= interval[0] and value <= interval[1]);
            lower[i] = lower[i] or value == interval[0];
            upper[i] = upper[i] or value == interval[1];
        }
    }
    for (lower, upper) |low, high| try testing.expect(low and high);

    var shrinker = try ShrinkSession.start(&bundle.module, testing.allocator, "BoundedQuota", "{\"init_args\":" ++ bounded_init ++ ",\"steps\":[]}");
    defer shrinker.deinit();
    const minima = [_]i128{ 0, 2, 0, -2 };
    for (minima, 0..) |minimum, index| {
        const proposed = try codec.parse(allocator, (try shrinker.next()).?);
        const args = (try codec.field(proposed, "init_args")).array.items;
        try testing.expectEqual(minimum, try boundedNumber(args[index]));
        try testing.expectEqual(7, try boundedNumber(args[4]));
        try shrinker.report(true);
    }
    try testing.expect((try shrinker.next()) == null);
}

fn boundedNumber(value: std.json.Value) !i128 {
    return switch (value) {
        .integer => value.integer,
        .number_string => try std.fmt.parseInt(i128, value.number_string, 10),
        else => error.ExpectedInteger,
    };
}

test "full-width signed and natural endpoints remain exact during replay and shrinking" {
    const source =
        \\machine Extremes
        \\  field signed: Int(-9223372036854775808..-9223372036854775806)
        \\  field natural: Nat(18446744073709551614..18446744073709551615)
        \\  init(signed: Int(-9223372036854775808..-9223372036854775806), natural: Nat(18446744073709551614..18446744073709551615))
        \\  action noop()
        \\end
    ;
    const model =
        \\require "LAWS"
        \\implement Extremes
        \\  def init(signed: Int(-9223372036854775808..-9223372036854775806), natural: Nat(18446744073709551614..18446744073709551615)) : StepResult(Extremes)
        \\    StepResult.accepted(Extremes.new(signed: signed, natural: natural))
        \\  end
        \\  on noop() do
        \\    self
        \\  end
        \\end
    ;
    var bundle = try Bundle.compile(testing.allocator, "LAWS", source, "PROOF", model);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var replay = try saul.conformance.replay.Session.start(&bundle.module, testing.allocator, "Extremes");
    defer replay.deinit();
    try testing.expectError(error.NumericOutOfBounds, replay.begin(.init, "[-9223372036854775809,18446744073709551615]"));
    try testing.expectError(error.NumericOutOfBounds, replay.begin(.init, "[-9223372036854775808,18446744073709551616]"));
    try replay.begin(.init, "[-9223372036854775808,18446744073709551615]");
    try expectReplayKind(&replay, .init, "{\"status\":\"accepted\",\"state\":{\"signed\":-9223372036854775808,\"natural\":18446744073709551615}}", "matched");
    var shrinker = try ShrinkSession.start(&bundle.module, testing.allocator, "Extremes", "{\"init_args\":[-9223372036854775808,18446744073709551615],\"steps\":[]}");
    defer shrinker.deinit();
    const first = (try shrinker.next()).?;
    try testing.expect(std.mem.indexOf(u8, first, "[-9223372036854775806,18446744073709551615]") != null);
    try shrinker.report(true);
    const second = (try shrinker.next()).?;
    try testing.expect(std.mem.indexOf(u8, second, "[-9223372036854775806,18446744073709551614]") != null);
    try shrinker.report(true);
    try testing.expect((try shrinker.next()) == null);
}

test "coverage witnesses enumerate bounded initialization and action endpoints" {
    const source =
        \\machine BoundedCover
        \\  field value: Nat(5..9)
        \\  init(value: Nat(5..9))
        \\  action probe(offset: Int(-8..-2))
        \\  law :boundary_hit do |service: BoundedCover, offset: Int(-8..-2)|
        \\    implies service.value == 9 and offset == -2, service.probe(offset).accepted?
        \\  end
        \\end
        \\implement BoundedCover
        \\  def init(value: Nat(5..9)) : StepResult(BoundedCover)
        \\    StepResult.accepted(BoundedCover.new(value: value))
        \\  end
        \\  on probe(offset: Int(-8..-2)) do
        \\    self
        \\  end
        \\end
        \\proof :boundary_hit do |service, offset|
        \\  qed
        \\end
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "bounded-witness.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var run = try saul.conformance.coverage.Run.init(&bundle.module, testing.allocator, "BoundedCover");
    defer run.deinit();
    var output: std.Io.Writer.Allocating = .init(testing.allocator);
    defer output.deinit();
    try saul.conformance.witness.writeSearch(&run, bundle.sources, testing.allocator, &.{"boundary_hit"}, .{ .depth = 1, .states = 8, .inputs = 2 }, &output.writer);
    try expectContains(output.written(), "\"status\":\"found\"");
    try expectContains(output.written(), "\"init_args\":[9]");
    try expectContains(output.written(), "\"args\":[-2]");
}

test "router calls preserve live-world transitions across single-line and multiline proofs" {
    const router_proof = @embedFile("fixtures/ProviderQuotaRouter.proof.saul");
    const call_formats = [_]struct { single_line: []const u8, multiline: []const u8 }{
        .{
            .single_line = "ProviderQuotaRouterWorld.new(first_owned: true, second_owned: true, first_ttl: Map.new(t1: 7, t2: 0, t3: 0), second_ttl: Map.new(t1: 0, t2: 7, t3: 0), first_used: 30, second_used: 29)",
            .multiline =
            \\ProviderQuotaRouterWorld.new(
            \\      first_owned: true,
            \\      second_owned: true,
            \\      first_ttl: Map.new(
            \\        t1: 7, t2: 0, t3: 0
            \\      ),
            \\      second_ttl: Map.new(t1: 0, t2: 7, t3: 0),
            \\      first_used: 30,
            \\      second_used: 29
            \\    )
            ,
        },
        .{
            .single_line = "self.with(first_ttl: self.tick(self.first_ttl), second_ttl: self.tick(self.second_ttl), first_used: self.first_used - self.released(self.first_ttl), second_used: self.second_used - self.released(self.second_ttl))",
            .multiline =
            \\self.with(
            \\      first_ttl: self.tick(
            \\        self.first_ttl
            \\      ),
            \\      second_ttl: self.tick(self.second_ttl),
            \\      first_used: self.first_used - self.released(self.first_ttl),
            \\      second_used: self.second_used - self.released(self.second_ttl)
            \\    )
            ,
        },
        .{
            .single_line = "self.with(primary: self.put(self.primary, topic, account), reverse: self.put(self.reverse, topic, account))",
            .multiline =
            \\self.with(
            \\      primary: self.put(self.primary, topic, account),
            \\      reverse: self.put(self.reverse, topic, account)
            \\    )
            ,
        },
        .{
            .single_line = "self.with(second_ttl: self.second_ttl.updated(topic, 7), second_used: self.second_used + 1)",
            .multiline =
            \\self.with(
            \\          second_ttl: self.second_ttl.updated(
            \\            topic, 7
            \\          ),
            \\          second_used: self.second_used + 1
            \\        )
            ,
        },
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var formatted: []const u8 = router_proof;
    for (call_formats) |format| {
        try testing.expectEqual(@as(usize, 1), std.mem.count(u8, formatted, format.single_line));
        formatted = try std.mem.replaceOwned(u8, arena.allocator(), formatted, format.single_line, format.multiline);
    }

    try expectRouterTransitions("ProviderQuotaRouter.proof.saul", router_proof);
    try expectRouterTransitions("ProviderQuotaRouter.formatted.proof.saul", formatted);
}

fn expectRouterTransitions(proof_path: []const u8, proof_source: []const u8) !void {
    const laws_source = @embedFile("fixtures/ProviderQuotaRouter.laws.saul");
    var bundle = try Bundle.compile(testing.allocator, "ProviderQuotaRouter.laws.saul", laws_source, proof_path, proof_source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var replay = try saul.conformance.replay.Session.start(&bundle.module, testing.allocator, "ProviderQuotaRouter");
    defer replay.deinit();
    try prepareRouterExpiry(&replay);
    try testing.expectError(error.InvalidValue, replay.begin(.action, "{\"name\":\"route\",\"args\":[" ++ router_t1 ++ ",{}]}"));
    try replay.begin(.action, "{\"name\":\"route\",\"args\":[" ++ router_t1 ++ "]}");
    const first_ttl = try replay.readWorld("first_ttl");
    defer testing.allocator.free(first_ttl);
    try testing.expectEqualStrings("{\"ok\":true,\"value\":{\"t1\":0,\"t2\":0,\"t3\":0}}", first_ttl);
    const first_used = try replay.readWorld("first_used");
    defer testing.allocator.free(first_used);
    try testing.expectEqualStrings("{\"ok\":true,\"value\":29}", first_used);
    const effect = try replay.callEffect("{\"name\":\"provider_query\",\"args\":[" ++ router_second ++ "," ++ router_t1 ++ "]}");
    defer testing.allocator.free(effect);
    try expectContains(effect, "\"$variant\":\"ok\",\"$args\":[0]");
    try expectReplayKind(&replay, .action, routerAccepted(router_rerouted), "matched");
}

const router_first = "{\"$variant\":\"first\",\"$args\":[]}";
const router_second = "{\"$variant\":\"second\",\"$args\":[]}";
const router_t1 = "{\"$variant\":\"t1\",\"$args\":[]}";
const router_some_first = "{\"$variant\":\"some\",\"$args\":[" ++ router_first ++ "]}";
const router_some_second = "{\"$variant\":\"some\",\"$args\":[" ++ router_second ++ "]}";
const router_none = "{\"$variant\":\"none\",\"$args\":[]}";
const router_before = "{\"t1\":" ++ router_some_first ++ ",\"t2\":" ++ router_some_second ++ ",\"t3\":" ++ router_none ++ "}";
const router_rerouted = "{\"t1\":" ++ router_some_second ++ ",\"t2\":" ++ router_some_second ++ ",\"t3\":" ++ router_none ++ "}";

fn routerAccepted(comptime index: []const u8) []const u8 {
    return "{\"status\":\"accepted\",\"state\":{\"primary\":" ++ index ++ ",\"reverse\":" ++ index ++ "}}";
}

fn prepareRouterExpiry(replay: *saul.conformance.replay.Session) !void {
    try replay.begin(.init, "[]");
    try expectReplayKind(replay, .init, routerAccepted(router_before), "matched");
    for (0..7) |day| {
        const advance = try replay.applyEnvironment("{\"name\":\"advance_day\",\"args\":[]}");
        testing.allocator.free(advance);
        if (day == 0) {
            const external = try replay.applyEnvironment("{\"name\":\"external_query\",\"args\":[" ++ router_second ++ "," ++ router_t1 ++ "]}");
            testing.allocator.free(external);
        }
    }
}

test "router multiline implies preserves observed expiry coverage" {
    const router_laws = @embedFile("fixtures/ProviderQuotaRouter.laws.saul");
    const router_proof = @embedFile("fixtures/ProviderQuotaRouter.proof.saul");
    const premises = [_][]const u8{
        "implies router.primary.lookup(topic) == Option.some(Account.first),",
        "implies world.first_ttl.lookup(topic) == 0,",
        "implies world.second_owned,",
        "implies world.second_ttl.lookup(topic) > 0,",
        "case router.route(topic, world)",
    };
    const original = try std.mem.join(testing.allocator, " ", &premises);
    defer testing.allocator.free(original);
    const multiline = try std.mem.join(testing.allocator, "\n      ", &premises);
    defer testing.allocator.free(multiline);
    try testing.expectEqual(@as(usize, 1), std.mem.count(u8, router_laws, original));
    const formatted_laws = try std.mem.replaceOwned(u8, testing.allocator, router_laws, original, multiline);
    defer testing.allocator.free(formatted_laws);

    for ([_][]const u8{ router_laws, formatted_laws }) |source| {
        var bundle = try Bundle.compile(testing.allocator, "ProviderQuotaRouter.laws.saul", source, "ProviderQuotaRouter.proof.saul", router_proof);
        defer bundle.deinit();
        try expectCompiled(&bundle);
        try testing.expect(try saul.verify(&bundle, testing.io));
        const cases = [_]struct { topic: []const u8, observed: []const u8, hits: u64 }{
            .{ .topic = router_t1, .observed = routerAccepted(router_rerouted), .hits = 1 },
            .{
                .topic = "{\"$variant\":\"t3\",\"$args\":[]}",
                .observed = routerAccepted("{\"t1\":" ++ router_some_first ++ ",\"t2\":" ++ router_some_second ++ ",\"t3\":" ++ router_some_second ++ "}"),
                .hits = 0,
            },
        };
        for (cases) |case| {
            var coverage = try saul.conformance.coverage.Run.init(&bundle.module, testing.allocator, "ProviderQuotaRouter");
            defer coverage.deinit();
            var replay = try saul.conformance.replay.Session.startCovered(&bundle.module, testing.allocator, &coverage, .witness);
            defer replay.deinit();
            try prepareRouterExpiry(&replay);
            // Both inputs use the second provider. Keep the first at quota so
            // the distinct topic takes a deterministic route as well.
            const fill = try replay.applyEnvironment("{\"name\":\"fill_account\",\"args\":[" ++ router_first ++ "]}");
            testing.allocator.free(fill);
            const action = try std.fmt.allocPrint(testing.allocator, "{{\"name\":\"route\",\"args\":[{s}]}}", .{case.topic});
            defer testing.allocator.free(action);
            try replay.begin(.action, action);
            const effect = try std.fmt.allocPrint(testing.allocator, "{{\"name\":\"provider_query\",\"args\":[{s},{s}]}}", .{ router_second, case.topic });
            defer testing.allocator.free(effect);
            const result = try replay.callEffect(effect);
            testing.allocator.free(result);
            try expectReplayKind(&replay, .action, case.observed, "matched");

            for (coverage.targets) |target| {
                if (!std.mem.eql(u8, "reroutes_after_expiry", bundle.module.interner.get(target.law.name))) continue;
                try testing.expectEqual(@as(usize, 4), target.premises.len);
                try testing.expectEqual(null, target.unsupported);
                try testing.expectEqual(case.hits, target.count);
                break;
            } else return error.MissingExpiryTarget;
        }
    }
}

test "coverage only grounds bounded law parameters with in-range raw action inputs" {
    const source =
        \\machine QuotaCoverage
        \\  field stored: Nat
        \\  init()
        \\  action submit(raw: Nat)
        \\  law :bounded_submission do |service: QuotaCoverage, raw: Nat(0..30)|
        \\    service.submit(raw).accepted?
        \\  end
        \\end
        \\implement QuotaCoverage
        \\  def init() : StepResult(QuotaCoverage)
        \\    StepResult.accepted(QuotaCoverage.new(stored: 0))
        \\  end
        \\  on submit(raw: Nat) do
        \\    guard raw <= 30, :capacity_out_of_range
        \\    self.with(stored: raw)
        \\  end
        \\end
        \\proof :bounded_submission do |service, raw|
        \\  qed
        \\end
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "bounded-coverage.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var coverage = try saul.conformance.coverage.Run.init(&bundle.module, testing.allocator, "QuotaCoverage");
    defer coverage.deinit();
    try testing.expectEqual(1, coverage.targets.len);
    try testing.expect(coverage.targets[0].unsupported == null);
    var replay = try saul.conformance.replay.Session.startCovered(&bundle.module, testing.allocator, &coverage, .normal);
    defer replay.deinit();
    try replay.begin(.init, "[]");
    try expectReplayKind(&replay, .init, "{\"status\":\"accepted\",\"state\":{\"stored\":0}}", "matched");
    try replay.begin(.action, "{\"name\":\"submit\",\"args\":[31]}");
    try expectReplayKind(&replay, .action,
        "{\"status\":\"rejected\",\"reason\":\"capacity_out_of_range\",\"state\":{\"stored\":0}}", "matched");
    try testing.expectEqual(0, coverage.targets[0].count);
    try replay.begin(.action, "{\"name\":\"submit\",\"args\":[30]}");
    try expectReplayKind(&replay, .action, "{\"status\":\"accepted\",\"state\":{\"stored\":30}}", "matched");
    try testing.expectEqual(1, coverage.targets[0].count);
}

test "counterexample search keeps seeded scalar probes inside bounded binders" {
    const source =
        \\law :positive do |n: Nat(5..9)|
        \\  n >= 5
        \\end
        \\law :negative do |n: Int(-8..-2)|
        \\  n <= -2
        \\end
        \\proof :positive do |n|
        \\  qed
        \\end
        \\proof :negative do |n|
        \\  qed
        \\end
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "bounded-counterexample.saul", source);
    defer bundle.deinit();
    try testing.expect(try saul.verify(&bundle, testing.io));
    var checked: usize = 0;
    for (bundle.module.laws.items) |law| {
        if (law.role == .prelude) continue;
        const counterexample = try saul.conformance.counterexample.find(testing.io, &bundle.module,
            testing.allocator, law.proposition, law.binders, .universal);
        defer if (counterexample) |value| testing.allocator.free(value);
        try testing.expect(counterexample == null);
        checked += 1;
    }
    try testing.expectEqual(2, checked);
}

test "constructor payloads carry numeric destination bounds through nested applications" {
    const source =
        \\type Box
        \\  boxed(value: Option(Nat))
        \\end
        \\def widen(value: Nat(0..30)) : Box
        \\  Box.boxed(Option.some(value))
        \\end
        \\def narrow(raw: Nat) : StepResult(Option(Nat(0..30)))
        \\  guard raw <= 30, :capacity_out_of_range
        \\  StepResult.accepted(Option.some(raw))
        \\end
    ;
    var valid = try Bundle.compileSingle(testing.allocator, "constructor-bounds.saul", source);
    defer valid.deinit();
    try testing.expect(try saul.verify(&valid, testing.io));

    const unchecked = try std.mem.replaceOwned(u8, testing.allocator, source,
        "  guard raw <= 30, :capacity_out_of_range\n", "");
    defer testing.allocator.free(unchecked);
    var invalid = try Bundle.compileSingle(testing.allocator, "unchecked-constructor.saul", unchecked);
    defer invalid.deinit();
    try expectCompiled(&invalid);
    try testing.expect(!try saul.verify(&invalid, testing.io));
    try expectBoundDiagnostic(&invalid, "cannot prove value is within Nat(0..30)");
}

test "optional map comparisons infer the empty arm in either position" {
    const Replay = saul.conformance.replay.Session;
    const option_laws = map_laws ++
        \\
        \\law :empty_symmetric do |table: Map(Topic, Option(Option(Account))), key: Topic|
        \\  implies table.lookup(key) == Option.none, Option.none == table.lookup(key)
        \\end
    ;
    const update = "self.with(routing: self.routing.updated(topic, Option.some(account)), reverse_index: self.reverse_index.updated(topic, Option.some(account)))";
    const option_proof = try std.mem.replaceOwned(u8, testing.allocator, map_proof ++ "\nproof :empty_symmetric do |table, key|\n  qed\nend\n", update, "if Option.none == self.routing.lookup(topic)\n      " ++ update ++ "\n    else\n      self\n    end");
    defer testing.allocator.free(option_proof);
    var bundle = try Bundle.compile(testing.allocator, "LAWS", option_laws, "PROOF", option_proof);
    defer bundle.deinit();
    try expectCompiled(&bundle);
    const verified = try saul.verify(&bundle, testing.io);
    try expectCompiled(&bundle);
    try testing.expect(verified);
    var replay = try Replay.start(&bundle.module, testing.allocator, "FiniteTopicRouter");
    defer replay.deinit();
    try replay.begin(.init, map_init_args);
    try expectReplayKind(&replay, .init, "{\"status\":\"accepted\",\"state\":" ++ map_init_state ++ "}", "matched");
    try replay.begin(.action, map_route);
    try expectReplayKind(&replay, .action, "{\"status\":\"accepted\",\"state\":" ++ map_route_state ++ "}", "matched");
    const again = try std.mem.replaceOwned(u8, testing.allocator, map_route, "first", "second");
    defer testing.allocator.free(again);
    try replay.begin(.action, again);
    try expectReplayKind(&replay, .action, "{\"status\":\"accepted\",\"state\":" ++ map_route_state ++ "}", "matched");
}

test "empty option comparisons retain type and ambiguity diagnostics" {
    for ([_][]const u8{ "Option.none == Option.none", "table.lookup(key) == Option.some(true)", "Option.some(true) == table.lookup(key)" }) |condition| {
        const invalid_laws = try std.fmt.allocPrint(testing.allocator, "{s}\nlaw :invalid_option do |table: Map(Topic, Option(Account)), key: Topic|\n  {s}\nend\n", .{ map_laws, condition });
        defer testing.allocator.free(invalid_laws);
        var bundle = try Bundle.compile(testing.allocator, "LAWS", invalid_laws, "PROOF", map_proof);
        defer bundle.deinit();
        try testing.expect(!try saul.kernel.typecheck.check(&bundle.module, &bundle.diagnostics));
        for (bundle.diagnostics.slice()) |entry| {
            if (entry.kind == .type_error and entry.span != null) break;
        } else return error.MissingScopedTypeError;
    }
}

test "numeric shrinking traverses public action inputs with an implicit world" {
    var bundle = try Bundle.compile(testing.allocator, "ProviderQuotaRouter.laws.saul", @embedFile("fixtures/ProviderQuotaRouter.laws.saul"), "ProviderQuotaRouter.proof.saul", @embedFile("fixtures/ProviderQuotaRouter.proof.saul"));
    defer bundle.deinit();
    const trace =
        \\{"init_args":[],"steps":[{"environment":true,"action":{"name":"advance_day","args":[]}},{"action":{"name":"route","args":[{"$variant":"t1","$args":[]}]}},{"action":{"name":"validate_capacity","args":[8]}}]}
    ;
    var shrinker = try ShrinkSession.start(&bundle.module, testing.allocator, "ProviderQuotaRouter", trace);
    defer shrinker.deinit();
    var saw_numeric = false;
    while (try shrinker.next()) |proposal| {
        if (std.mem.indexOf(u8, proposal, "\"args\":[0]") != null) saw_numeric = true;
        try shrinker.report(false);
    }
    try testing.expect(saw_numeric);
}
