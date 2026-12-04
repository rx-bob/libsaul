const std = @import("std");
const saul = @import("libsaul");
const testing = std.testing;
const Bundle = saul.frontend.bundle.Bundle;

test "Nat constructor matching and recursion use unboxed values" {
    const source =
        \\def countdown(n: Nat) : Nat
        \\  case n
        \\  when Nat.zero then 0
        \\  when Nat.succ(pred) then countdown(pred)
        \\  end
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "countdown.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);

    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var evaluator = saul.kernel.eval.Evaluator.init(&bundle.module, arena.allocator());
    for (bundle.module.signatures.items, 0..) |signature, index| {
        if (std.mem.eql(u8, bundle.module.interner.get(signature.name), "countdown")) {
            const result = try evaluator.call(@fromBackingInt(@intCast(index)), &.{.{ .nat = 50 }});
            try testing.expectEqual(@as(u64, 0), result.nat);
            return;
        }
    }
    return error.NoCountdownFunction;
}

test "structural induction proves a recursive Nat theorem" {
    const laws =
        \\def my_add(x: Nat, y: Nat) : Nat
        \\  case x
        \\  when Nat.zero then y
        \\  when Nat.succ(pred) then Nat.succ(my_add(pred, y))
        \\  end
        \\end
        \\law :my_add_zero do |x: Nat|
        \\  my_add(x, 0) == x
        \\end
        \\
    ;
    const proof =
        \\require "LAWS"
        \\proof :my_add_zero do |x|
        \\  induct x do
        \\  when Nat.zero
        \\    qed
        \\  when Nat.succ(pred)
        \\    qed
        \\  end
        \\end
        \\
    ;
    var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
    defer bundle.deinit();
    try verify(&bundle, true);
}

test "false goal fails with a normalized diagnostic and concrete bindings" {
    const source =
        \\law :wrong do |x: Nat|
        \\  x == 0
        \\end
        \\proof :wrong do |x|
        \\  refl
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "wrong.saul", source);
    defer bundle.deinit();
    try verify(&bundle, false);
    for (bundle.diagnostics.slice()) |entry| {
        if (entry.kind != .counterexample) continue;
        try testing.expect(entry.normalized_goal != null);
        try testing.expectEqualStrings("{\"x\":1}", entry.counterexample.?.bindings_json.?);
        return;
    }
    return error.MissingCounterexample;
}

test "empty induction branches cannot discharge a goal" {
    const source =
        \\law :fake do |n: Int|
        \\  n == n + 1
        \\end
        \\proof :fake do |n|
        \\  induct n do
        \\  end
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "empty-induction.saul", source);
    defer bundle.deinit();
    try verify(&bundle, false);
    var found = false;
    for (bundle.diagnostics.slice()) |entry| if (entry.failed_law != null) {
        found = true;
        break;
    };
    try testing.expect(found);
}

fn verify(bundle: *Bundle, expected: bool) !void {
    const ok = try saul.verify(bundle, testing.io);
    if (ok != expected) {
        for (bundle.diagnostics.slice()) |entry| {
            std.debug.print("{s}: {s} ({s})\n", .{ @tagName(entry.kind), entry.message, entry.normalized_goal orelse "" });
        }
    }
    try testing.expectEqual(expected, ok);
}

test "Nat commutativity is reusable as a typed prelude rewrite" {
    const source =
        \\law :commutes do |a: Nat, b: Nat|
        \\  a + b == b + a
        \\end
        \\proof :commutes do |a, b|
        \\  rewrite Nat.add_comm(a, b)
        \\  qed
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "commutes.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);
}

test "induction proves associativity of List append" {
    const source =
        \\def append(x: List(Nat), y: List(Nat)) : List(Nat)
        \\  case x
        \\  when List.nil then y
        \\  when List.cons(head, tail) then List.cons(head, append(tail, y))
        \\  end
        \\end
        \\law :append_assoc do |x: List(Nat), y: List(Nat), z: List(Nat)|
        \\  append(append(x, y), z) == append(x, append(y, z))
        \\end
        \\proof :append_assoc do |x, y, z|
        \\  induct x do
        \\  when List.nil
        \\    qed
        \\  when List.cons(head, tail)
        \\    qed
        \\  end
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "lists.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);
}

test "Int literals keep their context and elsif preserves branch order" {
    const source =
        \\def choose(n: Int) : Int
        \\  if n == 0 then
        \\    -9_223_372_036_854_775_808
        \\  elsif n < 0 then
        \\    -2
        \\  else
        \\    3
        \\  end
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "choose.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);

    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var evaluator = saul.kernel.eval.Evaluator.init(&bundle.module, arena.allocator());
    for (bundle.module.signatures.items, 0..) |signature, index| {
        if (!std.mem.eql(u8, bundle.module.interner.get(signature.name), "choose")) continue;
        const function: saul.ir.core.FnId = @fromBackingInt(@intCast(index));
        const run = [_]struct { input: i64, expected: i64 }{
            .{ .input = 0, .expected = std.math.minInt(i64) },
            .{ .input = -1, .expected = -2 },
            .{ .input = 1, .expected = 3 },
        };
        for (run) |item| {
            const result = try evaluator.call(function, &.{.{ .int = item.input }});
            try testing.expectEqual(item.expected, result.int);
        }
        return;
    }
    return error.NoChooseFunction;
}

test "proved invariant does not imply its predicate for arbitrary records" {
    const source =
        \\machine Gauge
        \\  field value: Nat
        \\  init()
        \\  action keep()
        \\  invariant :positive do |state: Gauge|
        \\    state.value > 0
        \\  end
        \\end
        \\implement Gauge
        \\  def init() : StepResult(Gauge)
        \\    StepResult.accepted(Gauge.new(value: 1))
        \\  end
        \\  on keep() do
        \\    self
        \\  end
        \\end
        \\proof :positive do
        \\  init do
        \\    qed
        \\  end
        \\  step do |state, act, ih|
        \\    case act
        \\    when GaugeAction.keep
        \\      qed
        \\    end
        \\  end
        \\end
        \\law :arbitrary_positive do |state: Gauge|
        \\  state.value > 0
        \\end
        \\proof :arbitrary_positive do |state|
        \\  rewrite positive(state)
        \\  qed
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "gauge.saul", source);
    defer bundle.deinit();
    try verify(&bundle, false);
    try testing.expectEqual(@as(usize, 1), bundle.diagnostics.len());
    const diagnostic = bundle.diagnostics.slice()[0];
    try testing.expectEqual(saul.ir.diagnostics.DiagnosticKind.counterexample, diagnostic.kind);
    try testing.expectEqualStrings("{\"state\":{\"value\":0}}", diagnostic.counterexample.?.bindings_json.?);
    const failed_law = bundle.module.laws.items[diagnostic.failed_law.?];
    try testing.expectEqualStrings("arbitrary_positive", bundle.module.interner.get(failed_law.name));
}

test "projection simplifies a field shared by conditional record branches" {
    const source =
        \\record Entry
        \\  flag: Bool
        \\  amount: Nat
        \\end
        \\def update(entry: Entry, choose: Bool) : Entry
        \\  if choose then entry.with(amount: 1) else entry.with(amount: 2) end
        \\end
        \\law :preserves_flag do |entry: Entry, choose: Bool|
        \\  update(entry, choose).flag == entry.flag
        \\end
        \\proof :preserves_flag do |entry, choose|
        \\  qed
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "projection.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);
}

test "finite transition choice must establish the invariant and law for every alternative" {
    const laws =
        \\machine Gauge
        \\  field value: Nat
        \\  init()
        \\  action pick()
        \\  invariant :positive do |state: Gauge|
        \\    state.value > 0
        \\  end
        \\end
        \\law :picking_accepts do |state: Gauge|
        \\  case state.pick()
        \\  when StepResult.accepted(next) then true
        \\  when StepResult.rejected(reason) then false
        \\  end
        \\end
    ;
    const prefix =
        \\require "LAWS"
        \\implement Gauge
        \\  def init() : StepResult(Gauge)
        \\    StepResult.accepted(Gauge.new(value: 1))
        \\  end
        \\  on pick() do
        \\    if self.value > 0 then
        \\      choose
        \\        self.with(value: 1)
        \\      or
        \\
    ;
    const suffix =
        \\      end
        \\    else
        \\      self.with(value: 1)
        \\    end
        \\  end
        \\end
        \\proof :positive do
        \\  init do
        \\    qed
        \\  end
        \\  step do |state, act, ih|
        \\    case act
        \\    when GaugeAction.pick
        \\      qed
        \\    end
        \\  end
        \\end
        \\proof :picking_accepts do |state|
        \\  qed
        \\end
    ;
    // Distinct transition calls choosing from the same input are independent.
    // Agreement is only guaranteed if a single evaluated result is reused.
    const law_start = std.mem.indexOf(u8, laws, "law :picking_accepts").?;
    const equality_laws = try std.fmt.allocPrint(testing.allocator, "{s}{s}", .{
        laws[0..law_start],
        "law :picking_accepts do |state: Gauge|\n  state.pick() == state.pick()\nend\n",
    });
    defer testing.allocator.free(equality_laws);
    const two_outcomes = prefix ++ "        self.with(value: 2)\n" ++ suffix;
    var equality_bundle = try Bundle.compile(testing.allocator, "LAWS", equality_laws, "PROOF", two_outcomes);
    defer equality_bundle.deinit();
    try verify(&equality_bundle, false);

    for ([_]struct { alternative: []const u8, valid: bool, law: ?[]const u8 }{
        .{ .alternative = "self.with(value: 2)", .valid = true, .law = null },
        .{ .alternative = "self.with(value: 0)", .valid = false, .law = "positive" },
        .{ .alternative = "reject :wrong", .valid = false, .law = "picking_accepts" },
        .{ .alternative = "true", .valid = false, .law = null },
    }) |case| {
        const proof = try std.fmt.allocPrint(testing.allocator, "{s}        {s}\n{s}", .{ prefix, case.alternative, suffix });
        defer testing.allocator.free(proof);
        var bundle = try Bundle.compile(testing.allocator, "LAWS", laws, "PROOF", proof);
        defer bundle.deinit();
        try verify(&bundle, case.valid);
        if (case.valid) continue;

        var found = false;
        for (bundle.diagnostics.slice()) |entry| {
            const span = entry.span orelse continue;
            if (@backingInt(span.source) != 1 or !std.mem.startsWith(u8, proof[span.start..], case.alternative)) continue;
            if (case.law) |name| {
                const law = bundle.module.laws.items[entry.failed_law orelse continue];
                try testing.expectEqualStrings(name, bundle.module.interner.get(law.name));
            } else {
                try testing.expectEqual(.type_error, entry.kind);
            }
            found = true;
        }
        try testing.expect(found);
    }
}

test "discarded non-final expressions still reject misplaced choices" {
    const source =
        \\def invalid_choice() : Nat
        \\  if true then
        \\    choose
        \\      1
        \\    or
        \\      2
        \\    end
        \\  else
        \\    0
        \\  end
        \\  1
        \\end
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "invalid-choice.saul", source);
    defer bundle.deinit();
    try verify(&bundle, false);
    const diagnostic = bundle.diagnostics.slice()[0];
    try testing.expectEqual(.type_error, diagnostic.kind);
    try testing.expect(std.mem.startsWith(u8, source[diagnostic.span.?.start..], "choose"));
}

test "unreachable statements still reject misplaced choices" {
    const source =
        \\record Box
        \\  field value: Nat
        \\end
        \\def invalid() : StepResult(Box)
        \\  reject :busy
        \\  choose
        \\    StepResult.accepted(Box.new(value: 1))
        \\  or
        \\    StepResult.accepted(Box.new(value: 2))
        \\  end
        \\end
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "unreachable-choice.saul", source);
    defer bundle.deinit();
    try verify(&bundle, false);
    const diagnostic = bundle.diagnostics.slice()[0];
    try testing.expectEqual(.type_error, diagnostic.kind);
    try testing.expect(std.mem.startsWith(u8, source[diagnostic.span.?.start..], "choose"));
}

test "choose remains an ordinary identifier inside expressions" {
    const source =
        \\def pass_through(choose: Nat) : Nat
        \\  selected = choose
        \\  selected
        \\end
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "choose-identifier.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);
}

test "rejected cleanup preserves invariant and its legacy reason pattern" {
    const source = @embedFile("fixtures/rejected_successor.saul");
    var bundle = try Bundle.compileSingle(testing.allocator, "assignment.saul", source);
    defer bundle.deinit();
    try verify(&bundle, true);

    const broken = try std.mem.replaceOwned(u8, testing.allocator, source, "primary: false, reverse: false", "primary: false, reverse: true");
    defer testing.allocator.free(broken);
    var invalid = try Bundle.compileSingle(testing.allocator, "assignment.saul", broken);
    defer invalid.deinit();
    try verify(&invalid, false);
    const failed = invalid.diagnostics.slice()[0];
    try testing.expectEqualStrings("indexes_agree", invalid.module.interner.get(invalid.module.laws.items[failed.failed_law.?].name));
}

test "rejected proof cases distinguish arbitrary hidden successors" {
    const source = @embedFile("fixtures/rejected_successor.saul") ++
        \\def reason_result(reason: Symbol) : StepResult(Assignment)
        \\  StepResult.rejected(reason)
        \\end
        \\
        \\law :forgets_cleanup do |result: StepResult(Assignment)|
        \\  case result
        \\  when StepResult.accepted(_) then true
        \\  when StepResult.rejected(reason) then result == reason_result(reason)
        \\  end
        \\end
        \\
        \\proof :forgets_cleanup do |result|
        \\  case result
        \\  when StepResult.accepted(state) then qed
        \\  when StepResult.rejected(reason) then qed
        \\  end
        \\end
        \\
    ;
    var bundle = try Bundle.compileSingle(testing.allocator, "assignment.saul", source);
    defer bundle.deinit();
    try verify(&bundle, false);
    const failed = bundle.diagnostics.slice()[0];
    try testing.expectEqual(saul.ir.diagnostics.DiagnosticKind.proof_failure, failed.kind);
    try testing.expectEqualStrings("forgets_cleanup", bundle.module.interner.get(bundle.module.laws.items[failed.failed_law.?].name));
}
