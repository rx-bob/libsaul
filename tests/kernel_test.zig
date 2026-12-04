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
