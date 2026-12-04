const std = @import("std");
const saul = @import("libsaul");
const Bundle = saul.frontend.bundle.Bundle;

const laws =
    \\machine Account
    \\  field balance: Nat
    \\  field min_balance: Nat
    \\  field frozen: Bool
    \\  init(initial: Nat, min: Nat)
    \\  action deposit(amount: Nat)
    \\  action withdraw(amount: Nat)
    \\  action freeze()
    \\  def solvent?(self) : Bool
    \\    self.balance >= self.min_balance
    \\  end
    \\  invariant :always_solvent do |acc: Account|
    \\    acc.solvent?
    \\  end
    \\  law :frozen_blocks_withdraw do |acc: Account, amt: Nat|
    \\    implies acc.frozen, acc.withdraw(amt).rejected?
    \\  end
    \\  law :withdraw_conserves_value do |acc: Account, amt: Nat|
    \\    case acc.withdraw(amt)
    \\    when StepResult.accepted(next) then next.balance + amt == acc.balance
    \\    when StepResult.rejected(_) then true
    \\    end
    \\  end
    \\end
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
    \\proof :always_solvent do
    \\  init do |initial, min|
    \\    qed
    \\  end
    \\  step do |acc, act, ih|
    \\    case act
    \\    when AccountAction.deposit(amt)
    \\      rewrite Nat.le_add_right(acc.min_balance, acc.balance, amt)
    \\      qed
    \\    when AccountAction.withdraw(amt)
    \\      rewrite Nat.sub_ge_from_add(acc.balance, acc.min_balance, amt)
    \\      qed
    \\    when AccountAction.freeze
    \\      qed
    \\    end
    \\  end
    \\end
    \\
    \\proof :frozen_blocks_withdraw do |acc, amt|
    \\  qed
    \\end
    \\
    \\proof :withdraw_conserves_value do |acc, amt|
    \\  rewrite Nat.sub_add_cancel(acc.balance, amt)
    \\  qed
    \\end
;

test "design Account laws and proof parse and lower to a machine bundle" {
    var bundle = try Bundle.compile(std.testing.allocator, "LAWS.saul", laws, "PROOF.saul", proof);
    defer bundle.deinit();
    for (bundle.diagnostics.slice()) |entry| std.debug.print("{s}: {s}\n", .{ @tagName(entry.kind), entry.message });
    try std.testing.expectEqual(@as(usize, 0), bundle.diagnostics.len());
    try std.testing.expect(bundle.two_role);
    try std.testing.expectEqual(@as(usize, 1), bundle.module.machines.items.len);
    const action_type = bundle.module.machines.items[0].action_type;
    const action_decl = bundle.module.type_decls.items[bundle.module.types.items[@backingInt(action_type)].decl.?];
    try std.testing.expectEqual(@as(usize, 3), action_decl.constructors.len);
    try std.testing.expectEqual(@as(usize, 2), bundle.sources.len);
}

test "standalone recursive generic ADT lowers constructors and patterns" {
    const source =
        \\type Tree(T)
        \\  nil
        \\  cons(head: T, tail: Tree(T))
        \\end
        \\
        \\def first(xs: Tree(Nat)) : Nat
        \\  case xs
        \\  when Tree.nil then 0
        \\  when Tree.cons(x, rest) then x
        \\  end
        \\end
    ;
    var bundle = try Bundle.compileSingle(std.testing.allocator, "list.saul", source);
    defer bundle.deinit();
    for (bundle.diagnostics.slice()) |entry| std.debug.print("{s}: {s}\n", .{ @tagName(entry.kind), entry.message });
    try std.testing.expectEqual(@as(usize, 0), bundle.diagnostics.len());
    const list_sym = try bundle.module.intern("Tree");
    var list_decl: ?saul.ir.core.TypeDecl = null;
    for (bundle.module.type_decls.items) |decl| if (decl.name == list_sym) {
        list_decl = decl;
        break;
    };
    try std.testing.expect(list_decl != null);
    try std.testing.expectEqualStrings("Tree.nil", bundle.module.interner.get(list_decl.?.constructors[0].name));
    try std.testing.expectEqualStrings("Tree.cons", bundle.module.interner.get(list_decl.?.constructors[1].name));
}

test "file bundles resolve sibling requirements and memory bundles diagnose missing sources" {
    const allocator = std.testing.allocator;
    const io = std.testing.io;
    var files = std.testing.tmpDir(.{});
    defer files.cleanup();
    try files.dir.writeFile(io, .{ .sub_path = "helpers.saul", .data = "def one() : Nat\n 1\nend\n" });
    try files.dir.writeFile(io, .{
        .sub_path = "main.saul",
        .data = "require \"helpers\"\ndef plus_one(n: Nat) : Nat\n n + one()\nend\n",
    });
    var path: [std.fs.max_path_bytes]u8 = undefined;
    const len = try files.dir.realPath(io, &path);
    const file = try std.fs.path.join(allocator, &.{ path[0..len], "main.saul" });
    defer allocator.free(file);
    var disk = try Bundle.compileFiles(allocator, io, file, null);
    defer disk.deinit();
    try std.testing.expectEqual(@as(usize, 0), disk.diagnostics.len());
    try std.testing.expectEqual(@as(usize, 2), disk.sources.len);

    var memory = try Bundle.compileSingle(allocator, "memory.saul", "require \"missing\"\n");
    defer memory.deinit();
    try std.testing.expectEqual(@as(usize, 1), memory.diagnostics.len());
    try std.testing.expect(std.mem.indexOf(u8, memory.diagnostics.slice()[0].message, "missing") != null);
}
