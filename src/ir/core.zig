const std = @import("std");
const Interner = @import("interner.zig").Interner;
const Span = @import("span.zig").Span;

pub const SymId = @import("interner.zig").SymId;
pub const TypeId = enum(u32) { _ };
pub const ExprId = enum(u32) { _ };
pub const PropId = enum(u32) { _ };
pub const ProofId = enum(u32) { _ };
pub const FnId = enum(u32) { _ };
pub const MachineId = enum(u32) { _ };

pub const Role = enum { prelude, laws, proof };
pub const TypeKind = enum { builtin, sum, record, parameter, application };
pub const BuiltinType = enum { bool, nat, int, symbol };
pub const Bounds = struct {
    lower: i128,
    upper: i128,

    pub fn contains(self: Bounds, value: i128) bool {
        return value >= self.lower and value <= self.upper;
    }
};

pub const TypeNode = struct { name: SymId, kind: TypeKind, builtin: ?BuiltinType = null, bounds: ?Bounds = null, decl: ?u32 = null, type_args: []const TypeId = &.{}, param_index: ?u16 = null };
pub const TypeParam = struct { name: SymId };
pub const Field = struct { name: SymId, ty: TypeId };
pub const Constructor = struct { name: SymId, fields: []const Field, span: ?Span = null };
pub const TypeDecl = struct {
    name: SymId,
    kind: TypeKind,
    params: []const TypeParam = &.{},
    fields: []const Field = &.{},
    constructors: []const Constructor = &.{},
    role: Role = .laws,
    span: ?Span = null,
};

pub const Param = struct { name: SymId, ty: TypeId };
pub const FnSig = struct { name: SymId, params: []const Param, result: TypeId, type_params: []const TypeParam = &.{}, role: Role, span: ?Span = null };
pub const FnDef = struct { sig: FnId, body: ?ExprId, role: Role, span: ?Span = null };
pub const Obligation = struct { binders: []const Param, proposition: PropId };
pub const Invariant = struct {
    init: Obligation,
    step: Obligation,
    preservation_hypothesis: PropId,
};
pub const LawDecl = struct {
    name: SymId,
    binders: []const Param,
    proposition: PropId,
    machine: ?SymId = null,
    invariant: ?Invariant = null,
    role: Role,
    span: ?Span = null,
};
pub const ProofDecl = struct {
    name: SymId,
    binders: []const Param = &.{},
    body: ?ProofId = null,
    init_body: ?ProofId = null,
    step_body: ?ProofId = null,
    init_binders: []const SymId = &.{},
    step_binders: []const SymId = &.{},
    role: Role,
    span: ?Span = null,
};
pub const map_lookup_prefix = "$map_lookup_";
pub const map_update_prefix = "$map_update_";
pub const MapType = struct { key: TypeId, value: TypeId };

pub fn mapType(module: *const CoreModule, id: TypeId) ?MapType {
    if (@backingInt(id) >= module.types.items.len) return null;
    const node = module.types.items[@backingInt(id)];
    if (node.kind != .application or node.type_args.len != 2 or
        !std.mem.eql(u8, module.interner.get(node.name), "Map")) return null;
    return .{ .key = node.type_args[0], .value = node.type_args[1] };
}

pub fn mapKeys(module: *const CoreModule, key: TypeId) ?[]const Constructor {
    if (@backingInt(key) >= module.types.items.len) return null;
    const node = module.types.items[@backingInt(key)];
    if (node.kind != .sum) return null;
    const id = node.decl orelse return null;
    if (id >= module.type_decls.items.len) return null;
    const declaration = module.type_decls.items[id];
    if (declaration.params.len != 0 or declaration.constructors.len == 0) return null;
    for (declaration.constructors) |ctor| if (ctor.fields.len != 0) return null;
    return declaration.constructors;
}

pub fn mapKeyName(module: *const CoreModule, qualified: SymId) ?SymId {
    const name = module.interner.get(qualified);
    const dot = std.mem.lastIndexOfScalar(u8, name, '.') orelse return null;
    return module.interner.find(name[dot + 1 ..]);
}

pub const step_reject_successor_fn = "$reject_with_successor";
pub const step_result_successor_fn = "$step_result_successor";

// A rejected transition can retain a successor without adding a public sum
// constructor or changing the single reason argument seen by existing patterns.
pub fn constructorPatternArity(name: []const u8, arguments: usize) usize {
    return if (arguments == 2 and std.mem.eql(u8, name, "StepResult.rejected")) 1 else arguments;
}

pub fn stepResultSuccessorIndex(name: []const u8, arguments: usize) ?usize {
    if (arguments == 1 and std.mem.eql(u8, name, "StepResult.accepted")) return 0;
    if (arguments == 2 and std.mem.eql(u8, name, "StepResult.rejected")) return 1;
    return null;
}

pub const MachineMetadata = struct {
    name: SymId,
    state_type: TypeId,
    action_type: TypeId,
    init_fn: FnId,
    step_fn: FnId,
    /// Set on the internal machine that owns a service machine's world.
    world_owner: ?SymId = null,
    has_choice: bool = false,
};

/// Effect functions accept the current world followed by their declared
/// arguments and return a record with successor world and result.
pub const Effect = struct { owner: SymId, name: SymId, function: FnId };

pub const Monitor = struct {
    step: FnId,
    action: SymId,
    required: []const SymId,
    span: Span,
};

pub const EffectMode = enum { required, optional, forbidden, ordered };

pub const Expr = union(enum) {
    variable: SymId,
    nat: u64,
    int: i64,
    boolean: bool,
    symbol: SymId,
    constructor: struct { name: SymId, args: []const ExprId },
    record_init: struct { ty: TypeId, fields: []const FieldValue },
    record_with: struct { base: ExprId, fields: []const FieldValue },
    field_get: struct { base: ExprId, field: SymId },
    call: struct { function: FnId, args: []const ExprId },
    let_bind: struct { name: SymId, value: ExprId, body: ExprId },
    if_expr: struct { condition: PropId, then_expr: ExprId, else_expr: ExprId, is_guard: bool = false },
    match_expr: struct { value: ExprId, arms: []const MatchArm },
    choose: []const ExprId,
    expect_effect: struct { effect: Effect, args: []const ExprId, mode: EffectMode, next: ExprId },
};
pub const FieldValue = struct { name: SymId, value: ExprId };
pub const Pattern = union(enum) { wildcard, bind: SymId, constructor: struct { name: SymId, fields: []const Pattern } };
pub const MatchArm = struct { pattern: Pattern, value: ExprId, span: ?Span = null };

pub const Prop = union(enum) {
    eq: struct { lhs: ExprId, rhs: ExprId },
    neq: struct { lhs: ExprId, rhs: ExprId },
    and_prop: struct { lhs: PropId, rhs: PropId },
    or_prop: struct { lhs: PropId, rhs: PropId },
    implies_prop: struct { lhs: PropId, rhs: PropId },
    not_prop: PropId,
    forall_prop: struct { binders: []const Param, body: PropId },
    term_bool: ExprId,
};

pub const Proof = union(enum) {
    qed,
    refl,
    sequence: []const ProofId,
    rewrite: struct { law: SymId, args: []const ExprId = &.{}, reverse: bool = false },
    cases: struct { value: ExprId, branches: []const ProofBranch },
    induct: struct { value: ExprId, branches: []const ProofBranch },
    have: struct { name: SymId, proposition: PropId, proof: ProofId, next: ProofId },
    split_if: struct { branches: []const ProofId },
};
pub const ProofBranch = struct { constructor: SymId, binders: []const SymId = &.{}, proof: ProofId };

/// All node and string storage is backed by one arena. Nodes refer to other
/// nodes by compact IDs, never pointers.
pub const CoreModule = struct {
    arena: *std.heap.ArenaAllocator,
    backing_allocator: std.mem.Allocator,
    interner: Interner,
    types: std.ArrayList(TypeNode) = .empty,
    type_decls: std.ArrayList(TypeDecl) = .empty,
    type_spans: std.ArrayList(?Span) = .empty,
    signatures: std.ArrayList(FnSig) = .empty,
    definitions: std.ArrayList(FnDef) = .empty,
    expressions: std.ArrayList(Expr) = .empty,
    expression_spans: std.ArrayList(?Span) = .empty,
    propositions: std.ArrayList(Prop) = .empty,
    proposition_spans: std.ArrayList(?Span) = .empty,
    proofs: std.ArrayList(Proof) = .empty,
    proof_spans: std.ArrayList(?Span) = .empty,
    laws: std.ArrayList(LawDecl) = .empty,
    proof_decls: std.ArrayList(ProofDecl) = .empty,
    machines: std.ArrayList(MachineMetadata) = .empty,
    effects: std.ArrayList(Effect) = .empty,
    monitors: std.ArrayList(Monitor) = .empty,

    pub fn init(backing_allocator: std.mem.Allocator) std.mem.Allocator.Error!CoreModule {
        const arena = try backing_allocator.create(std.heap.ArenaAllocator);
        arena.* = std.heap.ArenaAllocator.init(backing_allocator);
        errdefer {
            arena.deinit();
            backing_allocator.destroy(arena);
        }
        var module = CoreModule{ .arena = arena, .backing_allocator = backing_allocator, .interner = Interner.init(arena.allocator()) };
        try module.addBuiltins();
        try @import("prelude.zig").bootstrap(&module);
        return module;
    }

    pub fn deinit(self: *CoreModule) void {
        self.arena.deinit();
        self.backing_allocator.destroy(self.arena);
    }
    pub fn allocator(self: *CoreModule) std.mem.Allocator { return self.arena.allocator(); }

    pub fn intern(self: *CoreModule, text: []const u8) std.mem.Allocator.Error!SymId { return self.interner.intern(text); }

    pub fn addType(self: *CoreModule, node: TypeNode) std.mem.Allocator.Error!TypeId {
        return self.addTypeWithSpan(node, null);
    }
    pub fn addTypeWithSpan(self: *CoreModule, node: TypeNode, span: ?Span) std.mem.Allocator.Error!TypeId {
        const id: TypeId = @enumFromInt(self.types.items.len);
        try self.types.append(self.allocator(), node);
        try self.type_spans.append(self.allocator(), span);
        return id;
    }
    pub fn addTypeDecl(self: *CoreModule, decl: TypeDecl) std.mem.Allocator.Error!u32 {
        const id: u32 = @intCast(self.type_decls.items.len);
        try self.type_decls.append(self.allocator(), decl);
        return id;
    }
    pub fn addSignature(self: *CoreModule, sig: FnSig) std.mem.Allocator.Error!FnId {
        const id: FnId = @enumFromInt(self.signatures.items.len);
        try self.signatures.append(self.allocator(), sig);
        return id;
    }
    pub fn addDefinition(self: *CoreModule, definition: FnDef) std.mem.Allocator.Error!void { try self.definitions.append(self.allocator(), definition); }
    pub fn addExpression(self: *CoreModule, expression: Expr) std.mem.Allocator.Error!ExprId {
        return self.addExpressionWithSpan(expression, null);
    }
    pub fn addExpressionWithSpan(self: *CoreModule, expression: Expr, span: ?Span) std.mem.Allocator.Error!ExprId {
        const id: ExprId = @enumFromInt(self.expressions.items.len);
        try self.expressions.append(self.allocator(), expression);
        try self.expression_spans.append(self.allocator(), span);
        return id;
    }
    pub fn addProposition(self: *CoreModule, proposition: Prop) std.mem.Allocator.Error!PropId {
        return self.addPropositionWithSpan(proposition, null);
    }
    pub fn addPropositionWithSpan(self: *CoreModule, proposition: Prop, span: ?Span) std.mem.Allocator.Error!PropId {
        const id: PropId = @enumFromInt(self.propositions.items.len);
        try self.propositions.append(self.allocator(), proposition);
        try self.proposition_spans.append(self.allocator(), span);
        return id;
    }
    pub fn addProof(self: *CoreModule, proof: Proof) std.mem.Allocator.Error!ProofId {
        return self.addProofWithSpan(proof, null);
    }
    pub fn addProofWithSpan(self: *CoreModule, proof: Proof, span: ?Span) std.mem.Allocator.Error!ProofId {
        const id: ProofId = @enumFromInt(self.proofs.items.len);
        try self.proofs.append(self.allocator(), proof);
        try self.proof_spans.append(self.allocator(), span);
        return id;
    }
    pub fn addLaw(self: *CoreModule, law: LawDecl) std.mem.Allocator.Error!void { try self.laws.append(self.allocator(), law); }
    pub fn addProofDecl(self: *CoreModule, proof_decl: ProofDecl) std.mem.Allocator.Error!void { try self.proof_decls.append(self.allocator(), proof_decl); }

    fn addBuiltins(self: *CoreModule) std.mem.Allocator.Error!void {
        inline for (.{ .{ "Bool", BuiltinType.bool }, .{ "Nat", BuiltinType.nat }, .{ "Int", BuiltinType.int }, .{ "Symbol", BuiltinType.symbol } }) |entry| {
            const name = try self.intern(entry[0]);
            const constructors: []const Constructor = if (entry[1] == .nat)
                try self.allocator().dupe(Constructor, &.{
                    .{ .name = try self.intern("Nat.zero"), .fields = &.{} },
                    .{ .name = try self.intern("Nat.succ"), .fields = try self.allocator().dupe(Field, &.{.{ .name = try self.intern("pred"), .ty = @enumFromInt(1) }}) },
                })
            else if (entry[1] == .bool)
                try self.allocator().dupe(Constructor, &.{
                    .{ .name = try self.intern("true"), .fields = &.{} },
                    .{ .name = try self.intern("false"), .fields = &.{} },
                })
            else &.{};
            const decl_id = try self.addTypeDecl(.{ .name = name, .kind = if (constructors.len == 0) .builtin else .sum, .constructors = constructors, .role = .prelude });
            _ = try self.addType(.{ .name = name, .kind = .builtin, .builtin = entry[1], .decl = decl_id });
        }
    }
};
