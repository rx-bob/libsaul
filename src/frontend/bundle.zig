const std = @import("std");
const span_mod = @import("../ir/span.zig");
const core = @import("../ir/core.zig");
const diagnostics_mod = @import("../ir/diagnostics.zig");
const parser_mod = @import("parser.zig");
const desugar_mod = @import("desugar.zig");

pub const Source = struct {
    name: []const u8,
    text: []const u8,
    lines: span_mod.LineMap,
};

pub const SourceInput = struct { name: []const u8, text: []const u8, role: core.Role };
const LoadedInput = struct { name: []const u8, text: []const u8, role: core.Role };

/// A compiled source bundle owns its core module, diagnostics, and source maps.
/// Source bytes are copied into an arena so rendered spans remain valid after
/// callers release their input buffers.
pub const Bundle = struct {
    backing_allocator: std.mem.Allocator,
    arena: std.heap.ArenaAllocator,
    module: core.CoreModule,
    diagnostics: diagnostics_mod.DiagnosticBag,
    sources: []const Source = &.{},
    two_role: bool = false,

    pub fn compile(
        allocator: std.mem.Allocator,
        laws_name: []const u8,
        laws_src: []const u8,
        proof_name: ?[]const u8,
        proof_src: ?[]const u8,
    ) anyerror!Bundle {
        if (proof_src) |text| {
            const inputs = [_]SourceInput{
                .{ .name = laws_name, .text = laws_src, .role = .laws },
                .{ .name = proof_name orelse "PROOF.saul", .text = text, .role = .proof },
            };
            return compileSources(allocator, &inputs, true);
        }
        const inputs = [_]SourceInput{.{ .name = laws_name, .text = laws_src, .role = .laws }};
        return compileSources(allocator, &inputs, false);
    }

    pub fn compileSources(allocator: std.mem.Allocator, inputs: []const SourceInput, two_role: bool) anyerror!Bundle {
        var bundle = try init(allocator);
        errdefer bundle.deinit();
        const sources = try bundle.arena.allocator().alloc(Source, inputs.len);
        for (inputs, sources, 0..) |input, *source, index| source.* = try bundle.addSource(input.name, input.text, @intCast(index));
        bundle.sources = sources;
        bundle.two_role = two_role;
        for (inputs, sources) |input, source| {
            var source_parser = parser_mod.Parser.init(bundle.arena.allocator(), source.lines.source, source.text);
            var source_ast = try source_parser.parse();
            try source_parser.appendDiagnostics(&bundle.diagnostics);
            for (source_ast.childIds(source_ast.root)) |id| {
                const node = source_ast.get(id);
                if (node.kind != .require_decl or node.op.len == 0) continue;
                if (two_role and input.role == .proof and std.mem.eql(u8, node.op, "LAWS")) continue;
                for (inputs) |available| {
                    if (two_role and input.role == .laws and available.role == .proof) continue;
                    if (isRequiredSource(node.op, available.name)) break;
                } else {
                    const message = try std.fmt.allocPrint(bundle.module.allocator(), "required Saul source '{s}' is unavailable", .{node.op});
                    try bundle.diagnostics.append(.{ .kind = .syntax, .span = node.span, .message = message });
                }
            }
            var source_lowerer = desugar_mod.Desugarer.init(&bundle.module, &bundle.diagnostics, &source_ast, input.role);
            source_lowerer.standalone = !two_role;
            try source_lowerer.lower();
        }
        return bundle;
    }

    pub fn compileSingle(allocator: std.mem.Allocator, name: []const u8, source: []const u8) anyerror!Bundle {
        return compile(allocator, name, source, null, null);
    }

    /// CLI/file entry point. The `io` value is supplied by Zig 0.17.1's process
    /// initialization. `require "LAWS"` resolves in memory for two-role input.
    pub fn compileFiles(
        allocator: std.mem.Allocator,
        io: std.Io,
        laws_path: []const u8,
        proof_path: ?[]const u8,
    ) anyerror!Bundle {
        var load_arena = std.heap.ArenaAllocator.init(allocator);
        defer load_arena.deinit();
        const load_allocator = load_arena.allocator();
        var seen: std.StringHashMap(void) = .init(load_allocator);
        var loaded: std.ArrayListUnmanaged(LoadedInput) = .empty;
        try loadFileRec(load_allocator, io, laws_path, .laws, laws_path, proof_path, &seen, &loaded);
        if (proof_path) |path| try loadFileRec(load_allocator, io, path, .proof, laws_path, proof_path, &seen, &loaded);
        const inputs = try load_allocator.alloc(SourceInput, loaded.items.len);
        for (loaded.items, inputs) |item, *input| input.* = .{ .name = item.name, .text = item.text, .role = item.role };
        return compileSources(allocator, inputs, proof_path != null);
    }

    pub fn deinit(self: *Bundle) void {
        self.module.deinit();
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn sourceSlice(self: *const Bundle) []const Source {
        return self.sources;
    }

    fn init(allocator: std.mem.Allocator) anyerror!Bundle {
        var arena = std.heap.ArenaAllocator.init(allocator);
        errdefer arena.deinit();
        var module = try core.CoreModule.init(allocator);
        errdefer module.deinit();
        return .{
            .backing_allocator = allocator,
            .arena = arena,
            .module = module,
            .diagnostics = diagnostics_mod.DiagnosticBag.init(module.allocator()),
        };
    }

    fn addSource(self: *Bundle, name: []const u8, text: []const u8, id: u32) anyerror!Source {
        const allocator = self.arena.allocator();
        const source_id: span_mod.SourceId = @fromBackingInt(@intCast(id));
        const owned_name = try allocator.dupe(u8, name);
        const owned_text = try allocator.dupe(u8, text);
        return .{ .name = owned_name, .text = owned_text, .lines = try span_mod.LineMap.init(allocator, source_id, owned_text) };
    }
};

fn loadFileRec(
    allocator: std.mem.Allocator,
    io: std.Io,
    path: []const u8,
    role: core.Role,
    laws_path: []const u8,
    proof_path: ?[]const u8,
    seen: *std.StringHashMap(void),
    loaded: *std.ArrayListUnmanaged(LoadedInput),
) anyerror!void {
    const canonical = if (std.fs.path.isAbsolute(path))
        try std.Io.Dir.realPathFileAbsoluteAlloc(io, path, allocator)
    else
        try std.Io.Dir.cwd().realPathFileAlloc(io, path, allocator);
    if (seen.contains(canonical)) return;
    try seen.put(canonical, {});
    const text = try std.Io.Dir.cwd().readFileAlloc(io, path, allocator, .limited(16 * 1024 * 1024));
    var parse_arena = std.heap.ArenaAllocator.init(allocator);
    defer parse_arena.deinit();
    const parse_allocator = parse_arena.allocator();
    var parser = parser_mod.Parser.init(parse_allocator, @fromBackingInt(@intCast(0)), text);
    var ast = try parser.parse();
    for (ast.childIds(ast.root)) |node_id| {
        const node = ast.get(node_id);
        if (node.kind != .require_decl or node.op.len == 0) continue;
        if (role == .proof and (std.mem.eql(u8, node.op, "LAWS") or isRequiredSource(node.op, laws_path))) continue;
        if (role == .proof and proof_path != null and isRequiredSource(node.op, proof_path.?)) continue;
        const required_path = try resolveRequirePath(allocator, path, node.op);
        try loadFileRec(allocator, io, required_path, role, laws_path, proof_path, seen, loaded);
    }
    try loaded.append(allocator, .{ .name = try allocator.dupe(u8, path), .text = text, .role = role });
}

fn isRequiredSource(request: []const u8, provided: []const u8) bool {
    if (std.mem.eql(u8, request, provided)) return true;
    const requested_name = std.fs.path.basename(request);
    const provided_name = std.fs.path.basename(provided);
    return std.mem.eql(u8, withoutExtension(requested_name), withoutExtension(provided_name));
}

fn resolveRequirePath(allocator: std.mem.Allocator, from_path: []const u8, requested: []const u8) anyerror![]const u8 {
    const filename = if (std.fs.path.extension(requested).len == 0)
        try std.fmt.allocPrint(allocator, "{s}.saul", .{requested})
    else
        requested;
    if (std.fs.path.isAbsolute(filename)) return allocator.dupe(u8, filename);
    return std.fs.path.join(allocator, &.{ std.fs.path.dirname(from_path) orelse ".", filename });
}

fn withoutExtension(path: []const u8) []const u8 {
    return if (std.mem.endsWith(u8, path, ".saul")) path[0 .. path.len - ".saul".len] else path;
}
