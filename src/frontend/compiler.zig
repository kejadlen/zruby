const std = @import("std");
const prism = @import("prism.zig");
const ir = @import("ir.zig");
const Insn = ir.InstructionListNode;
const function = @import("function.zig");
const BasicBlock = @import("basic_block.zig").BasicBlock;
const heap_ssa = @import("heap_ssa.zig");
const Scope = @import("scope.zig").Scope;
const Var = @import("scope.zig").Var;
const Local = @import("scope.zig").Local;
const Value = @import("../value.zig").Value;
const vm_interp = @import("../backends/vm/interpreter.zig");
const RISeq = @import("../iseq.zig").RISeq;
const lir = @import("../backends/vm/lir.zig");
const runtime = @import("../runtime.zig");
const Runtime = runtime.Runtime;
const Function = function.Function;
const Layout = @import("../object.zig").Layout;
const TypeSet = @import("../object.zig").TypeSet;
const rbs = @import("rbs.zig");
const Atom = @import("../object.zig").Atom;
const type_lattice = @import("type_lattice.zig");

const c = @import("prism_c");

/// Synthetic local holding the `...` block (positional args ride `forward_slots`).
/// `%`-prefixed so it can't collide with a Ruby identifier, like `%cref`/`%ep`.
const primitive = @import("../primitive.zig");
const source = @import("../source.zig");
const encoding = @import("../encoding.zig");
const regexp = @import("../regexp.zig");

const Final = struct {
    ret: ?rbs.Check,
    required: ?u16,
};

pub const Warning = struct {
    path: []const u8,
    line: i32,
    message: []const u8,
};

pub const Compiler = struct {
    parser: *c.pm_parser_t,
    allocator: std.mem.Allocator,
    scope_ids: u32 = 0,
    builtin_table: ?[]const primitive.Builtin = null,
    sealed: bool = false,
    frozen_string_literal: ?bool = null,
    record_passes: bool = false,
    eval_binding: bool = false,
    top_label: []const u8 = "<main>",

    origins: *source.OriginTable,

    origins_owned: bool = true,
    /// Set with `error.SyntaxError`, in `allocator`.
    syntax_error: ?[]const u8 = null,
    /// Set with `error.TypeError`, in `allocator`.
    type_error: ?[]const u8 = null,
    raw_type_error: ?type_lattice.TypeError = null,

    warnings: std.ArrayList(Warning) = .empty,

    /// The file being compiled
    file: source.FileId,

    names: std.AutoHashMapUnmanaged(c.pm_constant_id_t, []const u8) = .empty,
    names_owned: bool = true,
    retired_names: std.ArrayList([]const u8) = .empty,

    /// The atom `self` has inside the lexical class currently being compiled, or
    /// null at the top level / inside a module. A plain builtin `def` with no
    /// explicit `@rbs self:` inherits this, so `self < 0` in `Integer#times` types
    /// its receiver as `.fixnum` and folds. Set only for classes whose name maps to
    /// an atom; saved and restored around each class body.
    enclosing_self_type: ?TypeSet = null,
    method_self_type: ?TypeSet = null,
    /// The full name of the class or module whose body is being compiled, like
    /// `File::Stat`, or null at the top level.
    lexical_path: ?[]const u8 = null,
    /// False inside a block or lambda, where `class_eval`, `instance_eval` and
    /// `Class.new` can put a nested `class` or `def` somewhere other than where it is
    /// written, so `lexical_path` can't say where it lands.
    lexical_known: bool = true,
    /// The class a plain `def` here defines its method on, which is the class its
    /// `self` is an instance of: `lexical_path` in a class body, null in a module, a
    /// singleton class, or a block.
    enclosing_self_class: ?[]const u8 = null,
    /// Whether the innermost class body is one tagged `# @final`.
    enclosing_final: bool = false,
    enclosing_ivar_decls: []const rbs.IvarDecl = &.{},
    method_ivar_decls: []const rbs.IvarDecl = &.{},
    /// From `#: [E]` above the class: names annotations here read as types.
    enclosing_type_params: []const []const u8 = &.{},
    enclosing_type_constraints: []const rbs.TypeParamConstraints = &.{},
    method_type_params: []const []const u8 = &.{},
    finals: std.StringHashMapUnmanaged(Final) = .empty,

    pub fn compileFile(allocator: std.mem.Allocator, rt: *Runtime, io: std.Io, path: []const u8) !Value {
        // Read the file source
        const src = try std.Io.Dir.cwd().readFileAlloc(io, path, allocator, .unlimited);
        defer allocator.free(src);
        const scope = rt.newScope();
        defer scope.release();
        const iseq = scope.holdRef(try Compiler.compileStringNamed(allocator, rt, src, path));
        if (std.Io.Dir.cwd().realPathFileAlloc(io, path, allocator)) |real| {
            defer allocator.free(real);
            const abs_id = try rt.intern(real);
            iseq.get().cast(RISeq).setAbsolutePathTree(abs_id);
        } else |_| {}
        return iseq.get();
    }

    pub fn compileString(allocator: std.mem.Allocator, rt: *Runtime, code: []const u8) !Value {
        return try Compiler.compileStringNamed(allocator, rt, code, "-e");
    }

    pub fn compileStringWithPath(allocator: std.mem.Allocator, rt: *Runtime, path: []const u8, code: []const u8) !Value {
        return try Compiler.compileStringNamed(allocator, rt, code, path);
    }

    pub fn compileStringNamed(allocator: std.mem.Allocator, rt: *Runtime, code: []const u8, path: []const u8) !Value {
        return compileStringWithLabel(allocator, rt, code, path, "<main>");
    }

    pub fn compileStringWithLabel(allocator: std.mem.Allocator, rt: *Runtime, code: []const u8, path: []const u8, top_label: []const u8) !Value {
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const alloc = arena.allocator();

        var message: ?[]const u8 = null;
        var warnings: std.ArrayList(Warning) = .empty;
        const encoded = compileISeqReportingInternal(alloc, code, path, .{
            .sealed = !rt.relaxed,
            .frozen_string_literal = rt.frozen_string_literal,
            .top_label = top_label,
        }, &message, &warnings) catch |err| switch (err) {
            error.SyntaxError => return rt.raiseWith(rt.eSyntaxError, message.?),
            error.TypeError => return rt.raiseWith(rt.eTypeError, message.?),
            else => |e| return e,
        };

        for (warnings.items) |w| {
            try rt.warn(w.path, w.line, w.message);
        }

        return try loadISeq(allocator, rt, encoded);
    }

    pub fn loadISeq(allocator: std.mem.Allocator, rt: *Runtime, encoded: vm_interp.EncodedISeq) !Value {
        const scope = rt.newScope();
        defer scope.release();
        const iseq = scope.holdRef(try vm_interp.loadISeq(allocator, rt, encoded));
        vm_interp.link(rt, iseq.get().cast(RISeq));
        return iseq.get();
    }

    pub fn compileISeq(alloc: std.mem.Allocator, code: []const u8, path: []const u8, opts: Options) !vm_interp.EncodedISeq {
        var message: ?[]const u8 = null;
        return compileISeqReportingInternal(alloc, code, path, opts, &message, null);
    }

    pub fn compileISeqReportingInternal(alloc: std.mem.Allocator, code: []const u8, path: []const u8, opts: Options, message: *?[]const u8, warnings_out: ?*std.ArrayList(Warning)) !vm_interp.EncodedISeq {
        const cfg = try compileCFGReportingInternal(alloc, code, path, opts, message, warnings_out);
        defer cfg.deinit();
        return vm_interp.compileISeq(alloc, cfg, lir.num_regs);
    }

    pub const Options = struct {
        sealed: bool = false,
        frozen_string_literal: ?bool = null,
        /// Keep each function's graph after every pass, for `--cfg iongraph`.
        record_passes: bool = false,
        top_label: []const u8 = "<main>",
    };

    pub fn compileCFG(alloc: std.mem.Allocator, code: []const u8, path: []const u8, opts: Options) !*Function {
        var message: ?[]const u8 = null;
        return compileCFGReporting(alloc, code, path, opts, &message);
    }

    /// `compileCFG`, leaving the text of an `error.SyntaxError` in `message`, in `alloc`.
    pub fn compileCFGReporting(alloc: std.mem.Allocator, code: []const u8, path: []const u8, opts: Options, message: *?[]const u8) !*Function {
        return compileCFGReportingInternal(alloc, code, path, opts, message, null);
    }

    pub fn compileCFGReportingInternal(alloc: std.mem.Allocator, code: []const u8, path: []const u8, opts: Options, message: *?[]const u8, warnings_out: ?*std.ArrayList(Warning)) !*Function {
        const pm_opts = try prism.Options.init();
        defer pm_opts.deinit();
        pm_opts.line(1);
        const pathz = try alloc.dupeSentinel(u8, path, 0);
        defer alloc.free(pathz);
        pm_opts.filepath(pathz);
        pm_opts.frozenStringLiteral(opts.frozen_string_literal orelse true);

        const utf8 = prism.sourceAsUtf8(alloc, code) catch |err| switch (err) {
            error.InvalidSourceEncoding => {
                message.* = try std.fmt.allocPrint(alloc, "{s}: invalid byte sequence for the encoding its magic comment names", .{path});
                return error.SyntaxError;
            },
            else => |e| return e,
        };
        defer if (utf8) |u| alloc.free(u);
        if (utf8 != null) pm_opts.lockUtf8();

        const parser = try prism.Prism.init(alloc, utf8 orelse code, pm_opts);
        defer parser.deinit();

        const root_node = parser.parse();

        if (parser.hasErrors()) {
            message.* = try prism.errorsText(parser.parser, alloc);
            return error.SyntaxError;
        }

        var scope_node = try prism.pmNewScopeNode(root_node);
        const cc = try Compiler.init(alloc, parser, path);
        defer cc.deinit(alloc);
        cc.sealed = opts.sealed;
        cc.frozen_string_literal = opts.frozen_string_literal;
        cc.record_passes = opts.record_passes;
        cc.top_label = opts.top_label;

        const res = cc.compile(&scope_node, null) catch |err| {
            if (err == error.SyntaxError) message.* = cc.syntax_error;
            if (err == error.TypeError) message.* = cc.type_error;
            return err;
        };
        if (warnings_out) |out| {
            try out.appendSlice(alloc, cc.warnings.items);
            cc.warnings.clearRetainingCapacity();
        }
        return res;
    }

    /// A scope a run-time `eval` string sits in, which it reads locals out of.
    pub const EvalScope = struct {
        locals: []const []const u8,
        kind: enum { method, block, lambda, other },
        name: []const u8 = "eval-outer",
        qualify_owner: bool = false,
        block_level: u8 = 0,
    };

    /// A run-time `eval` string, compiled as a block nested in `outer` (outermost
    /// first), whose locals it sees. A SyntaxError is raised, not returned.
    /// `through_binding`: the string's block takes the `Binding` as its argument, and
    /// makes itself the binding's innermost scope if it defines locals.
    pub fn compileEval(allocator: std.mem.Allocator, rt: *Runtime, code: []const u8, path: []const u8, line: i32, outer: []const EvalScope, through_binding: bool) !Value {
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const alloc = arena.allocator();

        // Prism takes the innermost scope as the string's own; an empty one keeps
        // the string's new locals out of the caller's.
        const pm_opts = try prism.Options.init();
        defer pm_opts.deinit();
        try pm_opts.scopes(outer.len + 1);
        pm_opts.scope(outer.len, &.{});
        for (outer, 0..) |sc, i| pm_opts.scope(i, sc.locals);
        pm_opts.frozenStringLiteral(rt.frozen_string_literal orelse true);
        pm_opts.line(line);
        pm_opts.filepath(try alloc.dupeSentinel(u8, path, 0));
        pm_opts.lockUtf8();

        const parser = try prism.Prism.init(alloc, code, pm_opts);
        defer parser.deinit();
        const root_node = parser.parse();

        if (parser.hasErrors())
            return rt.raiseWith(rt.eSyntaxError, try prism.errorsText(parser.parser, alloc));

        const cc = try Compiler.initWithLine(alloc, parser, path, @intCast(@max(1, line)));
        defer cc.deinit(alloc);
        cc.sealed = !rt.relaxed;
        cc.frozen_string_literal = rt.frozen_string_literal;
        cc.eval_binding = through_binding;

        var parent: ?*Scope = null;
        defer while (parent) |p| {
            parent = p.parent;
            p.deinit();
        };
        for (outer) |sc| {
            const locals = try alloc.alloc(Local, sc.locals.len);
            for (sc.locals, locals) |name, *l| l.* = .{ .name = name };
            const s = try Scope.init(alloc, 0, sc.name, parent, locals);
            s.is_method = sc.kind == .method;
            s.is_block = sc.kind == .block or sc.kind == .lambda;
            s.is_lambda = sc.kind == .lambda;
            s.qualify_owner = sc.qualify_owner;
            s.block_level = sc.block_level;
            parent = s;
        }

        // Its own scope is a block, so it needs one to sit in.
        const fallback = if (parent == null) try Scope.init(alloc, 0, "eval-outer", null, &.{}) else null;
        defer if (fallback) |f| f.deinit();

        var scope_node = try prism.pmNewScopeNode(root_node);
        const cfg = cc.compile(&scope_node, parent orelse fallback) catch |err| switch (err) {
            error.SyntaxError => return rt.raiseWith(rt.eSyntaxError, cc.syntax_error.?),
            error.TypeError => return rt.raiseWith(rt.eTypeError, cc.type_error.?),
            else => |e| return e,
        };
        defer cfg.deinit();

        for (cc.warnings.items) |w| {
            try rt.warn(w.path, w.line, w.message);
        }

        const encoded = try vm_interp.compileISeq(alloc, cfg, lir.num_regs);
        return try loadISeq(alloc, rt, encoded);
    }

    /// A compile-time `SyntaxError`, like CRuby's `COMPILE_ERROR`.
    fn syntaxError(cc: *Compiler, node: *const c.pm_node_t, message: []const u8) error{ OutOfMemory, SyntaxError } {
        cc.syntax_error = try std.fmt.allocPrint(cc.allocator, "{s}:{d}: {s}", .{
            cc.origins.sources.file(cc.file).path, prism.lineAt(cc.parser, node.*.location.start), message,
        });
        return error.SyntaxError;
    }

    pub fn init(allocator: std.mem.Allocator, parser: *prism.Prism, path: []const u8) !*Compiler {
        return initWithLine(allocator, parser, path, 1);
    }

    pub fn initWithLine(allocator: std.mem.Allocator, parser: *prism.Prism, path: []const u8, first_line: u32) !*Compiler {
        const cc = try allocator.create(Compiler);
        errdefer allocator.destroy(cc);

        const p: *c.pm_parser_t = @ptrCast(parser.parser);

        const origins = try allocator.create(source.OriginTable);
        errdefer allocator.destroy(origins);
        origins.* = .{};
        errdefer origins.deinit(allocator);

        cc.* = Compiler{
            .parser = p,
            .allocator = allocator,
            .origins = origins,
            .file = undefined,
        };
        cc.file = try origins.sources.addFileWithLine(allocator, path, prism.source(p), first_line);
        return cc;
    }

    pub fn deinit(self: *Compiler, allocator: std.mem.Allocator) void {
        // Only reached when `compile` never ran or failed; a successful compile
        // hands the table to the root function.
        if (self.origins_owned) {
            self.origins.deinit(allocator);
            allocator.destroy(self.origins);
        }
        if (self.names_owned) {
            var it = self.names.valueIterator();
            while (it.next()) |name| allocator.free(name.*);
            for (self.retired_names.items) |name| allocator.free(name);
        }
        self.names.deinit(allocator);
        self.retired_names.deinit(allocator);
        var finals = self.finals.keyIterator();
        while (finals.next()) |key| allocator.free(key.*);
        self.finals.deinit(allocator);
        for (self.warnings.items) |w| {
            allocator.free(w.path);
            allocator.free(w.message);
        }
        self.warnings.deinit(allocator);
        if (self.raw_type_error) |e| allocator.free(e.message);
        allocator.destroy(self);
    }

    fn originOf(cc: *Compiler, node: *const c.pm_node_t) !source.OriginId {
        return try cc.origins.intern(cc.allocator, .{
            .file = cc.file,
            .pos = .{ .span = .{ .start = node.*.location.start, .end = prism.locEnd(node.*.location) } },
            .node_id = node.*.node_id,
        });
    }

    fn originOfLocation(cc: *Compiler, loc: c.pm_location_t) !source.OriginId {
        return try cc.origins.intern(cc.allocator, .{
            .file = cc.file,
            .pos = .{ .span = .{ .start = loc.start, .end = prism.locEnd(loc) } },
        });
    }

    /// `parent` is the scope a run-time `eval` string sits in, or null for a file.
    pub fn compile(cc: *Compiler, node: *prism.pm_scope_node_t, parent: ?*Scope) error{ EmptyInstructionSequence, NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!*function.Function {
        errdefer if (cc.raw_type_error) |terr| {
            if (cc.origins.locate(terr.origin)) |loc| {
                cc.type_error = std.fmt.allocPrint(cc.allocator, "{s}:{d}: {s}", .{ loc.path, loc.pos.line, terr.message }) catch null;
            } else {
                cc.type_error = cc.allocator.dupe(u8, terr.message) catch null;
            }
            cc.allocator.free(terr.message);
            cc.raw_type_error = null;
        };
        const scope = try compileScopeNode(cc, parent, node);
        const root = try scope.cfg(cc.allocator);

        // Hand the origin table over. Children already hold the same pointer
        // (`Scope.cfg` copies it); the root is the one that frees it, after its
        // children are gone.
        root.owns_origins = true;
        cc.origins_owned = false;

        // Same for the pooled names, which outlive the compiler for the same reason.
        const names = try cc.allocator.alloc([]const u8, cc.names.count() + cc.retired_names.items.len);
        var it = cc.names.valueIterator();
        var i: usize = 0;
        while (it.next()) |name| : (i += 1) names[i] = name.*;
        for (cc.retired_names.items) |name| {
            names[i] = name;
            i += 1;
        }
        root.pooled_names = names;
        cc.names_owned = false;
        return root;
    }

    fn compileNode(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!*Insn {
        // std.debug.print("--> compiling type {s} {} op: {any}\n", .{c.pm_node_type(node.*.type), op});
        const saved_origin = scope.current_origin;
        defer scope.current_origin = saved_origin;
        if (scope.origins != null) scope.current_origin = try cc.originOf(node);

        const opnd = switch (node.*.type) {
            c.PM_ALIAS_METHOD_NODE => try cc.compileAliasMethodNode(scope, @ptrCast(@alignCast(node))),
            c.PM_AND_NODE => try cc.compileAndNode(scope, @ptrCast(@alignCast(node))),
            c.PM_ARRAY_NODE => try cc.compileArrayNode(scope, @ptrCast(@alignCast(node))),
            c.PM_BEGIN_NODE => try cc.compileBeginNode(scope, @ptrCast(@alignCast(node))),
            c.PM_RETRY_NODE => try cc.compileRetryNode(scope, @ptrCast(node)),
            c.PM_BREAK_NODE => try cc.afterJump(scope, try cc.compileBreakNode(scope, @ptrCast(@alignCast(node)))),
            c.PM_CALL_AND_WRITE_NODE => try cc.compileCallAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CALL_NODE => try cc.compileCallNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CALL_OPERATOR_WRITE_NODE => try cc.compileCallOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CALL_OR_WRITE_NODE => try cc.compileCallOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CASE_NODE => try cc.compileCaseNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CASE_MATCH_NODE => try cc.compileCaseMatchNode(scope, @ptrCast(@alignCast(node))),
            c.PM_MATCH_PREDICATE_NODE => try cc.compileMatchPredicateNode(scope, @ptrCast(@alignCast(node))),
            c.PM_MATCH_REQUIRED_NODE => try cc.compileMatchRequiredNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CLASS_NODE => try cc.compileClassNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CLASS_VARIABLE_AND_WRITE_NODE => try cc.compileClassVariableAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CLASS_VARIABLE_OPERATOR_WRITE_NODE => try cc.compileClassVariableOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CLASS_VARIABLE_OR_WRITE_NODE => try cc.compileClassVariableOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CLASS_VARIABLE_READ_NODE => try cc.compileClassVariableReadNode(scope, @ptrCast(node)),
            c.PM_CLASS_VARIABLE_WRITE_NODE => try cc.compileClassVariableWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_AND_WRITE_NODE => try cc.compileConstantAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_OPERATOR_WRITE_NODE => try cc.compileConstantOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_OR_WRITE_NODE => try cc.compileConstantOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_PATH_AND_WRITE_NODE => try cc.compileConstantPathAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_PATH_NODE => try cc.compileConstantPathNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_PATH_OPERATOR_WRITE_NODE => try cc.compileConstantPathOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_PATH_OR_WRITE_NODE => try cc.compileConstantPathOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_PATH_WRITE_NODE => try cc.compileConstantPathWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_CONSTANT_READ_NODE => try cc.compileConstantReadNode(scope, @ptrCast(node)),
            c.PM_CONSTANT_WRITE_NODE => try cc.compileConstantWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_SHAREABLE_CONSTANT_NODE => try cc.compileNode(scope, @as(*const c.pm_shareable_constant_node_t, @ptrCast(@alignCast(node))).write),
            c.PM_DEF_NODE => try cc.compileDefNode(scope, @ptrCast(@alignCast(node))),
            c.PM_DEFINED_NODE => try cc.compileDefinedNode(scope, @ptrCast(@alignCast(node))),
            c.PM_ELSE_NODE => try cc.compileElseNode(scope, @ptrCast(@alignCast(node))),
            c.PM_EMBEDDED_STATEMENTS_NODE => try cc.compileEmbeddedStatementsNode(scope, @ptrCast(@alignCast(node))),
            c.PM_EMBEDDED_VARIABLE_NODE => try cc.compileEmbeddedVariableNode(scope, @ptrCast(@alignCast(node))),
            c.PM_FALSE_NODE => try cc.compileFalseNode(scope, @ptrCast(node)),
            c.PM_FLIP_FLOP_NODE => try cc.compileFlipFlopNode(scope, @ptrCast(@alignCast(node))),
            c.PM_FLOAT_NODE => try cc.compileFloatNode(scope, @ptrCast(@alignCast(node))),
            c.PM_FORWARDING_SUPER_NODE => try cc.compileForwardingSuperNode(scope, @ptrCast(@alignCast(node))),
            c.PM_BACK_REFERENCE_READ_NODE => try cc.compileBackReferenceReadNode(scope, @ptrCast(node)),
            c.PM_NUMBERED_REFERENCE_READ_NODE => try cc.compileNumberedReferenceReadNode(scope, @ptrCast(node)),
            c.PM_GLOBAL_VARIABLE_AND_WRITE_NODE => try cc.compileGlobalVariableAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_GLOBAL_VARIABLE_OPERATOR_WRITE_NODE => try cc.compileGlobalVariableOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_GLOBAL_VARIABLE_OR_WRITE_NODE => try cc.compileGlobalVariableOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_GLOBAL_VARIABLE_READ_NODE => try cc.compileGlobalVariableReadNode(scope, @ptrCast(node)),
            c.PM_GLOBAL_VARIABLE_WRITE_NODE => try cc.compileGlobalVariableWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_HASH_NODE => try cc.compileHashNode(scope, @ptrCast(@alignCast(node))),
            c.PM_IF_NODE => try cc.compileIfNode(scope, @ptrCast(@alignCast(node))),
            c.PM_IMAGINARY_NODE => try cc.compileImaginaryNode(scope, @ptrCast(@alignCast(node))),
            c.PM_IMPLICIT_NODE => try cc.compileImplicitNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INDEX_AND_WRITE_NODE => try cc.compileIndexAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INDEX_OPERATOR_WRITE_NODE => try cc.compileIndexOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INDEX_OR_WRITE_NODE => try cc.compileIndexOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INSTANCE_VARIABLE_AND_WRITE_NODE => try cc.compileInstanceVariableAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INSTANCE_VARIABLE_OPERATOR_WRITE_NODE => try cc.compileInstanceVariableOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INSTANCE_VARIABLE_OR_WRITE_NODE => try cc.compileInstanceVariableOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INSTANCE_VARIABLE_READ_NODE => try cc.compileInstanceVariableReadNode(scope, @ptrCast(node)),
            c.PM_INSTANCE_VARIABLE_WRITE_NODE => try cc.compileInstanceVariableWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INTEGER_NODE => try cc.compileIntegerNode(scope, @ptrCast(@alignCast(node))),
            c.PM_KEYWORD_HASH_NODE => try cc.compileKeywordHashNode(scope, @ptrCast(@alignCast(node))),
            c.PM_RATIONAL_NODE => try cc.compileRationalNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INTERPOLATED_REGULAR_EXPRESSION_NODE => try cc.compileInterpolatedRegularExpressionNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INTERPOLATED_STRING_NODE => try cc.compileInterpolatedStringNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INTERPOLATED_X_STRING_NODE => try cc.compileInterpolatedXStringNode(scope, @ptrCast(@alignCast(node))),
            c.PM_INTERPOLATED_SYMBOL_NODE => try cc.compileInterpolatedSymbolNode(scope, @ptrCast(@alignCast(node))),
            c.PM_LAMBDA_NODE => try cc.compileLambdaNode(scope, @ptrCast(@alignCast(node))),
            c.PM_LOCAL_VARIABLE_AND_WRITE_NODE => try cc.compileLocalVariableAndWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_LOCAL_VARIABLE_OPERATOR_WRITE_NODE => try cc.compileLocalVariableOperatorWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_LOCAL_VARIABLE_OR_WRITE_NODE => try cc.compileLocalVariableOrWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_LOCAL_VARIABLE_READ_NODE => try cc.compileLocalVariableReadNode(scope, @ptrCast(@alignCast(node))),
            c.PM_IT_LOCAL_VARIABLE_READ_NODE => try cc.compileItLocalVariableReadNode(scope, node),
            c.PM_LOCAL_VARIABLE_WRITE_NODE => try cc.compileLocalVariableWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_MATCH_WRITE_NODE => try cc.compileMatchWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_MODULE_NODE => try cc.compileModuleNode(scope, @ptrCast(@alignCast(node))),
            c.PM_MULTI_WRITE_NODE => try cc.compileMultiWriteNode(scope, @ptrCast(@alignCast(node))),
            c.PM_NEXT_NODE => try cc.afterJump(scope, try cc.compileNextNode(scope, @ptrCast(@alignCast(node)))),
            c.PM_NIL_NODE => try scope.pushLoadNil(),
            c.PM_OR_NODE => try cc.compileOrNode(scope, @ptrCast(@alignCast(node))),
            c.PM_PARENTHESES_NODE => try cc.compileParenthesesNode(scope, @ptrCast(@alignCast(node))),
            c.PM_RANGE_NODE => try cc.compileRangeNode(scope, @ptrCast(@alignCast(node))),
            c.PM_REDO_NODE => try cc.afterJump(scope, try cc.compileRedoNode(scope, @ptrCast(@alignCast(node)))),
            c.PM_REQUIRED_PARAMETER_NODE => try cc.compileRequiredParameterNode(scope, @ptrCast(node)),
            c.PM_REGULAR_EXPRESSION_NODE => try cc.compileRegularExpressionNode(scope, @ptrCast(@alignCast(node))),
            c.PM_RESCUE_MODIFIER_NODE => try cc.compileRescueModifierNode(scope, @ptrCast(@alignCast(node))),
            c.PM_RETURN_NODE => try cc.afterJump(scope, try cc.compileReturnNode(scope, @ptrCast(@alignCast(node)))),
            c.PM_SCOPE_NODE => return cc.notImplemented(node, null),
            c.PM_SELF_NODE => try scope.readSelf(),
            c.PM_SINGLETON_CLASS_NODE => try cc.compileSingletonClassNode(scope, @ptrCast(@alignCast(node))),
            c.PM_SOURCE_ENCODING_NODE => try scope.pushLoadEncoding(prism.encodingIndexOf(cc.parser)),
            c.PM_SOURCE_FILE_NODE => try cc.compileSourceFileNode(scope, @ptrCast(@alignCast(node))),
            c.PM_SOURCE_LINE_NODE => try cc.compileSourceLineNode(scope, @ptrCast(node)),
            c.PM_STATEMENTS_NODE => try cc.compileStatementsNode(scope, @ptrCast(@alignCast(node))),
            c.PM_STRING_NODE => try cc.compileStringNode(scope, @ptrCast(@alignCast(node))),
            c.PM_SUPER_NODE => try cc.compileSuperNode(scope, @ptrCast(@alignCast(node))),
            c.PM_SYMBOL_NODE => try cc.compileSymbolNode(scope, @ptrCast(@alignCast(node))),
            c.PM_TRUE_NODE => try cc.compileTrueNode(scope, @ptrCast(node)),
            c.PM_UNDEF_NODE => try cc.compileUndefNode(scope, @ptrCast(@alignCast(node))),
            c.PM_UNLESS_NODE => try cc.compileUnlessNode(scope, @ptrCast(@alignCast(node))),
            c.PM_UNTIL_NODE => try cc.compileUntilNode(scope, @ptrCast(@alignCast(node))),
            c.PM_WHILE_NODE => try cc.compileWhileNode(scope, @ptrCast(@alignCast(node))),
            c.PM_FOR_NODE => try cc.compileForNode(scope, @ptrCast(@alignCast(node))),
            c.PM_POST_EXECUTION_NODE => try cc.compilePostExecutionNode(scope, @ptrCast(@alignCast(node))),
            c.PM_X_STRING_NODE => try cc.compileXStringNode(scope, @ptrCast(@alignCast(node))),
            c.PM_YIELD_NODE => try cc.compileYieldNode(scope, @ptrCast(@alignCast(node))),
            else => {
                std.debug.print("unknown type {s}\n", .{c.pm_node_type(node.*.type)});
                return cc.notImplemented(node, null);
            },
        };
        // std.debug.print("<-- compiling type {s}\n", .{c.pm_node_type(node.*.type)});
        return opnd;
    }

    fn compileBeginNode(cc: *Compiler, scope: *Scope, node: *const c.pm_begin_node_t) !*Insn {
        // Takes the rescue clause with it: `ensure` has to cover the clauses too.
        if (node.*.ensure_clause) |ensure| {
            return try cc.compileEnsure(scope, node, ensure);
        }

        if (node.*.rescue_clause) |rescue| {
            return try cc.compileRescue(scope, node.*.statements, rescue, node.*.else_clause);
        }

        // `else` without `rescue` is a syntax error, so the parser has already
        // ruled it out by the time a bare `begin` gets here.
        std.debug.assert(node.*.else_clause == null);

        if (node.*.statements) |stmt| {
            return try cc.compileNode(scope, @ptrCast(stmt));
        } else {
            return try scope.pushLoadNil();
        }
    }

    fn compileRetryNode(cc: *Compiler, scope: *Scope, node: *const c.pm_retry_node_t) !*Insn {
        if (scope.retry_stack.items.len == 0) return cc.notImplemented(@ptrCast(node), null);
        const target = scope.retry_stack.items[scope.retry_stack.items.len - 1];
        try scope.pushSetException(target.saved);
        const sentinel = try scope.pushLoadNil();
        try scope.pushJump(target.body);
        return sentinel;
    }

    const Region = struct {
        outer: ?*BasicBlock,
        body_entry: *BasicBlock,
        pad: *BasicBlock,
        exit: *BasicBlock,
    };

    /// Open a protected region at the current block: the body the pad covers, the
    /// pad itself, and the block both paths leave through.
    fn openRegion(_: *Compiler, scope: *Scope) !Region {
        const outer = scope.handler;
        const body_entry = try scope.newBlock();
        const pad = try scope.newBlock();
        const exit = try scope.newBlock();

        try scope.pushJump(body_entry);
        // `body_entry` is left unsealed: `retry` can add a back-edge to it, so the
        // caller seals it once its predecessors are all known (after the rescue
        // arms). A region with no `retry` just seals it right away.
        // Nothing jumps to the pad. Sealing it now is what tells the phi
        // construction not to wait for predecessors that never arrive.
        pad.landing_pad = true;
        try scope.sealBlock(pad);

        // Variables that are not Ruby locals like `self`, `%cref`, a loop's break
        // variable all reach the pad as ordinary SSA values.
        for (0..scope.varCount()) |i| {
            const v: Var = @fromBackingInt(@intCast(i));
            if (scope.slotOf(v) != null or !scope.hasDef(v) or scope.isRetired(v)) continue;
            try scope.writeVariable(v, pad, try scope.readVariable(v, scope.currentBlock()));
        }

        return .{ .outer = outer, .body_entry = body_entry, .pad = pad, .exit = exit };
    }

    fn reloadLocalsInPad(_: *Compiler, scope: *Scope, pad: *BasicBlock) !void {
        if (scope.locals.len == 0) return;
        const ep = try scope.pushGetEp(0);
        for (scope.local_vars, 0..) |v, i| {
            const r = try scope.pushGetLocal(ep, @intCast(i));
            try scope.bindVariable(v, pad, r);
        }
    }

    /// Put back the `errinfo` that was in flight before the region at `floor`, for a
    /// jump that leaves every region from there up without passing their normal exits.
    fn restoreErrinfo(_: *Compiler, scope: *Scope, floor: usize) !void {
        if (scope.rescue_saved.items.len <= floor) return;
        try scope.pushSetException(scope.rescue_saved.items[floor]);
    }

    const RescueArm = struct {
        block: *BasicBlock,
        clause: *const c.pm_rescue_node_t,
    };

    /// One `recv === arg` test: branch to `arm` when it matches, otherwise fall into
    /// a fresh block for the next test. Shared by `rescue`'s class list and `case`'s
    /// `when` conditions, which are the same dispatch chain and differ only in what
    /// the fallthrough past the last test does.
    fn emitEqqTest(_: *Compiler, scope: *Scope, recv: *Insn, arg: *Insn, arm: *BasicBlock) !void {
        const matched = try scope.pushCall(recv, "===", &.{arg});

        const next = try scope.newBlock();
        try scope.pushCond(try scope.pushTest(matched), arm, next);
        try scope.sealBlock(next);
        scope.setCurrentBlock(next);
    }

    fn compileRescue(
        cc: *Compiler,
        scope: *Scope,
        statements: ?*c.pm_statements_node_t,
        rescue: *const c.pm_rescue_node_t,
        else_clause: ?*c.pm_else_node_t,
    ) !*Insn {
        // Nil fill any variables that haven't been defined yet
        try cc.spillLocals(scope);

        // What a bare `raise` re-raises once this handler is done: nil, unless this
        // `rescue` sits inside an enclosing one. Read at run time rather than tracked
        // at compile time, so it is right however the region was entered — including
        // a block whose caller is midway through a handler.
        const saved = try scope.pushGetException();
        try scope.rescue_saved.append(cc.allocator, saved);
        defer _ = scope.rescue_saved.pop();

        const region = try cc.openRegion(scope);
        const pad = region.pad;
        const exit = region.exit;

        scope.handler = pad;
        region.body_entry.handler = pad;
        scope.setCurrentBlock(region.body_entry);
        const body_val = if (statements) |stmt|
            try cc.compileNode(scope, @ptrCast(stmt))
        else
            try scope.pushLoadNil();

        // What the normal path hands to `exit`: BODY's value, or ELSE's when there
        // is an `else` clause for it to fall into.
        var normal_val = body_val;
        var normal_terminated = scope.currentBlock().isTerminated();

        if (else_clause) |ec| {
            if (!normal_terminated) {
                scope.handler = region.outer;
                const else_entry = try scope.newBlock();
                try scope.pushJump(else_entry);
                try scope.sealBlock(else_entry);
                scope.setCurrentBlock(else_entry);

                normal_val = if (ec.*.statements) |stmt|
                    try cc.compileNode(scope, @ptrCast(stmt))
                else
                    try scope.pushLoadNil();
                normal_terminated = scope.currentBlock().isTerminated();
            }
        }

        // Where the normal path ended up. Kept because it is the block to carry on in
        // when nothing at all reaches `exit`.
        const normal_block = scope.currentBlock();
        if (!normal_terminated) try scope.pushJump(exit);
        scope.handler = region.outer;

        scope.setCurrentBlock(pad);
        const exc = try scope.pushGetException();
        try cc.reloadLocalsInPad(scope, pad);

        // A leave or a fatal error in flight goes past every clause, `rescue Object`
        // included, on its way to the `ensure`s and frames beyond.
        {
            const index = comptime primitive.indexOf(&primitive.table, "rb_exc_rescuable_p").?;
            const rescuable = try scope.pushInvokeBuiltin(index, "rb_exc_rescuable_p", &.{exc});
            const clauses = try scope.newBlock();
            const past = try scope.newBlock();
            try scope.pushCond(try scope.pushTest(rescuable), clauses, past);
            try scope.sealBlock(clauses);
            try scope.sealBlock(past);
            scope.setCurrentBlock(past);
            _ = try scope.pushLeave(try scope.pushSelfCall("raise", &.{exc}, null, .{}));
            scope.setCurrentBlock(clauses);
        }

        // The dispatch chain, then the bodies. Two passes because an arm's
        // predecessors are not all known until the last clause has been tested.
        var arms: std.ArrayList(RescueArm) = .empty;
        defer arms.deinit(cc.allocator);

        var clause: ?*const c.pm_rescue_node_t = rescue;
        while (clause) |rc| : (clause = @ptrCast(rc.*.subsequent)) {
            const arm = try scope.newBlock();
            try arms.append(cc.allocator, .{ .block = arm, .clause = rc });

            if (rc.*.exceptions.size == 0) {
                // A bare `rescue` is `rescue StandardError`, so a raise of
                // something outside that hierarchy passes through it.
                const cref = try scope.readVariable(.cref, scope.currentBlock());
                const klass = try scope.pushGetConstant(cref, "StandardError");
                try cc.emitEqqTest(scope, klass, exc, arm);
            } else {
                const check = comptime primitive.indexOf(&primitive.table, "rb_rescue_class").?;
                for (rc.*.exceptions.nodes[0..rc.*.exceptions.size]) |exc_node| {
                    if (c.PM_NODE_TYPE(exc_node) == c.PM_SPLAT_NODE) {
                        const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(exc_node));
                        const list = try cc.compileNode(scope, splat.*.expression orelse return cc.notImplemented(exc_node, null));
                        const fcore = try scope.pushLoadFrozenCore();
                        const matched = try scope.pushCall(fcore, "rescue_splat_eqq", &.{ list, exc });
                        const next = try scope.newBlock();
                        try scope.pushCond(try scope.pushTest(matched), arm, next);
                        try scope.sealBlock(next);
                        scope.setCurrentBlock(next);
                        continue;
                    }
                    const klass = try scope.pushInvokeBuiltin(check, "rb_rescue_class", &.{try cc.compileNode(scope, exc_node)});
                    try cc.emitEqqTest(scope, klass, exc, arm);
                }
            }
        }

        // Every test fell through, so this `begin` is not the owner. Back in flight
        // it goes, from a block the pad does not protect, and `leave` only marks the
        // block terminated — `raise` has already left by then.
        _ = try scope.pushLeave(try scope.pushSelfCall("raise", &.{exc}, null, .{}));

        try scope.retry_stack.append(cc.allocator, .{ .body = region.body_entry, .saved = saved });

        // One value per path that reaches `exit`, in the order those paths jump to
        // it, which is the order `exit` recorded its predecessors in.
        var phi_params: std.ArrayList(*Insn) = .empty;
        errdefer phi_params.deinit(cc.allocator);
        if (!normal_terminated) try phi_params.append(cc.allocator, normal_val);

        for (arms.items) |arm| {
            try scope.sealBlock(arm.block);
            scope.setCurrentBlock(arm.block);
            if (arm.clause.*.reference) |ref| try cc.bindRescueRef(scope, ref, exc);

            const val = if (arm.clause.*.statements) |stmt|
                try cc.compileNode(scope, @ptrCast(stmt))
            else
                try scope.pushLoadNil();

            if (!scope.currentBlock().isTerminated()) {
                // Leaving the handler puts back what was in flight before it, so the
                // caught exception stops being what a later bare `raise` would raise.
                try scope.pushSetException(saved);
                try scope.pushJump(exit);
                try phi_params.append(cc.allocator, val);
            }
        }

        // All `retry` back-edges have been emitted; `body_entry` can seal now.
        _ = scope.retry_stack.pop();
        try scope.sealBlock(region.body_entry);

        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);

        // No path reaches `exit`: every arm left by itself and so did the body, so
        // the `begin` as a whole does not fall through. `exit` is dead, but the sweep
        // that drops it runs over blocks that are all filled, so it gets a terminator
        // and the cursor goes back to a block that really is the end of a path.
        if (phi_params.items.len == 0) {
            phi_params.deinit(cc.allocator);
            const nil = try scope.pushLeave(try scope.pushLoadNil());
            scope.setCurrentBlock(normal_block);
            return nil;
        }
        if (phi_params.items.len == 1) {
            const only = phi_params.items[0];
            phi_params.deinit(cc.allocator);
            return only;
        }
        return try scope.pushPhi(phi_params);
    }

    fn compileRescueModifierNode(
        cc: *Compiler,
        scope: *Scope,
        node: *const c.pm_rescue_modifier_node_t,
    ) !*Insn {
        try cc.spillLocals(scope);

        const saved = try scope.pushGetException();
        try scope.rescue_saved.append(cc.allocator, saved);
        defer _ = scope.rescue_saved.pop();

        const region = try cc.openRegion(scope);
        const pad = region.pad;
        const exit = region.exit;

        scope.handler = pad;
        region.body_entry.handler = pad;
        scope.setCurrentBlock(region.body_entry);
        const body_val = try cc.compileNode(scope, node.*.expression);

        const normal_val = body_val;
        const normal_terminated = scope.currentBlock().isTerminated();
        const normal_block = scope.currentBlock();
        if (!normal_terminated) try scope.pushJump(exit);
        scope.handler = region.outer;

        scope.setCurrentBlock(pad);
        const exc = try scope.pushGetException();
        try cc.reloadLocalsInPad(scope, pad);

        {
            const index = comptime primitive.indexOf(&primitive.table, "rb_exc_rescuable_p").?;
            const rescuable = try scope.pushInvokeBuiltin(index, "rb_exc_rescuable_p", &.{exc});
            const clauses = try scope.newBlock();
            const past = try scope.newBlock();
            try scope.pushCond(try scope.pushTest(rescuable), clauses, past);
            try scope.sealBlock(clauses);
            try scope.sealBlock(past);
            scope.setCurrentBlock(past);
            _ = try scope.pushLeave(try scope.pushSelfCall("raise", &.{exc}, null, .{}));
            scope.setCurrentBlock(clauses);
        }

        const arm = try scope.newBlock();
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const klass = try scope.pushGetConstant(cref, "StandardError");
        try cc.emitEqqTest(scope, klass, exc, arm);

        _ = try scope.pushLeave(try scope.pushSelfCall("raise", &.{exc}, null, .{}));

        try scope.retry_stack.append(cc.allocator, .{ .body = region.body_entry, .saved = saved });

        var phi_params: std.ArrayList(*Insn) = .empty;
        errdefer phi_params.deinit(cc.allocator);
        if (!normal_terminated) try phi_params.append(cc.allocator, normal_val);

        try scope.sealBlock(arm);
        scope.setCurrentBlock(arm);

        const val = try cc.compileNode(scope, node.*.rescue_expression);

        if (!scope.currentBlock().isTerminated()) {
            try scope.pushSetException(saved);
            try scope.pushJump(exit);
            try phi_params.append(cc.allocator, val);
        }

        _ = scope.retry_stack.pop();
        try scope.sealBlock(region.body_entry);

        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);

        if (phi_params.items.len == 0) {
            phi_params.deinit(cc.allocator);
            const nil = try scope.pushLeave(try scope.pushLoadNil());
            scope.setCurrentBlock(normal_block);
            return nil;
        }
        if (phi_params.items.len == 1) {
            const only = phi_params.items[0];
            phi_params.deinit(cc.allocator);
            return only;
        }
        return try scope.pushPhi(phi_params);
    }

    /// `begin BODY ensure E end`: E runs on the way out whichever way that is, so
    /// it is emitted twice — once on the normal path, once in a pad that puts the
    /// exception back in flight afterwards. The `begin`'s value is BODY's; E's is
    /// discarded. A `rescue` on the same `begin` is compiled inside the region, so
    /// E also covers the clauses and their bodies.
    fn compileEnsure(
        cc: *Compiler,
        scope: *Scope,
        node: *const c.pm_begin_node_t,
        ensure: *const c.pm_ensure_node_t,
    ) !*Insn {
        try cc.spillLocals(scope);

        const region = try cc.openRegion(scope);
        try scope.sealBlock(region.body_entry);

        // Pending for the whole body: an early exit out of the region re-compiles
        // this body at the jump site, since it will not pass the normal exit below.
        try scope.ensure_stack.append(cc.allocator, .{
            .node = ensure,
            .outer_handler = region.outer,
            .loop_floor = scope.loop_stack.items.len,
        });

        region.pad.is_ensure_pad = true;
        scope.handler = region.pad;
        region.body_entry.handler = region.pad;
        scope.setCurrentBlock(region.body_entry);
        const body_val = if (node.*.rescue_clause) |rescue|
            try cc.compileRescue(scope, node.*.statements, rescue, node.*.else_clause)
        else if (node.*.statements) |stmt|
            try cc.compileNode(scope, @ptrCast(stmt))
        else
            try scope.pushLoadNil();
        const body_block = scope.currentBlock();
        const body_terminated = body_block.isTerminated();
        if (!body_terminated) try scope.pushJump(region.exit);

        scope.handler = region.outer;
        // Both copies below are outside the region, so neither owes this body.
        _ = scope.ensure_stack.pop();

        // Throw path. The exception stays in flight while E runs, so a bare `raise`
        // in there re-raises it and a fresh raise simply replaces it. Nothing restores
        // afterwards: this path always re-raises, so there is no way out of it.
        scope.setCurrentBlock(region.pad);
        const exc = try scope.pushGetException();
        try cc.reloadLocalsInPad(scope, region.pad);
        if (ensure.*.statements) |stmt| _ = try cc.compileNode(scope, @ptrCast(stmt));

        // A body that leaves by itself (`ensure; return 2; end`) wins over the
        // exception: Ruby drops what was in flight rather than re-raising after it.
        if (!scope.currentBlock().isTerminated()) {
            _ = try scope.pushLeave(try scope.pushSelfCall("raise", &.{exc}, null, .{}));
        }

        // Normal path. Nothing reaches `exit` when the body left by itself, and then
        // there is no normal path for E to run on. The cursor stays on the body's
        // terminated block, the way a bare `return` leaves it: parking it on the
        // unreachable `exit` instead would hand the caller a live-looking block whose
        // lack of predecessors trips the next variable read walking back through it.
        try scope.sealBlock(region.exit);
        if (body_terminated) {
            // `exit` is unreachable, but the sweep that drops it runs over blocks
            // that are all sealed and filled, so it still needs a terminator.
            scope.setCurrentBlock(region.exit);
            _ = try scope.pushLeave(try scope.pushLoadNil());
            scope.setCurrentBlock(body_block);
            return body_val;
        }
        scope.setCurrentBlock(region.exit);
        if (ensure.*.statements) |stmt| _ = try cc.compileNode(scope, @ptrCast(stmt));
        return body_val;
    }

    fn runPendingEnsures(cc: *Compiler, scope: *Scope, floor: usize) !bool {
        const saved_len = scope.ensure_stack.items.len;
        if (saved_len <= floor) return false;

        // Taken by value: a body of its own can push and pop the live stack (a nested
        // `ensure` inside it), so the frames still owed are read from this copy.
        const pending = try cc.allocator.dupe(Scope.EnsureFrame, scope.ensure_stack.items[floor..]);
        defer cc.allocator.free(pending);

        // The restore below never grows the array past where it already was, so the
        // capacity for it is still there however the nested compiles left things.
        const saved_handler = scope.handler;
        defer {
            scope.handler = saved_handler;
            scope.ensure_stack.shrinkRetainingCapacity(floor);
            scope.ensure_stack.appendSliceAssumeCapacity(pending);
        }

        // Truncated as we go, so an exit taken from inside body N owes only the
        // regions outside N — re-entering N's own body is then impossible.
        var i = saved_len;
        while (i > floor) {
            i -= 1;
            const frame = pending[i - floor];
            scope.ensure_stack.shrinkRetainingCapacity(i);

            scope.handler = frame.outer_handler;
            if (scope.currentBlock().handler != frame.outer_handler) {
                const cont = try scope.newBlock();
                try scope.pushJump(cont);
                try scope.sealBlock(cont);
                scope.setCurrentBlock(cont);
            }

            if (frame.node.*.statements) |stmt| _ = try cc.compileNode(scope, @ptrCast(stmt));

            // The body left by itself, so the jump that asked for this never runs and
            // the outer bodies are that new exit's business, not ours.
            if (scope.currentBlock().isTerminated()) return true;
        }
        return false;
    }

    fn ensureFloorForLoop(_: *Compiler, scope: *Scope) usize {
        const loop_depth = scope.loop_stack.items.len;
        for (scope.ensure_stack.items, 0..) |frame, i| {
            if (frame.loop_floor >= loop_depth) return i;
        }
        return scope.ensure_stack.items.len;
    }

    /// `rescue => e`: the exception is already in hand, so this is an assignment
    /// like any other, env write-through included.
    fn bindRescueRef(cc: *Compiler, scope: *Scope, ref: *c.pm_node_t, exc: *Insn) !void {
        switch (c.PM_NODE_TYPE(ref)) {
            c.PM_LOCAL_VARIABLE_TARGET_NODE => {
                const target: *const c.pm_local_variable_target_node_t = @ptrCast(@alignCast(ref));
                try cc.writeLocalAt(scope, target.*.name, @intCast(target.*.depth), exc);
            },
            c.PM_GLOBAL_VARIABLE_TARGET_NODE => {
                const target: *const c.pm_global_variable_target_node_t = @ptrCast(@alignCast(ref));
                try writeGlobalVariable(scope, cc.stringFromId(target.*.name), exc);
            },
            else => return cc.notImplemented(ref, "rescue binding to anything but a local or global"),
        }
    }

    fn compileDefNode(cc: *Compiler, scope: *Scope, node: *const c.pm_def_node_t) !*Insn {
        // Only a singleton `def obj.foo` has a receiver. A plain `def` installs
        // into the cref, so there is nothing to evaluate here — reading `self`
        // anyway held a register live across the definition for nothing.
        const recv_op = if (node.*.receiver) |recv|
            try cc.compileNode(scope, recv)
        else
            null;

        const method_name = cc.stringFromId(node.*.name);
        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const method_scope = try cc.compileScopeNode(scope, &scope_node);

        var type_arena: std.heap.ArenaAllocator = .init(cc.allocator);
        defer type_arena.deinit();
        const ta = type_arena.allocator();
        const m_lock = method_scope.lock;
        // A type parameter's check depends on the receiver, which nothing reading
        // these has, so those are left out.
        const m_ret: ?rbs.Check = if (method_scope.return_check) |r| if (r.param == null) .{
            .atoms = r.atoms,
            .class = if (r.class) |cpath| try ta.dupe(u8, cpath) else null,
        } else null else null;
        var m_param_list: std.ArrayList(rbs.Param) = .empty;
        for (method_scope.param_checks) |src| {
            if (src.check.param != null) continue;
            try m_param_list.append(ta, .{
                .name = try ta.dupe(u8, src.name),
                .check = .{
                    .atoms = src.check.atoms,
                    .class = if (src.check.class) |cpath| try ta.dupe(u8, cpath) else null,
                },
            });
        }
        const m_params = m_param_list.items;
        const m_builtin_names = try ta.alloc([]const u8, method_scope.builtin_type_names.len);
        for (method_scope.builtin_type_names, m_builtin_names) |n, *out| out.* = try ta.dupe(u8, n);

        const method_cfg = try method_scope.cfg(cc.allocator);

        const positionals: usize = if (node.*.parameters) |params|
            params.*.requireds.size + params.*.optionals.size
        else
            0;
        // `dispatchArity` is a signed i8, so the positionals have to leave room for the
        // `-(required+1)` range encoding.
        if (positionals >= std.math.maxInt(i8)) return cc.notImplemented(@ptrCast(node), "more positional parameters than the arity encoding holds");

        if (cc.builtin_table == null) try checkBuiltinTypeNames(scope, m_builtin_names);

        if (recv_op) |recv| {
            const cref = try scope.pushLoadCref();
            _ = try scope.pushDefinesMethod(recv, method_name, cref, method_cfg);
            if (node.*.receiver) |recv_node| {
                if (c.PM_NODE_TYPE(recv_node) == c.PM_LOCAL_VARIABLE_READ_NODE) {
                    const lread: *const c.pm_local_variable_read_node_t = @ptrCast(@alignCast(recv_node));
                    const demoted = try scope.pushDemote(recv);
                    try cc.writeLocalAt(scope, lread.*.name, @intCast(lread.*.depth), demoted);
                } else if (c.PM_NODE_TYPE(recv_node) == c.PM_SELF_NODE) {
                    scope.demoteSelf();
                }
            }
        } else {
            _ = try scope.pushDefineMethod(method_name, method_cfg);
        }

        if (cc.builtin_table == null and (m_params.len > 0 or m_ret != null or m_lock != .none)) {
            const target_insn = recv_op orelse try scope.pushLoadNil();
            const sym = try scope.pushLoadSymbol(method_name);
            const is_sing = if (recv_op != null) try scope.pushLoadTrue() else try scope.pushLoadFalse();
            const lock_insn = try scope.pushLoadi(@intFromEnum(m_lock));
            const ret_atoms = if (m_ret) |r| try scope.pushLoadi(@intCast(r.atoms.toBits())) else try scope.pushLoadNil();
            const ret_path = if (m_ret) |r|
                (if (r.class) |p| try scope.pushLoadString(p, .utf_8) else try scope.pushLoadNil())
            else
                try scope.pushLoadNil();
            const params_arr = if (m_params.len == 0)
                try scope.pushLoadNil()
            else blk: {
                var items: std.ArrayList(*Insn) = .empty;
                defer items.deinit(cc.allocator);
                for (m_params) |p| {
                    try items.append(cc.allocator, try scope.pushLoadSymbol(p.name));
                    try items.append(cc.allocator, try scope.pushLoadi(@intCast(p.check.atoms.toBits())));
                    try items.append(cc.allocator, if (p.check.class) |cp| try scope.pushLoadString(cp, .utf_8) else try scope.pushLoadNil());
                }
                const arr = try scope.pushNewArray(try scope.pushLoadi(items.items.len));
                for (items.items, 0..) |item, i| {
                    try scope.pushAset(arr, try scope.pushLoadi(i), item);
                }
                break :blk arr;
            };
            const idx = comptime primitive.indexOf(&primitive.table, "rb_define_method_type").?;
            _ = try scope.pushInvokeBuiltin(idx, "rb_define_method_type", &.{ target_insn, sym, is_sing, lock_insn, ret_atoms, ret_path, params_arr });
        }

        return try scope.pushLoadSymbol(method_name);
    }

    fn compileBlockOperand(cc: *Compiler, scope: *Scope, blk_node: *c.pm_node_t, literal: *bool) !*Insn {
        return switch (c.PM_NODE_TYPE(blk_node)) {
            c.PM_BLOCK_NODE => blk: {
                literal.* = true;
                const bn: *const c.pm_block_node_t = @ptrCast(@alignCast(blk_node));
                const requireds: usize = if (bn.*.parameters) |bp| switch (c.PM_NODE_TYPE(bp)) {
                    c.PM_BLOCK_PARAMETERS_NODE => blk_req: {
                        const cast: *const c.pm_block_parameters_node_t = @ptrCast(@alignCast(bp));
                        const inner: ?*const c.pm_parameters_node_t = @ptrCast(@alignCast(cast.*.parameters));
                        break :blk_req if (inner) |p| p.*.requireds.size else 0;
                    },
                    c.PM_NUMBERED_PARAMETERS_NODE => @as(*const c.pm_numbered_parameters_node_t, @ptrCast(@alignCast(bp))).*.maximum,
                    c.PM_IT_PARAMETERS_NODE => 1,
                    else => return cc.notImplemented(bp, "block parameters of this kind"),
                } else 0;
                if (requireds > std.math.maxInt(u8)) return cc.notImplemented(blk_node, "more than 255 required block parameters");

                const scope_node = try prism.pmNewScopeNode(@ptrCast(blk_node));
                const block_scope = try cc.compileScopeNode(scope, &scope_node);
                const block_cfg = try block_scope.cfg(cc.allocator);

                const self_op = try scope.readSelf();
                const cref = try scope.pushLoadCref();
                const ep = try scope.readVariable(.ep, scope.currentBlock());
                break :blk try scope.pushMakeBlock(self_op, cref, ep, block_cfg);
            },
            c.PM_BLOCK_ARGUMENT_NODE => blk: {
                const ban: *const c.pm_block_argument_node_t = @ptrCast(@alignCast(blk_node));
                // A bare `&` passes on the method's anonymous block.
                const expr = ban.*.expression orelse break :blk try cc.anonymousParam(scope, blk_node, "&");
                break :blk try cc.coerceToBlock(scope, try cc.compileNode(scope, expr));
            },
            else => error.NotImplementedError,
        };
    }

    /// `for x in coll; body; end` is `coll.each { |v| x = v; body }`, with `x` and
    /// every local in `body` belonging to the enclosing scope.
    fn compileForNode(cc: *Compiler, scope: *Scope, node: *const c.pm_for_node_t) !*Insn {
        const recv = try cc.compileNode(scope, node.*.collection);

        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const for_scope = try cc.compileScopeNode(scope, &scope_node);
        const for_cfg = try for_scope.cfg(cc.allocator);

        const self_op = try scope.readSelf();
        const cref = try scope.pushLoadCref();
        const ep = try scope.readVariable(.ep, scope.currentBlock());
        const blk = try scope.pushMakeBlock(self_op, cref, ep, for_cfg);

        try cc.spillLocals(scope);
        const call = try scope.pushCallWithBlock(recv, "each", &.{}, blk, .{});
        try cc.reloadLocals(scope);
        return call;
    }

    fn compilePostExecutionNode(cc: *Compiler, scope: *Scope, node: *const c.pm_post_execution_node_t) !*Insn {
        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const post_scope = try cc.compileScopeNode(scope, &scope_node);
        const post_cfg = try post_scope.cfg(cc.allocator);

        try cc.spillLocals(scope);

        const self_op = try scope.readSelf();
        const cref = try scope.pushLoadCref();
        const cur = try scope.readVariable(.ep, scope.currentBlock());
        const ep = try scope.pushEscapeEnv(cur);
        try scope.writeVariable(.ep, scope.currentBlock(), ep);
        const blk = try scope.pushMakeBlock(self_op, cref, ep, post_cfg);

        const index = primitive.indexOf(&primitive.table, "rb_set_end_proc").?;
        _ = try scope.pushInvokeBuiltin(index, "rb_set_end_proc", &.{blk});
        return try scope.pushLoadNil();
    }

    fn compileLambdaNode(cc: *Compiler, scope: *Scope, node: *const c.pm_lambda_node_t) !*Insn {
        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const lambda_scope = try cc.compileScopeNode(scope, &scope_node);
        const lambda_cfg = try lambda_scope.cfg(cc.allocator);

        // The lambda reads captured locals from the enclosing frame's env, so spill
        // the SSA ones into it first (env-resident captured locals are already there).
        try cc.spillLocals(scope);

        const self_op = try scope.readSelf();
        const cref = try scope.pushLoadCref();
        const cur = try scope.readVariable(.ep, scope.currentBlock());
        const ep = try scope.pushEscapeEnv(cur);
        try scope.writeVariable(.ep, scope.currentBlock(), ep);
        return try scope.pushMakeBlock(self_op, cref, ep, lambda_cfg);
    }

    fn compileSuperNode(self: *Compiler, scope: *Scope, node: *const c.pm_super_node_t) !*Insn {
        var flags: ir.CallFlags = .{};
        const params: std.ArrayList(*Insn) = if (node.*.arguments) |argnode|
            try self.compileArguments(scope, argnode, &flags)
        else
            .empty;
        return self.emitSuper(scope, params, node.*.block, flags);
    }

    /// Whether a block or lambda in `body` passes on its method's `...`, by name or
    /// with a bare `super`. A nested `def` or class body has its own.
    fn forwardsFromBlock(body: *const c.pm_node_t) bool {
        const Scan = struct {
            in_block: bool,
            found: bool = false,

            fn visit(n: ?*const c.pm_node_t, data: ?*anyopaque) callconv(.c) c.pm_visit_result_t {
                const s: *@This() = @ptrCast(@alignCast(data));
                switch (c.PM_NODE_TYPE(n.?)) {
                    c.PM_DEF_NODE, c.PM_CLASS_NODE, c.PM_MODULE_NODE, c.PM_SINGLETON_CLASS_NODE => return c.PM_VISIT_SKIP,
                    c.PM_BLOCK_NODE, c.PM_LAMBDA_NODE => if (!s.in_block) {
                        var inner: @This() = .{ .in_block = true };
                        _ = c.pm_visit_child_nodes(n.?, visit, &inner);
                        s.found = inner.found;
                        return if (s.found) c.PM_VISIT_STOP else c.PM_VISIT_SKIP;
                    },
                    c.PM_FORWARDING_ARGUMENTS_NODE, c.PM_FORWARDING_SUPER_NODE => if (s.in_block) {
                        s.found = true;
                        return c.PM_VISIT_STOP;
                    },
                    else => {},
                }
                return c.PM_VISIT_DESCEND;
            }
        };
        var scan: Scan = .{ .in_block = false };
        _ = c.pm_visit_node(body, Scan.visit, &scan);
        return scan.found;
    }

    /// Mark the locals a block or lambda in `body` reaches as captured before the
    /// body is compiled, and put their values so far (parameters') in the env. Every
    /// later write then goes to the env, so no spill can store a stale SSA copy
    /// over what a closure wrote. A local captured some other way, by a `binding`,
    /// is still captured when it is reached.
    fn residentCapturedLocals(_: *Compiler, scope: *Scope, body: *const c.pm_node_t) !void {
        if (scope.local_ids.len == 0) return;
        const Scan = struct {
            scope: *Scope,
            /// Blocks and lambdas entered; a local this many scopes out is ours.
            level: u32 = 0,

            fn mark(s: *@This(), name: c.pm_constant_id_t, depth: u32) void {
                if (s.level == 0 or depth != s.level) return;
                for (s.scope.local_ids, 0..) |id, slot| {
                    if (id == name) return s.scope.markEnvResident(@intCast(slot));
                }
            }

            fn visit(n: ?*const c.pm_node_t, data: ?*anyopaque) callconv(.c) c.pm_visit_result_t {
                const s: *@This() = @ptrCast(@alignCast(data));
                const node = n.?;
                switch (c.PM_NODE_TYPE(node)) {
                    c.PM_DEF_NODE, c.PM_CLASS_NODE, c.PM_MODULE_NODE, c.PM_SINGLETON_CLASS_NODE => return c.PM_VISIT_SKIP,
                    c.PM_BLOCK_NODE, c.PM_LAMBDA_NODE => {
                        s.level += 1;
                        _ = c.pm_visit_child_nodes(node, visit, data);
                        s.level -= 1;
                        return c.PM_VISIT_SKIP;
                    },
                    c.PM_LOCAL_VARIABLE_READ_NODE => s.markAs(c.pm_local_variable_read_node_t, node),
                    c.PM_LOCAL_VARIABLE_WRITE_NODE => s.markAs(c.pm_local_variable_write_node_t, node),
                    c.PM_LOCAL_VARIABLE_TARGET_NODE => s.markAs(c.pm_local_variable_target_node_t, node),
                    c.PM_LOCAL_VARIABLE_OPERATOR_WRITE_NODE => s.markAs(c.pm_local_variable_operator_write_node_t, node),
                    c.PM_LOCAL_VARIABLE_AND_WRITE_NODE => s.markAs(c.pm_local_variable_and_write_node_t, node),
                    c.PM_LOCAL_VARIABLE_OR_WRITE_NODE => s.markAs(c.pm_local_variable_or_write_node_t, node),
                    else => {},
                }
                return c.PM_VISIT_DESCEND;
            }

            fn markAs(s: *@This(), comptime T: type, node: *const c.pm_node_t) void {
                const x: *const T = @ptrCast(@alignCast(node));
                s.mark(x.*.name, x.*.depth);
            }
        };
        var scan: Scan = .{ .scope = scope };
        _ = c.pm_visit_node(body, Scan.visit, &scan);

        var ep: ?*Insn = null;
        for (scope.local_vars, 0..) |v, slot| {
            if (!scope.isEnvResident(v) or !scope.hasDef(v)) continue;
            const env = ep orelse try scope.pushGetEp(0);
            ep = env;
            try scope.pushSetLocal(env, @intCast(slot), try scope.readVariable(v, scope.currentBlock()));
            scope.locals_in_env = true;
        }
    }

    /// A local no source names, for a parameter Prism gives none.
    fn appendParamLocals(cc: *Compiler, out: *std.ArrayList(Local), params: *const c.pm_parameters_node_t) !void {
        const positional = [_]struct { list: c.pm_node_list_t, rest: bool = false }{
            .{ .list = params.*.requireds },
            .{ .list = params.*.optionals },
            .{ .list = .{}, .rest = true },
            .{ .list = params.*.posts },
            .{ .list = params.*.keywords },
        };
        for (positional) |group| {
            if (group.rest) {
                const rest = params.*.rest orelse continue;
                const local: Local = switch (c.PM_NODE_TYPE(rest)) {
                    c.PM_REST_PARAMETER_NODE => blk: {
                        const rp: *const c.pm_rest_parameter_node_t = @ptrCast(@alignCast(rest));
                        break :blk if (rp.*.name != 0) .{ .name = cc.stringFromId(rp.*.name), .id = rp.*.name } else .{ .name = "*" };
                    },
                    else => .{ .name = implicit_rest },
                };
                try out.append(cc.allocator, local);
                continue;
            }
            if (group.list.size == 0) continue;
            for (group.list.nodes[0..group.list.size]) |param| {
                // `name` sits at the same offset in every named parameter node.
                const named: *const c.pm_required_parameter_node_t = @ptrCast(@alignCast(param));
                try out.append(cc.allocator, if (c.PM_NODE_TYPE(param) == c.PM_MULTI_TARGET_NODE)
                    .{ .name = "%destructured" }
                else
                    .{ .name = cc.stringFromId(named.*.name), .id = named.*.name });
            }
        }
        if (params.*.keyword_rest) |kr| {
            if (c.PM_NODE_TYPE(kr) == c.PM_KEYWORD_REST_PARAMETER_NODE) {
                const kp: *const c.pm_keyword_rest_parameter_node_t = @ptrCast(@alignCast(kr));
                try out.append(cc.allocator, if (kp.*.name != 0) .{ .name = cc.stringFromId(kp.*.name), .id = kp.*.name } else .{ .name = "**" });
            }
        }
        if (params.*.block) |blk| {
            if (c.PM_NODE_TYPE(blk) == c.PM_BLOCK_PARAMETER_NODE) {
                const bp: *const c.pm_block_parameter_node_t = @ptrCast(@alignCast(blk));
                try out.append(cc.allocator, if (bp.*.name != 0) .{ .name = cc.stringFromId(bp.*.name), .id = bp.*.name } else .{ .name = "&" });
            }
        }
    }

    /// The rest `|a,|` implies, which `parameters` and `arity` leave out.
    pub const implicit_rest = "%*";

    /// A block's `it`, hidden so `parameters` and `local_variables` leave it out.
    pub const implicit_it = "%it";

    pub const numbered_param_names = [9][]const u8{ "_1", "_2", "_3", "_4", "_5", "_6", "_7", "_8", "_9" };

    pub fn isNumberedParam(name: []const u8) bool {
        return name.len == 2 and name[0] == '_' and name[1] >= '1' and name[1] <= '9';
    }

    /// Binds a positional parameter, unless an earlier one of the same name
    /// (`|_, _|`) already did.
    fn bindParam(cc: *Compiler, scope: *Scope, bound: *std.ArrayList(Var), v: Var, value: *Insn) !void {
        for (bound.items) |b| if (std.meta.eql(b, v)) return;
        try bound.append(cc.allocator, v);
        try scope.writeVariable(v, scope.currentBlock(), value);
    }

    fn hiddenLocal(scope: *Scope, name: []const u8) !Var {
        if (scope.localSlotNamed(name)) |found| return scope.local_vars[found];
        const slot = scope.locals.len;
        try scope.appendLocals(&.{.{ .name = name }});
        return scope.local_vars[slot];
    }

    /// What a bare `*`, `**` or `&` argument passes on: this scope's anonymous
    /// parameter of that kind, bound to the hidden local of the same name.
    fn anonymousParam(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t, name: []const u8) !*Insn {
        const slot = scope.localSlotNamed(name) orelse return cc.notImplemented(node, "a bare `*`, `**` or `&` without the anonymous parameter");
        return cc.readSlotAt(scope, slot, 0);
    }

    /// The method `scope` is in, itself or the `def` around its blocks, and how many
    /// scopes out it is.
    fn methodOf(scope: *Scope) struct { *Scope, u16 } {
        var method = scope;
        var depth: u16 = 0;
        while (method.is_block) {
            method = method.parent orelse break;
            depth += 1;
        }
        return .{ method, depth };
    }

    const Forwarded = struct { rest: *Insn, kw: *Insn };

    /// What `...` passes as a rest Array and a keyword Hash: read from the hidden
    /// locals when a block needed them reified, otherwise gathered off this frame.
    /// Null outside a method that takes `...`.
    fn forwardedArgs(cc: *Compiler, scope: *Scope) !?Forwarded {
        const method, const depth = methodOf(scope);
        if (!method.is_forwarding) return null;
        if (method.forward_env) |first| return .{
            .rest = try cc.readSlotAt(scope, first, depth),
            .kw = try cc.readSlotAt(scope, first + 1, depth),
        };
        if (depth > 0) return null;
        const gathered = try scope.pushGatherRest(method.forward_ci.?, method.forward_first, method.forward_slots);
        const split = comptime primitive.indexOf(&primitive.table, "rb_forward_split_kw").?;
        return .{ .rest = gathered, .kw = try scope.pushInvokeBuiltin(split, "rb_forward_split_kw", &.{ gathered, method.forward_ci.? }) };
    }

    /// The block `...` passes on.
    fn forwardedBlock(cc: *Compiler, scope: *Scope) !*Insn {
        const method, const depth = methodOf(scope);
        if (method.forward_env) |first| return cc.readSlotAt(scope, first + 2, depth);
        return scope.readVariable(.fwd_block, scope.currentBlock());
    }

    fn compileForwardingSuperNode(cc: *Compiler, scope: *Scope, node: *const c.pm_forwarding_super_node_t) !*Insn {
        // The method whose parameters a bare `super` passes on: this scope's own, or
        // the `def` around the block it sits in, read through the env.
        const method, const depth = methodOf(scope);
        // A class body's frame entry has no name, so the VM raises there by itself.
        if (!method.is_method and depth == 0) return cc.emitSuper(scope, .empty, @ptrCast(node.*.block), .{});
        if (!method.is_method) {
            // A block not in any `def` can only reach `super` as a `define_method` body.
            const fcore = try scope.pushLoadFrozenCore();
            const text = try scope.pushLoadString("implicit argument passing of super from method defined by define_method() is not supported. Specify all arguments explicitly.", .utf_8);
            return try scope.pushCall(fcore, "raise", &.{text});
        }
        const at: ParamReader = .{ .cc = cc, .scope = scope, .method = method, .depth = depth };

        var params: std.ArrayList(*Insn) = .empty;
        for (method.required_vars, method.required_names) |v, name| {
            try params.append(cc.allocator, try at.read(v, name));
        }

        for (method.optional_vars, method.optional_names) |v, name| {
            try params.append(cc.allocator, try at.read(v, name));
        }

        if (method.is_forwarding) {
            // `def foo(...)`: a bare `super` is `super(...)`, the frame's args as given.
            var flags: ir.CallFlags = .{ .has_splat = true };
            if (params.items.len == 0 and depth == 0 and method.forward_env == null) {
                try params.appendSlice(cc.allocator, method.forward_slots);
                flags.has_forward = true;
            } else {
                const fwd = (try cc.forwardedArgs(scope)).?;
                const splat = try cc.splatToNewArray(scope, fwd.rest);
                const push = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_push").?;
                _ = try scope.pushInvokeBuiltin(push, "rb_builtin_ary_push", &.{ splat, fwd.kw });
                try params.append(cc.allocator, splat);
                flags.has_kwsplat = true;
            }
            return cc.emitSuper(scope, params, @ptrCast(node.*.block), flags);
        }

        // A bare `super` forwards this frame's keywords as the values their locals hold
        // now, under the sorted names the parent declares them by. Forwarding none
        // would quietly hand the parent its own defaults instead. Behind a `**kw` they
        // all go as one Hash, the swept ones first, the way CRuby orders it.
        var kw_flags: ir.CallFlags = .{ .kw_names = method.kw_names };
        var kw_values: std.ArrayList(*Insn) = .empty;
        defer kw_values.deinit(cc.allocator);
        if (method.kwrest_var) |kwrest_var| {
            const swept = try at.read(kwrest_var, method.kwrest_name.?);
            var all = swept;
            if (method.kw_names.len > 0) {
                const built = try scope.pushNewHash(try scope.pushLoadi(method.kw_names.len));
                for (method.kw_names, method.kw_vars) |name, v| {
                    try scope.pushHset(built, try scope.pushLoadSymbol(name), try at.read(v, name));
                }
                const merge = comptime primitive.indexOf(&primitive.table, "rb_builtin_kwsplat_merge").?;
                all = try scope.pushInvokeBuiltin(merge, "rb_builtin_kwsplat_merge", &.{ swept, built });
            }
            try kw_values.append(cc.allocator, all);
            kw_flags = .{ .has_kwsplat = true };
        } else {
            for (method.kw_vars, method.kw_names) |v, name| {
                try kw_values.append(cc.allocator, try at.read(v, name));
            }
        }

        if (!method.arity.has_rest) {
            for (method.post_vars, method.post_names) |v, name| {
                try params.append(cc.allocator, try at.read(v, name));
            }
            try params.appendSlice(cc.allocator, kw_values.items);
            return cc.emitSuper(scope, params, @ptrCast(node.*.block), kw_flags);
        }

        const rest_var = method.rest_var orelse return cc.notImplemented(@ptrCast(node), "bare `super` with a rest parameter but no name for it");
        const rest = try at.read(rest_var, method.rest_name.?);
        const trailing = method.post_names.len + kw_values.items.len > 0;
        const splat = if (trailing) try cc.splatToNewArray(scope, rest) else try cc.coerceToArray(scope, rest);
        try params.append(cc.allocator, splat);
        const push = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_push").?;
        for (method.post_vars, method.post_names) |v, name| {
            const val = try at.read(v, name);
            _ = try scope.pushInvokeBuiltin(push, "rb_builtin_ary_push", &.{ splat, val });
        }
        for (kw_values.items) |val| {
            _ = try scope.pushInvokeBuiltin(push, "rb_builtin_ary_push", &.{ splat, val });
        }
        kw_flags.has_splat = true;
        return cc.emitSuper(scope, params, @ptrCast(node.*.block), kw_flags);
    }

    /// Reads a parameter of `method` from `scope`, `depth` scopes in from it.
    const ParamReader = struct {
        cc: *Compiler,
        scope: *Scope,
        method: *Scope,
        depth: u16,

        fn read(self: ParamReader, v: Var, name: []const u8) !*Insn {
            if (self.depth == 0) return self.scope.readVariable(v, self.scope.currentBlock());
            const slot = self.method.localSlotNamed(name) orelse return noLocalSlot(name, self.depth);
            return self.cc.readSlotAt(self.scope, slot, self.depth);
        }
    };

    fn emitSuper(
        cc: *Compiler,
        scope: *Scope,
        params_in: std.ArrayList(*Insn),
        block_node: ?*c.pm_node_t,
        arg_flags: ir.CallFlags,
    ) !*Insn {
        var params = params_in;
        defer params.deinit(cc.allocator);

        var literal_block = false;
        const block_op: *Insn = if (block_node) |bn|
            try cc.compileBlockOperand(scope, bn, &literal_block)
        else
            // Both forms forward this frame's block when none is written at the site.
            try scope.pushLoadBlock();

        var flags = arg_flags;
        flags.self_call = true;
        flags.super = true;

        if (escapesEnvironment(scope.name)) try cc.prepareEscapeSite(scope);

        if (literal_block) {
            try cc.spillLocals(scope);
            const call = try scope.pushSelfCall(scope.name, params.items, block_op, flags);
            try cc.reloadLocals(scope);
            return call;
        }
        return try scope.pushSelfCall(scope.name, params.items, block_op, flags);
    }

    /// `eval "literal"`, compiled here instead of parsed at run time: the string is a
    /// block over this scope, called at once. It sees the enclosing locals as a block
    /// does, and its own locals stay its own, as an `eval`'s do. A string that does
    /// not parse raises `SyntaxError` when the `eval` runs, as it would have. Null for
    /// any other `eval`, which is left to the method.
    fn compileInlineEval(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t) !?*Insn {
        const argnode = node.*.arguments orelse return null;
        if (argnode.*.arguments.size != 1) return null;
        const code = try cc.literalText(argnode.*.arguments.nodes[0]) orelse return null;
        defer cc.allocator.free(code);

        // What the string can see: this scope's locals and those of the blocks it is
        // in, up to the method or class body they belong to. Prism wants them
        // outermost first, and takes the innermost as the string's own, so an empty
        // one goes last: the string's new locals are its own, the caller's one out.
        var chain: std.ArrayList(*Scope) = .empty;
        defer chain.deinit(cc.allocator);
        var at: ?*Scope = scope;
        while (at) |sc| {
            try chain.append(cc.allocator, sc);
            if (!sc.is_block) break;
            at = sc.parent;
        }
        const outer_path = cc.origins.sources.files.items[@backingInt(cc.file)].path;
        const label = try std.fmt.allocPrintSentinel(cc.allocator, "(eval at {s}:{d})", .{ outer_path, prism.lineAt(cc.parser, node.*.base.location.start) }, 0);
        defer cc.allocator.free(label);

        const opts = try prism.Options.init();
        defer opts.deinit();
        try opts.scopes(chain.items.len + 1);
        opts.scope(chain.items.len, &.{});
        for (chain.items, 0..) |sc, i| {
            var filtered: std.ArrayList([]const u8) = .empty;
            defer filtered.deinit(cc.allocator);
            for (sc.locals) |name| {
                if (!isNumberedParam(name)) try filtered.append(cc.allocator, name);
            }
            opts.scope(chain.items.len - 1 - i, filtered.items);
        }
        opts.line(1);
        opts.filepath(label);
        opts.frozenStringLiteral(cc.frozen_string_literal orelse true);
        opts.lockUtf8();

        const parser = try prism.Prism.init(cc.allocator, code, opts);
        defer parser.deinit();
        const root = parser.parse();

        if (parser.hasErrors()) {
            const msg = try prism.errorsText(parser.parser, cc.allocator);
            defer cc.allocator.free(msg);
            return try raiseSyntaxError(scope, msg);
        }

        // The string's nodes name things through its own parser and sit in its own
        // source, so compile it with those in place of the file's.
        const saved_parser = cc.parser;
        const saved_file = cc.file;
        const saved_names = cc.names;
        cc.parser = parser.parser;
        cc.file = try cc.origins.sources.addFile(cc.allocator, label, code);
        cc.names = .empty;
        const eval_cfg = blk: {
            defer {
                var it = cc.names.valueIterator();
                while (it.next()) |name| cc.retired_names.append(cc.allocator, name.*) catch cc.allocator.free(name.*);
                cc.names.deinit(cc.allocator);
                cc.parser = saved_parser;
                cc.file = saved_file;
                cc.names = saved_names;
            }
            var scope_node = try prism.pmNewScopeNode(root);
            const eval_scope = cc.compileScopeNode(scope, &scope_node) catch |err| switch (err) {
                error.SyntaxError => break :blk null,
                else => |e| return e,
            };
            break :blk try eval_scope.cfg(cc.allocator);
        } orelse {
            // Raised when the `eval` runs, as a parse error is.
            const msg = cc.syntax_error.?;
            defer cc.allocator.free(msg);
            cc.syntax_error = null;
            return try raiseSyntaxError(scope, msg);
        };

        const self_op = try scope.readSelf();
        const cref = try scope.pushLoadCref();
        const ep = try scope.readVariable(.ep, scope.currentBlock());
        const blk = try scope.pushMakeBlock(self_op, cref, ep, eval_cfg);
        try cc.spillLocals(scope);
        const fcore = try scope.pushLoadFrozenCore();
        const call = try scope.pushCallWithBlock(fcore, "eval_inline", &.{}, blk, .{});
        try cc.reloadLocals(scope);
        return call;
    }

    fn raiseSyntaxError(scope: *Scope, message: []const u8) !*Insn {
        const fcore = try scope.pushLoadFrozenCore();
        const text = try scope.pushLoadString(message, .utf_8);
        return try scope.pushCall(fcore, "raise_syntax_error", &.{text});
    }

    /// A string literal's text, if it has no interpolation: a plain string, or the
    /// pieces a `<<~` heredoc's dedent splits into. Caller frees.
    fn literalText(cc: *Compiler, node: *const c.pm_node_t) !?[]const u8 {
        switch (c.PM_NODE_TYPE(node)) {
            c.PM_STRING_NODE => return try cc.allocator.dupe(u8, prism.Prism.unwrapString(@ptrCast(@alignCast(node)))),
            c.PM_INTERPOLATED_STRING_NODE => {
                const interp: *const c.pm_interpolated_string_node_t = @ptrCast(@alignCast(node));
                const parts = interp.*.parts.nodes[0..interp.*.parts.size];
                for (parts) |part| if (c.PM_NODE_TYPE(part) != c.PM_STRING_NODE) return null;
                var text: std.ArrayList(u8) = .empty;
                errdefer text.deinit(cc.allocator);
                for (parts) |part| try text.appendSlice(cc.allocator, prism.Prism.unwrapString(@ptrCast(@alignCast(part))));
                return try text.toOwnedSlice(cc.allocator);
            },
            else => return null,
        }
    }

    fn compileCallNode(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t) !*Insn {
        const method_name = cc.stringFromId(node.*.name);

        if (cc.builtin_table) |tbl| {
            if (node.*.receiver) |recv_node| {
                if (c.PM_NODE_TYPE(recv_node) == c.PM_CONSTANT_READ_NODE) {
                    const const_node: *const c.pm_constant_read_node_t = @ptrCast(@alignCast(recv_node));
                    if (std.mem.eql(u8, cc.stringFromId(const_node.*.name), "Primitive")) {
                        return try cc.compilePrimitiveCall(scope, node, method_name, tbl);
                    }
                }

                // `i.saturating_succ`: a counter's `succ` that stays a Fixnum, clamping at
                // the top instead of going to a bignum, so the lattice can keep the
                // counter a Fixnum and nothing dispatches. Builtins only; there is no
                // such method for user code to call.
                if (std.mem.eql(u8, method_name, "saturating_succ") and
                    node.*.arguments == null and node.*.block == null)
                {
                    return try scope.pushSaturatingAdd(try cc.compileNode(scope, recv_node), 1);
                }
            }
        }

        if (node.*.receiver == null and node.*.block == null and std.mem.eql(u8, method_name, "eval")) {
            if (try cc.compileInlineEval(scope, node)) |value| return value;
        }

        // A call reaches a private method only when its receiver is `self`: either
        // implicit (no receiver written) or an explicit `self.foo`. Any other explicit
        // receiver makes a private target a NoMethodError at dispatch.
        const is_self_call = if (node.*.receiver) |recv|
            c.PM_NODE_TYPE(recv) == c.PM_SELF_NODE
        else
            true;

        if ((node.*.base.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) != 0)
            return try cc.compileSafeNavCall(scope, node, try cc.compileNode(scope, node.*.receiver.?), is_self_call);

        // A call on `self` names no receiver: it reads the frame's.
        const recv_op: Scope.Receiver = if (is_self_call) .self else .{ .value = try cc.compileNode(scope, node.*.receiver.?) };
        return try cc.compileCallWithReceiver(scope, node, recv_op, is_self_call, try cc.typedNew(scope, node));
    }

    fn compileSafeNavCall(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t, recv_op: *Insn, is_self_call: bool) !*Insn {
        const skip = try beginNilSkip(scope, recv_op);
        const called = try cc.compileCallWithReceiver(scope, node, .{ .value = recv_op }, is_self_call, null);
        return try cc.endNilSkip(scope, skip, called);
    }

    /// Branch on `recv` being nil, leaving the current block on the non-nil arm.
    /// Answers the nil arm, for `endNilSkip`.
    fn beginNilSkip(scope: *Scope, recv: *Insn) !*BasicBlock {
        const do_it = try scope.newBlock();
        const skip = try scope.newBlock();
        try scope.pushCond(try scope.pushIsTypeSet(recv, .initOne(.nil), null), skip, do_it);
        try scope.sealBlock(do_it);
        try scope.sealBlock(skip);
        scope.setCurrentBlock(do_it);
        return skip;
    }

    /// Join the non-nil arm, whose result is `value`, with the nil arm.
    fn endNilSkip(cc: *Compiler, scope: *Scope, skip: *BasicBlock, value: *Insn) !*Insn {
        const merge = try scope.newBlock();
        // The non-nil arm jumps to merge first, so its value leads the phi.
        const terminated = scope.currentBlock().isTerminated();
        if (!terminated) try scope.pushJump(merge);

        scope.setCurrentBlock(skip);
        const nil = try scope.pushLoadNil();
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
        if (terminated) return nil;

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ value, nil });
        return try scope.pushPhi(phi_params);
    }

    fn isKernelReceiver(cc: *Compiler, recv: ?*const c.pm_node_t) bool {
        const node = recv orelse return false;
        return switch (c.PM_NODE_TYPE(node)) {
            c.PM_CONSTANT_READ_NODE => blk: {
                const n: *const c.pm_constant_read_node_t = @ptrCast(@alignCast(node));
                break :blk std.mem.eql(u8, cc.stringFromId(n.*.name), "Kernel");
            },
            c.PM_CONSTANT_PATH_NODE => blk: {
                const n: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(node));
                break :blk n.*.parent == null and std.mem.eql(u8, cc.stringFromId(n.*.name), "Kernel");
            },
            else => false,
        };
    }

    /// The arguments, block and dispatch of a call whose receiver is already compiled.
    /// `bound_types` are what a `new` binds, from `typedNew`.
    fn compileCallWithReceiver(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t, recv_op: Scope.Receiver, is_self_call: bool, bound_types: ?rbs.TypeApplication) !*Insn {
        var flags: ir.CallFlags = .{ .self_call = is_self_call };

        // `x.y = v` / `a[i] = v` returns `v` regardless of writer returns.
        var assigned: ?*Insn = null;
        const attr_write = (node.*.base.flags & c.PM_CALL_NODE_FLAGS_ATTRIBUTE_WRITE) != 0;
        var params: std.ArrayList(*Insn) = if (node.*.arguments) |argnode|
            try cc.compileArgumentsFrom(scope, argnode, &flags, 0, if (attr_write) &assigned else null)
        else
            .empty;
        defer params.deinit(cc.allocator);

        const forwards = if (node.*.arguments) |an|
            (an.*.base.flags & c.PM_ARGUMENTS_NODE_FLAGS_CONTAINS_FORWARDING) != 0
        else
            false;

        var literal_block = false;
        const block_op: ?*Insn = if (node.*.block) |blk_node|
            try cc.compileBlockOperand(scope, blk_node, &literal_block)
        else if (forwards)
            try cc.forwardedBlock(scope)
        else
            null;

        // Get a pooled string that's owned by the VM
        const name = cc.stringFromId(node.*.name);

        // Only a site like these may hand out this frame's locals, so a method with
        // none keeps them to itself. An alias or `send` of one raises.
        const eval_site = block_op == null and (std.mem.eql(u8, name, "instance_eval") or
            std.mem.eql(u8, name, "class_eval") or std.mem.eql(u8, name, "module_eval") or
            (is_self_call and std.mem.eql(u8, name, "eval")));
        const binding_site = (is_self_call or cc.isKernelReceiver(node.*.receiver)) and std.mem.eql(u8, name, "binding");
        if (!flags.super and (eval_site or binding_site)) try cc.prepareEscapeSite(scope);

        if (block_op != null and literal_block) {
            // We need to spill locals because the callee could refer to them.
            // This branch is for code that's like:
            //
            // sum = 0
            // list.each { sum += 1 }
            try cc.spillLocals(scope);
            const call = try scope.pushSend(recv_op, name, params.items, block_op, flags);
            try cc.reloadLocals(scope);
            return call;
        }

        // A String of code runs over this frame's locals, and may write them.
        if (eval_site) {
            const call = try scope.pushSend(recv_op, name, params.items, null, flags);
            try cc.reloadLocals(scope);
            return call;
        }

        if (block_op == null and recv_op == .value) {
            if (try pushIndexOp(scope, recv_op.value, name, params.items, flags)) |value| return value;
        }

        if (block_op == null) {
            if (try cc.optNew(scope, recv_op, name, params.items, flags, bound_types)) |obj| return assigned orelse obj;
        }

        if (is_self_call and block_op == null and !flags.super and !flags.has_splat and
            !flags.has_forward and !flags.has_kwsplat and flags.kw_names.len == 0)
        {
            flags.final = scope.self_class;
        }

        var buf: [256]u8 = undefined;
        const recorded: ?Final = if (flags.final) |class| blk: {
            const key = std.fmt.bufPrint(&buf, "{s}#{s}", .{ class, name }) catch break :blk null;
            break :blk cc.finals.get(key);
        } else null;
        if (recorded) |r| flags.simple = r.required != null and r.required.? == params.items.len;

        // Blockless calls, plus `list.each(&foo)` where the block is already a value.
        const call = try scope.pushSend(recv_op, name, params.items, block_op, flags);
        if (recorded) |r| {
            if (r.ret) |check| {
                // A final method calling itself on `self`: its body runs only if this
                // `def` took, and then nothing else can answer. It checks its own
                // return, so the caller can just assume it.
                if (scope.is_method and scope.lock == .final and std.mem.eql(u8, scope.name, name)) {
                    const checked = if (check.class == null and check.param == null) try scope.pushGuardType(call, check.atoms) else call;
                    return assigned orelse checked;
                }
                const checked = try cc.checkDeclared(scope, call, check);
                return assigned orelse checked;
            }
        }
        return assigned orelse call;
    }

    fn isNewCall(cc: *Compiler, node: *const c.pm_node_t) bool {
        if (c.PM_NODE_TYPE(node) != c.PM_CALL_NODE) return false;
        const call: *const c.pm_call_node_t = @ptrCast(@alignCast(node));
        return call.*.receiver != null and std.mem.eql(u8, cc.stringFromId(call.*.name), "new");
    }

    /// The type arguments a `#: Box[...]` right after a `Box.new` binds, wherever
    /// the call is written. Under anything else the comment is an assertion, which
    /// isn't checked yet.
    fn typedNew(cc: *Compiler, scope: *Scope, call: *const c.pm_call_node_t) !?rbs.TypeApplication {
        const recv = call.*.receiver orelse return null;
        if (!std.mem.eql(u8, cc.stringFromId(call.*.name), "new")) return null;
        const cm = prism.trailingComment(cc.parser, @ptrCast(call)) orelse return null;
        const line = prism.lineAt(cc.parser, cm.start);
        // The instruction arena: the class paths outlive the compile.
        const read = try rbs.readTypeApplication(scope.arena.allocator(), cm.text, cc.method_type_params);
        if (read.warning) |w| try cc.addWarning(line, w);
        const app = read.app orelse return null;

        if (call.*.block != null) {
            try cc.addWarning(line, "type arguments aren't bound by a `new` with a block");
            return null;
        }
        const written = prism.text(cc.parser, recv.*.location);
        if (!std.mem.eql(u8, written, app.class)) {
            cc.type_error = try std.fmt.allocPrint(cc.allocator, "{s}:{d}: `#: {s}[...]` names a class other than `{s}`", .{ cc.origins.sources.file(cc.file).path, line, app.class, written });
            return error.TypeError;
        }
        return app;
    }

    fn bindTypes(cc: *Compiler, scope: *Scope, obj: *Insn, app: rbs.TypeApplication) !void {
        for (app.args, 0..) |arg, i| {
            const check = arg orelse rbs.Check{ .atoms = .top };
            const class = if (check.class) |path| try cc.annotationConstant(scope, path) else null;
            _ = try scope.pushBindType(obj, class, check.atoms, @intCast(i), @intCast(app.args.len));
        }
    }

    /// The type arguments a `#: Array[...]` right after a literal of `class` binds.
    /// A comment naming anything else is an assertion.
    fn typedLiteral(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t, class: []const u8) !?rbs.TypeApplication {
        const cm = prism.trailingComment(cc.parser, node) orelse return null;
        const read = try rbs.readTypeApplication(scope.arena.allocator(), cm.text, cc.method_type_params);
        if (read.warning) |w| try cc.addWarning(prism.lineAt(cc.parser, cm.start), w);
        const app = read.app orelse return null;
        const named = if (std.mem.startsWith(u8, app.class, "::")) app.class[2..] else app.class;
        return if (std.mem.eql(u8, named, class)) app else null;
    }

    /// `recv.new(args)` as `allocate` and a call to `initialize` when `new` is the
    /// builtin `Class#new`, which leaves its frame out. Any other `new` is called.
    /// Never with a block: a `break` in it is the value of the whole `new`.
    fn optNew(cc: *Compiler, scope: *Scope, recv_op: Scope.Receiver, name: []const u8, params: []const *Insn, flags: ir.CallFlags, bound_types: ?rbs.TypeApplication) !?*Insn {
        if (!std.mem.eql(u8, name, "new") or flags.super) return null;
        const recv = switch (recv_op) {
            .self => try scope.readSelf(),
            .value => |v| v,
        };
        const fast = try scope.newBlock();
        const slow = try scope.newBlock();
        const done = try scope.newBlock();
        try scope.pushCond(try scope.pushIsBuiltin(recv, "new", .Class), fast, slow);
        try scope.sealBlock(fast);
        try scope.sealBlock(slow);

        scope.setCurrentBlock(fast);
        const obj = try scope.pushAllocate(recv);
        // Bound before `initialize`, so its writes are checked against them.
        if (bound_types) |app| try cc.bindTypes(scope, obj, app);
        // What `Primitive.send` makes: `initialize` is private, and whatever the
        // object's class defines.
        var init_flags = flags;
        init_flags.self_call = true;
        init_flags.dispatch = true;
        init_flags.static = null;
        init_flags.final = null;
        init_flags.simple = false;
        _ = try scope.pushCallWithBlock(obj, "initialize", params, null, init_flags);
        try scope.pushJump(done);

        scope.setCurrentBlock(slow);
        const own_new = comptime primitive.indexOf(&primitive.table, "rb_bound_types_own_new").?;
        const called = if (bound_types != null)
            try scope.pushInvokeBuiltin(own_new, "rb_bound_types_own_new", &.{recv})
        else
            try scope.pushSend(recv_op, name, params, null, flags);
        try scope.pushJump(done);

        try scope.sealBlock(done);
        scope.setCurrentBlock(done);
        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ obj, called });
        return try scope.pushPhi(phi_params);
    }

    /// An annotation's bare `Integer` is compiled as the builtin. Where the cref finds
    /// another `Integer`, that's fatal at runtime.
    fn checkBuiltinTypeNames(scope: *Scope, names: []const []const u8) !void {
        if (names.len == 0) return;
        const arr = try scope.pushNewArray(try scope.pushLoadi(names.len));
        for (names, 0..) |n, i| try scope.pushAset(arr, try scope.pushLoadi(i), try scope.pushLoadSymbol(n));
        const idx = comptime primitive.indexOf(&primitive.table, "rb_check_builtin_type_names").?;
        _ = try scope.pushInvokeBuiltin(idx, "rb_check_builtin_type_names", &.{arr});
    }

    /// `recv[k]` and `recv[k] = v` in their plain form, as `cget`/`cset`. Answers the
    /// expression's value, or null when the call is not that form.
    fn pushIndexOp(scope: *Scope, recv: *Insn, name: []const u8, params: []const *Insn, flags: ir.CallFlags) !?*Insn {
        if (flags.self_call or flags.super or flags.has_splat or flags.has_forward or
            flags.has_kwsplat or flags.kw_names.len != 0) return null;
        if (std.mem.eql(u8, name, "[]") and params.len == 1) return try scope.pushCget(recv, params[0]);
        if (std.mem.eql(u8, name, "[]=") and params.len == 2) {
            try scope.pushCset(recv, params[0], params[1]);
            return params[1];
        }
        return null;
    }

    /// `recv[params]`, a splat in `params` included.
    fn indexRead(scope: *Scope, recv: *Insn, params: []const *Insn, flags: ir.CallFlags) !*Insn {
        if (try pushIndexOp(scope, recv, "[]", params, flags)) |value| return value;
        return try scope.pushCallWithBlock(recv, "[]", params, null, flags);
    }

    /// `recv[params] = value`. Past a splat the value has no argument slot of its
    /// own, so it goes on the end of a copy of the splat Array, which can be one the
    /// program still holds.
    fn indexWrite(self: *Compiler, scope: *Scope, recv: *Insn, params: []const *Insn, flags: ir.CallFlags, value: *Insn) !void {
        var write_params: std.ArrayList(*Insn) = .empty;
        defer write_params.deinit(self.allocator);
        if (flags.has_splat) {
            const copy = try self.splatToNewArray(scope, params[params.len - 1]);
            const push = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_push").?;
            _ = try scope.pushInvokeBuiltin(push, "rb_builtin_ary_push", &.{ copy, value });
            try write_params.appendSlice(self.allocator, params[0 .. params.len - 1]);
            try write_params.append(self.allocator, copy);
            _ = try scope.pushCallWithBlock(recv, "[]=", write_params.items, null, flags);
            return;
        }
        try write_params.appendSlice(self.allocator, params);
        try write_params.append(self.allocator, value);
        _ = (try pushIndexOp(scope, recv, "[]=", write_params.items, flags)) orelse
            try scope.pushCall(recv, "[]=", write_params.items);
    }

    fn compileArguments(self: *Compiler, scope: *Scope, argnode: *const c.pm_arguments_node_t, flags: *ir.CallFlags) !std.ArrayList(*Insn) {
        return self.compileArgumentsFrom(scope, argnode, flags, 0, null);
    }

    /// `last`, when given, receives the final positional argument's value even when it
    /// was folded onto a splat Array.
    fn compileArgumentsFrom(self: *Compiler, scope: *Scope, argnode: *const c.pm_arguments_node_t, flags: *ir.CallFlags, start: usize, last: ?*?*Insn) !std.ArrayList(*Insn) {
        var params: std.ArrayList(*Insn) = .empty;
        // The splat Array trailing args fold onto, valid once `flags.has_splat`.
        var splat_param: *Insn = undefined;

        const arg_size = argnode.*.arguments.size;
        const args = argnode.*.arguments.nodes[start..arg_size];

        for (args, 0..) |arg, i| {
            if (c.PM_NODE_TYPE(arg) == c.PM_FORWARDING_ARGUMENTS_NODE) {
                // `bar(...)` / `bar(a, ...)`, always last. `...` outside a forwarding
                // method (or captured into a block) has nothing to forward.
                if (scope.is_forwarding and scope.forward_env == null and params.items.len == 0 and !flags.has_splat) {
                    // Pure `bar(...)`: pass the unreified frame args; the VM repacks
                    // them, no Array. `has_splat` brings the dynamic-arg plumbing,
                    // `has_forward` selects the repack.
                    try params.appendSlice(self.allocator, scope.forward_slots);
                    flags.has_splat = true;
                    flags.has_forward = true;
                } else {
                    // `bar(x, ...)`, `bar(*a, ...)` or `...` from a block: the args go
                    // as a splat Array with the keywords as a `**` Hash on its end.
                    const fwd = try self.forwardedArgs(scope) orelse return self.notImplemented(arg, "`...` outside a method that takes `...`");
                    if (flags.has_splat) {
                        const concat = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_concat").?;
                        _ = try scope.pushInvokeBuiltin(concat, "rb_builtin_ary_concat", &.{ splat_param, fwd.rest });
                    } else {
                        splat_param = try self.splatToNewArray(scope, fwd.rest);
                        try params.append(self.allocator, splat_param);
                        flags.has_splat = true;
                    }
                    const push = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_push").?;
                    _ = try scope.pushInvokeBuiltin(push, "rb_builtin_ary_push", &.{ splat_param, fwd.kw });
                    flags.has_kwsplat = true;
                }
            } else if (c.PM_NODE_TYPE(arg) == c.PM_SPLAT_NODE) {
                const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(arg));
                // A bare `*` passes on the method's anonymous rest.
                const val = if (splat.*.expression) |expr|
                    try self.compileNode(scope, expr)
                else
                    try self.anonymousParam(scope, arg, "*");
                if (flags.has_splat) {
                    const src = try self.splatToNewArray(scope, val);
                    const idx = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_concat").?;
                    _ = try scope.pushInvokeBuiltin(idx, "rb_builtin_ary_concat", &.{ splat_param, src });
                } else {
                    // When the splat is last, the coerced Array can flow straight through
                    // (no mutation follows). When args trail it, fold them onto a fresh
                    // mutable dup, so `splatToNewArray` (not `coerceToArray`) is required.
                    splat_param = if (i == args.len - 1)
                        try self.coerceToArray(scope, val)
                    else
                        try self.splatToNewArray(scope, val);
                    try params.append(self.allocator, splat_param);
                    flags.has_splat = true;
                }
                if (last) |l| l.* = val;
            } else if (c.PM_NODE_TYPE(arg) == c.PM_KEYWORD_HASH_NODE) {
                // `foo(a: 1, b: 2)`: a trailing keyword hash. Prism only ever emits
                // it last.
                if (i != args.len - 1) return self.notImplemented(arg, "keyword arguments before the last argument");
                if (flags.has_splat) {
                    // `foo(*a, **h)`: the keyword values fold onto the end of the splat
                    // Array instead of riding as arguments of their own. The VM expands
                    // that Array into the argument slots and the callee reads keywords
                    // off the end of what landed, so the convention is unchanged — only
                    // where the values are staged is.
                    var kw_params: std.ArrayList(*Insn) = .empty;
                    defer kw_params.deinit(self.allocator);
                    flags.kw_names = try self.compileKeywordArguments(scope, @ptrCast(@alignCast(arg)), &kw_params, flags);
                    const idx = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_push").?;
                    for (kw_params.items) |kv| {
                        _ = try scope.pushInvokeBuiltin(idx, "rb_builtin_ary_push", &.{ splat_param, kv });
                    }
                } else {
                    flags.kw_names = try self.compileKeywordArguments(scope, @ptrCast(@alignCast(arg)), &params, flags);
                }
            } else if (flags.has_splat) {
                const val = try self.compileNode(scope, arg);
                const idx = comptime primitive.indexOf(&primitive.table, "rb_builtin_ary_push").?;
                _ = try scope.pushInvokeBuiltin(idx, "rb_builtin_ary_push", &.{ splat_param, val });
                if (last) |l| l.* = val;
            } else {
                const val = try self.compileNode(scope, arg);
                try params.append(self.allocator, val);
                if (last) |l| l.* = val;
            }
        }

        return params;
    }

    fn compileKeywordArguments(
        cc: *Compiler,
        scope: *Scope,
        node: *const c.pm_keyword_hash_node_t,
        params: *std.ArrayList(*Insn),
        flags: *ir.CallFlags,
    ) ![]const []const u8 {
        const elements = node.*.elements.nodes[0..node.*.elements.size];

        // `foo(**h)`: the Hash goes straight through, no copy per call.
        if (elements.len == 1 and c.PM_NODE_TYPE(elements[0]) == c.PM_ASSOC_SPLAT_NODE) {
            const splat: *const c.pm_assoc_splat_node_t = @ptrCast(@alignCast(elements[0]));
            // A bare `**` passes on the method's anonymous keyword rest.
            const raw_kw = if (splat.*.value) |value| try cc.compileNode(scope, value) else try cc.anonymousParam(scope, elements[0], "**");
            const kw = if (splat.*.value != null) try cc.coerceVia(scope, raw_kw, .hash, "coerce_to_kwsplat") else raw_kw;
            try params.append(cc.allocator, kw);
            flags.has_kwsplat = true;
            return &.{};
        }

        // `foo(a: 1, **h)` / `foo(**h, **g)` / `foo(1 => 2)`: one Hash built here
        // instead, in written order so later keys win. A non-Symbol key has no name to
        // sort by, so it goes this way too. `hset` and the merge primitive are both
        // unredefinable, so a monkey patch cannot change what the call passes.
        const mixed = for (elements) |elem| {
            if (c.PM_NODE_TYPE(elem) == c.PM_ASSOC_SPLAT_NODE) break true;
            const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(elem));
            if (c.PM_NODE_TYPE(assoc.*.key) != c.PM_SYMBOL_NODE) break true;
        } else false;
        if (mixed) {
            const size = try scope.pushLoadi(elements.len);
            var built = try scope.pushNewHash(size);
            for (elements) |e| {
                switch (c.PM_NODE_TYPE(e)) {
                    c.PM_ASSOC_NODE => {
                        const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(e));
                        const key = try cc.compileNode(scope, assoc.*.key);
                        const value = try cc.compileNode(scope, assoc.*.value);
                        // A key whose `hash`/`eql?` may run Ruby inserts as a call.
                        if (heap_ssa.isSafeHashKey(key)) {
                            try scope.pushHset(built, key, value);
                        } else {
                            try scope.pushCset(built, key, value);
                        }
                    },
                    c.PM_ASSOC_SPLAT_NODE => {
                        const splat: *const c.pm_assoc_splat_node_t = @ptrCast(@alignCast(e));
                        const raw_other = if (splat.*.value) |value| try cc.compileNode(scope, value) else try cc.anonymousParam(scope, e, "**");
                        const other = if (splat.*.value != null) try cc.coerceVia(scope, raw_other, .hash, "coerce_to_kwsplat") else raw_other;
                        const idx = comptime primitive.indexOf(&primitive.table, "rb_builtin_kwsplat_merge").?;
                        built = try scope.pushInvokeBuiltin(idx, "rb_builtin_kwsplat_merge", &.{ built, other });
                    },
                    else => return cc.notImplemented(e, null),
                }
            }
            try params.append(cc.allocator, built);
            flags.has_kwsplat = true;
            return &.{};
        }

        const Pair = struct { name: []const u8, value: *Insn };
        const pairs = try cc.allocator.alloc(Pair, elements.len);
        defer cc.allocator.free(pairs);

        for (elements, pairs) |elem, *pair| {
            if (c.PM_NODE_TYPE(elem) != c.PM_ASSOC_NODE) return cc.notImplemented(elem, null);
            const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(elem));
            const key: *const c.pm_symbol_node_t = @ptrCast(@alignCast(assoc.*.key));
            pair.* = .{
                .name = prism.Prism.unwrapSymbol(key),
                .value = try cc.compileNode(scope, assoc.*.value),
            };
        }

        const Ctx = struct {
            fn lessThan(_: void, a: Pair, b: Pair) bool {
                return std.mem.lessThan(u8, a.name, b.name);
            }
        };
        std.mem.sort(Pair, pairs, {}, Ctx.lessThan);

        const names = try scope.arena.allocator().alloc([]const u8, pairs.len);
        for (pairs, names) |pair, *slot| {
            slot.* = pair.name;
            try params.append(cc.allocator, pair.value);
        }
        return names;
    }

    fn coerceToBlock(cc: *Compiler, scope: *Scope, value: *Insn) !*Insn {
        const passes: TypeSet = .initMany(&.{ .block, .nil });
        const already = try scope.newBlock();
        const coerce = try scope.newBlock();
        const merge = try scope.newBlock();
        try scope.pushCond(try scope.pushIsTypeSet(value, passes, null), already, coerce);
        try scope.sealBlock(already);
        try scope.sealBlock(coerce);

        scope.setCurrentBlock(already);
        try scope.pushJump(merge);

        scope.setCurrentBlock(coerce);
        const fcore = try scope.pushLoadFrozenCore();
        const coerced = try scope.pushCall(fcore, "coerce_to_block", &.{value});
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
        var params: std.ArrayList(*Insn) = .empty;
        try params.appendSlice(cc.allocator, &.{ value, coerced });
        return try scope.pushGuardType(try scope.pushPhi(params), passes);
    }

    fn coerceToArray(cc: *Compiler, scope: *Scope, value: *Insn) !*Insn {
        return cc.coerceVia(scope, value, .array, "coerce_to_a");
    }

    /// `value` if it is already an `atom`, otherwise what the FrozenCore method
    /// `helper` converts it to, which has to be one.
    fn coerceVia(cc: *Compiler, scope: *Scope, value: *Insn, atom: Atom, helper: []const u8) !*Insn {
        const already = try scope.newBlock();
        const coerce = try scope.newBlock();
        const merge = try scope.newBlock();
        try scope.pushCond(try scope.pushIsType(value, atom), already, coerce);
        try scope.sealBlock(already);
        try scope.sealBlock(coerce);

        scope.setCurrentBlock(already);
        try scope.pushJump(merge);

        scope.setCurrentBlock(coerce);
        const fcore = try scope.pushLoadFrozenCore();
        const coerced = try scope.pushCall(fcore, helper, &.{value});
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
        // Phi operands follow predecessor order: `already` (value), then `coerce`.
        var params: std.ArrayList(*Insn) = .empty;
        try params.appendSlice(cc.allocator, &.{ value, coerced });
        // Both arms yield an `atom`, but the lattice only sees the phi as `top`
        // (the coerce arm is an opaque call). Assert the result back to it.
        return try scope.pushGuardType(try scope.pushPhi(params), .initOne(atom));
    }

    /// Coerce a splat source to a *fresh, mutable* Array — CRuby's `splatarray true`,
    /// for `[*foo]` (and multiple assignment). The difference from `coerceToArray`
    /// is that *both* arms have to produce an Array nothing else holds. `Array#to_a`
    /// returns self, so an existing Array (frozen or not) must be duped; and a `to_a`
    /// on any other object may hand back an Array it keeps — `coerce_to_a` fabricates
    /// one only for an object with no `to_a` at all. Either way the new literal would
    /// otherwise alias, and mutate, its source.
    fn splatToNewArray(cc: *Compiler, scope: *Scope, value: *Insn) !*Insn {
        const already = try scope.newBlock();
        const coerce = try scope.newBlock();
        const merge = try scope.newBlock();
        try scope.pushCond(try scope.pushIsType(value, .array), already, coerce);
        try scope.sealBlock(already);
        try scope.sealBlock(coerce);

        // Already an Array: dup it so the literal owns a distinct, mutable copy.
        scope.setCurrentBlock(already);
        const duped = try scope.pushDup(value, .array);
        try scope.pushJump(merge);

        scope.setCurrentBlock(coerce);
        const fcore = try scope.pushLoadFrozenCore();
        const coerced = try scope.pushDup(try scope.pushCall(fcore, "coerce_to_a", &.{value}), .array);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
        // Predecessor order: `already` (duped) first, then `coerce`.
        var arr_params: std.ArrayList(*Insn) = .empty;
        try arr_params.appendSlice(cc.allocator, &.{ duped, coerced });
        return try scope.pushGuardType(try scope.pushPhi(arr_params), .initOne(.array));
    }

    fn spillLocals(cc: *Compiler, scope: *Scope) !void {
        _ = cc;
        scope.locals_in_env = true;
        var ep: ?*Insn = null;
        for (scope.local_vars, 0..) |lv, i| {
            if (scope.isEnvResident(lv)) continue;
            const env = ep orelse blk: {
                const e = try scope.pushGetEp(0);
                ep = e;
                break :blk e;
            };
            const v = try scope.readVariable(lv, scope.currentBlock());
            try scope.pushSetLocal(env, @intCast(i), v);
        }
    }

    const BlockLabel = struct {
        name: []const u8,
        qualify_owner: bool,
        block_level: u8,
    };

    /// `block in foo`, or `block (2 levels) in foo` for a block nested in another.
    fn blockLabelInfo(mem: std.mem.Allocator, parent: ?*Scope) !BlockLabel {
        var levels: usize = 1;
        var home = parent orelse return .{ .name = "block", .qualify_owner = false, .block_level = 1 };
        while (home.is_block and !home.is_eval) : (levels += 1) home = home.parent orelse break;
        levels += home.block_level;
        const base = if (home.block_level > 0)
            if (std.mem.indexOf(u8, home.name, " in ")) |sep| home.name[sep + 4 ..] else home.name
        else
            home.name;
        const level_u8: u8 = @intCast(@min(levels, std.math.maxInt(u8)));
        const name = if (levels == 1)
            try std.fmt.allocPrint(mem, "block in {s}", .{base})
        else
            try std.fmt.allocPrint(mem, "block ({d} levels) in {s}", .{ levels, base });
        return .{
            .name = name,
            .qualify_owner = home.is_method or home.qualify_owner,
            .block_level = level_u8,
        };
    }

    fn escapesEnvironment(name: []const u8) bool {
        for ([_][]const u8{ "binding", "eval", "instance_eval", "class_eval", "module_eval" }) |n| {
            if (std.mem.eql(u8, name, n)) return true;
        }
        return false;
    }

    /// A call that may hand out this frame's locals: they go to the env now, and
    /// stay there so a binding or a block made by the eval sees later writes too.
    fn prepareEscapeSite(cc: *Compiler, scope: *Scope) !void {
        scope.locals_escape = true;
        scope.markAllCaptured();
        var s = scope;
        while (s.is_block) {
            s = s.parent orelse break;
            s.markAllCaptured();
        }
        try cc.spillLocals(scope);
    }

    /// Reload each defined local from its env slot after a call-with-block, and
    /// route later reads at the reloaded value. The set matches `spillLocals`:
    /// the call adds no locals and removes no defs. A fresh `get_ep 0` rather than
    /// one saved across the call — the base is frame-invariant, so recomputing it
    /// is cheaper than keeping a register live over the call.
    fn reloadLocals(cc: *Compiler, scope: *Scope) !void {
        _ = cc;
        var ep: ?*Insn = null;
        for (scope.local_vars, 0..) |v, i| {
            if (!scope.hasDef(v)) continue;
            const env = ep orelse blk: {
                const e = try scope.pushGetEp(0);
                ep = e;
                break :blk e;
            };
            const r = try scope.pushGetLocal(env, @intCast(i));
            try scope.bindVariable(v, scope.currentBlock(), r);
        }
    }

    fn compileXStringNode(self: *Compiler, scope: *Scope, node: *const c.pm_x_string_node_t) !*Insn {
        const str = try self.compileStaticString(scope, @ptrCast(node));
        // A backtick literal is a funcall, so a private `` ` `` is reachable from it.
        return try scope.pushSelfCall("`", &.{str}, null, .{ .self_call = true });
    }

    fn compileInterpolatedXStringNode(self: *Compiler, scope: *Scope, node: *const c.pm_interpolated_x_string_node_t) !*Insn {
        const cmd = try self.compileInterpolationParts(scope, node.*.parts.nodes[0..node.*.parts.size]);
        return try scope.pushSelfCall("`", &.{cmd}, null, .{ .self_call = true });
    }

    fn compileYieldNode(cc: *Compiler, scope: *Scope, node: *const c.pm_yield_node_t) !*Insn {
        // Prism leaves this to the compiler when parsing an `eval`.
        var owner = scope;
        var levels: u16 = 0;
        while (owner.is_block) : (levels += 1) owner = owner.parent orelse break;
        if (!owner.is_method) return cc.syntaxError(@ptrCast(node), "Invalid yield");
        try scope.noteOuter("yield", levels, false);

        var params: std.ArrayList(*Insn) = .empty;
        defer params.deinit(cc.allocator);
        var splat = false;
        var kwsplat = false;

        if (node.*.arguments) |argnode| {
            const arg_size = argnode.*.arguments.size;
            const args = argnode.*.arguments.nodes[0..arg_size];

            for (args) |arg| {
                if (c.PM_NODE_TYPE(arg) == c.PM_SPLAT_NODE) splat = true;
            }
            if (splat) {
                var flags: ir.CallFlags = .{};
                params = try cc.compileArgumentsFrom(scope, argnode, &flags, 0, null);
                if (flags.has_forward) {
                    return cc.notImplemented(@ptrCast(node), "`yield` with forwarding arguments");
                }
                kwsplat = flags.has_kwsplat;
            } else {
                for (args) |arg| {
                    if (c.PM_NODE_TYPE(arg) == c.PM_KEYWORD_HASH_NODE) {
                        kwsplat = true;
                    }
                    try params.append(cc.allocator, (try cc.compileNode(scope, arg)));
                }
            }
        }

        const blk = try scope.pushCheckBlock(try scope.pushLoadBlock());
        const blk_self = try scope.pushBlockSelf(blk);
        return try scope.pushInvokeBlock(blk, blk_self, params.items, false, splat, kwsplat);
    }

    fn compileClassNode(cc: *Compiler, scope: *Scope, node: *const c.pm_class_node_t) !*Insn {
        const cref = try scope.pushLoadCref();

        const path = node.*.constant_path;
        const cbase = switch (c.PM_NODE_TYPE(path)) {
            c.PM_CONSTANT_READ_NODE => cref,
            c.PM_CONSTANT_PATH_NODE => blk: {
                const cast: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(path));
                break :blk if (cast.*.parent) |parent|
                    try cc.compileNode(scope, parent)
                else
                    try scope.pushLoadRootCbase();
            },
            else => return cc.notImplemented(path, "a class name of this kind"),
        };

        const superclass = if (node.*.superclass) |sup|
            try cc.compileNode(scope, sup)
        else
            try scope.pushLoadNil();

        const class_name = cc.stringFromId(node.*.name);

        const saved_path = cc.lexical_path;
        defer cc.lexical_path = saved_path;
        const saved_self_class = cc.enclosing_self_class;
        defer cc.enclosing_self_class = saved_self_class;
        cc.lexical_path = try cc.nestedPath(path);
        cc.enclosing_self_class = cc.lexical_path;
        const final = cc.taggedFinal(@ptrCast(node));
        const saved_final = cc.enclosing_final;
        defer cc.enclosing_final = saved_final;
        cc.enclosing_final = final;

        const saved_self_type = cc.enclosing_self_type;
        defer cc.enclosing_self_type = saved_self_type;
        // By the whole path: a `Liquid::String` is no String. The receiver-side map,
        // too: `typeSetForRbsName` also knows result-only names (`Rational` is
        // `.object`, which says nothing about its methods' self).
        cc.enclosing_self_type = if (cc.lexical_path) |p| type_lattice.typeSetForClassName(p) else null;

        const saved_ivar_decls = cc.enclosing_ivar_decls;
        defer cc.enclosing_ivar_decls = saved_ivar_decls;
        const saved_type_params = cc.enclosing_type_params;
        defer cc.enclosing_type_params = saved_type_params;
        const saved_type_constraints = cc.enclosing_type_constraints;
        defer cc.enclosing_type_constraints = saved_type_constraints;
        var ivar_arena: std.heap.ArenaAllocator = .init(cc.allocator);
        defer ivar_arena.deinit();
        const type_params = try cc.classTypeParams(ivar_arena.allocator(), @ptrCast(node));
        cc.enclosing_type_params = type_params.names;
        cc.enclosing_type_constraints = type_params.constraints;
        cc.enclosing_ivar_decls = try cc.collectIvarDecls(ivar_arena.allocator(), node.*.body);

        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const class_scope = try cc.compileScopeNode(scope, &scope_node);
        // How the body tells the runtime its class is final.
        if (final) class_scope.lock = .final;
        const body_cfg = try class_scope.cfg(cc.allocator);

        const def_insn = try scope.pushDefineClass(cbase, class_name, cref, superclass, body_cfg);
        return try cc.handleClassJump(scope, class_scope, def_insn);
    }

    const DefinedExits = struct {
        merge: ?*BasicBlock = null,
        nils: std.ArrayList(*Insn) = .empty,
    };

    fn compileDefinedNode(cc: *Compiler, scope: *Scope, node: *const c.pm_defined_node_t) !*Insn {
        if (definedRunsReceiver(node.*.value)) return try cc.compileGuardedDefined(scope, node.*.value);
        return try cc.compileDefinedValue(scope, node.*.value);
    }

    fn definedRunsReceiver(value: *const c.pm_node_t) bool {
        if (value.*.type != c.PM_CALL_NODE) return false;
        const call: *const c.pm_call_node_t = @ptrCast(@alignCast(value));
        const recv = call.*.receiver orelse return false;
        return staticDefined(recv) == null;
    }

    /// `defined?(a(1).b)`: anything the receiver raises makes the answer nil.
    fn compileGuardedDefined(cc: *Compiler, scope: *Scope, value: *const c.pm_node_t) !*Insn {
        try cc.spillLocals(scope);
        const saved = try scope.pushGetException();

        const region = try cc.openRegion(scope);
        try scope.sealBlock(region.body_entry);
        scope.handler = region.pad;
        region.body_entry.handler = region.pad;
        scope.setCurrentBlock(region.body_entry);
        const answer = try cc.compileDefinedValue(scope, value);
        try scope.pushJump(region.exit);
        scope.handler = region.outer;

        // Throws and fatal errors keep going.
        scope.setCurrentBlock(region.pad);
        const exc = try scope.pushGetException();
        try cc.reloadLocalsInPad(scope, region.pad);
        const index = comptime primitive.indexOf(&primitive.table, "rb_exc_rescuable_p").?;
        const rescuable = try scope.pushInvokeBuiltin(index, "rb_exc_rescuable_p", &.{exc});
        const swallow = try scope.newBlock();
        const past = try scope.newBlock();
        try scope.pushCond(try scope.pushTest(rescuable), swallow, past);
        try scope.sealBlock(swallow);
        try scope.sealBlock(past);
        scope.setCurrentBlock(past);
        _ = try scope.pushLeave(try scope.pushSelfCall("raise", &.{exc}, null, .{}));

        scope.setCurrentBlock(swallow);
        try scope.pushSetException(saved);
        const nil = try scope.pushLoadNil();
        try scope.pushJump(region.exit);

        try scope.sealBlock(region.exit);
        scope.setCurrentBlock(region.exit);
        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ answer, nil });
        return try scope.pushPhi(phi_params);
    }

    fn compileDefinedValue(cc: *Compiler, scope: *Scope, value: *const c.pm_node_t) !*Insn {
        var exits: DefinedExits = .{};
        const answer = try cc.compileDefinedExpr(scope, value, &exits);
        const merge = exits.merge orelse return answer;
        try scope.pushJump(merge);
        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
        try exits.nils.append(cc.allocator, answer);
        return try scope.pushPhi(exits.nils);
    }

    fn compileDefinedExpr(cc: *Compiler, scope: *Scope, value: *const c.pm_node_t, exits: *DefinedExits) !*Insn {
        if (staticDefined(value)) |answer| return try scope.pushLoadString(answer, .utf_8);
        return switch (value.*.type) {
            c.PM_CONSTANT_PATH_NODE => blk: {
                const read: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(value));
                const parent = if (read.*.parent) |parent_node| p: {
                    try cc.definedPrecheck(scope, parent_node, exits);
                    break :p try cc.compileNode(scope, parent_node);
                } else try scope.pushLoadRootCbase();
                break :blk try scope.pushDefinedNode(parent, try scope.readSelf(), cc.stringFromId(read.*.name), .constant);
            },
            c.PM_CONSTANT_READ_NODE => blk: {
                const read: *const c.pm_constant_read_node_t = @ptrCast(@alignCast(value));
                const cref = try scope.readVariable(.cref, scope.currentBlock());
                break :blk try scope.pushDefinedNode(cref, try scope.readSelf(), cc.stringFromId(read.*.name), .constant);
            },
            c.PM_INSTANCE_VARIABLE_READ_NODE => blk: {
                const read: *const c.pm_instance_variable_read_node_t = @ptrCast(@alignCast(value));
                const self_op = try scope.readSelf();
                break :blk try scope.pushDefinedNode(self_op, self_op, cc.stringFromId(read.*.name), .ivar);
            },
            c.PM_CLASS_VARIABLE_READ_NODE => blk: {
                const read: *const c.pm_class_variable_read_node_t = @ptrCast(@alignCast(value));
                const cref = try scope.readVariable(.cref, scope.currentBlock());
                const target = try scope.pushGetCbase(cref);
                break :blk try scope.pushDefinedNode(target, target, cc.stringFromId(read.*.name), .cvar);
            },
            c.PM_GLOBAL_VARIABLE_READ_NODE => blk: {
                const read: *const c.pm_global_variable_read_node_t = @ptrCast(@alignCast(value));
                const self_op = try scope.readSelf();
                break :blk try scope.pushDefinedNode(self_op, self_op, canonicalGlobalName(cc.stringFromId(read.*.name)), .gvar);
            },
            c.PM_CALL_NODE => blk: {
                const call: *const c.pm_call_node_t = @ptrCast(@alignCast(value));
                if (call.*.block != null) return cc.notImplemented(@ptrCast(value), null);
                // CRuby checks the arguments before the receiver.
                if (call.*.arguments) |argnode| {
                    for (argnode.*.arguments.nodes[0..argnode.*.arguments.size]) |arg| {
                        try cc.definedPrecheck(scope, arg, exits);
                    }
                }
                // Only a receiverless call may reach a private method; unlike a call,
                // `defined?(self.foo)` does not.
                const recv_node = call.*.receiver orelse {
                    const self_op = try scope.readSelf();
                    break :blk try scope.pushDefinedNode(self_op, self_op, cc.stringFromId(call.*.name), .func);
                };
                try cc.definedPrecheck(scope, recv_node, exits);
                const recv = try cc.compileNode(scope, recv_node);
                const caller = try scope.readSelf();
                break :blk try scope.pushDefinedNode(recv, caller, cc.stringFromId(call.*.name), .method);
            },
            // A literal is an expression once everything in it is defined.
            c.PM_ARRAY_NODE, c.PM_HASH_NODE, c.PM_KEYWORD_HASH_NODE => blk: {
                try cc.definedPrecheckElements(scope, value, exits);
                break :blk try scope.pushLoadString("expression", .utf_8);
            },
            // `defined?(yield)` is "yield" while the method was passed a block.
            c.PM_YIELD_NODE => blk: {
                var owner = scope;
                var levels: u16 = 0;
                while (owner.is_block) : (levels += 1) owner = owner.parent orelse break;
                if (!owner.is_method) break :blk try scope.pushLoadNil();
                try scope.noteOuter("yield", levels, false);
                try cc.definedPrecheckValue(scope, try scope.pushLoadBlock(), exits);
                break :blk try scope.pushLoadString("yield", .utf_8);
            },
            // `$1`, `$&` and the rest are defined while the frame's match has them.
            c.PM_NUMBERED_REFERENCE_READ_NODE, c.PM_BACK_REFERENCE_READ_NODE => blk: {
                try cc.definedPrecheckValue(scope, try cc.compileNode(scope, value), exits);
                break :blk try scope.pushLoadString("global-variable", .utf_8);
            },
            else => return cc.notImplemented(@ptrCast(value), null),
        };
    }

    /// Leave for `exits` unless every element of the literal `node` is defined.
    fn definedPrecheckElements(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t, exits: *DefinedExits) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        const list: *const c.pm_node_list_t = switch (node.*.type) {
            c.PM_ARRAY_NODE => &@as(*const c.pm_array_node_t, @ptrCast(@alignCast(node))).*.elements,
            c.PM_HASH_NODE => &@as(*const c.pm_hash_node_t, @ptrCast(@alignCast(node))).*.elements,
            c.PM_KEYWORD_HASH_NODE => &@as(*const c.pm_keyword_hash_node_t, @ptrCast(@alignCast(node))).*.elements,
            else => unreachable,
        };
        if (list.*.size == 0) return;
        for (list.*.nodes[0..list.*.size]) |e| switch (e.*.type) {
            c.PM_SPLAT_NODE => if (@as(*const c.pm_splat_node_t, @ptrCast(@alignCast(e))).*.expression) |inner| try cc.definedPrecheck(scope, inner, exits),
            c.PM_ASSOC_SPLAT_NODE => if (@as(*const c.pm_assoc_splat_node_t, @ptrCast(@alignCast(e))).*.value) |inner| try cc.definedPrecheck(scope, inner, exits),
            c.PM_ASSOC_NODE => {
                const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(e));
                try cc.definedPrecheck(scope, assoc.*.key, exits);
                try cc.definedPrecheck(scope, assoc.*.value, exits);
            },
            c.PM_ARRAY_NODE, c.PM_HASH_NODE, c.PM_KEYWORD_HASH_NODE => try cc.definedPrecheckElements(scope, e, exits),
            else => try cc.definedPrecheck(scope, e, exits),
        };
    }

    /// The `defined?` answers known without running anything.
    fn staticDefined(node: *const c.pm_node_t) ?[]const u8 {
        return switch (node.*.type) {
            c.PM_LOCAL_VARIABLE_READ_NODE, c.PM_IT_LOCAL_VARIABLE_READ_NODE => "local-variable",
            c.PM_SELF_NODE => "self",
            c.PM_NIL_NODE => "nil",
            c.PM_TRUE_NODE => "true",
            c.PM_FALSE_NODE => "false",
            c.PM_INTEGER_NODE, c.PM_FLOAT_NODE, c.PM_STRING_NODE, c.PM_SYMBOL_NODE => "expression",
            else => null,
        };
    }

    /// Leave for `exits` unless `node` is defined.
    fn definedPrecheck(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t, exits: *DefinedExits) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        if (staticDefined(node) != null) return;
        try cc.definedPrecheckValue(scope, try cc.compileDefinedExpr(scope, node, exits), exits);
    }

    /// Leave for `exits`, answering nil, when `answer` is nil.
    fn definedPrecheckValue(cc: *Compiler, scope: *Scope, answer: *Insn, exits: *DefinedExits) !void {
        const merge = exits.merge orelse blk: {
            const b = try scope.newBlock();
            exits.merge = b;
            break :blk b;
        };
        const defined = try scope.newBlock();
        const undefined_ = try scope.newBlock();
        try scope.pushCond(answer, defined, undefined_);
        try scope.sealBlock(defined);
        try scope.sealBlock(undefined_);

        scope.setCurrentBlock(undefined_);
        try scope.pushJump(merge);
        try exits.nils.append(cc.allocator, answer);

        scope.setCurrentBlock(defined);
    }

    fn compileElseNode(cc: *Compiler, scope: *Scope, node: *const c.pm_else_node_t) !*Insn {
        if (node.*.statements) |stmt| {
            return cc.compileNode(scope, @ptrCast(stmt));
        } else {
            return try scope.pushLoadNil();
        }
    }

    /// Sort keyword parameters by name. Both the caller and the callee sort with this
    /// key, so a keyword ends up in the same argument slot on each side.
    fn keywordParamLessThan(cc: *Compiler, a: [*c]c.pm_node_t, b: [*c]c.pm_node_t) bool {
        const ka: *const c.pm_required_keyword_parameter_node_t = @ptrCast(@alignCast(a));
        const kb: *const c.pm_required_keyword_parameter_node_t = @ptrCast(@alignCast(b));
        return std.mem.lessThan(u8, cc.stringFromId(ka.*.name), cc.stringFromId(kb.*.name));
    }

    /// One optional parameter's branch: bind the caller's value when `passed` says the
    /// argument arrived, otherwise run `default`. Leaves the scope on the merge block,
    /// so a chain of these threads straight through. Shared by the positional and the
    /// keyword chain.
    fn compileOptionalBranch(
        cc: *Compiler,
        scope: *Scope,
        v: Var,
        raw: *Insn,
        passed: *Insn,
        default: [*c]c.pm_node_t,
    ) !void {
        const given_entry = try scope.newBlock();
        const default_entry = try scope.newBlock();
        const merge = try scope.newBlock();

        try scope.pushCond(passed, given_entry, default_entry);
        try scope.sealBlock(given_entry);
        try scope.sealBlock(default_entry);

        scope.setCurrentBlock(given_entry);
        try scope.writeVariable(v, given_entry, raw);
        try scope.pushJump(merge);

        scope.setCurrentBlock(default_entry);
        const value = try cc.compileNode(scope, default);
        // A default can terminate its own block (`b = return 1`), in which case it has
        // already filled it — same check `compileIfNode` makes.
        if (!scope.currentBlock().isTerminated()) {
            try scope.writeVariable(v, scope.currentBlock(), value);
            try scope.pushJump(merge);
        }

        // Nobody else can jump to the merge, so the phi reading `name` back has both
        // arms in hand.
        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
    }

    fn compileScopeNode(cc: *Compiler, parent: ?*Scope, node: *const prism.pm_scope_node_t) !*Scope {
        var opt_slots: []const *Insn = &.{};
        // `def foo(b: 1)`'s optional keywords, in source order with the slot each one
        // was sorted into: the defaults run left to right as written, the slots do not.
        const KwOptional = struct { node: *const c.pm_optional_keyword_parameter_node_t, raw: *Insn };
        var opt_kws: []const KwOptional = &.{};
        var requireds_list: ?*const c.pm_node_list_t = null;
        var keywords_list: ?*const c.pm_node_list_t = null;
        var posts_list: ?*const c.pm_node_list_t = null;

        const parameters_node: ?*const c.pm_parameters_node_t = if (node.*.parameters) |params|
            switch (c.PM_NODE_TYPE(params)) {
                c.PM_PARAMETERS_NODE => @ptrCast(@alignCast(params)),
                // A block's `|x, y|` — a wrapper whose `parameters` is the same
                // ParametersNode a `def` carries (null for `{ || }`).
                c.PM_BLOCK_PARAMETERS_NODE => blk: {
                    const cast: *const c.pm_block_parameters_node_t = @ptrCast(@alignCast(params));
                    break :blk @ptrCast(cast.*.parameters);
                },
                c.PM_NUMBERED_PARAMETERS_NODE, c.PM_IT_PARAMETERS_NODE => null,
                else => return cc.notImplemented(params, "parameters of this kind"),
            }
        else
            null;
        const implicit_names: []const []const u8 = if (node.*.parameters) |params| switch (c.PM_NODE_TYPE(params)) {
            c.PM_NUMBERED_PARAMETERS_NODE => numbered_param_names[0..@as(*const c.pm_numbered_parameters_node_t, @ptrCast(@alignCast(params))).*.maximum],
            c.PM_IT_PARAMETERS_NODE => &.{implicit_it},
            else => &.{},
        } else &.{};

        const ast_node = node.*.ast_node;

        // A program node with a parent is an inlined `eval` string's body.
        const eval_body = c.PM_NODE_TYPE(ast_node) == c.PM_PROGRAM_NODE and parent != null;

        var label_arena: std.heap.ArenaAllocator = .init(cc.allocator);
        defer label_arena.deinit();
        var qualify_owner = false;
        var block_level: u8 = 0;
        const scope_name: []const u8 = switch (c.PM_NODE_TYPE(ast_node)) {
            c.PM_PROGRAM_NODE => blk: {
                if (eval_body) {
                    if (parent) |p| if (!std.mem.eql(u8, p.name, "eval-outer")) {
                        qualify_owner = p.is_method or p.qualify_owner;
                        block_level = p.block_level;
                        break :blk p.name;
                    };
                    break :blk "eval";
                }
                break :blk cc.top_label;
            },
            c.PM_DEF_NODE => blk: {
                qualify_owner = true;
                const cast: *const c.pm_def_node_t = @ptrCast(@alignCast(ast_node));
                break :blk cc.stringFromId(cast.*.name);
            },
            c.PM_CLASS_NODE => blk: {
                const cast: *const c.pm_class_node_t = @ptrCast(@alignCast(ast_node));
                break :blk try std.fmt.allocPrint(label_arena.allocator(), "<class:{s}>", .{cc.stringFromId(cast.*.name)});
            },
            c.PM_MODULE_NODE => blk: {
                const cast: *const c.pm_module_node_t = @ptrCast(@alignCast(ast_node));
                break :blk try std.fmt.allocPrint(label_arena.allocator(), "<module:{s}>", .{cc.stringFromId(cast.*.name)});
            },
            c.PM_BLOCK_NODE, c.PM_FOR_NODE, c.PM_POST_EXECUTION_NODE, c.PM_LAMBDA_NODE => blk: {
                const info = try blockLabelInfo(label_arena.allocator(), parent);
                qualify_owner = info.qualify_owner;
                block_level = info.block_level;
                break :blk info.name;
            },
            c.PM_SINGLETON_CLASS_NODE => "singleton class",
            else => return cc.notImplemented(ast_node, "a scope of this kind"),
        };

        // A `TypeSet` rather than a `Layout`: `@rbs self: Integer` has no layout
        // to name, and `Integer` becomes more than one atom once bignum lands.
        const self_types: ?TypeSet = if (cc.builtin_table) |_|
            switch (c.PM_NODE_TYPE(ast_node)) {
                c.PM_PROGRAM_NODE => if (eval_body) cc.method_self_type else .initOne(.object),
                c.PM_DEF_NODE => blk: {
                    if (prism.annotatedSelfType(cc.parser, ast_node)) |self_type|
                        break :blk type_lattice.typeSetForRbsName(self_type);
                    const def_node: *const c.pm_def_node_t = @ptrCast(@alignCast(ast_node));
                    break :blk if (def_node.*.receiver == null) cc.enclosing_self_type else null;
                },
                c.PM_CLASS_NODE => .initOne(.class),
                c.PM_MODULE_NODE => .initOne(.module),
                c.PM_BLOCK_NODE, c.PM_FOR_NODE, c.PM_POST_EXECUTION_NODE => cc.method_self_type,
                c.PM_LAMBDA_NODE => null,
                c.PM_SINGLETON_CLASS_NODE => .initOne(.class),
                else => null,
            }
        else
            null;
        const self_class: ?[]const u8 = if (c.PM_NODE_TYPE(ast_node) == c.PM_DEF_NODE) blk: {
            if (cc.builtin_table != null) if (prism.annotatedSelfType(cc.parser, ast_node)) |self_type| break :blk self_type;
            const def_node: *const c.pm_def_node_t = @ptrCast(@alignCast(ast_node));
            break :blk if (def_node.*.receiver == null) cc.enclosing_self_class else null;
        } else null;

        const saved_self_type = cc.enclosing_self_type;
        defer cc.enclosing_self_type = saved_self_type;
        const saved_self_class = cc.enclosing_self_class;
        defer cc.enclosing_self_class = saved_self_class;
        const saved_lexical_known = cc.lexical_known;
        defer cc.lexical_known = saved_lexical_known;
        switch (c.PM_NODE_TYPE(ast_node)) {
            c.PM_BLOCK_NODE, c.PM_LAMBDA_NODE, c.PM_FOR_NODE, c.PM_POST_EXECUTION_NODE => {
                cc.enclosing_self_type = null;
                cc.enclosing_self_class = null;
                cc.lexical_known = false;
            },
            // A top-level `def` is a method on `Object`.
            c.PM_PROGRAM_NODE => if (!eval_body and cc.builtin_table == null) {
                cc.enclosing_self_class = "Object";
            },
            else => {},
        }

        const saved_method_self_type = cc.method_self_type;
        defer cc.method_self_type = saved_method_self_type;
        const saved_method_ivar_decls = cc.method_ivar_decls;
        defer cc.method_ivar_decls = saved_method_ivar_decls;
        const saved_method_type_params = cc.method_type_params;
        defer cc.method_type_params = saved_method_type_params;
        switch (c.PM_NODE_TYPE(ast_node)) {
            c.PM_BLOCK_NODE, c.PM_LAMBDA_NODE, c.PM_FOR_NODE, c.PM_POST_EXECUTION_NODE => {},
            c.PM_DEF_NODE => {
                const def_node: *const c.pm_def_node_t = @ptrCast(@alignCast(ast_node));
                cc.method_self_type = self_types;
                const instance = def_node.*.receiver == null;
                cc.method_ivar_decls = if (instance) cc.enclosing_ivar_decls else &.{};
                cc.method_type_params = if (instance) cc.enclosing_type_params else &.{};
            },
            else => if (!eval_body) {
                cc.method_self_type = null;
                cc.method_ivar_decls = &.{};
                cc.method_type_params = &.{};
            },
        }

        // Parameters lead the table in declaration order, which is how
        // `parameters` finds their names; the body's own locals follow.
        var local_list: std.ArrayList(Local) = .empty;
        defer local_list.deinit(cc.allocator);
        if (parameters_node) |params| try cc.appendParamLocals(&local_list, params);
        for (implicit_names) |name| {
            const id = if (name.ptr == implicit_it.ptr) 0 else c.pm_parser_constant_find(cc.parser, name.ptr, name.len);
            try local_list.append(cc.allocator, .{ .name = name, .id = id });
        }
        const param_locals = local_list.items.len;
        if (node.*.locals.size > 0) {
            ids: for (node.*.locals.ids[0..node.*.locals.size]) |id| {
                for (local_list.items[0..param_locals]) |l| if (l.id == id) continue :ids;
                try local_list.append(cc.allocator, .{ .name = cc.stringFromId(id), .id = id });
            }
        }
        const locals: []const Local = local_list.items;

        const scope = try Scope.init(cc.allocator, cc.scope_ids, scope_name, parent, locals);
        errdefer scope.deinit();
        scope.name = try scope.arena.allocator().dupe(u8, scope_name);
        scope.parser = cc.parser;
        scope.is_lambda = c.PM_NODE_TYPE(ast_node) == c.PM_LAMBDA_NODE;
        scope.is_for = c.PM_NODE_TYPE(ast_node) == c.PM_FOR_NODE;
        scope.is_post_execution = c.PM_NODE_TYPE(ast_node) == c.PM_POST_EXECUTION_NODE;
        scope.is_block = c.PM_NODE_TYPE(ast_node) == c.PM_BLOCK_NODE or scope.is_lambda or eval_body or scope.is_for or scope.is_post_execution;
        scope.is_method = c.PM_NODE_TYPE(ast_node) == c.PM_DEF_NODE;
        scope.qualify_owner = qualify_owner;
        scope.block_level = block_level;
        scope.is_eval = eval_body;
        scope.arity.lambda = scope.is_lambda;
        scope.trusted = cc.builtin_table != null;
        scope.sealed = cc.sealed;
        scope.record_passes = cc.record_passes;
        if (cc.builtin_table == null) scope.self_class = switch (c.PM_NODE_TYPE(ast_node)) {
            c.PM_PROGRAM_NODE => if (eval_body) null else "Object",
            c.PM_DEF_NODE => self_class,
            else => null,
        };
        try scope.sealBlock(scope.currentBlock());
        cc.scope_ids += 1;

        scope.origins = cc.origins;
        scope.type_error_out = &cc.raw_type_error;
        scope.current_origin = try cc.originOf(ast_node);

        // A `for` body takes each element as a block takes `|x|`.
        const for_value = if (scope.is_for) blk: {
            scope.arity.required = 1;
            break :blk try scope.pushGetParam(1);
        } else null;
        const binding_param = if (eval_body and cc.eval_binding) blk: {
            cc.eval_binding = false;
            scope.arity.required = 1;
            break :blk try scope.pushGetParam(1);
        } else null;

        const param_base: usize = 1;

        var destructures: std.ArrayList(struct { node: *const c.pm_multi_target_node_t, value: *Insn }) = .empty;
        defer destructures.deinit(cc.allocator);
        var bound: std.ArrayList(Var) = .empty;
        defer bound.deinit(cc.allocator);

        if (implicit_names.len > 0) {
            scope.arity = .{
                .required = @intCast(implicit_names.len),
                .lambda = scope.is_lambda,
            };
            const req_names = try scope.arena.allocator().alloc([]const u8, implicit_names.len);
            const req_vars = try scope.arena.allocator().alloc(Var, implicit_names.len);
            for (0..implicit_names.len) |i| {
                const value = try scope.pushGetParam(i + param_base);
                req_names[i] = scope.locals[i];
                req_vars[i] = scope.local_vars[i];
                try cc.bindParam(scope, &bound, req_vars[i], value);
            }
            scope.required_names = req_names;
            scope.required_vars = req_vars;
        }

        if (parameters_node) |params| {
            requireds_list = &params.*.requireds;
            keywords_list = &params.*.keywords;
            posts_list = &params.*.posts;

            const forwarding = if (params.*.keyword_rest) |kr|
                c.PM_NODE_TYPE(kr) == c.PM_FORWARDING_PARAMETER_NODE
            else
                false;
            const kwrest: ?*const c.pm_keyword_rest_parameter_node_t = if (params.*.keyword_rest) |kr| switch (c.PM_NODE_TYPE(kr)) {
                c.PM_FORWARDING_PARAMETER_NODE => null,
                c.PM_KEYWORD_REST_PARAMETER_NODE => @ptrCast(kr),
                else => return cc.notImplemented(kr, "a `**` parameter of this kind"),
            } else null;
            // Keywords the dispatch binds past a rest or posts, or sweeps into a `**`
            // Hash, which it does at the call boundary into fixed slots.
            const kw_tail = kwrest != null or
                (params.*.keywords.size > 0 and (params.*.rest != null or params.*.posts.size > 0));

            scope.arity = .{
                .required = @intCast(params.*.requireds.size),
                .post = @intCast(params.*.posts.size),
                .optional = @intCast(params.*.optionals.size),
                .has_rest = params.*.rest != null or forwarding,
                .forwards = forwarding,
                .lambda = scope.is_lambda,
            };

            // `nodes` is null when the list is empty (`def foo(&b)`), and
            // slicing a null [*c] pointer traps even at length zero.
            if (requireds_list) |listptr| {
                if (listptr.*.size > 0) {
                    const list = listptr.*.nodes[0..listptr.*.size];
                    const req_names = try scope.arena.allocator().alloc([]const u8, list.len);
                    const req_vars = try scope.arena.allocator().alloc(Var, list.len);
                    for (list, 0..) |param, i| {
                        const value = try scope.pushGetParam(i + param_base);
                        switch (c.PM_NODE_TYPE(param)) {
                            c.PM_REQUIRED_PARAMETER_NODE => {
                                const p: *const c.pm_required_parameter_node_t = @ptrCast(@alignCast(param));
                                req_names[i] = cc.stringFromId(p.*.name);
                                req_vars[i] = try cc.localVar(scope, p.*.name);
                                try cc.bindParam(scope, &bound, req_vars[i], value);
                            },
                            // `do |(a, b), i|`: the slot itself gets a hidden name, so a
                            // bare `super` forwards the argument as it was passed rather
                            // than the pieces. Taking it apart needs branches, so it
                            // waits until the prologue is done reading argument slots.
                            c.PM_MULTI_TARGET_NODE => {
                                req_names[i] = try std.fmt.allocPrint(scope.arena.allocator(), "%destructured{d}", .{i});
                                req_vars[i] = try scope.freshVar();
                                try scope.writeVariable(req_vars[i], scope.currentBlock(), value);
                                try destructures.append(cc.allocator, .{ .node = @ptrCast(@alignCast(param)), .value = value });
                            },
                            else => return cc.notImplemented(param, null),
                        }
                    }
                    scope.required_names = req_names;
                    scope.required_vars = req_vars;
                }
            }

            // `def foo(a, b = 1)`: read every optional's argument slot
            if (params.*.optionals.size > 0) {
                if (forwarding)
                    return cc.notImplemented(@ptrCast(params), "optional parameters with `...`");

                const list = params.*.optionals.nodes[0..params.*.optionals.size];
                const first_opt = param_base + params.*.requireds.size;

                const opt_names = try scope.arena.allocator().alloc([]const u8, list.len);
                const opt_vars = try scope.arena.allocator().alloc(Var, list.len);
                const slots = try scope.arena.allocator().alloc(*Insn, list.len);
                for (list, opt_names, opt_vars, slots, first_opt..) |onode, *name, *v, *slot, idx| {
                    if (c.PM_NODE_TYPE(onode) != c.PM_OPTIONAL_PARAMETER_NODE) {
                        return cc.notImplemented(onode, null);
                    }
                    const op: *const c.pm_optional_parameter_node_t = @ptrCast(@alignCast(onode));
                    name.* = cc.stringFromId(op.*.name);
                    v.* = try cc.localVar(scope, op.*.name);
                    slot.* = try scope.pushGetParam(idx);
                }
                scope.optional_names = opt_names;
                scope.optional_vars = opt_vars;
                opt_slots = slots;
            }

            // `def foo(a, b = 1, c)`: without a rest, the posts get slots of their own
            // after the optionals, where dispatch moves them however many optionals
            // the call filled.
            if (params.*.posts.size > 0 and params.*.rest == null) {
                const posts = params.*.posts.nodes[0..params.*.posts.size];
                const first_post = param_base + params.*.requireds.size + params.*.optionals.size;
                if (first_post + posts.len > lir.max_args) return cc.notImplemented(@ptrCast(params), "post parameters past the argument-register window");

                const post_names = try scope.arena.allocator().alloc([]const u8, posts.len);
                const post_vars = try scope.arena.allocator().alloc(Var, posts.len);
                for (posts, post_names, post_vars, first_post..) |pnode, *name, *v, idx| {
                    if (c.PM_NODE_TYPE(pnode) != c.PM_REQUIRED_PARAMETER_NODE) return cc.notImplemented(pnode, null);
                    const pp: *const c.pm_required_parameter_node_t = @ptrCast(@alignCast(pnode));
                    name.* = cc.stringFromId(pp.*.name);
                    v.* = try cc.localVar(scope, pp.*.name);
                    try cc.bindParam(scope, &bound, v.*, try scope.pushGetParam(idx));
                }
                scope.post_names = post_names;
                scope.post_vars = post_vars;
            }

            const kw_first = param_base + params.*.requireds.size + params.*.optionals.size +
                (if (params.*.rest == null) params.*.posts.size else 0);

            // Keyword parameters (`def foo(a:, b: 1)`), required and optional alike:
            // both sides sort the whole set by name, so a keyword's slot is its index
            // in that sorted list.
            if (params.*.keywords.size > 0) {
                const kws = params.*.keywords.nodes[0..params.*.keywords.size];
                // Keyword binding tracks the declared set in a 64-bit mask.
                if (kws.len > 64) return cc.notImplemented(@ptrCast(params), "more than 64 keyword parameters");

                var kw_optional: u16 = 0;
                for (kws) |knode| {
                    switch (c.PM_NODE_TYPE(knode)) {
                        c.PM_REQUIRED_KEYWORD_PARAMETER_NODE => {},
                        c.PM_OPTIONAL_KEYWORD_PARAMETER_NODE => kw_optional += 1,
                        else => {
                            return cc.notImplemented(knode, null);
                        },
                    }
                }

                const first = kw_first;

                const KwNode = @typeInfo(@TypeOf(kws)).pointer.child;
                const sorted = try cc.allocator.alloc(KwNode, kws.len);
                defer cc.allocator.free(sorted);
                @memcpy(sorted, kws);
                std.mem.sort(KwNode, sorted, cc, keywordParamLessThan);

                // Every declared keyword reads its slot here in the prologue. A
                // required one binds its local right away; an optional one leaves the
                // raw value for the chain below, which is what makes `def foo(a: a)`
                // read the nil-filled local rather than an unfilled argument register.
                const kw_names = try scope.arena.allocator().alloc([]const u8, kws.len);
                const kw_vars = try scope.arena.allocator().alloc(Var, kws.len);
                const raws = try cc.allocator.alloc(*Insn, kws.len);
                defer cc.allocator.free(raws);
                var mask: u64 = 0;
                for (sorted, kw_names, kw_vars, raws, 0..) |knode, *nm, *v, *raw, i| {
                    // `name` sits at the same offset in both keyword node types, which
                    // is also what lets `keywordParamLessThan` sort them together.
                    const kp: *const c.pm_required_keyword_parameter_node_t = @ptrCast(@alignCast(knode));
                    nm.* = cc.stringFromId(kp.*.name);
                    v.* = try cc.localVar(scope, kp.*.name);
                    raw.* = try scope.pushGetParam(first + i);
                    if (c.PM_NODE_TYPE(knode) == c.PM_REQUIRED_KEYWORD_PARAMETER_NODE) {
                        if (i < 64) mask |= @as(u64, 1) << @intCast(i);
                        try scope.writeVariable(v.*, scope.currentBlock(), raw.*);
                    }
                }

                if (kw_optional > 0) {
                    const buf = try scope.arena.allocator().alloc(KwOptional, kw_optional);
                    var n: usize = 0;
                    for (kws) |knode| {
                        if (c.PM_NODE_TYPE(knode) != c.PM_OPTIONAL_KEYWORD_PARAMETER_NODE) continue;
                        var j: usize = 0;
                        while (sorted[j] != knode) j += 1;
                        buf[n] = .{ .node = @ptrCast(@alignCast(knode)), .raw = raws[j] };
                        n += 1;
                    }
                    opt_kws = buf;
                }

                scope.arity.kw_required = @intCast(kws.len - kw_optional);
                scope.arity.kw_optional = kw_optional;
                scope.arity.kw_req_mask = mask;
                scope.kw_names = kw_names;
                scope.kw_vars = kw_vars;
            }

            // `def foo(**kw)`: the Hash the dispatch swept the undeclared keywords into,
            // in the slot after the declared ones.
            if (kwrest) |kr| {
                if (kr.*.name == 0) {
                    scope.kwrest_name = "**";
                    scope.kwrest_var = try hiddenLocal(scope, "**");
                } else {
                    scope.kwrest_name = cc.stringFromId(kr.*.name);
                    scope.kwrest_var = try cc.localVar(scope, kr.*.name);
                }
                try scope.writeVariable(scope.kwrest_var.?, scope.currentBlock(), try scope.pushGetParam(kw_first + params.*.keywords.size));
                scope.arity.kw_rest = true;
            }

            // `def foo(a, *rest, z)`: gather every argument past the leading requireds
            // into one Array, then peel the trailing posts off its end; what remains is
            // the rest. `param_layout` recovers the caller's argument count; `gather_rest`
            // reads the register-resident arguments (`getparam(first..max_args-1)`, listed
            // so the allocator keeps those arg registers live) plus any stack overflow.
            const first = param_base + params.*.requireds.size + params.*.optionals.size;

            // The register-resident rest/forward arguments, emitted first: every
            // `getparam` has to sit in the entry prologue, ahead of `param_layout`,
            // so the allocator keeps those arg registers live.
            if (params.*.rest != null or forwarding) {
                if (first > lir.max_args) return cc.notImplemented(@ptrCast(params), "a `*rest` or `...` after more parameters than the argument registers hold");
                // With keywords behind it the rest is always built at the call
                // boundary, and the slots past `first` are the keywords'.
                const slots = try scope.arena.allocator().alloc(*Insn, if (kw_tail) 0 else lir.max_args - first);
                for (slots, first..) |*slot, idx| slot.* = try scope.pushGetParam(idx);

                const layout = try scope.pushParamLayout();

                if (forwarding) {
                    // `def foo(...)`: keep the args unreified for a forwarding call
                    // (repacked from the frame, no Array; reified on demand if needed).
                    scope.forward_slots = slots;
                    scope.forward_ci = layout;
                    scope.is_forwarding = true;
                    scope.forward_first = @intCast(first);
                } else {
                    // `def foo(a, *rest, z)`: gather all args past the leading requireds
                    // into one Array, then peel the trailing posts off its end.
                    // An anonymous `*`, or the implicit one in `|a,|`, binds a hidden local
                    // named `*`, which `bar(*)` and a bare `super` read it back from.
                    const rest_node = params.*.rest.?;
                    const rest_name: []const u8, const rest_var: Var = switch (c.PM_NODE_TYPE(rest_node)) {
                        c.PM_REST_PARAMETER_NODE => blk: {
                            const rp: *const c.pm_rest_parameter_node_t = @ptrCast(@alignCast(rest_node));
                            if (rp.*.name != 0) break :blk .{ cc.stringFromId(rp.*.name), try cc.localVar(scope, rp.*.name) };
                            break :blk .{ "*", try hiddenLocal(scope, "*") };
                        },
                        c.PM_IMPLICIT_REST_NODE => .{ implicit_rest, try hiddenLocal(scope, implicit_rest) },
                        else => return cc.notImplemented(rest_node, "a rest parameter of this kind"),
                    };

                    const gathered = try scope.pushGatherRest(layout, @intCast(first), slots);

                    if (params.*.posts.size > 0) {
                        const posts = params.*.posts.nodes[0..params.*.posts.size];
                        const post_names = try scope.arena.allocator().alloc([]const u8, posts.len);
                        const post_vars = try scope.arena.allocator().alloc(Var, posts.len);
                        const post_values = try scope.arena.allocator().alloc(?*Insn, posts.len);
                        @memset(post_values, null);
                        var pi = posts.len;
                        while (pi > 0) {
                            pi -= 1;
                            const popped = try scope.pushCall(gathered, "pop", &.{});
                            switch (c.PM_NODE_TYPE(posts[pi])) {
                                c.PM_REQUIRED_PARAMETER_NODE => {
                                    const pp: *const c.pm_required_parameter_node_t = @ptrCast(@alignCast(posts[pi]));
                                    post_names[pi] = cc.stringFromId(pp.*.name);
                                    post_vars[pi] = try cc.localVar(scope, pp.*.name);
                                },
                                // `|a, *, (b, c)|`: taken apart after the prologue, like a
                                // destructuring required parameter.
                                c.PM_MULTI_TARGET_NODE => {
                                    post_names[pi] = try std.fmt.allocPrint(scope.arena.allocator(), "%destructured_post{d}", .{pi});
                                    post_vars[pi] = try scope.freshVar();
                                    try destructures.append(cc.allocator, .{ .node = @ptrCast(@alignCast(posts[pi])), .value = popped });
                                },
                                else => return cc.notImplemented(posts[pi], null),
                            }
                            if (c.PM_NODE_TYPE(posts[pi]) == c.PM_REQUIRED_PARAMETER_NODE) post_values[pi] = popped else try scope.writeVariable(post_vars[pi], scope.currentBlock(), popped);
                        }
                        // Bound in declaration order: the first of a repeated `_` keeps its value.
                        for (post_vars, post_values) |v, value| if (value) |val| try cc.bindParam(scope, &bound, v, val);
                        scope.post_names = post_names;
                        scope.post_vars = post_vars;
                    }

                    scope.rest_name = rest_name;
                    scope.rest_var = rest_var;
                    try scope.writeVariable(rest_var, scope.currentBlock(), gathered);
                }
            }

            // `def foo(&b)` or `proc { |&b| }`: bind the frame's block slot to the local.
            if (params.*.block) |blk_node| {
                if (c.PM_NODE_TYPE(blk_node) == c.PM_NO_BLOCK_PARAMETER_NODE) return cc.notImplemented(blk_node, "a `&nil` parameter");
                const blk_param: *const c.pm_block_parameter_node_t = @ptrCast(@alignCast(blk_node));
                scope.arity.has_block = true;
                const blk_var = if (blk_param.*.name == 0) try hiddenLocal(scope, "&") else try cc.localVar(scope, blk_param.*.name);
                const passed = try scope.pushLoadBlockAs(false);
                try scope.writeVariable(blk_var, scope.currentBlock(), try scope.pushEscapeBlock(passed));
            }

            // `...` forwards the block too.
            if (forwarding) {
                try scope.writeVariable(.fwd_block, scope.currentBlock(), try scope.pushLoadBlock());
            }
        }

        if (self_types != null or self_class != null) {
            const types = self_types orelse TypeSet.top;
            if (!types.hasEveryAtom()) scope.self_types = types;
            scope.self_guard = if (self_class) |name| types.withClass(name) else types;
        }

        try scope.writeVariable(.cref, scope.currentBlock(), try scope.pushLoadCref());

        // `%ep` is this frame's env handle
        try scope.writeVariable(.ep, scope.currentBlock(), try scope.pushGetEp(0));

        // A block can't reach this frame's argument registers, so when one passes `...`
        // on, the args are reified here into hidden locals it can read.
        if (scope.is_forwarding and node.*.body != null and forwardsFromBlock(node.*.body.?)) {
            const gathered = try scope.pushGatherRest(scope.forward_ci.?, scope.forward_first, scope.forward_slots);
            const split = comptime primitive.indexOf(&primitive.table, "rb_forward_split_kw").?;
            const kw = try scope.pushInvokeBuiltin(split, "rb_forward_split_kw", &.{ gathered, scope.forward_ci.? });
            const blk = try scope.pushEscapeBlock(try scope.readVariable(.fwd_block, scope.currentBlock()));
            const first: u16 = @intCast(scope.locals.len);
            try scope.appendLocals(&.{ .{ .name = "%fwd_rest" }, .{ .name = "%fwd_kw" }, .{ .name = "%fwd_blk" } });
            for ([_]*Insn{ gathered, kw, blk }, first..) |val, slot| {
                try scope.writeVariable(scope.local_vars[slot], scope.currentBlock(), val);
            }
            scope.forward_env = first;
        }

        // Only parameters are bound so far, and each counts as an assignment.
        for (scope.local_vars, 0..) |v, slot| {
            if (scope.hasDef(v)) scope.noteWrite(@intCast(slot));
        }

        // Define all locals as nil up front
        for (scope.local_vars) |v| {
            if (scope.hasDef(v)) continue;
            try scope.writeVariable(v, scope.currentBlock(), try scope.pushLoadNil());
        }

        if (for_value) |v| {
            const index = @as(*const c.pm_for_node_t, @ptrCast(@alignCast(ast_node))).*.index;
            var preps: TargetPreps = .{};
            defer preps.deinit(cc.allocator);
            try cc.prepareTarget(scope, index, &preps);
            if (c.PM_NODE_TYPE(index) == c.PM_MULTI_TARGET_NODE)
                try cc.destructureParam(scope, @ptrCast(@alignCast(index)), v, &preps)
            else
                try cc.assignTarget(scope, index, v, &preps);
        }

        // Locals an `eval` defines through a binding outlive it in the binding, so
        // they live in an env the binding takes over before anything writes them.
        if (binding_param) |b| if (scope.locals.len > 0) {
            scope.markAllCaptured();
            try cc.spillLocals(scope);
            _ = try scope.pushCall(try scope.pushLoadFrozenCore(), "binding_extend", &.{b});
        };

        // Now that every local exists, take each destructuring parameter apart —
        // before the optional defaults, so a default may read what it bound.
        var no_preps: TargetPreps = .{};
        for (destructures.items) |d| try cc.destructureParam(scope, d.node, d.value, &no_preps);

        // Whether the caller filled each optional's slot, asked once for the defaults
        // and the overload checks alike. Dispatch leaves `absent` in whichever slot,
        // positional or keyword, it did not fill.
        var optionals: std.ArrayList(Optional) = .empty;
        defer optionals.deinit(cc.allocator);
        if (opt_slots.len > 0) {
            const list = parameters_node.?.*.optionals.nodes[0..opt_slots.len];
            for (list, opt_slots, scope.optional_vars) |onode, raw, v| {
                const op: *const c.pm_optional_parameter_node_t = @ptrCast(@alignCast(onode));
                try optionals.append(cc.allocator, .{ .v = v, .raw = raw, .passed = try scope.pushParamGiven(raw), .value = op.*.value });
            }
        }
        // Keyword defaults run in source order, which is not slot order: the slots
        // are sorted by name, but `def foo(b: 1, a: b + 1)` gives `a == 2`.
        for (opt_kws) |ok| {
            const v = try cc.localVar(scope, ok.node.*.name);
            try optionals.append(cc.allocator, .{ .v = v, .raw = ok.raw, .passed = try scope.pushParamGiven(ok.raw), .value = ok.node.*.value });
        }

        const declared: rbs.Annotations = if (c.PM_NODE_TYPE(ast_node) == c.PM_DEF_NODE) blk: {
            const opt_kw_names = try scope.arena.allocator().alloc([]const u8, opt_kws.len);
            for (opt_kws, opt_kw_names) |ok, *name| name.* = cc.stringFromId(ok.node.*.name);
            const declared = try cc.declaredTypes(scope, @ptrCast(@alignCast(ast_node)), opt_kw_names);
            if (cc.enclosing_final and scope.self_class != null) scope.lock = .final;
            // Before the body, whose own calls on `self` are what most often reach it.
            if (scope.lock == .final) if (scope.self_class) |class| {
                const key = try std.fmt.allocPrint(cc.allocator, "{s}#{s}", .{ class, scope_name });
                const gop = try cc.finals.getOrPut(cc.allocator, key);
                if (gop.found_existing) cc.allocator.free(key);
                const a = scope.arity;
                gop.value_ptr.* = .{
                    .ret = scope.return_check,
                    .required = if (a.optional == 0 and a.post == 0 and !a.has_rest and !a.forwards and
                        a.keywords() == 0 and !a.kw_rest) a.required else null,
                };
            };
            break :blk declared;
        } else .{};

        var overloads: Overloads = .{ .optionals = optionals.items, .positionals = opt_slots.len, .node = node };
        if (declared.shapes.len > 0 and overloads.copies(declared.shapes) <= max_overload_copies) {
            const union_ret = scope.return_check;
            try cc.checkShapes(scope, declared.shapes, overloads);
            scope.return_check = union_ret;
            return scope;
        }

        // One branch per optional: bind the caller's value if the slot was filled,
        // otherwise run the default. Late enough that `%ep` exists, so a default is
        // free to be any expression — read an earlier parameter, open a block, raise.
        for (optionals.items) |o| try cc.compileOptionalBranch(scope, o.v, o.raw, o.passed, o.value);

        // Every parameter has its value by now, a default's included.
        try cc.checkParams(scope, declared.params);
        if (declared.shapes.len > 0) {
            const done = try scope.newBlock();
            overloads.done = done;
            try cc.checkShapes(scope, declared.shapes, overloads);
            try scope.sealBlock(done);
            scope.setCurrentBlock(done);
        }

        if (c.PM_NODE_TYPE(ast_node) == c.PM_CLASS_NODE and cc.enclosing_type_params.len > 0) {
            const names = try scope.pushNewArray(try scope.pushLoadi(cc.enclosing_type_params.len));
            for (cc.enclosing_type_params, 0..) |name, i| {
                try scope.pushAset(names, try scope.pushLoadi(i), try scope.pushLoadSymbol(name));
            }
            const params = try scope.pushNewArray(try scope.pushLoadi(2));
            try scope.pushAset(params, try scope.pushLoadi(0), names);
            try scope.pushAset(params, try scope.pushLoadi(1), try cc.typeParamConstraints(scope));
            const idx = comptime primitive.indexOf(&primitive.table, "rb_define_type_params").?;
            _ = try scope.pushInvokeBuiltin(idx, "rb_define_type_params", &.{ try scope.readSelf(), params });
        }
        if (c.PM_NODE_TYPE(ast_node) == c.PM_CLASS_NODE or c.PM_NODE_TYPE(ast_node) == c.PM_MODULE_NODE) {
            if (cc.enclosing_ivar_decls.len > 0) {
                const self_insn = try scope.readSelf();
                const def_ivar_idx = comptime primitive.indexOf(&primitive.table, "rb_define_ivar_type").?;
                for (cc.enclosing_ivar_decls) |decl| {
                    const sym = try scope.pushLoadSymbol(decl.name);
                    const atoms = try scope.pushLoadi(@intCast(decl.check.atoms.toBits()));
                    const path = if (decl.check.class) |p| try scope.pushLoadString(p, .utf_8) else try scope.pushLoadNil();
                    const param = if (decl.check.param) |i| try scope.pushLoadi(i) else try scope.pushLoadNil();
                    _ = try scope.pushInvokeBuiltin(def_ivar_idx, "rb_define_ivar_type", &.{ self_insn, sym, atoms, path, param });
                }
            }
        }

        if (node.*.body) |body| try cc.residentCapturedLocals(scope, body);

        if (scope.is_block and !eval_body) {
            const redo_target = try scope.newBlock();
            try scope.pushJump(redo_target);
            scope.setCurrentBlock(redo_target);
            scope.block_redo_target = redo_target;
        }

        const last_op = if (node.*.body) |body|
            (try cc.compileNode(scope, @ptrCast(body)))
        else
            try scope.pushLoadNil();

        if (scope.block_redo_target) |redo_target| {
            try scope.sealBlock(redo_target);
        }

        // After the body, so a shadowing class it defines is there to find.
        const is_class_body = c.PM_NODE_TYPE(ast_node) == c.PM_CLASS_NODE or c.PM_NODE_TYPE(ast_node) == c.PM_MODULE_NODE;
        if (is_class_body and cc.builtin_table == null and !scope.currentBlock().isTerminated()) {
            var names: std.ArrayList([]const u8) = .empty;
            defer names.deinit(cc.allocator);
            for (cc.enclosing_ivar_decls) |decl| for (decl.builtin_names) |n| {
                for (names.items) |seen| {
                    if (std.mem.eql(u8, seen, n)) break;
                } else try names.append(cc.allocator, n);
            };
            try checkBuiltinTypeNames(scope, names.items);
        }

        if (!scope.currentBlock().isTerminated()) _ = try scope.pushLeave(try cc.checkReturn(scope, scope, last_op));

        return scope;
    }

    fn taggedFinal(cc: *const Compiler, node: *const c.pm_node_t) bool {
        var it = prism.leadingComments(cc.parser, node);
        while (it.next()) |cm| {
            if (rbs.tagOf(cm.text) == .final) return true;
        }
        return false;
    }

    /// The rbs-inline annotations on a method. A user method's are checks: each
    /// annotated parameter's at entry, and the return type's wherever it returns.
    fn declaredTypes(cc: *Compiler, scope: *Scope, def: *const c.pm_def_node_t, opt_kw_names: []const []const u8) !rbs.Annotations {
        var comments: std.ArrayList([]const u8) = .empty;
        defer comments.deinit(cc.allocator);
        var it = prism.leadingComments(cc.parser, @ptrCast(def));
        while (it.next()) |cm| try comments.append(cc.allocator, cm.text);
        if (comments.items.len == 0) return .{};
        // Read upward from the `def`; overloads are tried in the order written.
        std.mem.reverse([]const u8, comments.items);

        // The instruction arena, which the strings have to outlive the compile in.
        const arena = scope.arena.allocator();
        const declared = try rbs.read(arena, comments.items, .{
            .requireds = scope.required_names,
            .optionals = scope.optional_names,
            .posts = scope.post_names,
            .keywords = scope.kw_names,
            .optional_keywords = opt_kw_names,
            .variadic = scope.arity.has_rest or scope.arity.kw_rest or scope.arity.forwards,
            .type_params = cc.method_type_params,
        });
        scope.lock = declared.lock;
        if (!cc.checksTypes()) return .{ .lock = declared.lock };

        for (declared.warnings) |w| try cc.addWarning(prism.lineAt(cc.parser, def.*.base.location.start), w);
        scope.param_checks = declared.params;
        scope.return_check = declared.ret;
        scope.builtin_type_names = declared.builtin_names;
        return declared;
    }

    fn checkParams(cc: *Compiler, scope: *Scope, params: []const rbs.Param) !void {
        for (params) |p| {
            // A destructured parameter has no variable of its own.
            const v = scope.paramVar(p.name) orelse continue;
            const val = try scope.readVariable(v, scope.currentBlock());
            try scope.writeVariable(v, scope.currentBlock(), try cc.checkDeclared(scope, val, p.check));
        }
    }

    /// An optional parameter, positional or keyword.
    const Optional = struct {
        v: Var,
        raw: *Insn,
        /// Whether the caller filled `raw`'s slot.
        passed: *Insn,
        value: [*c]c.pm_node_t,
    };

    /// Past this many, an overloaded method shares one body and checks what any of
    /// its overloads returns.
    const max_overload_copies = 8;

    /// How an overloaded method's checks pick a body. Without `done`, each overload the
    /// arguments pass compiles a copy of the body of its own, which knows the parameter
    /// types and return type that overload declares, and binds the defaults the call's
    /// shape needs.
    const Overloads = struct {
        /// The optional positionals, then the optional keywords in source order.
        optionals: []const Optional,
        positionals: usize,
        node: *const prism.pm_scope_node_t,
        /// The body every pick shares, after the defaults are bound.
        done: ?*BasicBlock = null,

        const Split = struct { optional: usize, at: usize };

        /// Where `shapes`, which share the prefix the branches so far took, split next:
        /// first by the count of optional positionals, then one optional keyword at a
        /// time. Null once they all check the same.
        fn split(o: Overloads, shapes: []const rbs.ShapeCheck) ?Split {
            for (shapes[1..]) |sc| {
                if (!sc.sameChecks(shapes[0])) break;
            } else return null;

            // Shapes come grouped by positional count, keyword combinations within.
            if (shapes[0].given != shapes[shapes.len - 1].given) {
                const given = shapes[0].given;
                var i: usize = 0;
                while (shapes[i].given == given) i += 1;
                return .{ .optional = given, .at = i };
            }
            // The run is ordered by `kw_given`, so its highest differing bit splits it in two.
            var differ: u64 = 0;
            for (shapes) |sc| differ |= sc.kw_given ^ shapes[0].kw_given;
            const bit: u6 = @intCast(63 - @clz(differ));
            var i: usize = 0;
            while ((shapes[i].kw_given >> bit) & 1 == 0) i += 1;
            return .{ .optional = o.positionals + bit, .at = i };
        }

        /// The bodies `shapes` would compile, one per overload a call can pick.
        fn copies(o: Overloads, shapes: []const rbs.ShapeCheck) usize {
            const s = o.split(shapes) orelse {
                const sc = shapes[0];
                // The first overload without parameters to test always passes.
                for (sc.overloads, 1..) |choice, n| if (choice.params.len == 0) return n;
                return @max(sc.overloads.len, 1);
            };
            return o.copies(shapes[0..s.at]) + o.copies(shapes[s.at..]);
        }
    };

    /// Branches on which optionals the caller passed until the shapes left all check
    /// the same, then checks them.
    fn checkShapes(cc: *Compiler, scope: *Scope, shapes: []const rbs.ShapeCheck, o: Overloads) !void {
        const s = o.split(shapes) orelse return cc.checkShape(scope, shapes, o);
        const absent = try scope.newBlock();
        const present = try scope.newBlock();
        try scope.pushCond(o.optionals[s.optional].passed, present, absent);
        try scope.sealBlock(absent);
        try scope.sealBlock(present);
        scope.setCurrentBlock(absent);
        try cc.checkShapes(scope, shapes[0..s.at], o);
        scope.setCurrentBlock(present);
        try cc.checkShapes(scope, shapes[s.at..], o);
    }

    /// The first overload whose types the arguments have, by test, for `shapes`, which
    /// all check the same. When none has them, the checks for what any overload takes,
    /// then for what the first takes, raise for whichever argument fails.
    fn checkShape(cc: *Compiler, scope: *Scope, shapes: []const rbs.ShapeCheck, o: Overloads) !void {
        if (o.done == null and !(try cc.bindDefaults(scope, shapes, o))) return;
        const sc = shapes[0];
        for (sc.overloads) |choice| {
            if (choice.params.len == 0) return cc.pickOverload(scope, choice.ret, o);
            const next = try scope.newBlock();
            for (choice.params) |p| {
                const v = scope.paramVar(p.name) orelse continue;
                const val = try scope.readVariable(v, scope.currentBlock());
                const class = if (p.check.class) |path| try cc.annotationConstant(scope, path) else null;
                const pass = try scope.newBlock();
                try scope.pushCond(try scope.pushIsTypeSet(val, p.check.atoms, class), pass, next);
                try scope.sealBlock(pass);
                scope.setCurrentBlock(pass);
            }
            try cc.pickOverload(scope, choice.ret, o);
            try scope.sealBlock(next);
            scope.setCurrentBlock(next);
        }
        try cc.checkParams(scope, sc.params);
        if (sc.overloads.len == 0) return cc.pickOverload(scope, sc.ret, o);
        try cc.checkParams(scope, sc.overloads[0].params);
        if (o.done) |done| return scope.pushJump(done);
        // Never reached: the arguments failed the first overload's tests too.
        _ = try scope.pushLeave(try scope.pushLoadNil());
    }

    fn pickOverload(cc: *Compiler, scope: *Scope, ret: ?rbs.Check, o: Overloads) !void {
        if (o.done) |done| return scope.pushJump(done);
        scope.return_check = ret;
        const last_op = if (o.node.*.body) |body|
            (try cc.compileNode(scope, @ptrCast(body)))
        else
            try scope.pushLoadNil();
        if (!scope.currentBlock().isTerminated()) _ = try scope.pushLeave(try cc.checkReturn(scope, scope, last_op));
    }

    /// The defaults `shapes` leave to run, straight-line where they all agree on
    /// whether the caller passed the parameter. False when a default left the method.
    fn bindDefaults(cc: *Compiler, scope: *Scope, shapes: []const rbs.ShapeCheck, o: Overloads) !bool {
        var min_given = shapes[0].given;
        var max_given = shapes[0].given;
        var kw_all: u64 = shapes[0].kw_given;
        var kw_any: u64 = 0;
        for (shapes) |sc| {
            min_given = @min(min_given, sc.given);
            max_given = @max(max_given, sc.given);
            kw_all &= sc.kw_given;
            kw_any |= sc.kw_given;
        }
        for (o.optionals, 0..) |opt, i| {
            const passed: ?bool = if (i < o.positionals)
                (if (i < min_given) true else if (i >= max_given) false else null)
            else blk: {
                const bit: u6 = @intCast(i - o.positionals);
                break :blk if ((kw_all >> bit) & 1 == 1) true else if ((kw_any >> bit) & 1 == 0) false else null;
            };
            const p = passed orelse {
                try cc.compileOptionalBranch(scope, opt.v, opt.raw, opt.passed, opt.value);
                continue;
            };
            if (p) {
                try scope.writeVariable(opt.v, scope.currentBlock(), opt.raw);
                continue;
            }
            const value = try cc.compileNode(scope, opt.value);
            if (scope.currentBlock().isTerminated()) return false;
            try scope.writeVariable(opt.v, scope.currentBlock(), value);
        }
        return true;
    }

    /// `val`, checked against the return type `target` declares, from a return in `scope`.
    fn checkReturn(cc: *Compiler, scope: *Scope, target: *Scope, val: *Insn) !*Insn {
        const check = target.return_check orelse return val;
        return cc.checkDeclared(scope, val, check);
    }

    /// Annotations are checks only in sealed user code: builtins are trusted, and
    /// unsealed code runs without them.
    fn checksTypes(cc: *const Compiler) bool {
        return cc.builtin_table == null and cc.sealed;
    }

    fn classTypeParams(cc: *Compiler, arena: std.mem.Allocator, node: *const c.pm_node_t) !rbs.TypeParams {
        var comments: std.ArrayList([]const u8) = .empty;
        var it = prism.leadingComments(cc.parser, node);
        while (it.next()) |cm| try comments.append(arena, cm.text);
        const parsed = try rbs.readTypeParams(arena, comments.items);
        if (parsed.warning) |w| try cc.addWarning(prism.lineAt(cc.parser, node.location.start), w);
        return parsed;
    }

    /// `rb_define_type_params`' constraints: per parameter, the atoms and class of
    /// its upper bound, lower bound and fixed type, each nil when it has none. Nil
    /// when no parameter has any.
    fn typeParamConstraints(cc: *Compiler, scope: *Scope) !*Insn {
        for (cc.enclosing_type_constraints) |ct| {
            if (ct.any()) break;
        } else return try scope.pushLoadNil();
        const slots = 6;
        const info = try scope.pushNewArray(try scope.pushLoadi(cc.enclosing_type_constraints.len * slots));
        for (cc.enclosing_type_constraints, 0..) |ct, i| {
            for ([_]?rbs.Check{ ct.upper, ct.lower, ct.fixed }, 0..) |ck, j| {
                const atoms = if (ck) |k| try scope.pushLoadi(@intCast(k.atoms.toBits())) else try scope.pushLoadNil();
                const class = if (ck) |k| (if (k.class) |p| try cc.annotationConstant(scope, p) else try scope.pushLoadNil()) else try scope.pushLoadNil();
                try scope.pushAset(info, try scope.pushLoadi(i * slots + j * 2), atoms);
                try scope.pushAset(info, try scope.pushLoadi(i * slots + j * 2 + 1), class);
            }
        }
        return info;
    }

    /// The ivar types a class body declares, as Sorbet reads them: a `#:` above
    /// `attr_reader`/`attr_writer`/`attr_accessor`, or after an `@x = ...` at the top
    /// of `initialize`.
    fn collectIvarDecls(cc: *Compiler, arena: std.mem.Allocator, body: ?*const c.pm_node_t) ![]const rbs.IvarDecl {
        var comments: std.ArrayList(rbs.IvarComment) = .empty;
        var inferred: std.ArrayList(rbs.IvarDecl) = .empty;
        for (statementsOf(body)) |stmt| switch (c.PM_NODE_TYPE(stmt)) {
            c.PM_CALL_NODE => try cc.attrTypeComments(arena, @ptrCast(@alignCast(stmt)), &comments),
            c.PM_DEF_NODE => try cc.initializeTypeComments(arena, @ptrCast(@alignCast(stmt)), &comments, &inferred),
            else => {},
        };
        const parsed = try rbs.readIvars(arena, comments.items, cc.enclosing_type_params);
        for (parsed.warnings) |w| try cc.addWarning(w.line, w.message);
        if (parsed.conflict) |w| {
            cc.type_error = try std.fmt.allocPrint(cc.allocator, "{s}:{d}: {s}", .{ cc.origins.sources.file(cc.file).path, w.line, w.message });
            return error.TypeError;
        }
        if (inferred.items.len == 0) return parsed.decls;

        // A written declaration wins over one read off a parameter.
        var decls: std.ArrayList(rbs.IvarDecl) = .empty;
        try decls.appendSlice(arena, parsed.decls);
        for (inferred.items) |inf| {
            for (decls.items) |d| {
                if (std.mem.eql(u8, d.name, inf.name)) break;
            } else try decls.append(arena, inf);
        }
        return decls.items;
    }

    fn statementsOf(node: ?*const c.pm_node_t) []const *c.pm_node_t {
        const n = node orelse return &.{};
        if (c.PM_NODE_TYPE(n) != c.PM_STATEMENTS_NODE) return &.{};
        const stmts: *const c.pm_statements_node_t = @ptrCast(@alignCast(n));
        if (stmts.*.body.size == 0) return &.{};
        return @ptrCast(stmts.*.body.nodes[0..stmts.*.body.size]);
    }

    fn attrTypeComments(cc: *Compiler, arena: std.mem.Allocator, call: *const c.pm_call_node_t, out: *std.ArrayList(rbs.IvarComment)) !void {
        if (call.*.receiver != null) return;
        const name = cc.stringFromId(call.*.name);
        const attrs = [_][]const u8{ "attr_reader", "attr_writer", "attr_accessor" };
        for (attrs) |a| {
            if (std.mem.eql(u8, name, a)) break;
        } else return;
        const argnode = call.*.arguments orelse return;

        var it = prism.leadingComments(cc.parser, @ptrCast(call));
        const cm = while (it.next()) |cm| {
            if (rbs.isColonAnnotation(cm.text)) break cm;
        } else return;
        for (argnode.*.arguments.nodes[0..argnode.*.arguments.size]) |arg| {
            if (c.PM_NODE_TYPE(arg) != c.PM_SYMBOL_NODE) continue;
            const ivar = try std.fmt.allocPrint(arena, "@{s}", .{prism.Prism.unwrapSymbol(@ptrCast(@alignCast(arg)))});
            try out.append(arena, .{ .name = ivar, .text = cm.text, .line = prism.lineAt(cc.parser, cm.start) });
        }
    }

    /// A `#:` after an ivar write anywhere but `initialize` would be a second place
    /// to declare the type, so it only warns. In `initialize`, an ivar whose first
    /// write is a bare `@x = param` takes the parameter's declared type.
    fn initializeTypeComments(
        cc: *Compiler,
        arena: std.mem.Allocator,
        def: *const c.pm_def_node_t,
        out: *std.ArrayList(rbs.IvarComment),
        inferred: *std.ArrayList(rbs.IvarDecl),
    ) !void {
        if (def.*.receiver != null) return;
        const in_initialize = std.mem.eql(u8, cc.stringFromId(def.*.name), "initialize");
        const params: []const rbs.Param = if (in_initialize) try cc.signatureParams(arena, def) else &.{};
        var written: std.ArrayList([]const u8) = .empty;
        for (statementsOf(def.*.body)) |stmt| {
            if (c.PM_NODE_TYPE(stmt) != c.PM_INSTANCE_VARIABLE_WRITE_NODE) continue;
            const write: *const c.pm_instance_variable_write_node_t = @ptrCast(@alignCast(stmt));
            const ivar = cc.stringFromId(write.*.name);
            const first = for (written.items) |w| {
                if (std.mem.eql(u8, w, ivar)) break false;
            } else true;
            if (first) try written.append(arena, ivar);

            const cm = prism.trailingComment(cc.parser, stmt);
            if (cm == null or !rbs.isColonAnnotation(cm.?.text)) {
                if (!first) continue;
                const check = cc.assignedParamCheck(params, def, write.*.value) orelse continue;
                try inferred.append(arena, .{ .name = ivar, .check = check, .line = prism.lineAt(cc.parser, stmt.*.location.start) });
                continue;
            }
            const line = prism.lineAt(cc.parser, cm.?.start);
            if (!in_initialize) {
                // `@box = Box.new #: Box[Integer]` and `@list = [] #: Array[Integer]`
                // bind type arguments; they declare nothing.
                const binds = isNewCall(cc, write.*.value) or c.PM_NODE_TYPE(write.*.value) == c.PM_ARRAY_NODE or c.PM_NODE_TYPE(write.*.value) == c.PM_HASH_NODE;
                if (binds and (try rbs.readTypeApplication(arena, cm.?.text, cc.enclosing_type_params)).app != null) continue;
                try cc.addWarning(line, try std.fmt.allocPrint(arena, "the type of `{s}` is declared only in `initialize` or on an attr_*", .{ivar}));
                continue;
            }
            try out.append(arena, .{ .name = ivar, .text = cm.?.text, .line = line });
        }
    }

    /// The parameter types a method's one signature gives, read before the method
    /// has a scope. Overloads give a parameter no single type, so they give none.
    fn signatureParams(cc: *Compiler, arena: std.mem.Allocator, def: *const c.pm_def_node_t) ![]const rbs.Param {
        const params = def.*.parameters orelse return &.{};
        var comments: std.ArrayList([]const u8) = .empty;
        var it = prism.leadingComments(cc.parser, @ptrCast(def));
        while (it.next()) |cm| try comments.append(arena, cm.text);
        if (comments.items.len == 0) return &.{};
        std.mem.reverse([]const u8, comments.items);

        var optional_keywords: std.ArrayList([]const u8) = .empty;
        const keywords = try arena.alloc([]const u8, params.*.keywords.size);
        for (keywords, 0..) |*name, i| {
            const node = params.*.keywords.nodes[i];
            // `name` sits at the same offset in both keyword node types.
            const kp: *const c.pm_required_keyword_parameter_node_t = @ptrCast(@alignCast(node));
            name.* = cc.stringFromId(kp.*.name);
            if (c.PM_NODE_TYPE(node) == c.PM_OPTIONAL_KEYWORD_PARAMETER_NODE) try optional_keywords.append(arena, name.*);
        }
        const optionals = try arena.alloc([]const u8, params.*.optionals.size);
        for (optionals, 0..) |*name, i| {
            const op: *const c.pm_optional_parameter_node_t = @ptrCast(@alignCast(params.*.optionals.nodes[i]));
            name.* = cc.stringFromId(op.*.name);
        }
        const declared = try rbs.read(arena, comments.items, .{
            .requireds = try cc.requiredNames(arena, params.*.requireds),
            .optionals = optionals,
            .posts = try cc.requiredNames(arena, params.*.posts),
            .keywords = keywords,
            .optional_keywords = optional_keywords.items,
            .variadic = params.*.rest != null or params.*.keyword_rest != null,
            .type_params = cc.enclosing_type_params,
        });
        if (declared.shapes.len > 0) return &.{};
        return declared.params;
    }

    fn requiredNames(cc: *Compiler, arena: std.mem.Allocator, list: c.pm_node_list_t) ![]const []const u8 {
        const names = try arena.alloc([]const u8, list.size);
        for (names, 0..) |*name, i| {
            const node = list.nodes[i];
            // A destructured `(a, b)` has no name a signature could give a type.
            name.* = if (c.PM_NODE_TYPE(node) == c.PM_REQUIRED_PARAMETER_NODE) blk: {
                const rp: *const c.pm_required_parameter_node_t = @ptrCast(@alignCast(node));
                break :blk cc.stringFromId(rp.*.name);
            } else "";
        }
        return names;
    }

    /// The declared type of the parameter `value` reads, when `value` is nothing but
    /// that read and the method never assigns the parameter.
    fn assignedParamCheck(cc: *Compiler, params: []const rbs.Param, def: *const c.pm_def_node_t, value: *const c.pm_node_t) ?rbs.Check {
        if (params.len == 0 or c.PM_NODE_TYPE(value) != c.PM_LOCAL_VARIABLE_READ_NODE) return null;
        const read: *const c.pm_local_variable_read_node_t = @ptrCast(@alignCast(value));
        if (read.*.depth != 0) return null;
        const name = cc.stringFromId(read.*.name);
        const check = for (params) |p| {
            if (std.mem.eql(u8, p.name, name)) break p.check;
        } else return null;

        const Scan = struct {
            name: c.pm_constant_id_t,
            found: bool = false,

            fn visit(n: ?*const c.pm_node_t, data: ?*anyopaque) callconv(.c) c.pm_visit_result_t {
                const s: *@This() = @ptrCast(@alignCast(data));
                const written = switch (c.PM_NODE_TYPE(n.?)) {
                    c.PM_DEF_NODE, c.PM_CLASS_NODE, c.PM_MODULE_NODE, c.PM_SINGLETON_CLASS_NODE => return c.PM_VISIT_SKIP,
                    c.PM_LOCAL_VARIABLE_WRITE_NODE => @as(*const c.pm_local_variable_write_node_t, @ptrCast(@alignCast(n.?))).*.name,
                    c.PM_LOCAL_VARIABLE_AND_WRITE_NODE => @as(*const c.pm_local_variable_and_write_node_t, @ptrCast(@alignCast(n.?))).*.name,
                    c.PM_LOCAL_VARIABLE_OR_WRITE_NODE => @as(*const c.pm_local_variable_or_write_node_t, @ptrCast(@alignCast(n.?))).*.name,
                    c.PM_LOCAL_VARIABLE_OPERATOR_WRITE_NODE => @as(*const c.pm_local_variable_operator_write_node_t, @ptrCast(@alignCast(n.?))).*.name,
                    c.PM_LOCAL_VARIABLE_TARGET_NODE => @as(*const c.pm_local_variable_target_node_t, @ptrCast(@alignCast(n.?))).*.name,
                    else => return c.PM_VISIT_DESCEND,
                };
                if (written != s.name) return c.PM_VISIT_DESCEND;
                s.found = true;
                return c.PM_VISIT_STOP;
            }
        };
        var scan: Scan = .{ .name = read.*.name };
        _ = c.pm_visit_node(def.*.body, Scan.visit, &scan);
        return if (scan.found) null else check;
    }

    /// The warning outlives the compile, and the source table holding the path does not.
    fn addWarning(cc: *Compiler, line: i32, message: []const u8) !void {
        // A def inside an overloaded method compiles once per copy of the body.
        for (cc.warnings.items) |w| if (w.line == line and std.mem.eql(u8, w.message, message)) return;
        try cc.warnings.append(cc.allocator, .{
            .path = try cc.allocator.dupe(u8, cc.origins.sources.file(cc.file).path),
            .line = line,
            .message = try cc.allocator.dupe(u8, message),
        });
    }

    fn declaredIvarCheck(cc: *Compiler, name: []const u8) ?rbs.Check {
        if (!cc.checksTypes()) return null;
        for (cc.method_ivar_decls) |d| {
            if (std.mem.eql(u8, d.name, name)) return d.check;
        }
        return null;
    }

    fn readSelfIvar(cc: *Compiler, scope: *Scope, name: []const u8) !*Insn {
        const read = try scope.pushSelfInstanceVariableRead(name);
        if (cc.declaredIvarCheck(name)) |ck| {
            if (!ck.atoms.contains(.nil) or ck.param != null) return try cc.checkDeclared(scope, read, ck);
            if (ck.class == null) return try scope.pushGuardType(read, ck.atoms);
        }
        return read;
    }

    fn writeSelfIvar(cc: *Compiler, scope: *Scope, name: []const u8, value: *Insn) !*Insn {
        const checked = if (cc.declaredIvarCheck(name)) |ck| try cc.checkDeclared(scope, value, ck) else value;
        _ = try scope.pushSelfInstanceVariableWrite(name, checked);
        return checked;
    }

    fn checkDeclared(cc: *Compiler, scope: *Scope, val: *Insn, check: rbs.Check) !*Insn {
        const class = if (check.class) |path| try cc.annotationConstant(scope, path) else null;
        const bound_type = if (check.param) |i| try scope.pushGetSelfBoundType(i) else null;
        return scope.pushCheckDecl(val, check.atoms, class, bound_type);
    }

    /// A class path from an annotation, looked up when the check runs, the way the
    /// same path written in the method body would be.
    fn annotationConstant(_: *Compiler, scope: *Scope, path: []const u8) !*Insn {
        var rest = path;
        var owner = if (std.mem.startsWith(u8, path, "::")) blk: {
            rest = path[2..];
            break :blk try scope.pushLoadRootCbase();
        } else try scope.readVariable(.cref, scope.currentBlock());
        var it = std.mem.splitSequence(u8, rest, "::");
        while (it.next()) |segment| owner = try scope.pushGetConstant(owner, segment);
        return owner;
    }

    /// `$&`, `` $` ``, `$'`, `$+`. `$~` itself is a plain global and does not
    /// come through here.
    fn compileBackReferenceReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_back_reference_read_node_t) !*Insn {
        const name = cc.stringFromId(node.*.name);
        const which: regexp.Backref = if (name.len == 2) switch (name[1]) {
            '&' => .{ .kind = .group, .n = 0 },
            '`' => .{ .kind = .pre },
            '\'' => .{ .kind = .post },
            '+' => .{ .kind = .last },
            else => return cc.notImplemented(@ptrCast(node), "this back reference"),
        } else return cc.notImplemented(@ptrCast(node), "this back reference");
        return try scope.pushGetBackref(which);
    }

    /// `$1`..`$9` and beyond. Prism reports a number too large for a capture
    /// group as zero, which reads as nil.
    fn compileNumberedReferenceReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_numbered_reference_read_node_t) !*Insn {
        _ = cc;
        const n = node.*.number;
        if (n == 0 or n > std.math.maxInt(u8)) return try scope.pushLoadNil();
        return try scope.pushGetBackref(.{ .kind = .group, .n = @intCast(n) });
    }

    fn canonicalGlobalName(name: []const u8) []const u8 {
        return runtime.global_aliases.get(name) orelse name;
    }

    fn readGlobalVariable(scope: *Scope, name_in: []const u8) !*Insn {
        const name = canonicalGlobalName(name_in);
        // `$!` is the exception in flight, which a handler keeps in `errinfo`.
        if (std.mem.eql(u8, name, "$!")) {
            const index = comptime primitive.indexOf(&primitive.table, "rb_errinfo_visible").?;
            return try scope.pushInvokeBuiltin(index, "rb_errinfo_visible", &.{try scope.pushGetException()});
        }
        // `$~` belongs to the method frame, not the global table.
        if (std.mem.eql(u8, name, "$~")) {
            const index = comptime primitive.indexOf(&primitive.table, "rb_backref_get").?;
            return try scope.pushInvokeBuiltin(index, "rb_backref_get", &.{});
        }
        if (std.mem.eql(u8, name, "$@")) {
            const index = comptime primitive.indexOf(&primitive.table, "rb_errat_get").?;
            return try scope.pushInvokeBuiltin(index, "rb_errat_get", &.{try readGlobalVariable(scope, "$!")});
        }
        return try scope.pushGetGlobalVariable(name);
    }

    fn writeGlobalVariable(scope: *Scope, name_in: []const u8, value: *Insn) !void {
        const name = canonicalGlobalName(name_in);
        if (std.mem.eql(u8, name, "$~")) {
            const index = comptime primitive.indexOf(&primitive.table, "rb_backref_set").?;
            _ = try scope.pushInvokeBuiltin(index, "rb_backref_set", &.{value});
            return;
        }
        if (std.mem.eql(u8, name, "$@")) {
            const index = comptime primitive.indexOf(&primitive.table, "rb_errat_set").?;
            _ = try scope.pushInvokeBuiltin(index, "rb_errat_set", &.{ try readGlobalVariable(scope, "$!"), value });
            return;
        }
        // Builtins write `$?` and friends directly.
        if (!scope.trusted and runtime.global_setters.has(name)) {
            const index = comptime primitive.indexOf(&primitive.table, "rb_gvar_check").?;
            const checked = try scope.pushInvokeBuiltin(index, "rb_gvar_check", &.{ try scope.pushLoadSymbol(name_in), value });
            return try scope.pushSetGlobalVariable(name, checked);
        }
        try scope.pushSetGlobalVariable(name, value);
    }

    fn compileGlobalVariableAndWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_global_variable_and_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const current = try readGlobalVariable(scope, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_true);
        const rhs = try self.compileNode(scope, node.*.value);
        try writeGlobalVariable(scope, name, rhs);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileGlobalVariableOperatorWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_global_variable_operator_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const current_value = try readGlobalVariable(scope, name);
        const op = self.stringFromId(node.*.binary_operator);

        const new_value = try scope.pushCall(current_value, op, &.{try self.compileNode(scope, node.*.value)});
        try writeGlobalVariable(scope, name, new_value);
        return new_value;
    }

    fn compileGlobalVariableOrWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_global_variable_or_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const current = try readGlobalVariable(scope, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        // nobody else can jump to these blocks, so seal them
        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_false);
        const rhs = try self.compileNode(scope, node.*.value);
        try writeGlobalVariable(scope, name, rhs);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_true);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileGlobalVariableReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_global_variable_read_node_t) !*Insn {
        return try readGlobalVariable(scope, cc.stringFromId(node.*.name));
    }

    fn compileGlobalVariableWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_global_variable_write_node_t) !*Insn {
        const name = cc.stringFromId(node.*.name);
        const value = try cc.compileNode(scope, @ptrCast(node.*.value));
        try writeGlobalVariable(scope, name, value);
        return value;
    }

    fn compileHashNode(cc: *Compiler, scope: *Scope, node: *const c.pm_hash_node_t) !*Insn {
        return try cc.compileHashElements(scope, &node.elements, try cc.typedLiteral(scope, @ptrCast(node), "Hash"));
    }

    fn compileKeywordHashNode(cc: *Compiler, scope: *Scope, node: *const c.pm_keyword_hash_node_t) !*Insn {
        return try cc.compileHashElements(scope, &node.elements, null);
    }

    /// With `bound`, the hash is bound before it is filled, so every entry is
    /// checked as it is stored.
    fn compileHashElements(cc: *Compiler, scope: *Scope, elements: *const c.pm_node_list_t, bound: ?rbs.TypeApplication) !*Insn {
        const size = try scope.pushLoadi(elements.*.size);
        const hash = try scope.pushNewHash(size);
        if (bound) |app| try cc.bindTypes(scope, hash, app);
        var fcore: ?*Insn = null;
        if (elements.*.size > 0) {
            const nodes = elements.*.nodes[0..elements.*.size];
            for (nodes) |element| {
                switch (element.*.type) {
                    c.PM_ASSOC_NODE => {
                        const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(element));
                        const key = try cc.compileNode(scope, assoc.key);
                        const value = try cc.compileNode(scope, assoc.value);
                        if (heap_ssa.isSafeHashKey(key)) {
                            try scope.pushHset(hash, key, value);
                        } else {
                            // The key's hash/eql may run user code, so the
                            // insertion is a call as far as effects go
                            try scope.pushCset(hash, key, value);
                        }
                    },
                    c.PM_ASSOC_SPLAT_NODE => {
                        const splat: *const c.pm_assoc_splat_node_t = @ptrCast(@alignCast(element));
                        // A bare `**` passes on the method's anonymous keyword rest.
                        const other = if (splat.*.value) |value| try cc.compileNode(scope, value) else try cc.anonymousParam(scope, element, "**");
                        if (fcore == null) fcore = try scope.pushLoadFrozenCore();
                        _ = try scope.pushCall(fcore.?, "hash_merge_kwd", &.{ hash, other });
                    },
                    else => {
                        return cc.notImplemented(element, null);
                    },
                }
            }
        }
        return hash;
    }

    const CaseArm = struct {
        block: *BasicBlock,
        clause: *const c.pm_when_node_t,
    };

    fn compileCaseNode(cc: *Compiler, scope: *Scope, node: *const c.pm_case_node_t) !*Insn {
        const pred = if (node.*.predicate) |p| try cc.compileNode(scope, p) else null;

        const exit = try scope.newBlock();

        // The chain first, then the bodies. Two passes because an arm's predecessors
        // are not all known until every condition that can reach it has been tested —
        // `when A, B` branches to one arm from two blocks.
        var arms: std.ArrayList(CaseArm) = .empty;
        defer arms.deinit(cc.allocator);

        for (node.*.conditions.nodes[0..node.*.conditions.size]) |cond_node| {
            // `case/in` parses as a CaseMatchNode, so every condition here is a `when`.
            std.debug.assert(cond_node.*.type == c.PM_WHEN_NODE);
            const when: *const c.pm_when_node_t = @ptrCast(@alignCast(cond_node));

            const arm = try scope.newBlock();
            try arms.append(cc.allocator, .{ .block = arm, .clause = when });

            for (when.*.conditions.nodes[0..when.*.conditions.size]) |test_node| {
                if (test_node.*.type == c.PM_SPLAT_NODE) {
                    const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(test_node));
                    const ary = try cc.compileNode(scope, splat.*.expression orelse return cc.notImplemented(test_node, null));
                    const fcore = try scope.pushLoadFrozenCore();
                    const matched = if (pred) |p|
                        try scope.pushCall(fcore, "case_splat_eqq", &.{ ary, p })
                    else
                        try scope.pushCall(fcore, "case_splat_test", &.{ary});
                    const next = try scope.newBlock();
                    try scope.pushCond(try scope.pushTest(matched), arm, next);
                    try scope.sealBlock(next);
                    scope.setCurrentBlock(next);
                    continue;
                }

                const val = try cc.compileNode(scope, test_node);
                if (pred) |p| {
                    try cc.emitEqqTest(scope, val, p, arm);
                } else {
                    const next = try scope.newBlock();
                    try scope.pushCond(try scope.pushTest(val), arm, next);
                    try scope.sealBlock(next);
                    scope.setCurrentBlock(next);
                }
            }
        }

        // One value per path that reaches `exit`, in the order those paths jump to it,
        // which is the order `exit` recorded its predecessors in. The chain falls
        // through to the `else` body, so that path jumps first and comes first here.
        var phi_params: std.ArrayList(*Insn) = .empty;
        errdefer phi_params.deinit(cc.allocator);

        const else_val = if (node.*.else_clause) |els|
            try cc.compileNode(scope, @ptrCast(els))
        else
            try scope.pushLoadNil();
        if (!scope.currentBlock().isTerminated()) {
            try scope.pushJump(exit);
            try phi_params.append(cc.allocator, else_val);
        }

        for (arms.items) |arm| {
            try scope.sealBlock(arm.block);
            scope.setCurrentBlock(arm.block);

            const val = if (arm.clause.*.statements) |stmt|
                try cc.compileNode(scope, @ptrCast(stmt))
            else
                try scope.pushLoadNil();

            // An arm ending in `return` has already filled its block, so it reaches
            // `exit` by no path and contributes no phi operand.
            if (!scope.currentBlock().isTerminated()) {
                try scope.pushJump(exit);
                try phi_params.append(cc.allocator, val);
            }
        }

        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);

        // Every arm returned, so `exit` is unreachable and cleanup drops it.
        if (phi_params.items.len == 0) {
            phi_params.deinit(cc.allocator);
            return try scope.pushLoadNil();
        }
        if (phi_params.items.len == 1) {
            const only = phi_params.items[0];
            phi_params.deinit(cc.allocator);
            return only;
        }
        return try scope.pushPhi(phi_params);
    }

    /// How a pattern is being matched.
    const PatternCtx = struct {
        /// A lone pattern (`=>`, or a `case/in` with one clause and no `else`):
        /// a missing hash key raises NoMatchingPatternKeyError naming it.
        single: bool,
        /// The `case` subject's cached #deconstruct, for a pattern matched
        /// against the subject itself; null for nested values.
        cache: ?*Insn,

        fn nested(self: PatternCtx) PatternCtx {
            return .{ .single = self.single, .cache = null };
        }
    };

    /// A node list as a slice. An empty list's `nodes` is null, which can't be sliced.
    fn patternList(list: c.pm_node_list_t) []const [*c]c.pm_node_t {
        return if (list.size == 0) &.{} else list.nodes[0..list.size];
    }

    /// Continues in a fresh block when `cond` is truthy, else jumps to `fail`.
    fn branchUnless(scope: *Scope, cond: *Insn, fail: *BasicBlock) !void {
        const next = try scope.newBlock();
        try scope.pushCond(try scope.pushTest(cond), next, fail);
        try scope.sealBlock(next);
        scope.setCurrentBlock(next);
    }

    fn patternEqq(scope: *Scope, pattern: *Insn, val: *Insn, fail: *BasicBlock) !void {
        try branchUnless(scope, try scope.pushCall(pattern, "===", &.{val}), fail);
    }

    /// Whether a top-level pattern deconstructs the subject as an array, so the
    /// `case` needs a cache for it.
    fn patternDeconstructs(node: *const c.pm_node_t) bool {
        return switch (c.PM_NODE_TYPE(node)) {
            c.PM_ARRAY_PATTERN_NODE, c.PM_FIND_PATTERN_NODE => true,
            c.PM_ALTERNATION_PATTERN_NODE => blk: {
                const alt: *const c.pm_alternation_pattern_node_t = @ptrCast(@alignCast(node));
                break :blk patternDeconstructs(alt.*.left) or patternDeconstructs(alt.*.right);
            },
            c.PM_CAPTURE_PATTERN_NODE => patternDeconstructs(@as(*const c.pm_capture_pattern_node_t, @ptrCast(@alignCast(node))).*.value),
            else => false,
        };
    }

    /// Matches `val` against `node`, binding its variables. Falls through in the
    /// current block on a match and jumps to `fail` otherwise.
    fn compilePattern(
        cc: *Compiler,
        scope: *Scope,
        node: *const c.pm_node_t,
        val: *Insn,
        fail: *BasicBlock,
        ctx: PatternCtx,
    ) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        switch (c.PM_NODE_TYPE(node)) {
            c.PM_LOCAL_VARIABLE_TARGET_NODE => {
                const t: *const c.pm_local_variable_target_node_t = @ptrCast(@alignCast(node));
                try cc.writeLocalAt(scope, t.*.name, @intCast(t.*.depth), val);
            },
            c.PM_ARRAY_PATTERN_NODE => try cc.compileArrayPattern(scope, @ptrCast(@alignCast(node)), val, fail, ctx),
            c.PM_FIND_PATTERN_NODE => try cc.compileFindPattern(scope, @ptrCast(@alignCast(node)), val, fail, ctx),
            c.PM_HASH_PATTERN_NODE => try cc.compileHashPattern(scope, @ptrCast(@alignCast(node)), val, fail, ctx),
            c.PM_ALTERNATION_PATTERN_NODE => {
                const alt: *const c.pm_alternation_pattern_node_t = @ptrCast(@alignCast(node));
                // Neither side names the failing key: the other side may still match.
                const side: PatternCtx = .{ .single = false, .cache = ctx.cache };
                const try_right = try scope.newBlock();
                const matched = try scope.newBlock();
                try cc.compilePattern(scope, alt.*.left, val, try_right, side);
                try scope.pushJump(matched);
                try scope.sealBlock(try_right);
                scope.setCurrentBlock(try_right);
                try cc.compilePattern(scope, alt.*.right, val, fail, side);
                try scope.pushJump(matched);
                try scope.sealBlock(matched);
                scope.setCurrentBlock(matched);
            },
            c.PM_CAPTURE_PATTERN_NODE => {
                const cap: *const c.pm_capture_pattern_node_t = @ptrCast(@alignCast(node));
                try cc.compilePattern(scope, cap.*.value, val, fail, ctx);
                try cc.compilePattern(scope, @ptrCast(cap.*.target), val, fail, ctx);
            },
            c.PM_PINNED_VARIABLE_NODE => {
                const pin: *const c.pm_pinned_variable_node_t = @ptrCast(@alignCast(node));
                try patternEqq(scope, try cc.compileNode(scope, pin.*.variable), val, fail);
            },
            c.PM_PINNED_EXPRESSION_NODE => {
                const pin: *const c.pm_pinned_expression_node_t = @ptrCast(@alignCast(node));
                try patternEqq(scope, try cc.compileNode(scope, pin.*.expression), val, fail);
            },
            // A value pattern: literals, ranges, constants.
            else => try patternEqq(scope, try cc.compileNode(scope, node), val, fail),
        }
    }

    /// `val.deconstruct`, jumping to `fail` when `val` has none. Called here rather
    /// than in a helper, so the caller's refinements apply. With a cache, the
    /// first array pattern to ask stores the answer, a miss included, for the rest.
    fn emitDeconstruct(_: *Compiler, scope: *Scope, val: *Insn, fail: *BasicBlock, cache: ?*Insn) !*Insn {
        const fcore = try scope.pushLoadFrozenCore();
        const sym = try scope.pushLoadSymbol("deconstruct");
        const store = cache orelse {
            try branchUnless(scope, try scope.pushCall(val, "respond_to?", &.{sym}), fail);
            return try scope.pushCall(fcore, "pm_check_deconstruct", &.{try scope.pushCall(val, "deconstruct", &.{})});
        };

        const result = try scope.freshVar();
        const hit = try scope.newBlock();
        const miss = try scope.newBlock();
        const call = try scope.newBlock();
        const none = try scope.newBlock();
        const join = try scope.newBlock();
        try scope.pushCond(try scope.pushTest(try scope.pushCall(fcore, "pm_cached", &.{store})), hit, miss);
        try scope.sealBlock(hit);
        try scope.sealBlock(miss);

        scope.setCurrentBlock(hit);
        try scope.writeVariable(result, hit, try scope.pushCall(store, "[]", &.{try scope.pushLoadi(0)}));
        try scope.pushJump(join);

        scope.setCurrentBlock(miss);
        try scope.pushCond(try scope.pushTest(try scope.pushCall(val, "respond_to?", &.{sym})), call, none);
        try scope.sealBlock(call);
        try scope.sealBlock(none);

        scope.setCurrentBlock(call);
        const ary = try scope.pushCall(fcore, "pm_check_deconstruct", &.{try scope.pushCall(val, "deconstruct", &.{})});
        _ = try scope.pushCall(store, "<<", &.{ary});
        try scope.writeVariable(result, scope.currentBlock(), ary);
        try scope.pushJump(join);

        scope.setCurrentBlock(none);
        const nil = try scope.pushLoadNil();
        _ = try scope.pushCall(store, "<<", &.{nil});
        try scope.writeVariable(result, none, nil);
        try scope.pushJump(join);

        try scope.sealBlock(join);
        scope.setCurrentBlock(join);
        const out = try scope.readVariable(result, join);
        scope.retireVar(result);
        try branchUnless(scope, out, fail);
        return out;
    }

    /// `Const(pat, *rest, pat)`: `Const === val`, then `val.deconstruct` with the
    /// right length, then each element in order.
    fn compileArrayPattern(cc: *Compiler, scope: *Scope, node: *const c.pm_array_pattern_node_t, val: *Insn, fail: *BasicBlock, ctx: PatternCtx) !void {
        if (node.*.constant) |k| try patternEqq(scope, try cc.compileNode(scope, k), val, fail);
        const fcore = try scope.pushLoadFrozenCore();
        const ary = try cc.emitDeconstruct(scope, val, fail, ctx.cache);

        const reqs = patternList(node.*.requireds);
        const posts = patternList(node.*.posts);
        const has_rest = node.*.rest != null;
        const count = try scope.pushLoadi(reqs.len + posts.len);
        const ok = try scope.pushCall(fcore, "pm_length_ok", &.{ ary, count, if (has_rest) try scope.pushLoadTrue() else try scope.pushLoadFalse() });
        try branchUnless(scope, ok, fail);

        const inner = ctx.nested();
        for (reqs, 0..) |req, i| {
            const elem = try scope.pushCall(ary, "[]", &.{try scope.pushLoadi(i)});
            try cc.compilePattern(scope, req, elem, fail, inner);
        }
        if (node.*.rest) |rest| if (c.PM_NODE_TYPE(rest) == c.PM_SPLAT_NODE) {
            const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(rest));
            if (splat.*.expression) |target| {
                const slice = try scope.pushCall(fcore, "pm_slice", &.{ ary, try scope.pushLoadi(reqs.len), try scope.pushLoadi(posts.len) });
                try cc.compilePattern(scope, target, slice, fail, inner);
            }
        };
        for (posts, 0..) |post, j| {
            const from_end: i64 = -@as(i64, @intCast(posts.len - j));
            const elem = try scope.pushCall(ary, "[]", &.{try scope.pushLoadi(@bitCast(from_end))});
            try cc.compilePattern(scope, post, elem, fail, inner);
        }
    }

    /// `[*pre, pat, pat, *post]`: tries the patterns at each offset in turn,
    /// a loop whose index Braun's construction carries through the back edge.
    fn compileFindPattern(cc: *Compiler, scope: *Scope, node: *const c.pm_find_pattern_node_t, val: *Insn, fail: *BasicBlock, ctx: PatternCtx) !void {
        if (node.*.constant) |k| try patternEqq(scope, try cc.compileNode(scope, k), val, fail);
        const fcore = try scope.pushLoadFrozenCore();
        const ary = try cc.emitDeconstruct(scope, val, fail, ctx.cache);

        const reqs = patternList(node.*.requireds);
        const count = try scope.pushLoadi(reqs.len);
        const limit = try scope.pushCall(fcore, "pm_find_limit", &.{ ary, count });

        const index = try scope.freshVar();
        try scope.writeVariable(index, scope.currentBlock(), try scope.pushLoadi(0));
        const header = try scope.newBlock();
        const advance = try scope.newBlock();
        try scope.pushJump(header);

        scope.setCurrentBlock(header);
        const at = try scope.readVariable(index, header);
        try branchUnless(scope, try scope.pushCall(at, "<=", &.{limit}), fail);

        // A missing key at one offset is only a mismatch there: a later offset
        // may still match.
        const inner: PatternCtx = .{ .single = false, .cache = null };
        for (reqs, 0..) |req, k| {
            const pos = if (k == 0) at else try scope.pushCall(at, "+", &.{try scope.pushLoadi(k)});
            const elem = try scope.pushCall(ary, "[]", &.{pos});
            try cc.compilePattern(scope, req, elem, advance, inner);
        }
        if (node.*.left.*.expression) |target| {
            const pre = try scope.pushCall(ary, "[]", &.{ try scope.pushLoadi(0), at });
            try cc.compilePattern(scope, target, pre, fail, inner);
        }
        if (node.*.right) |right| if (right.*.expression) |target| {
            const post = try scope.pushCall(fcore, "pm_find_post", &.{ ary, at, count });
            try cc.compilePattern(scope, target, post, fail, inner);
        };
        const matched = try scope.newBlock();
        try scope.pushJump(matched);

        try scope.sealBlock(advance);
        scope.setCurrentBlock(advance);
        try scope.writeVariable(index, advance, try scope.pushCall(at, "+", &.{try scope.pushLoadi(1)}));
        try cc.reloadCapturedForBackEdge(scope);
        try scope.pushJump(header);
        try scope.sealBlock(header);
        scope.retireVar(index);

        try scope.sealBlock(matched);
        scope.setCurrentBlock(matched);
    }

    /// `Const(k: pat, **rest)`: `Const === val`, then `val.deconstruct_keys`, then
    /// each key present and matching, then whatever the rest requires.
    fn compileHashPattern(cc: *Compiler, scope: *Scope, node: *const c.pm_hash_pattern_node_t, val: *Insn, fail: *BasicBlock, ctx: PatternCtx) !void {
        if (node.*.constant) |k| try patternEqq(scope, try cc.compileNode(scope, k), val, fail);
        const fcore = try scope.pushLoadFrozenCore();
        const elements = patternList(node.*.elements);

        const keys = try cc.allocator.alloc(*Insn, elements.len);
        defer cc.allocator.free(keys);
        for (elements, 0..) |el, i| {
            if (c.PM_NODE_TYPE(el) != c.PM_ASSOC_NODE) return cc.notImplemented(el, "a hash pattern element");
            const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(el));
            keys[i] = try cc.compileNode(scope, assoc.*.key);
        }
        const key_list = try scope.pushCall(fcore, "pm_keys", keys);

        // `**rest` takes every other pair and `**nil` has to see that there are
        // none, so either asks #deconstruct_keys for all of them.
        const rest = node.*.rest;
        const wants_all = if (rest) |r| switch (c.PM_NODE_TYPE(r)) {
            c.PM_ASSOC_SPLAT_NODE => @as(*const c.pm_assoc_splat_node_t, @ptrCast(@alignCast(r))).*.value != null,
            c.PM_NO_KEYWORDS_PARAMETER_NODE => true,
            else => false,
        } else false;
        const wanted = if (wants_all) try scope.pushLoadNil() else key_list;
        // Called here rather than in a helper, so the caller's refinements apply.
        try branchUnless(scope, try scope.pushCall(val, "respond_to?", &.{try scope.pushLoadSymbol("deconstruct_keys")}), fail);
        const hash = try scope.pushCall(fcore, "pm_check_deconstruct_keys", &.{try scope.pushCall(val, "deconstruct_keys", &.{wanted})});

        // `in {}` matches only an empty hash.
        if (elements.len == 0 and rest == null) try branchUnless(scope, try scope.pushCall(hash, "empty?", &.{}), fail);

        const inner = ctx.nested();
        for (elements, 0..) |el, i| {
            const assoc: *const c.pm_assoc_node_t = @ptrCast(@alignCast(el));
            const present = if (ctx.single)
                try scope.pushCall(fcore, "pm_key_required", &.{ hash, keys[i] })
            else
                try scope.pushCall(hash, "key?", &.{keys[i]});
            try branchUnless(scope, present, fail);
            const value = try scope.pushCall(hash, "[]", &.{keys[i]});
            const pat = assoc.*.value orelse return cc.notImplemented(el, "a hash pattern key with no value");
            // `k:` binds the local `k`.
            const target = if (c.PM_NODE_TYPE(pat) == c.PM_IMPLICIT_NODE)
                @as(*const c.pm_implicit_node_t, @ptrCast(@alignCast(pat))).*.value
            else
                pat;
            try cc.compilePattern(scope, target, value, fail, inner);
        }

        if (rest) |r| switch (c.PM_NODE_TYPE(r)) {
            c.PM_ASSOC_SPLAT_NODE => if (@as(*const c.pm_assoc_splat_node_t, @ptrCast(@alignCast(r))).*.value) |target| {
                const others = try scope.pushCall(fcore, "pm_hash_rest", &.{ hash, key_list });
                try cc.compilePattern(scope, target, others, fail, inner);
            },
            // `**nil`: no keys besides the named ones.
            c.PM_NO_KEYWORDS_PARAMETER_NODE => try branchUnless(scope, try scope.pushCall(fcore, "pm_hash_rest_empty", &.{ hash, key_list }), fail),
            else => return cc.notImplemented(r, "a hash pattern rest"),
        };
    }

    /// An `in` clause's pattern and its `if`/`unless` guard, if any.
    fn compileInClause(cc: *Compiler, scope: *Scope, pattern: *const c.pm_node_t, val: *Insn, fail: *BasicBlock, ctx: PatternCtx) !void {
        const guard: ?struct { pred: *const c.pm_node_t, stmts: *const c.pm_statements_node_t, unless: bool } = switch (c.PM_NODE_TYPE(pattern)) {
            c.PM_IF_NODE => blk: {
                const n: *const c.pm_if_node_t = @ptrCast(@alignCast(pattern));
                break :blk .{ .pred = n.*.predicate, .stmts = n.*.statements, .unless = false };
            },
            c.PM_UNLESS_NODE => blk: {
                const n: *const c.pm_unless_node_t = @ptrCast(@alignCast(pattern));
                break :blk .{ .pred = n.*.predicate, .stmts = n.*.statements, .unless = true };
            },
            else => null,
        };
        const g = guard orelse return cc.compilePattern(scope, pattern, val, fail, ctx);
        try cc.compilePattern(scope, g.stmts.*.body.nodes[0], val, fail, ctx);
        const ok = try scope.newBlock();
        const cond = try cc.compilePredicate(scope, g.pred);
        if (g.unless) try scope.pushCond(cond, fail, ok) else try scope.pushCond(cond, ok, fail);
        try scope.sealBlock(ok);
        scope.setCurrentBlock(ok);
    }

    fn inClausePattern(pattern: *const c.pm_node_t) *const c.pm_node_t {
        return switch (c.PM_NODE_TYPE(pattern)) {
            c.PM_IF_NODE => @as(*const c.pm_if_node_t, @ptrCast(@alignCast(pattern))).*.statements.*.body.nodes[0],
            c.PM_UNLESS_NODE => @as(*const c.pm_unless_node_t, @ptrCast(@alignCast(pattern))).*.statements.*.body.nodes[0],
            else => pattern,
        };
    }

    fn compileCaseMatchNode(cc: *Compiler, scope: *Scope, node: *const c.pm_case_match_node_t) !*Insn {
        const subject = try cc.compileNode(scope, node.*.predicate);
        const clauses = patternList(node.*.conditions);

        var deconstructs = false;
        for (clauses) |cl| {
            const in_node: *const c.pm_in_node_t = @ptrCast(@alignCast(cl));
            if (patternDeconstructs(inClausePattern(in_node.*.pattern))) deconstructs = true;
        }
        const ctx: PatternCtx = .{
            .single = clauses.len == 1 and node.*.else_clause == null,
            .cache = if (deconstructs) try scope.pushCall(try scope.pushLoadFrozenCore(), "pm_cache", &.{}) else null,
        };

        // Braun's construction joins the arms' values at `exit`.
        const result = try scope.freshVar();
        const exit = try scope.newBlock();
        var reaches_exit = false;

        for (clauses) |cl| {
            const in_node: *const c.pm_in_node_t = @ptrCast(@alignCast(cl));
            const next = try scope.newBlock();
            try cc.compileInClause(scope, in_node.*.pattern, subject, next, ctx);
            const val = if (in_node.*.statements) |stmts| try cc.compileNode(scope, @ptrCast(stmts)) else try scope.pushLoadNil();
            if (!scope.currentBlock().isTerminated()) {
                try scope.writeVariable(result, scope.currentBlock(), val);
                try scope.pushJump(exit);
                reaches_exit = true;
            }
            try scope.sealBlock(next);
            scope.setCurrentBlock(next);
        }

        const else_val = if (node.*.else_clause) |els|
            try cc.compileNode(scope, @ptrCast(els))
        else blk: {
            _ = try scope.pushCall(try scope.pushLoadFrozenCore(), "pm_no_match", &.{subject});
            break :blk try scope.pushLoadNil();
        };
        if (!scope.currentBlock().isTerminated()) {
            try scope.writeVariable(result, scope.currentBlock(), else_val);
            try scope.pushJump(exit);
            reaches_exit = true;
        }

        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);
        // Every arm returned, so `exit` is unreachable and cleanup drops it.
        const out = if (reaches_exit) try scope.readVariable(result, exit) else try scope.pushLoadNil();
        scope.retireVar(result);
        return out;
    }

    /// `value in pattern`: true or false.
    fn compileMatchPredicateNode(cc: *Compiler, scope: *Scope, node: *const c.pm_match_predicate_node_t) !*Insn {
        const val = try cc.compileNode(scope, node.*.value);
        const ctx: PatternCtx = .{
            .single = false,
            .cache = if (patternDeconstructs(node.*.pattern)) try scope.pushCall(try scope.pushLoadFrozenCore(), "pm_cache", &.{}) else null,
        };
        const result = try scope.freshVar();
        const no = try scope.newBlock();
        const exit = try scope.newBlock();
        try cc.compilePattern(scope, node.*.pattern, val, no, ctx);
        try scope.writeVariable(result, scope.currentBlock(), try scope.pushLoadTrue());
        try scope.pushJump(exit);
        try scope.sealBlock(no);
        scope.setCurrentBlock(no);
        try scope.writeVariable(result, no, try scope.pushLoadFalse());
        try scope.pushJump(exit);
        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);
        const out = try scope.readVariable(result, exit);
        scope.retireVar(result);
        return out;
    }

    /// `value => pattern`: nil, or NoMatchingPatternError.
    fn compileMatchRequiredNode(cc: *Compiler, scope: *Scope, node: *const c.pm_match_required_node_t) !*Insn {
        const val = try cc.compileNode(scope, node.*.value);
        const ctx: PatternCtx = .{
            .single = true,
            .cache = if (patternDeconstructs(node.*.pattern)) try scope.pushCall(try scope.pushLoadFrozenCore(), "pm_cache", &.{}) else null,
        };
        const no = try scope.newBlock();
        const exit = try scope.newBlock();
        try cc.compilePattern(scope, node.*.pattern, val, no, ctx);
        try scope.pushJump(exit);
        try scope.sealBlock(no);
        scope.setCurrentBlock(no);
        _ = try scope.pushCall(try scope.pushLoadFrozenCore(), "pm_no_match", &.{val});
        try scope.pushJump(exit);
        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);
        return try scope.pushLoadNil();
    }

    fn compileIfNode(cc: *Compiler, scope: *Scope, node: *const c.pm_if_node_t) !*Insn {
        const predicate = try cc.compilePredicate(scope, node.*.predicate);

        const then_entry = try scope.newBlock();
        const else_entry = try scope.newBlock();
        const if_exit = try scope.newBlock();

        try scope.pushCond(predicate, then_entry, else_entry);

        // Nobody else can jump to these two blocks
        try scope.sealBlock(then_entry);
        try scope.sealBlock(else_entry);

        // Compile the true branch and get a return value
        scope.setCurrentBlock(then_entry);
        const truthy = if (node.*.statements) |then|
            try cc.compileNode(scope, @ptrCast(then))
        else
            try scope.pushLoadNil();

        const then_terminated = scope.currentBlock().isTerminated();

        // Check if someone put "return" in the if statement. If they did,
        // compileReturnNode's pushLeave already filled the block; otherwise
        // pushJump does so here.
        if (!then_terminated) {
            try scope.pushJump(if_exit);
        }

        // Compile the false branch and get a return value
        scope.setCurrentBlock(else_entry);
        const falsy = if (node.*.subsequent) |sub|
            try cc.compileNode(scope, @ptrCast(sub))
        else
            try scope.pushLoadNil();

        const else_terminated = scope.currentBlock().isTerminated();

        // Check if someone put a return in the else side. Same logic as
        // the then arm — either compileReturnNode filled it or pushJump does.
        if (!else_terminated) {
            try scope.pushJump(if_exit);
        }

        // Both sides got a return
        if (then_terminated and else_terminated) {
            try scope.sealBlock(if_exit);
            scope.setCurrentBlock(if_exit);
            return try scope.pushLoadNil();
        } else {
            // Nobody else can jump to if_exit now.
            try scope.sealBlock(if_exit);
            scope.setCurrentBlock(if_exit);

            if (then_terminated) {
                return falsy;
            } else if (else_terminated) {
                return truthy;
            } else {
                var phi_params: std.ArrayList(*Insn) = .empty;
                try phi_params.appendSlice(cc.allocator, &.{ truthy, falsy });
                return try scope.pushPhi(phi_params);
            }
        }
    }

    fn compileImplicitNode(self: *Compiler, scope: *Scope, node: *const c.pm_implicit_node_t) !*Insn {
        return try self.compileNode(scope, node.*.value);
    }

    fn compileIndexOperatorWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_index_operator_write_node_t) !*Insn {
        // Safe navigation is unhandled (see `compileIndexOrWriteNode`); a block on
        // the index (`a[&blk] += v`) isn't supported either.
        if ((node.*.base.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) != 0 or node.*.block != null)
            return self.notImplemented(@ptrCast(node), null);

        const recv = try self.compileNode(scope, node.*.receiver);
        var flags: ir.CallFlags = .{ .self_call = false };
        var params: std.ArrayList(*Insn) = if (node.*.arguments) |argnode|
            try self.compileArguments(scope, argnode, &flags)
        else
            .empty;
        defer params.deinit(self.allocator);

        // `a[k] op= v` is straight-line, not short-circuit: read the element once,
        // apply the operator, and store the result back with the same receiver and
        // index arguments. The expression's value is the operator's result.
        const current = try indexRead(scope, recv, params.items, flags);

        const op = self.stringFromId(node.*.binary_operator);
        const updated = try scope.pushCall(current, op, &.{try self.compileNode(scope, node.*.value)});

        try self.indexWrite(scope, recv, params.items, flags, updated);

        return updated;
    }

    fn compileIndexOrWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_index_or_write_node_t) !*Insn {
        // `base.flags` here holds `pm_call_node_flags`. Of the four that can appear,
        // only SAFE_NAVIGATION (`a&.[k] ||= v`, which must no-op when `a` is nil)
        // changes the lowering, and we don't handle it yet. VARIABLE_CALL never
        // applies to an index, and ATTRIBUTE_WRITE / IGNORE_VISIBILITY don't affect
        // the `[]` / `[]=` dispatch we emit — so we mask for SAFE_NAVIGATION alone
        // rather than bailing on any nonzero flag (the field also carries the common
        // NEWLINE bit and prism internals).
        if ((node.*.base.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) != 0) return self.notImplemented(@ptrCast(node), null);

        var flags: ir.CallFlags = .{ .self_call = false };
        const recv = try self.compileNode(scope, node.*.receiver);
        var params: std.ArrayList(*Insn) = if (node.*.arguments) |argnode|
            try self.compileArguments(scope, argnode, &flags)
        else
            .empty;
        defer params.deinit(self.allocator);

        const value = try indexRead(scope, recv, params.items, flags);
        const cmp = try scope.pushTest(value);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        try scope.pushCond(cmp, on_true, on_false);

        // nobody else can jump to these blocks, so seal them
        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        // Falsy: evaluate the RHS and store it with `[]=`, reusing the receiver
        // and index arguments already computed above. The assignment expression's
        // value is the RHS itself, not whatever `[]=` returns. This arm jumps to
        // merge first, so it is merge's predecessor 0 — the phi lists it first.
        scope.setCurrentBlock(on_false);
        const rhs = try self.compileNode(scope, node.*.value);
        try self.indexWrite(scope, recv, params.items, flags, rhs);
        try scope.pushJump(merge);

        // Truthy: the existing element carries straight through.
        scope.setCurrentBlock(on_true);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, value });
        return try scope.pushPhi(phi_params);
    }

    fn compileIndexAndWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_index_and_write_node_t) !*Insn {
        if ((node.*.base.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) != 0 or node.*.block != null)
            return self.notImplemented(@ptrCast(node), null);

        var flags: ir.CallFlags = .{ .self_call = false };
        const recv = try self.compileNode(scope, node.*.receiver);
        var params: std.ArrayList(*Insn) = if (node.*.arguments) |argnode|
            try self.compileArguments(scope, argnode, &flags)
        else
            .empty;
        defer params.deinit(self.allocator);

        const value = try indexRead(scope, recv, params.items, flags);
        const cmp = try scope.pushTest(value);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        try scope.pushCond(cmp, on_true, on_false);

        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        // Truthy: evaluate the RHS and store it with `[]=`
        scope.setCurrentBlock(on_true);
        const rhs = try self.compileNode(scope, node.*.value);
        try self.indexWrite(scope, recv, params.items, flags, rhs);
        try scope.pushJump(merge);

        // Falsy: the existing element carries straight through.
        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, value });
        return try scope.pushPhi(phi_params);
    }

    /// The fields `recv.m ||= v`, `recv.m &&= v` and `recv.m op= v` share.
    const CallWrite = struct {
        node: *const c.pm_node_t,
        receiver: ?*const c.pm_node_t,
        read_name: c.pm_constant_id_t,
        write_name: c.pm_constant_id_t,
        value: *const c.pm_node_t,
        kind: union(enum) { @"or", @"and", operator: c.pm_constant_id_t },
    };

    fn compileCallOrWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_call_or_write_node_t) !*Insn {
        return cc.compileCallWrite(scope, .{ .node = @ptrCast(node), .receiver = node.*.receiver, .read_name = node.*.read_name, .write_name = node.*.write_name, .value = node.*.value, .kind = .@"or" });
    }

    fn compileCallAndWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_call_and_write_node_t) !*Insn {
        return cc.compileCallWrite(scope, .{ .node = @ptrCast(node), .receiver = node.*.receiver, .read_name = node.*.read_name, .write_name = node.*.write_name, .value = node.*.value, .kind = .@"and" });
    }

    fn compileCallOperatorWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_call_operator_write_node_t) !*Insn {
        return cc.compileCallWrite(scope, .{ .node = @ptrCast(node), .receiver = node.*.receiver, .read_name = node.*.read_name, .write_name = node.*.write_name, .value = node.*.value, .kind = .{ .operator = node.*.binary_operator } });
    }

    fn compileCallWrite(cc: *Compiler, scope: *Scope, w: CallWrite) !*Insn {
        // `self.m ||= v` may reach a private `m` and `m=`.
        const flags: ir.CallFlags = .{ .self_call = if (w.receiver) |r| c.PM_NODE_TYPE(r) == c.PM_SELF_NODE else true };

        if ((w.node.*.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) == 0)
            return cc.compileCallWriteBody(scope, w, if (flags.self_call) .self else .{ .value = try cc.compileNode(scope, w.receiver.?) }, flags);
        const recv = try cc.compileNode(scope, w.receiver.?);
        const skip = try beginNilSkip(scope, recv);
        const value = try cc.compileCallWriteBody(scope, w, .{ .value = recv }, flags);
        return try cc.endNilSkip(scope, skip, value);
    }

    fn compileCallWriteBody(cc: *Compiler, scope: *Scope, w: CallWrite, recv: Scope.Receiver, flags: ir.CallFlags) !*Insn {
        const write_name = cc.stringFromId(w.write_name);
        const current = try scope.pushSend(recv, cc.stringFromId(w.read_name), &.{}, null, flags);

        const op = switch (w.kind) {
            .operator => |op| op,
            .@"or", .@"and" => {
                const store = try scope.newBlock();
                const keep = try scope.newBlock();
                const merge = try scope.newBlock();
                const cmp = try scope.pushTest(current);
                if (w.kind == .@"or")
                    try scope.pushCond(cmp, keep, store)
                else
                    try scope.pushCond(cmp, store, keep);
                try scope.sealBlock(store);
                try scope.sealBlock(keep);

                // The expression's value is `v`, not what `m=` returns. This arm
                // jumps to merge first, so it leads the phi.
                scope.setCurrentBlock(store);
                const rhs = try cc.compileNode(scope, w.value);
                const store_terminated = scope.currentBlock().isTerminated();
                if (!store_terminated) {
                    _ = try scope.pushSend(recv, write_name, &.{rhs}, null, flags);
                    try scope.pushJump(merge);
                }

                scope.setCurrentBlock(keep);
                try scope.pushJump(merge);

                try scope.sealBlock(merge);
                scope.setCurrentBlock(merge);
                if (store_terminated) return current;

                var phi_params: std.ArrayList(*Insn) = .empty;
                try phi_params.appendSlice(cc.allocator, &.{ rhs, current });
                return try scope.pushPhi(phi_params);
            },
        };

        const updated = try scope.pushCall(current, cc.stringFromId(op), &.{try cc.compileNode(scope, w.value)});
        _ = try scope.pushSend(recv, write_name, &.{updated}, null, flags);
        return updated;
    }

    fn compileInstanceVariableOperatorWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_instance_variable_operator_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const current_value = try self.readSelfIvar(scope, name);
        const op = self.stringFromId(node.*.binary_operator);

        const new_value = try scope.pushCall(current_value, op, &.{try self.compileNode(scope, node.*.value)});
        return try self.writeSelfIvar(scope, name, new_value);
    }

    fn compileInstanceVariableOrWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_instance_variable_or_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const current = try self.readSelfIvar(scope, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        // nobody else can jump to these blocks, so seal them
        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        // Falsy: the RHS is stored and is the expression's value. This arm jumps to
        // merge first, so it is merge's predecessor 0 — the phi lists it first.
        scope.setCurrentBlock(on_false);
        const rhs = try self.writeSelfIvar(scope, name, try self.compileNode(scope, node.*.value));
        try scope.pushJump(merge);

        // Truthy: the slot keeps what it had, and nothing is written.
        scope.setCurrentBlock(on_true);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileInstanceVariableAndWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_instance_variable_and_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const current = try self.readSelfIvar(scope, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        // Truthy: the RHS is stored and is the expression's value.
        scope.setCurrentBlock(on_true);
        const rhs = try self.writeSelfIvar(scope, name, try self.compileNode(scope, node.*.value));
        try scope.pushJump(merge);

        // Falsy: nothing is written.
        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileInstanceVariableReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_instance_variable_read_node_t) !*Insn {
        return try cc.readSelfIvar(scope, cc.stringFromId(node.*.name));
    }

    fn compileInstanceVariableWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_instance_variable_write_node_t) !*Insn {
        const value = try cc.compileNode(scope, @ptrCast(node.*.value));
        return try cc.writeSelfIvar(scope, cc.stringFromId(node.*.name), value);
    }

    fn compilePrimitiveCall(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t, name: []const u8, tbl: []const primitive.Builtin) !*Insn {
        // `Primitive.send(recv, :sel, args...)` is a funcall: a direct call that
        // ignores visibility (how `Class#new` reaches the private `initialize`).
        if (std.mem.eql(u8, name, "send")) return cc.compilePrimitiveSend(scope, node);

        if (std.mem.eql(u8, name, "coerce_to")) return cc.compilePrimitiveCoerceTo(scope, node);

        if (std.mem.eql(u8, name, "yield_pair")) return cc.compilePrimitiveYieldPair(scope, node);

        if (std.mem.eql(u8, name, "pack_args")) return cc.compilePrimitivePackArgs(scope, node);

        if (std.mem.eql(u8, name, "rb_getiv") or std.mem.eql(u8, name, "rb_setiv")) {
            if (try cc.compilePrimitiveIvar(scope, node, name)) |insn| return insn;
        }

        var params: std.ArrayList(*Insn) = .empty;
        defer params.deinit(cc.allocator);
        if (node.*.arguments) |argnode| {
            const args = argnode.*.arguments.nodes[0..argnode.*.arguments.size];
            for (args) |arg| try params.append(cc.allocator, try cc.compileNode(scope, arg));
        }

        if (primitive.Inlined.lookup(name)) |inl| {
            try cc.checkPrimitiveArity(name, params.items.len, inl.arity());
            return switch (inl) {
                .rb_builtin_is_string => try scope.pushIsType(params.items[0], .string),
                .rb_builtin_is_array => try scope.pushIsType(params.items[0], .array),
                .rb_builtin_alen => try scope.pushAlen(params.items[0]),
                .rb_builtin_is_fixnum => try scope.pushIsType(params.items[0], .fixnum),
                .rb_builtin_is_proc => try scope.pushIsType(params.items[0], .block),
                .rb_builtin_fixsign => try scope.pushFixSign(params.items[0]),
                .rb_ensure_cmp => try scope.pushCheckCmp(params.items[0], params.items[1], params.items[2]),
            };
        }

        const index = primitive.indexOf(tbl, name) orelse {
            std.debug.print("unknown Primitive.{s}\n", .{name});
            return error.NotImplementedError;
        };
        try cc.checkPrimitiveArity(name, params.items.len, tbl[index].arity);

        return try scope.pushInvokeBuiltin(index, name, params.items);
    }

    fn compilePrimitiveYieldPair(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t) !*Insn {
        var params: std.ArrayList(*Insn) = .empty;
        defer params.deinit(cc.allocator);
        if (node.*.arguments) |argnode| {
            const args = argnode.*.arguments.nodes[0..argnode.*.arguments.size];
            for (args) |arg| try params.append(cc.allocator, try cc.compileNode(scope, arg));
        }
        try cc.checkPrimitiveArity("yield_pair", params.items.len, 2);

        const blk = try scope.pushCheckBlock(try scope.pushLoadBlock());
        const blk_self = try scope.pushBlockSelf(blk);
        return try scope.pushInvokeBlock(blk, blk_self, params.items, true, false, false);
    }

    /// `Primitive.pack_args` in a `|value, argc|` block: marks how the block binds,
    /// and runs nothing.
    fn compilePrimitivePackArgs(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t) !*Insn {
        try cc.checkPrimitiveArity("pack_args", if (node.*.arguments) |a| a.*.arguments.size else 0, 0);
        const a = scope.arity;
        if (!scope.is_block or scope.is_lambda or a.required != 2 or a.optional != 0 or a.post != 0 or
            a.has_rest or a.keywords() != 0 or a.kw_rest)
        {
            return cc.notImplemented(@ptrCast(node), "`Primitive.pack_args` outside a `|value, argc|` block");
        }
        scope.arity.packs = true;
        return try scope.pushLoadNil();
    }

    /// `Primitive.rb_getiv(obj, :name)` and `Primitive.rb_setiv(obj, :name, v)` with a
    /// Symbol literal name are plain ivar reads and writes. Null for any other name,
    /// which takes the native call.
    fn compilePrimitiveIvar(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t, name: []const u8) !?*Insn {
        const write = std.mem.eql(u8, name, "rb_setiv");
        const argnode = node.*.arguments orelse return null;
        const args = argnode.*.arguments.nodes[0..argnode.*.arguments.size];
        if (args.len != @as(usize, if (write) 3 else 2)) return null;
        if (c.PM_NODE_TYPE(args[1]) != c.PM_SYMBOL_NODE) return null;
        const ivar = prism.Prism.unwrapSymbol(@ptrCast(@alignCast(args[1])));

        if (c.PM_NODE_TYPE(args[0]) == c.PM_SELF_NODE) {
            if (!write) return try cc.readSelfIvar(scope, ivar);
            const value = try cc.compileNode(scope, args[2]);
            return try cc.writeSelfIvar(scope, ivar, value);
        }
        const recv = try cc.compileNode(scope, args[0]);
        if (!write) return try scope.pushInstanceVariableRead(recv, ivar);
        const value = try cc.compileNode(scope, args[2]);
        _ = try scope.pushInstanceVariableWrite(recv, ivar, value);
        return value;
    }

    /// `Primitive.send(recv, :selector, args...)`
    /// Make a call but ignore the visibility of the receiving method.
    fn compilePrimitiveSend(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t) !*Insn {
        const argnode = node.*.arguments orelse return cc.notImplemented(@ptrCast(node), "`Primitive.send` without arguments");
        const args = argnode.*.arguments.nodes[0..argnode.*.arguments.size];
        if (args.len < 2) return cc.notImplemented(@ptrCast(node), "`Primitive.send` with fewer than two arguments");

        const recv = try cc.compileNode(scope, args[0]);

        if (c.PM_NODE_TYPE(args[1]) != c.PM_SYMBOL_NODE) return cc.notImplemented(args[1], "`Primitive.send` with a method name that is not a Symbol literal");
        const selector = prism.Prism.unwrapSymbol(@ptrCast(@alignCast(args[1])));

        // `self_call` is the funcall flag: it skips the private-visibility check.
        var flags: ir.CallFlags = .{ .self_call = true, .dispatch = true };
        var params = try cc.compileArgumentsFrom(scope, argnode, &flags, 2, null);
        defer params.deinit(cc.allocator);

        // Forward this frame's block when the tail is `...`.
        const forwards = (argnode.*.base.flags & c.PM_ARGUMENTS_NODE_FLAGS_CONTAINS_FORWARDING) != 0;
        const block_op: ?*Insn = if (forwards)
            try cc.forwardedBlock(scope)
        else
            null;

        return try scope.pushCallWithBlock(recv, selector, params.items, block_op, flags);
    }

    /// The type tags `Primitive.coerce_to(x, :tag)` accepts, and the `TypeSet` each
    /// names. Kept small and explicit rather than routed through the RBS class-name
    /// map: a coercion target is a deliberate choice at a call site, not every class.
    /// What a `coerce_to` tag requires, and the FrozenCore method that converts
    /// anything else into it. A tag without one only checks.
    const CoerceTag = struct { atom: Atom, helper: ?[]const u8 = null };

    fn coerceTag(tag: []const u8) ?CoerceTag {
        const tags = std.StaticStringMap(CoerceTag).initComptime(.{
            .{ "int", CoerceTag{ .atom = .fixnum } },
            .{ "str", CoerceTag{ .atom = .string, .helper = "coerce_to_str" } },
            .{ "long", CoerceTag{ .atom = .fixnum, .helper = "coerce_to_long" } },
            .{ "array", CoerceTag{ .atom = .array, .helper = "coerce_to_array" } },
            .{ "hash", CoerceTag{ .atom = .hash, .helper = "coerce_to_hash" } },
        });
        return tags.get(tag);
    }

    /// `Primitive.coerce_to(x, :int)` — check `x` against the tag's type at run time,
    /// raising `TypeError` on a miss, and narrow the lattice to it on success. A tag
    /// with a helper (`:str`) converts a miss implicitly instead, CRuby's
    /// `rb_convert_type`, and narrows just the same.
    fn compilePrimitiveCoerceTo(cc: *Compiler, scope: *Scope, node: *const c.pm_call_node_t) !*Insn {
        const argnode = node.*.arguments orelse return cc.notImplemented(@ptrCast(node), "`Primitive.coerce_to` without arguments");
        const args = argnode.*.arguments.nodes[0..argnode.*.arguments.size];
        try cc.checkPrimitiveArity("coerce_to", args.len, 2);

        if (c.PM_NODE_TYPE(args[1]) != c.PM_SYMBOL_NODE) return cc.notImplemented(args[1], "`Primitive.coerce_to` with a tag that is not a Symbol literal");
        const tag = prism.Prism.unwrapSymbol(@ptrCast(@alignCast(args[1])));
        const t = coerceTag(tag) orelse {
            std.debug.print("unknown Primitive.coerce_to tag :{s}\n", .{tag});
            return error.NotImplementedError;
        };

        const in = try cc.compileNode(scope, args[0]);
        if (t.helper) |helper| return cc.coerceVia(scope, in, t.atom, helper);
        return try scope.pushCheckType(in, .initOne(t.atom));
    }

    fn checkPrimitiveArity(_: *Compiler, name: []const u8, given: usize, want: u8) !void {
        if (given == want) return;
        std.debug.print("Primitive.{s} expects {d} args, got {d}\n", .{ name, want, given });
        return error.NotImplementedError;
    }

    fn compileParenthesesNode(cc: *Compiler, scope: *Scope, node: *const c.pm_parentheses_node_t) !*Insn {
        if (node.*.body) |body| {
            return try cc.compileNode(scope, body);
        }
        return try scope.pushLoadNil();
    }

    fn compileUndefNode(self: *Compiler, scope: *Scope, node: *const c.pm_undef_node_t) !*Insn {
        if (node.*.names.size > 0) {
            const fcore = try scope.pushLoadFrozenCore();
            const cref = try scope.readVariable(.cref, scope.currentBlock());
            const list = node.*.names.nodes[0..node.*.names.size];
            for (list) |child| {
                const val = try self.compileNode(scope, child);
                _ = try scope.pushCall(fcore, "undefine_method", &.{ cref, val });
            }
        }
        return try scope.pushLoadNil();
    }

    fn compileUnlessNode(cc: *Compiler, scope: *Scope, node: *const c.pm_unless_node_t) !*Insn {
        const predicate = try cc.compilePredicate(scope, node.*.predicate);

        const body_entry = try scope.newBlock(); // predicate falsey
        const else_entry = try scope.newBlock(); // predicate truthy
        const unless_exit = try scope.newBlock();

        // Truthy skips the body and runs the else clause; falsey runs the body.
        try scope.pushCond(predicate, else_entry, body_entry);

        // Nobody else can jump to these two blocks.
        try scope.sealBlock(body_entry);
        try scope.sealBlock(else_entry);

        // Body arm (predicate falsey). `statements` is null for an empty body.
        scope.setCurrentBlock(body_entry);
        const body_val = if (node.*.statements) |stmts|
            try cc.compileNode(scope, @ptrCast(stmts))
        else
            try scope.pushLoadNil();
        const body_terminated = scope.currentBlock().isTerminated();
        if (!body_terminated) try scope.pushJump(unless_exit);

        // Else arm (predicate truthy).
        scope.setCurrentBlock(else_entry);
        const else_val = if (node.*.else_clause) |els|
            try cc.compileNode(scope, @ptrCast(els))
        else
            try scope.pushLoadNil();
        const else_terminated = scope.currentBlock().isTerminated();
        if (!else_terminated) try scope.pushJump(unless_exit);

        try scope.sealBlock(unless_exit);
        scope.setCurrentBlock(unless_exit);

        if (body_terminated and else_terminated) {
            return try scope.pushLoadNil();
        } else if (body_terminated) {
            return else_val;
        } else if (else_terminated) {
            return body_val;
        } else {
            // The body arm jumps to the exit first, so it is predecessor 0; the
            // phi lists its value first to match, same convention as the `if`.
            var phi_params: std.ArrayList(*Insn) = .empty;
            try phi_params.appendSlice(cc.allocator, &.{ body_val, else_val });
            return try scope.pushPhi(phi_params);
        }
    }

    fn compileAliasMethodNode(self: *Compiler, scope: *Scope, node: *const c.pm_alias_method_node_t) !*Insn {
        const cref = try scope.pushLoadCref();
        const new_name = try self.compileNode(scope, node.*.new_name);
        const old_name = try self.compileNode(scope, node.*.old_name);
        try scope.pushAliasMethod(cref, new_name, old_name);
        // The LIR op writes no register, so returning the insn would leave `leave`
        // reading a slot nothing defines. CRuby's `set_method_alias` returns nil too.
        return scope.pushLoadNil();
    }

    fn compileAndNode(cc: *Compiler, scope: *Scope, node: *const c.pm_and_node_t) !*Insn {
        return cc.compileShortCircuit(scope, node.*.left, node.*.right, true);
    }

    fn compileArrayNode(self: *Compiler, scope: *Scope, node: *const c.pm_array_node_t) !*Insn {
        const n = node.*.elements.size;
        // `[]` leaves `nodes` null, which is not a slice-able pointer.
        const bound = try self.typedLiteral(scope, @ptrCast(node), "Array");
        if (n == 0) {
            const array = try scope.pushNewArray(try scope.pushLoadi(0));
            if (bound) |app| try self.bindTypes(scope, array, app);
            return array;
        }
        return self.compileArrayElements(scope, node.*.elements.nodes[0..n], bound);
    }

    /// With `bound`, the array is bound before it is filled, so every element is
    /// checked as it is stored.
    fn compileArrayElements(self: *Compiler, scope: *Scope, elements: []const [*c]c.pm_node_t, bound: ?rbs.TypeApplication) !*Insn {
        const n = elements.len;
        if (bound == null and n == 1 and c.PM_NODE_TYPE(elements[0]) == c.PM_SPLAT_NODE) {
            const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(elements[0]));
            const expr = splat.*.expression orelse return self.notImplemented(elements[0], "bare `*` in an array literal");
            return try self.splatToNewArray(scope, try self.compileNode(scope, expr));
        }

        var splats: usize = 0;
        for (elements) |element| {
            if (c.PM_NODE_TYPE(element) == c.PM_SPLAT_NODE) splats += 1;
        }

        // Capacity, not length: room for the elements we can count here. Each splat
        // grows the array past this, which is `ary_concat`'s problem.
        const array = try scope.pushNewArray(try scope.pushLoadi(n - splats));
        if (bound) |app| try self.bindTypes(scope, array, app);
        // Hoisted, so a literal with several splats loads the receiver once. This
        // block dominates every block the elements below go on to create.
        const fcore = if (splats > 0) try scope.pushLoadFrozenCore() else null;

        var splatted = false;
        for (elements, 0..) |element, i| {
            if (c.PM_NODE_TYPE(element) == c.PM_SPLAT_NODE) {
                const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(element));
                // A bare `*` is legal only as a multiple-assignment target.
                const expr = splat.*.expression orelse return self.notImplemented(element, null);
                const src = try self.splatToNewArray(scope, try self.compileNode(scope, expr));
                _ = try scope.pushCall(fcore.?, "ary_concat", &.{ array, src });
                splatted = true;
            } else if (onlyAssocSplats(element)) {
                // `[1, **h]`: always last, and gone when `h` is empty.
                const hash = try self.compileNode(scope, element);
                const fc = fcore orelse try scope.pushLoadFrozenCore();
                _ = try scope.pushCall(fc, "ary_push_kwsplat", &.{ array, hash });
            } else {
                const val = try self.compileNode(scope, element);
                if (splatted) {
                    // Past a splat the length is a runtime fact, so the element has
                    // no index to store at and appends instead.
                    _ = try scope.pushCall(fcore.?, "ary_push", &.{ array, val });
                } else {
                    try scope.pushAset(array, try scope.pushLoadi(i), val);
                }
            }
        }
        return array;
    }

    fn onlyAssocSplats(node: *const c.pm_node_t) bool {
        if (c.PM_NODE_TYPE(node) != c.PM_KEYWORD_HASH_NODE) return false;
        const kw: *const c.pm_keyword_hash_node_t = @ptrCast(@alignCast(node));
        for (kw.*.elements.nodes[0..kw.*.elements.size]) |e| {
            if (c.PM_NODE_TYPE(e) != c.PM_ASSOC_SPLAT_NODE) return false;
        }
        return true;
    }

    fn compileRangeNode(cc: *Compiler, scope: *Scope, node: *const c.pm_range_node_t) !*Insn {
        // An absent bound is nil, which is what `(1..).end` answers.
        const begin = if (node.*.left) |l| try cc.compileNode(scope, l) else try scope.pushLoadNil();
        const end = if (node.*.right) |r| try cc.compileNode(scope, r) else try scope.pushLoadNil();
        const exclude = (node.*.base.flags & c.PM_RANGE_FLAGS_EXCLUDE_END) != 0;
        if (node.*.left != null and node.*.right != null) try cc.checkRange(scope, begin, end);
        return try scope.pushNewRange(begin, end, exclude);
    }

    /// Two Fixnums always compare; any other pair goes through the FrozenCore check.
    fn checkRange(cc: *Compiler, scope: *Scope, begin: *Insn, end: *Insn) !void {
        _ = cc;
        const end_test = try scope.newBlock();
        const slow = try scope.newBlock();
        const done = try scope.newBlock();
        try scope.pushCond(try scope.pushIsType(begin, .fixnum), end_test, slow);
        try scope.sealBlock(end_test);

        scope.setCurrentBlock(end_test);
        try scope.pushCond(try scope.pushIsType(end, .fixnum), done, slow);
        try scope.sealBlock(slow);

        scope.setCurrentBlock(slow);
        const fcore = try scope.pushLoadFrozenCore();
        _ = try scope.pushCall(fcore, "check_range", &.{ begin, end });
        try scope.pushJump(done);

        try scope.sealBlock(done);
        scope.setCurrentBlock(done);
    }

    fn compileFlipFlopNode(cc: *Compiler, scope: *Scope, node: *const c.pm_flip_flop_node_t) !*Insn {
        const cond_l = node.*.left orelse return cc.notImplemented(@ptrCast(node), "a flip-flop with no left condition");
        const cond_r = node.*.right orelse return cc.notImplemented(@ptrCast(node), "a flip-flop with no right condition");
        // `..` (inclusive) re-tests the end side the same pass it turns on; `...`
        // (exclusive-end flag) waits at least one more pass.
        const two_dot = (node.*.base.flags & c.PM_RANGE_FLAGS_EXCLUDE_END) == 0;

        // The owning non-block scope and the env depth out to it. An `eval` owns its
        // own: the scopes past it are frames that already exist, with no slot to add.
        var owning = scope;
        var depth: u16 = 0;
        while (owning.is_block and !owning.is_eval) : (depth += 1) owning = owning.parent orelse return cc.notImplemented(@ptrCast(node), "a flip-flop in a block with no enclosing method");

        const gop = try owning.flip_flops.getOrPut(owning.arena.allocator(), @intFromPtr(node));
        if (!gop.found_existing) {
            gop.value_ptr.* = try owning.reserveHiddenLocal();
            try owning.seedHiddenLocalFalse(gop.value_ptr.*);
        }
        const slot = gop.value_ptr.*;

        // A synthetic SSA variable carries the boolean out of the machine's arms;
        // Braun's phi construction joins them at `done`.
        const result_var = try scope.freshVar();

        const on = try scope.newBlock();
        const off = try scope.newBlock();
        const done = try scope.newBlock();

        // Dispatch on the current state.
        const state = try cc.readSlotAt(scope, slot, depth);
        try scope.pushCond(state, on, off);
        try scope.sealBlock(on);
        try scope.sealBlock(off);

        // ON: test the end side only. The pass that turns off is still `true`.
        scope.setCurrentBlock(on);
        {
            const r = try cc.compileNode(scope, cond_r);
            const stay = try scope.newBlock();
            const turn_off = try scope.newBlock();
            try scope.pushCond(r, turn_off, stay);
            try scope.sealBlock(stay);
            try scope.sealBlock(turn_off);

            scope.setCurrentBlock(turn_off);
            try cc.writeSlotAt(scope, slot, depth, try scope.pushLoadFalse());
            try scope.writeVariable(result_var, scope.currentBlock(), try scope.pushLoadTrue());
            try scope.pushJump(done);

            scope.setCurrentBlock(stay);
            try scope.writeVariable(result_var, scope.currentBlock(), try scope.pushLoadTrue());
            try scope.pushJump(done);
        }

        // OFF: test the start side only.
        scope.setCurrentBlock(off);
        {
            const l = try cc.compileNode(scope, cond_l);
            const rising = try scope.newBlock();
            const stay_off = try scope.newBlock();
            try scope.pushCond(l, rising, stay_off);
            try scope.sealBlock(rising);
            try scope.sealBlock(stay_off);

            // Still off: the whole flip-flop is `false` this pass.
            scope.setCurrentBlock(stay_off);
            try scope.writeVariable(result_var, scope.currentBlock(), try scope.pushLoadFalse());
            try scope.pushJump(done);

            // Rising edge: turn on. The rising pass is `true`; `..` re-tests the end
            // side the same pass, `...` does not.
            scope.setCurrentBlock(rising);
            try cc.writeSlotAt(scope, slot, depth, try scope.pushLoadTrue());
            if (two_dot) {
                const r = try cc.compileNode(scope, cond_r);
                const re_off = try scope.newBlock();
                const re_on = try scope.newBlock();
                try scope.pushCond(r, re_off, re_on);
                try scope.sealBlock(re_off);
                try scope.sealBlock(re_on);

                scope.setCurrentBlock(re_off);
                try cc.writeSlotAt(scope, slot, depth, try scope.pushLoadFalse());
                try scope.writeVariable(result_var, scope.currentBlock(), try scope.pushLoadTrue());
                try scope.pushJump(done);

                scope.setCurrentBlock(re_on);
                try scope.writeVariable(result_var, scope.currentBlock(), try scope.pushLoadTrue());
                try scope.pushJump(done);
            } else {
                try scope.writeVariable(result_var, scope.currentBlock(), try scope.pushLoadTrue());
                try scope.pushJump(done);
            }
        }

        try scope.sealBlock(done);
        scope.setCurrentBlock(done);
        const result = try scope.readVariable(result_var, done);
        scope.retireVar(result_var);
        return result;
    }

    fn compileOrNode(cc: *Compiler, scope: *Scope, node: *const c.pm_or_node_t) !*Insn {
        return cc.compileShortCircuit(scope, node.*.left, node.*.right, false);
    }

    /// Short-circuit `&&`/`||`.
    fn compileShortCircuit(cc: *Compiler, scope: *Scope, left_node: *c.pm_node_t, right_node: *c.pm_node_t, is_and: bool) !*Insn {
        const left = try cc.compileNode(scope, left_node);

        const eval_right = try scope.newBlock();
        const short_circuit = try scope.newBlock();
        const merge = try scope.newBlock();

        // `&&`: a truthy left means the result depends on the right, so branch
        // to eval_right; a falsy left short-circuits to `left`. `||` swaps the
        // two targets. `cond` applies its own truthiness test, so the raw
        // operand value is a fine condition.
        if (is_and)
            try scope.pushCond(left, eval_right, short_circuit)
        else
            try scope.pushCond(left, short_circuit, eval_right);

        // Nobody else jumps into these two.
        try scope.sealBlock(eval_right);
        try scope.sealBlock(short_circuit);

        // Evaluate the right operand. It jumps to merge first, so it is merge's
        // predecessor 0 — the phi lists its value first to match.
        scope.setCurrentBlock(eval_right);
        const right = try cc.compileNode(scope, right_node);
        const right_terminated = scope.currentBlock().isTerminated();
        if (!right_terminated) {
            try scope.pushJump(merge);
        }

        // The short-circuit arm just carries `left` through to merge.
        scope.setCurrentBlock(short_circuit);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        // If the right operand terminated its block (e.g. `a && return`), only
        // the short-circuit arm reaches merge, so the value is just `left`.
        if (right_terminated) {
            return left;
        }

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ right, left });
        return try scope.pushPhi(phi_params);
    }

    /// A predicate is any expression evaluated for its truthiness: compile it
    /// to a value, then `tst` it to a boolean. There is nothing type-specific to
    /// do — `compileNode` already rejects genuinely unimplemented nodes — so this
    /// takes anything an expression position takes (`self`, `a && b`, `!x`, ...).
    fn compilePredicate(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t) !*Insn {
        const val = try cc.compileNode(scope, node);
        return try scope.pushTest(val);
    }

    fn compileTrueNode(_: *Compiler, scope: *Scope, _: *const c.pm_true_node_t) !*Insn {
        return try scope.pushLoadTrue();
    }

    fn compileFalseNode(_: *Compiler, scope: *Scope, _: *const c.pm_false_node_t) !*Insn {
        return try scope.pushLoadFalse();
    }

    fn compileFloatNode(_: *Compiler, scope: *Scope, node: *const c.pm_float_node_t) !*Insn {
        return try scope.pushLoadFloat(node.*.value);
    }

    fn compileIntegerNode(_: *Compiler, scope: *Scope, node: *const c.pm_integer_node_t) !*Insn {
        return try loadInteger(scope, &node.*.value);
    }

    fn compileRationalNode(_: *Compiler, scope: *Scope, node: *const c.pm_rational_node_t) !*Insn {
        const num = try loadInteger(scope, &node.*.numerator);
        const den = try loadInteger(scope, &node.*.denominator);
        return try scope.pushInvokeBuiltin(primitive.indexOf(&primitive.table, "rb_rational_raw").?, "rb_rational_raw", &.{ num, den });
    }

    fn compileImaginaryNode(cc: *Compiler, scope: *Scope, node: *const c.pm_imaginary_node_t) !*Insn {
        const imag = try cc.compileNode(scope, node.*.numeric);
        const real = try scope.pushLoadi(0);
        return try scope.pushInvokeBuiltin(primitive.indexOf(&primitive.table, "rb_complex_raw").?, "rb_complex_raw", &.{ real, imag });
    }

    fn loadInteger(scope: *Scope, int: *const c.pm_integer_t) !*Insn {
        if (int.length <= 2) {
            const mag = c.pm_integer_uint64_value(int);
            if (mag <= std.math.maxInt(i64)) {
                const signed: i64 = @intCast(mag);
                const v = if (int.negative) -signed else signed;
                if (Value.fixnumFits(v)) return try scope.pushLoadi(@bitCast(v));
            }
            const digits = try scope.arena.allocator().dupe(u64, &.{mag});
            return try scope.pushLoadBignum(digits, int.negative);
        }

        // Paired up into 64-bit digits, which is what a bignum holds.
        var len: u32 = 0;
        const words = c.pm_integer_words(int, &len)[0..len];
        const digits = try scope.arena.allocator().alloc(u64, (words.len + 1) / 2);
        for (digits, 0..) |*d, i| {
            const hi: u64 = if (2 * i + 1 < words.len) words[2 * i + 1] else 0;
            d.* = (hi << 32) | words[2 * i];
        }
        return try scope.pushLoadBignum(digits, int.negative);
    }

    fn compileInterpolatedStringNode(cc: *Compiler, scope: *Scope, node: *const c.pm_interpolated_string_node_t) !*Insn {
        const parts = node.*.parts.nodes[0..node.*.parts.size];

        // Adjacent literals — `"a" "b"`, a heredoc's plain lines. There is nothing to
        // interpolate, and CRuby joins these at parse time, so join them here into one
        // literal. That is also the only way a frozen result can be the pool's own
        // object rather than something `concatstring` freshly allocated.
        if (parts.len > 0 and allStringNodes(parts)) {
            var bytes: std.ArrayList(u8) = .empty;
            for (parts) |part| {
                try bytes.appendSlice(scope.arena.allocator(), prism.Prism.unwrapString(@ptrCast(@alignCast(part))));
            }
            var flags: c.pm_node_flags_t = 0;
            for (parts) |part| flags |= part.*.flags;
            const joined = try scope.pushLoadString(bytes.items, cc.literalEncoding(flags));
            if ((node.*.base.flags & c.PM_INTERPOLATED_STRING_NODE_FLAGS_FROZEN) != 0) return joined;
            return try scope.pushDup(joined, .string);
        }

        const result = try cc.compileInterpolationParts(scope, parts);
        if (result.data == .concatstring) return result;
        return try scope.pushDup(result, .string);
    }

    fn compileInterpolationParts(cc: *Compiler, scope: *Scope, parts: []const [*c]c.pm_node_t) !*Insn {
        var acc: ?*Insn = null;
        for (parts) |part| {
            const str = if (c.PM_NODE_TYPE(part) == c.PM_STRING_NODE)
                try cc.compileNode(scope, part)
            else
                try cc.compileObjToString(scope, try cc.compileNode(scope, part));
            // `concatstring` allocates rather than appending, so folding never
            // mutates the literal `acc` started as.
            acc = if (acc) |a| try scope.pushConcatString(a, str) else str;
        }

        // `""` parses as a plain string node, so an empty parts list only turns up
        // for shapes the parser builds oddly; an empty String is still the answer.
        return acc orelse try scope.pushLoadString("", prism.encOf(cc.parser));
    }

    fn compileInterpolatedSymbolNode(self: *Compiler, scope: *Scope, node: *const c.pm_interpolated_symbol_node_t) !*Insn {
        const parts = node.*.parts.nodes[0..node.*.parts.size];

        var acc = if (c.PM_NODE_TYPE(parts[0]) == c.PM_STRING_NODE)
            try self.compileNode(scope, parts[0])
        else
            try self.compileObjToString(scope, try self.compileNode(scope, parts[0]));

        for (parts[1..]) |part| {
            const str = if (c.PM_NODE_TYPE(part) == c.PM_STRING_NODE)
                try self.compileNode(scope, part)
            else
                try self.compileObjToString(scope, try self.compileNode(scope, part));

            acc = try scope.pushConcatString(acc, str);
        }

        return try scope.pushIntern(acc);
    }

    fn compileObjToString(cc: *Compiler, scope: *Scope, val: *Insn) !*Insn {
        const is_str = try scope.pushIsType(val, .string);

        const do_call = try scope.newBlock();
        const already_str = try scope.newBlock();
        const merge = try scope.newBlock();

        try scope.pushCond(is_str, already_str, do_call);

        // Nobody else jumps into these two.
        try scope.sealBlock(do_call);
        try scope.sealBlock(already_str);

        // This arm jumps to merge first, so it is merge's predecessor 0 — the phi lists
        // its value first to match.
        scope.setCurrentBlock(do_call);
        const tos = try scope.pushCall(val, "to_s", &.{});
        const converted = try scope.pushAnyToString(val, tos);
        try scope.pushJump(merge);

        scope.setCurrentBlock(already_str);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ converted, val });
        return try scope.pushGuardType(try scope.pushPhi(phi_params), .initOne(.string));
    }

    /// Whether every part is a plain string literal, which is what separates
    /// `"a" "b"` from `"a#{b}"` — and from `"#{"a"}"`, whose one part is an embedded
    /// statement that happens to contain a string and which CRuby leaves mutable.
    fn allStringNodes(parts: []const ?*c.pm_node_t) bool {
        for (parts) |part| {
            const p = part orelse return false;
            if (c.PM_NODE_TYPE(p) != c.PM_STRING_NODE) return false;
        }
        return true;
    }

    /// The `#{...}` in an interpolation. `statements` is null for `"#{}"`.
    fn compileEmbeddedStatementsNode(cc: *Compiler, scope: *Scope, node: *const c.pm_embedded_statements_node_t) !*Insn {
        const statements = node.*.statements orelse return try scope.pushLoadNil();
        return try cc.compileNode(scope, @ptrCast(statements));
    }

    fn compileEmbeddedVariableNode(cc: *Compiler, scope: *Scope, node: *const c.pm_embedded_variable_node_t) !*Insn {
        return try cc.compileNode(scope, @ptrCast(node.*.variable));
    }

    /// What a string literal is written in: the file's encoding, unless an
    /// escape in it forced another. `\u` forces UTF-8; a high `\x` byte forces
    /// binary, but only where the source could not hold the byte itself.
    fn literalEncoding(cc: *Compiler, flags: c.pm_node_flags_t) encoding.Enc {
        if (flags & c.PM_STRING_FLAGS_FORCED_UTF8_ENCODING != 0) return .utf_8;
        if (flags & c.PM_STRING_FLAGS_FORCED_BINARY_ENCODING != 0) return .ascii_8bit;
        return prism.encOf(cc.parser);
    }

    fn compileStringNode(cc: *Compiler, scope: *Scope, node: *const c.pm_string_node_t) !*Insn {
        const str = try cc.compileStaticString(scope, node);

        // Prism stamps this from the file's `frozen_string_literal` comment, so a
        // literal that stays mutable needs its own copy on every evaluation.
        if ((node.*.base.flags & c.PM_STRING_FLAGS_FROZEN) != 0) return str;
        return try scope.pushDup(str, .string);
    }

    fn compileStaticString(self: *Compiler, scope: *Scope, node: *const c.pm_string_node_t) !*Insn {
        return try scope.pushLoadString(prism.Prism.unwrapString(node), self.literalEncoding(node.*.base.flags));
    }

    /// A regexp literal's encoding. Unlike a string's, the source file's encoding
    /// is only the fallback: `/.../u` and friends name one outright, and prism
    /// reports a `FORCED_*` flag when the literal's own bytes settle it.
    /// A regexp literal's encoding, and whether it is pinned to it
    /// (`Regexp#fixed_encoding?`). An unpinned regexp re-reads itself in the
    /// subject's encoding at match time; a pinned one refuses.
    fn regexpEncoding(cc: *Compiler, flags: c.pm_node_flags_t, src: []const u8) struct { encoding.Enc, bool } {
        // `/u` names an encoding outright and pins the regexp to it.
        if (flags & c.PM_REGULAR_EXPRESSION_FLAGS_UTF_8 != 0) return .{ .utf_8, true };
        // `/n` reads as ASCII-8BIT but is only pinned if the pattern itself pins it.
        if (flags & c.PM_REGULAR_EXPRESSION_FLAGS_ASCII_8BIT != 0) return .{ .ascii_8bit, regexp.pinsEncoding(src) };
        if (flags & c.PM_REGULAR_EXPRESSION_FLAGS_FORCED_BINARY_ENCODING != 0) return .{ .ascii_8bit, true };
        if (flags & c.PM_REGULAR_EXPRESSION_FLAGS_FORCED_UTF8_ENCODING != 0) return .{ .utf_8, true };
        // Whatever the flags say, a pattern that names a character above ASCII
        // has settled its own encoding.
        if (regexp.pinsEncoding(src)) return .{ prism.encOf(cc.parser), true };
        if (flags & c.PM_REGULAR_EXPRESSION_FLAGS_FORCED_US_ASCII_ENCODING != 0) return .{ .utf_8, false };
        return .{ prism.encOf(cc.parser), false };
    }

    const legacy_regexp_flags = c.PM_REGULAR_EXPRESSION_FLAGS_EUC_JP | c.PM_REGULAR_EXPRESSION_FLAGS_WINDOWS_31J;
    const legacy_regexp_message = "/e and /s regexps are not supported: a String is UTF-8 or ASCII-8BIT";

    fn compileRegularExpressionNode(cc: *Compiler, scope: *Scope, node: *const c.pm_regular_expression_node_t) !*Insn {
        const flags = node.*.base.flags;
        if (flags & legacy_regexp_flags != 0) return raiseSyntaxError(scope, legacy_regexp_message);
        const src = prism.Prism.unwrapString(@ptrCast(node));
        const enc, const fixed = cc.regexpEncoding(flags, src);
        return scope.pushLoadRegexp(src, enc, .{
            .ignorecase = flags & c.PM_REGULAR_EXPRESSION_FLAGS_IGNORE_CASE != 0,
            .extended = flags & c.PM_REGULAR_EXPRESSION_FLAGS_EXTENDED != 0,
            .multiline = flags & c.PM_REGULAR_EXPRESSION_FLAGS_MULTI_LINE != 0,
            .fixed_encoding = fixed,
            .encoding_none = flags & c.PM_REGULAR_EXPRESSION_FLAGS_ASCII_8BIT != 0,
        });
    }

    fn compileInterpolatedRegularExpressionNode(
        cc: *Compiler,
        scope: *Scope,
        node: *const c.pm_interpolated_regular_expression_node_t,
    ) !*Insn {
        const flags = node.*.base.flags;
        if (flags & legacy_regexp_flags != 0) return raiseSyntaxError(scope, legacy_regexp_message);
        const parts = node.*.parts.nodes[0..node.*.parts.size];

        // The literal halves, which is what settles `fixed_encoding?` at compile
        // time; the interpolated halves bring their own encoding at run time.
        var literal: std.ArrayList(u8) = .empty;
        for (parts) |part| {
            if (c.PM_NODE_TYPE(part) == c.PM_STRING_NODE) {
                try literal.appendSlice(scope.arena.allocator(), prism.Prism.unwrapString(@ptrCast(@alignCast(part))));
            }
        }

        const enc, const fixed = cc.regexpEncoding(flags, literal.items);
        var options: regexp.Options = .{
            .ignorecase = flags & c.PM_REGULAR_EXPRESSION_FLAGS_IGNORE_CASE != 0,
            .extended = flags & c.PM_REGULAR_EXPRESSION_FLAGS_EXTENDED != 0,
            .multiline = flags & c.PM_REGULAR_EXPRESSION_FLAGS_MULTI_LINE != 0,
            .fixed_encoding = fixed,
            .encoding_none = flags & c.PM_REGULAR_EXPRESSION_FLAGS_ASCII_8BIT != 0,
        };

        // Nothing to interpolate — `"a" "b"`-style adjacency, or a heredoc body.
        // Same object every evaluation, as for a plain literal.
        if (parts.len > 0 and allStringNodes(parts)) {
            return scope.pushLoadRegexp(literal.items, enc, options);
        }

        // `/o` (`ONCE`) is ignored.
        const forced_enc: ?encoding.Enc = if (flags & c.PM_REGULAR_EXPRESSION_FLAGS_UTF_8 != 0) .utf_8 else null;
        // The joined string's own encoding decides, so the compile-time guess is
        // only good for the pinning bit.
        options.fixed_encoding = fixed and (flags & c.PM_REGULAR_EXPRESSION_FLAGS_FORCED_US_ASCII_ENCODING == 0);

        var acc: ?*Insn = null;
        for (parts) |part| {
            const str = if (c.PM_NODE_TYPE(part) == c.PM_STRING_NODE)
                try cc.compileNode(scope, part)
            else
                try cc.compileObjToString(scope, try cc.compileNode(scope, part));
            acc = if (acc) |a| try scope.pushConcatString(a, str) else str;
        }
        const joined = acc orelse try scope.pushLoadString("", prism.encOf(cc.parser));
        return scope.pushToRegexp(joined, options, forced_enc);
    }

    fn compileSymbolNode(_: *Compiler, scope: *Scope, node: *const c.pm_symbol_node_t) !*Insn {
        return try scope.pushLoadSymbol(prism.Prism.unwrapSymbol(node));
    }

    /// A local the env has no slot for. No node to point at: the lookup is by name,
    /// and failing it means the compiler lost track of a capture, not that Ruby
    /// asked for something unsupported.
    fn noLocalSlot(name: []const u8, depth: u16) error{NotImplementedError} {
        if (@import("builtin").is_test) return error.NotImplementedError;
        std.debug.print("unimplemented: local `{s}` at depth {d} has no env slot\n", .{ name, depth });
        return error.NotImplementedError;
    }

    /// A local depth as the scopes count it, from Prism's, which doesn't count the
    /// `for` bodies in between.
    fn realDepth(scope: *Scope, prism_depth: u16) u16 {
        var s = scope;
        var real: u16 = 0;
        var left = prism_depth;
        while (true) {
            if (!s.is_for and !s.is_post_execution) {
                if (left == 0) return real;
                left -= 1;
            }
            s = s.parent orelse return real;
            real += 1;
        }
    }

    fn readLocalAt(cc: *Compiler, scope: *Scope, id: c.pm_constant_id_t, prism_depth: u16) !*Insn {
        const depth = realDepth(scope, prism_depth);
        return try cc.readSlotAt(scope, try cc.slotAt(scope, id, depth), depth);
    }

    fn writeLocalAt(cc: *Compiler, scope: *Scope, id: c.pm_constant_id_t, prism_depth: u16, val: *Insn) !void {
        const depth = realDepth(scope, prism_depth);
        try cc.writeSlotAt(scope, try cc.slotAt(scope, id, depth), depth, val);
    }

    fn slotAt(cc: *Compiler, scope: *Scope, id: c.pm_constant_id_t, depth: u16) !u16 {
        const owner = scope.ancestor(depth) orelse return noLocalSlot(cc.stringFromId(id), depth);
        // An eval's enclosing scopes came from another parse, whose ids aren't ours.
        const slot = if (owner.parser == cc.parser) owner.localSlot(id) else owner.localSlotNamed(cc.stringFromId(id));
        return slot orelse noLocalSlot(cc.stringFromId(id), depth);
    }

    /// This scope's own `Var` for the local Prism calls `id`.
    fn localVar(cc: *Compiler, scope: *Scope, id: c.pm_constant_id_t) !Var {
        return scope.localVar(id) orelse noLocalSlot(cc.stringFromId(id), 0);
    }

    /// `depth` counts scopes, `for` bodies included.
    fn readSlotAt(_: *Compiler, scope: *Scope, slot: u16, depth: u16) !*Insn {
        if (depth == 0) {
            // A captured local lives in the env — read it through this frame's `%ep`
            // so the owner sees the same storage the closure writes. Otherwise SSA.
            const v = scope.local_vars[slot];
            if (scope.isCaptured(v))
                return try scope.pushGetLocal(try scope.readVariable(.ep, scope.currentBlock()), slot);
            return try scope.readVariable(v, scope.currentBlock());
        }
        // Reaching a local from a nested scope captures it in its owner.
        const owner = scope.ancestor(depth).?;
        owner.markCaptured(slot);
        try scope.noteOuter(owner.locals[slot], depth, false);
        return try scope.pushGetLocal(try scope.pushGetEp(depth), slot);
    }

    fn writeSlotAt(cc: *Compiler, scope: *Scope, slot: u16, depth: u16, val: *Insn) !void {
        scope.ancestor(depth).?.noteWrite(slot);
        if (depth == 0) {
            const v = scope.local_vars[slot];
            if (scope.isCaptured(v)) {
                try scope.pushSetLocal(try scope.readVariable(.ep, scope.currentBlock()), slot, val);
                // Reads compiled before the capture was known are SSA, like a loop
                // header's, and only see the write through its definition.
                try scope.bindVariable(v, scope.currentBlock(), val);
                return;
            }
            try scope.writeVariable(v, scope.currentBlock(), val);
            try cc.writeThrough(scope, v, val);
            return;
        }
        const owner = scope.ancestor(depth).?;
        owner.markCaptured(slot);
        try scope.noteOuter(owner.locals[slot], depth, true);
        try scope.pushSetLocal(try scope.pushGetEp(depth), slot, val);
    }

    fn compileLocalVariableOrWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_local_variable_or_write_node_t) !*Insn {
        // Read the local
        const local = try self.readLocalAt(scope, node.*.name, @intCast(node.*.depth));

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        // Test if the local is true
        const cmp = try scope.pushTest(local);
        try scope.pushCond(cmp, on_true, on_false);

        // nobody else can jump to these blocks, so seal them
        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_false);
        const rhs = try self.compileNode(scope, node.*.value);
        try self.writeLocalAt(scope, node.*.name, @intCast(node.*.depth), rhs);
        try scope.pushJump(merge);

        // Truthy: the existing element carries straight through.
        scope.setCurrentBlock(on_true);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, local });
        return try scope.pushPhi(phi_params);
    }

    fn compileLocalVariableReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_local_variable_read_node_t) !*Insn {
        return try cc.readLocalAt(scope, node.*.name, @intCast(node.*.depth));
    }

    fn compileItLocalVariableReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_node_t) !*Insn {
        const depth = realDepth(scope, 0);
        const owner = scope.ancestor(depth) orelse return cc.notImplemented(node, "`it` outside a block");
        const slot = owner.localSlotNamed(implicit_it) orelse return cc.notImplemented(node, "`it` outside a block");
        return try cc.readSlotAt(scope, slot, depth);
    }

    fn compileLocalVariableAndWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_local_variable_and_write_node_t) !*Insn {
        // Read the local
        const local = try self.readLocalAt(scope, node.*.name, @intCast(node.*.depth));

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        // Test if the local is true
        const cmp = try scope.pushTest(local);
        try scope.pushCond(cmp, on_true, on_false);

        // nobody else can jump to these blocks, so seal them
        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_true);
        const rhs = try self.compileNode(scope, node.*.value);
        try self.writeLocalAt(scope, node.*.name, @intCast(node.*.depth), rhs);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, local });
        return try scope.pushPhi(phi_params);
    }

    fn compileLocalVariableOperatorWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_local_variable_operator_write_node_t) !*Insn {
        const name = node.*.name;
        const depth: u16 = @intCast(node.*.depth);

        // Through `readLocalAt`/`writeLocalAt` so a captured local is marked and kept
        // env-resident, same as a plain read or write.
        const recv = try cc.readLocalAt(scope, name, depth);
        const op = cc.stringFromId(node.*.binary_operator);
        const result = try scope.pushCall(recv, op, &.{try cc.compileNode(scope, node.*.value)});
        try cc.writeLocalAt(scope, name, depth, result);
        return result;
    }

    /// Mirror a depth-0 assignment into the env area when a landing pad could
    /// observe it. The pad has no predecessors to build a phi from, so memory is
    /// the only place it can find whichever assignment ran last.
    fn writeThrough(cc: *Compiler, scope: *Scope, v: Var, value: *Insn) !void {
        _ = cc;
        if (scope.handler == null) return;
        const offset = scope.slotOf(v) orelse return;
        try scope.pushSetLocal(try scope.pushGetEp(0), offset, value);
    }

    fn compileLocalVariableWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_local_variable_write_node_t) !*Insn {
        const out = try cc.compileNode(scope, node.*.value);
        try cc.writeLocalAt(scope, node.*.name, @intCast(node.*.depth), out);
        return out;
    }

    /// `/(?<name>...)/ =~ s`: the match, then each named group into the local of
    /// that name, all nil when it failed.
    fn compileMatchWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_match_write_node_t) !*Insn {
        const result = try cc.compileNode(scope, @ptrCast(node.*.call));
        const md = try readGlobalVariable(scope, "$~");
        const fcore = try scope.pushLoadFrozenCore();
        for (node.*.targets.nodes[0..node.*.targets.size]) |t| {
            const target: *const c.pm_local_variable_target_node_t = @ptrCast(@alignCast(t));
            const name = try scope.pushLoadSymbol(cc.stringFromId(target.*.name));
            const value = try scope.pushCall(fcore, "named_capture", &.{ md, name });
            try cc.writeLocalAt(scope, target.*.name, @intCast(target.*.depth), value);
        }
        return result;
    }

    fn compileReturnNode(cc: *Compiler, scope: *Scope, node: *const c.pm_return_node_t) !*Insn {
        // Inside a block, `return` belongs to the method (or lambda) that created it,
        // however many blocks out that is — a lambda returns from itself, so the walk
        // stops there. `throw` carries the count and walks there at run time.
        var target: *Scope = scope;
        const depth = blk: {
            var levels: u16 = 0;
            while (target.is_block and !target.is_lambda) : (levels += 1) target = target.parent orelse
                // A block with no enclosing scope: nothing to return from.
                return cc.notImplemented(@ptrCast(node), "`return` in a block with no enclosing method");
            break :blk levels;
        };

        // The value is computed first, and inside every region still open: a raise
        // from it belongs to the enclosing `rescue`, and an `ensure` that assigns to
        // a local cannot change what was already read. A declared return type is
        // checked there too.
        const val = try cc.checkReturn(scope, target, if (node.*.arguments) |arg| val_blk: {
            const args = arg.*.arguments.nodes[0..arg.*.arguments.size];
            if (args.len > 1 or c.PM_NODE_TYPE(args[0]) == c.PM_SPLAT_NODE)
                break :val_blk try cc.compileArrayElements(scope, args, null);
            break :val_blk try cc.compileNode(scope, args[0]);
        } else try scope.pushLoadNil());

        // Before the bodies run, not after: on a return out of a `rescue` arm, the
        // caught exception is no longer in flight by the time `ensure` sees `$!`.
        try cc.restoreErrinfo(scope, 0);

        // `leave` walks straight out of the frame, so every `ensure` body between
        // here and the top of this scope has to be emitted before it.
        if (try cc.runPendingEnsures(scope, 0)) return val;

        return if (depth == 0) try scope.pushLeave(val) else try scope.pushThrow(val, .{ .@"return" = depth });
    }

    /// `val` is a jump's sentinel. The rest of an expression the jump sits in
    /// (`"#{break}"`'s `to_s` check) still compiles, into a block nothing reaches,
    /// which the sweep drops. An `ensure` body that left by itself may already have
    /// parked the cursor in one.
    fn afterJump(_: *Compiler, scope: *Scope, val: *Insn) !*Insn {
        if (scope.currentBlock().dead) return val;
        const unreached = try scope.newBlock();
        try scope.sealBlock(unreached);
        scope.setCurrentBlock(unreached);
        return val;
    }

    const EnclosingTarget = union(enum) {
        loop: struct {
            scope: *Scope,
            frame: *Scope.LoopFrame,
        },
        block: struct {
            scope: *Scope,
        },
    };

    fn findEnclosingTarget(start_scope: *Scope) ?EnclosingTarget {
        var curr: ?*Scope = start_scope;
        while (curr) |s| {
            if (s.currentLoopFrame()) |f| {
                return .{ .loop = .{ .scope = s, .frame = f } };
            }
            if (s.is_block) {
                return .{ .block = .{ .scope = s } };
            }
            if (s.is_method or s.is_eval) {
                return null;
            }
            curr = s.parent;
        }
        return null;
    }

    fn handleClassJump(cc: *Compiler, scope: *Scope, child_scope: *Scope, def_insn: *Insn) !*Insn {
        if (!child_scope.has_class_jump) return def_insn;

        const enclosing = findEnclosingTarget(scope) orelse return def_insn;

        const normal_exit = try scope.newBlock();
        const check_jump = try scope.newBlock();
        const break_branch = try scope.newBlock();
        const next_branch = try scope.newBlock();

        const type_idx = primitive.indexOf(&primitive.table, "rb_class_jump_type").?;
        const jump_type = try scope.pushInvokeBuiltin(type_idx, "rb_class_jump_type", &.{def_insn});

        try scope.pushCond(jump_type, check_jump, normal_exit);
        try scope.sealBlock(check_jump);

        scope.setCurrentBlock(check_jump);
        const val_idx = primitive.indexOf(&primitive.table, "rb_class_jump_value").?;
        const jump_val = try scope.pushInvokeBuiltin(val_idx, "rb_class_jump_value", &.{def_insn});

        const one = try scope.pushLoadi(1);
        const is_break = try scope.pushEql(jump_type, one);
        try scope.pushCond(is_break, break_branch, next_branch);
        try scope.sealBlock(break_branch);
        try scope.sealBlock(next_branch);

        // Break branch
        scope.setCurrentBlock(break_branch);
        switch (enclosing) {
            .loop => |l| {
                if (l.scope == scope) {
                    l.frame.value_break = true;
                    try cc.restoreErrinfo(scope, l.frame.rescue_floor);
                    if (!try cc.runPendingEnsures(scope, cc.ensureFloorForLoop(scope))) {
                        try scope.writeVariable(l.frame.break_var, scope.currentBlock(), jump_val);
                        try scope.pushJump(l.frame.break_target);
                    }
                } else {
                    try cc.restoreErrinfo(scope, 0);
                    if (!try cc.runPendingEnsures(scope, 0)) {
                        _ = try scope.pushLeave(def_insn);
                        scope.has_class_jump = true;
                    }
                }
            },
            .block => |b| {
                if (b.scope == scope) {
                    try cc.restoreErrinfo(scope, 0);
                    if (!try cc.runPendingEnsures(scope, 0)) {
                        _ = if (scope.is_lambda) try scope.pushLeave(jump_val) else try scope.pushThrow(jump_val, .@"break");
                    }
                } else {
                    try cc.restoreErrinfo(scope, 0);
                    if (!try cc.runPendingEnsures(scope, 0)) {
                        _ = try scope.pushLeave(def_insn);
                        scope.has_class_jump = true;
                    }
                }
            },
        }

        // Next branch
        scope.setCurrentBlock(next_branch);
        switch (enclosing) {
            .loop => |l| {
                if (l.scope == scope) {
                    try cc.restoreErrinfo(scope, l.frame.rescue_floor);
                    if (!try cc.runPendingEnsures(scope, cc.ensureFloorForLoop(scope))) {
                        try cc.reloadCapturedForBackEdge(scope);
                        try scope.pushJump(l.frame.next_target);
                    }
                } else {
                    try cc.restoreErrinfo(scope, 0);
                    if (!try cc.runPendingEnsures(scope, 0)) {
                        _ = try scope.pushLeave(def_insn);
                        scope.has_class_jump = true;
                    }
                }
            },
            .block => |b| {
                if (b.scope == scope) {
                    try cc.restoreErrinfo(scope, 0);
                    if (!try cc.runPendingEnsures(scope, 0)) {
                        _ = try scope.pushLeave(jump_val);
                    }
                } else {
                    try cc.restoreErrinfo(scope, 0);
                    if (!try cc.runPendingEnsures(scope, 0)) {
                        _ = try scope.pushLeave(def_insn);
                        scope.has_class_jump = true;
                    }
                }
            },
        }

        try scope.sealBlock(normal_exit);
        scope.setCurrentBlock(normal_exit);
        return def_insn;
    }

    fn compileBreakNode(cc: *Compiler, scope: *Scope, node: *const c.pm_break_node_t) !*Insn {
        // Value: `break` == nil, `break EXPR` == EXPR, `break a, b` == [a, b].
        const val = if (node.*.arguments) |arg| val_blk: {
            const args = arg.*.arguments.nodes[0..arg.*.arguments.size];
            if (args.len > 1 or c.PM_NODE_TYPE(args[0]) == c.PM_SPLAT_NODE)
                break :val_blk try cc.compileArrayElements(scope, args, null);
            break :val_blk try cc.compileNode(scope, args[0]);
        } else try scope.pushLoadNil();

        const target = findEnclosingTarget(scope) orelse
            return cc.notImplemented(@ptrCast(node), "`break` outside a loop or block");

        switch (target) {
            .loop => |l| {
                if (l.scope == scope) {
                    const frame = l.frame;
                    if (node.*.arguments != null) frame.value_break = true;
                    try cc.restoreErrinfo(scope, frame.rescue_floor);
                    if (try cc.runPendingEnsures(scope, cc.ensureFloorForLoop(scope))) return val;
                    try scope.writeVariable(frame.break_var, scope.currentBlock(), val);
                    try scope.pushJump(frame.break_target);
                    return val;
                } else {
                    l.frame.value_break = true;
                    try cc.restoreErrinfo(scope, 0);
                    if (try cc.runPendingEnsures(scope, 0)) return val;
                    const idx = primitive.indexOf(&primitive.table, "rb_class_break_new").?;
                    const jump_obj = try scope.pushInvokeBuiltin(idx, "rb_class_break_new", &.{val});
                    scope.has_class_jump = true;
                    return try scope.pushLeave(jump_obj);
                }
            },
            .block => |b| {
                if (b.scope == scope) {
                    try cc.restoreErrinfo(scope, 0);
                    if (try cc.runPendingEnsures(scope, 0)) return val;
                    return if (scope.is_lambda) try scope.pushLeave(val) else try scope.pushThrow(val, .@"break");
                } else {
                    try cc.restoreErrinfo(scope, 0);
                    if (try cc.runPendingEnsures(scope, 0)) return val;
                    const idx = primitive.indexOf(&primitive.table, "rb_class_break_new").?;
                    const jump_obj = try scope.pushInvokeBuiltin(idx, "rb_class_break_new", &.{val});
                    scope.has_class_jump = true;
                    return try scope.pushLeave(jump_obj);
                }
            },
        }
    }

    fn compileConstantReadNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_read_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const constant_name = cc.stringFromId(node.*.name);
        return try scope.pushGetConstant(cref, constant_name);
    }

    fn compileClassVariableReadNode(self: *Compiler, scope: *Scope, node: *const c.pm_class_variable_read_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const target = try scope.pushGetCbase(cref);
        return try scope.pushClassVariableRead(target, self.stringFromId(node.*.name));
    }

    fn compileClassVariableWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_class_variable_write_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const target = try scope.pushGetCbase(cref);
        const value = try self.compileNode(scope, @ptrCast(node.*.value));
        _ = try scope.pushClassVariableWrite(target, self.stringFromId(node.*.name), value);
        return value;
    }

    fn compileClassVariableOperatorWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_class_variable_operator_write_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const target = try scope.pushGetCbase(cref);
        const name = self.stringFromId(node.*.name);
        const current_value = try scope.pushClassVariableRead(target, name);
        const op = self.stringFromId(node.*.binary_operator);

        const new_value = try scope.pushCall(current_value, op, &.{try self.compileNode(scope, node.*.value)});
        _ = try scope.pushClassVariableWrite(target, name, new_value);
        return new_value;
    }

    fn compileClassVariableOrWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_class_variable_or_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const target = try scope.pushGetCbase(cref);

        const is_def = try scope.pushDefinedNode(target, target, name, .cvar);
        const on_defined = try scope.newBlock();
        const on_write = try scope.newBlock();
        const on_keep = try scope.newBlock();
        const merge = try scope.newBlock();

        const test_def = try scope.pushTest(is_def);
        try scope.pushCond(test_def, on_defined, on_write);
        try scope.sealBlock(on_defined);

        scope.setCurrentBlock(on_defined);
        const current = try scope.pushClassVariableRead(target, name);
        const test_val = try scope.pushTest(current);
        try scope.pushCond(test_val, on_keep, on_write);
        try scope.sealBlock(on_keep);
        try scope.sealBlock(on_write);

        scope.setCurrentBlock(on_keep);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_write);
        const rhs = try self.compileNode(scope, node.*.value);
        _ = try scope.pushClassVariableWrite(target, name, rhs);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ current, rhs });
        return try scope.pushPhi(phi_params);
    }

    fn compileClassVariableAndWriteNode(self: *Compiler, scope: *Scope, node: *const c.pm_class_variable_and_write_node_t) !*Insn {
        const name = self.stringFromId(node.*.name);
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const target = try scope.pushGetCbase(cref);
        const current = try scope.pushClassVariableRead(target, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_true);
        const rhs = try self.compileNode(scope, node.*.value);
        _ = try scope.pushClassVariableWrite(target, name, rhs);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(self.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileConstantPathNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_path_node_t) !*Insn {
        const owner = if (node.*.parent) |parent|
            try cc.compileNode(scope, parent)
        else
            try scope.pushLoadRootCbase();
        return try scope.pushGetConstant(owner, cc.stringFromId(node.*.name));
    }

    fn compileConstantWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_write_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const constant_name = cc.stringFromId(node.*.name);
        const value = try cc.compileNode(scope, @ptrCast(node.*.value));
        _ = try scope.pushSetConstant(cref, constant_name, value);
        return value;
    }

    fn compileConstantOperatorWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_operator_write_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const name = cc.stringFromId(node.*.name);
        const current = try scope.pushGetConstant(cref, name);
        const op = cc.stringFromId(node.*.binary_operator);
        const new_val = try scope.pushCall(current, op, &.{try cc.compileNode(scope, node.*.value)});
        _ = try scope.pushSetConstant(cref, name, new_val);
        return new_val;
    }

    fn compileConstantAndWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_and_write_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const name = cc.stringFromId(node.*.name);
        const current = try scope.pushGetConstant(cref, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_true);
        const rhs = try cc.compileNode(scope, node.*.value);
        _ = try scope.pushSetConstant(cref, name, rhs);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileConstantOrWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_or_write_node_t) !*Insn {
        const cref = try scope.readVariable(.cref, scope.currentBlock());
        const name = cc.stringFromId(node.*.name);
        const self_op = try scope.readSelf();
        const is_def = try scope.pushDefinedNode(cref, self_op, name, .constant);

        const on_defined = try scope.newBlock();
        const on_write = try scope.newBlock();
        const on_keep = try scope.newBlock();
        const merge = try scope.newBlock();

        const test_def = try scope.pushTest(is_def);
        try scope.pushCond(test_def, on_defined, on_write);
        try scope.sealBlock(on_defined);

        scope.setCurrentBlock(on_defined);
        const current = try scope.pushGetConstant(cref, name);
        const test_val = try scope.pushTest(current);
        try scope.pushCond(test_val, on_keep, on_write);
        try scope.sealBlock(on_keep);
        try scope.sealBlock(on_write);

        scope.setCurrentBlock(on_keep);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_write);
        const rhs = try cc.compileNode(scope, node.*.value);
        _ = try scope.pushSetConstant(cref, name, rhs);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ current, rhs });
        return try scope.pushPhi(phi_params);
    }

    fn compileConstantPathWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_path_write_node_t) !*Insn {
        const target: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(node.*.target));
        // Receiver before value: `a::B = c` evaluates left to right.
        const owner = if (target.*.parent) |parent|
            try cc.compileNode(scope, parent)
        else
            try scope.pushLoadRootCbase();
        const value = try cc.compileNode(scope, @ptrCast(node.*.value));
        _ = try scope.pushSetConstant(owner, cc.stringFromId(target.*.name), value);
        return value;
    }

    fn compileConstantPathOperatorWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_path_operator_write_node_t) !*Insn {
        const target: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(node.*.target));
        const owner = if (target.*.parent) |parent|
            try cc.compileNode(scope, parent)
        else
            try scope.pushLoadRootCbase();
        const name = cc.stringFromId(target.*.name);
        const current = try scope.pushGetConstant(owner, name);
        const op = cc.stringFromId(node.*.binary_operator);
        const new_val = try scope.pushCall(current, op, &.{try cc.compileNode(scope, node.*.value)});
        _ = try scope.pushSetConstant(owner, name, new_val);
        return new_val;
    }

    fn compileConstantPathAndWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_path_and_write_node_t) !*Insn {
        const target: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(node.*.target));
        const owner = if (target.*.parent) |parent|
            try cc.compileNode(scope, parent)
        else
            try scope.pushLoadRootCbase();
        const name = cc.stringFromId(target.*.name);
        const current = try scope.pushGetConstant(owner, name);

        const on_true = try scope.newBlock();
        const on_false = try scope.newBlock();
        const merge = try scope.newBlock();

        const cmp = try scope.pushTest(current);
        try scope.pushCond(cmp, on_true, on_false);

        try scope.sealBlock(on_true);
        try scope.sealBlock(on_false);

        scope.setCurrentBlock(on_true);
        const rhs = try cc.compileNode(scope, node.*.value);
        _ = try scope.pushSetConstant(owner, name, rhs);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_false);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ rhs, current });
        return try scope.pushPhi(phi_params);
    }

    fn compileConstantPathOrWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_constant_path_or_write_node_t) !*Insn {
        const target: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(node.*.target));
        const owner = if (target.*.parent) |parent|
            try cc.compileNode(scope, parent)
        else
            try scope.pushLoadRootCbase();
        const name = cc.stringFromId(target.*.name);
        const self_op = try scope.readSelf();
        const is_def = try scope.pushDefinedNode(owner, self_op, name, .constant);

        const on_defined = try scope.newBlock();
        const on_write = try scope.newBlock();
        const on_keep = try scope.newBlock();
        const merge = try scope.newBlock();

        const test_def = try scope.pushTest(is_def);
        try scope.pushCond(test_def, on_defined, on_write);
        try scope.sealBlock(on_defined);

        scope.setCurrentBlock(on_defined);
        const current = try scope.pushGetConstant(owner, name);
        const test_val = try scope.pushTest(current);
        try scope.pushCond(test_val, on_keep, on_write);
        try scope.sealBlock(on_keep);
        try scope.sealBlock(on_write);

        scope.setCurrentBlock(on_keep);
        try scope.pushJump(merge);

        scope.setCurrentBlock(on_write);
        const rhs = try cc.compileNode(scope, node.*.value);
        _ = try scope.pushSetConstant(owner, name, rhs);
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);

        var phi_params: std.ArrayList(*Insn) = .empty;
        try phi_params.appendSlice(cc.allocator, &.{ current, rhs });
        return try scope.pushPhi(phi_params);
    }

    fn compileModuleNode(cc: *Compiler, scope: *Scope, node: *const c.pm_module_node_t) !*Insn {
        const cref = try scope.pushLoadCref();

        const path = node.*.constant_path;
        const cbase = switch (c.PM_NODE_TYPE(path)) {
            c.PM_CONSTANT_READ_NODE => cref,
            c.PM_CONSTANT_PATH_NODE => blk: {
                const cast: *const c.pm_constant_path_node_t = @ptrCast(@alignCast(path));
                break :blk if (cast.*.parent) |parent|
                    try cc.compileNode(scope, parent)
                else
                    try scope.pushLoadRootCbase();
            },
            else => return cc.notImplemented(path, "a module name of this kind"),
        };

        const module_name = cc.stringFromId(node.*.name);

        // Its methods' self is no instance of a class this module is nested in.
        const saved_self_type = cc.enclosing_self_type;
        defer cc.enclosing_self_type = saved_self_type;
        cc.enclosing_self_type = null;
        const saved_path = cc.lexical_path;
        defer cc.lexical_path = saved_path;
        const saved_self_class = cc.enclosing_self_class;
        defer cc.enclosing_self_class = saved_self_class;
        cc.lexical_path = try cc.nestedPath(path);
        cc.enclosing_self_class = null;
        const saved_type_params = cc.enclosing_type_params;
        defer cc.enclosing_type_params = saved_type_params;
        cc.enclosing_type_params = &.{};

        const saved_ivar_decls = cc.enclosing_ivar_decls;
        defer cc.enclosing_ivar_decls = saved_ivar_decls;
        var ivar_arena: std.heap.ArenaAllocator = .init(cc.allocator);
        defer ivar_arena.deinit();
        cc.enclosing_ivar_decls = try cc.collectIvarDecls(ivar_arena.allocator(), node.*.body);

        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const module_scope = try cc.compileScopeNode(scope, &scope_node);
        const body_cfg = try module_scope.cfg(cc.allocator);

        const def_insn = try scope.pushDefineModule(cbase, module_name, cref, body_cfg);
        return try cc.handleClassJump(scope, module_scope, def_insn);
    }

    /// Report a construct the compiler can't lower yet at `node`'s location, and fail
    /// with `NotImplementedError`. `reason` says what is missing when the node's type
    /// alone doesn't, which is most guards: a `def` whose parameter mix is not
    /// supported is still just a `PM_PARAMETERS_NODE`.
    fn notImplemented(self: *Compiler, node: *const c.pm_node_t, reason: ?[]const u8) error{NotImplementedError} {
        // Tests assert on the error. Printing would put it on the test step's stderr,
        // which the build runner reports under a "failed command" header even when
        // every test passes.
        if (@import("builtin").is_test) return error.NotImplementedError;

        const src = self.origins.sources.file(self.file);
        const lc = src.lineColumn(node.location.start);
        const kind = c.pm_node_type(node.*.type);

        if (reason) |r| {
            std.debug.print("{s}:{d}:{d}: unimplemented: {s} ({s})\n", .{ src.path, lc.line, lc.column, r, kind });
        } else {
            std.debug.print("{s}:{d}:{d}: unimplemented node {s}\n", .{ src.path, lc.line, lc.column, kind });
        }
        return error.NotImplementedError;
    }

    /// An index or call target's receiver and arguments evaluated before RHS.
    const TargetPrep = struct {
        recv: *Insn,
        args: []const *Insn,
        /// An index target's `args` end in a splat Array.
        splat: bool = false,
    };

    /// The target preps for one multiple assignment, in the order the targets are
    /// walked. `prepareTargets` fills it and `assignTarget` drains it; both walks
    /// visit the same targets in the same order, so position is the whole key.
    const TargetPreps = struct {
        items: std.ArrayList(TargetPrep) = .empty,
        taken: usize = 0,

        fn deinit(self: *TargetPreps, allocator: std.mem.Allocator) void {
            for (self.items.items) |prep| if (prep.args.len > 0) allocator.free(prep.args);
            self.items.deinit(allocator);
        }

        fn take(self: *TargetPreps) TargetPrep {
            defer self.taken += 1;
            return self.items.items[self.taken];
        }
    };

    /// Evaluate each index target's receiver and index arguments, left to right,
    /// before the right-hand side exists. Every other kind of target is a name,
    /// with nothing to evaluate ahead of time.
    fn prepareTargets(
        cc: *Compiler,
        scope: *Scope,
        lefts: []const [*c]c.pm_node_t,
        rest: ?*c.pm_node_t,
        rights: []const [*c]c.pm_node_t,
        preps: *TargetPreps,
    ) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        for (lefts) |target| try cc.prepareTarget(scope, target, preps);
        if (rest) |rest_node| {
            if (try restTarget(rest_node)) |target| try cc.prepareTarget(scope, target, preps);
        }
        for (rights) |target| try cc.prepareTarget(scope, target, preps);
    }

    fn prepareTarget(
        cc: *Compiler,
        scope: *Scope,
        target: *const c.pm_node_t,
        preps: *TargetPreps,
    ) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        switch (c.PM_NODE_TYPE(target)) {
            c.PM_CALL_TARGET_NODE => {
                const t: *const c.pm_call_target_node_t = @ptrCast(@alignCast(target));
                if ((t.*.base.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) != 0)
                    return cc.notImplemented(target, "a call target with `&.`");

                const recv = try cc.compileNode(scope, t.*.receiver);
                try preps.items.append(cc.allocator, .{
                    .recv = recv,
                    .args = &.{},
                });
            },
            c.PM_CONSTANT_PATH_TARGET_NODE => {
                const t: *const c.pm_constant_path_target_node_t = @ptrCast(@alignCast(target));
                const owner = if (t.*.parent) |parent|
                    try cc.compileNode(scope, parent)
                else
                    try scope.pushLoadRootCbase();
                try preps.items.append(cc.allocator, .{
                    .recv = owner,
                    .args = &.{},
                });
            },
            c.PM_INDEX_TARGET_NODE => {
                const t: *const c.pm_index_target_node_t = @ptrCast(@alignCast(target));
                // `a&.[i] = v` must no-op when `a` is nil, and a block argument on an
                // index has nowhere to go in the `[]=` we emit.
                if ((t.*.base.flags & c.PM_CALL_NODE_FLAGS_SAFE_NAVIGATION) != 0 or t.*.block != null)
                    return cc.notImplemented(target, "an index target with `&.` or a block");

                const recv = try cc.compileNode(scope, t.*.receiver);
                var flags: ir.CallFlags = .{ .self_call = false };
                var args: std.ArrayList(*Insn) = if (t.*.arguments) |argnode|
                    try cc.compileArguments(scope, argnode, &flags)
                else
                    .empty;
                errdefer args.deinit(cc.allocator);

                // The assigned value goes on the end of the argument list, past
                // keywords — which is not where the boundary would put it.
                if (flags.has_kwsplat or flags.has_forward or flags.kw_names.len > 0)
                    return cc.notImplemented(target, "an index target with keywords or `...`");

                try preps.items.append(cc.allocator, .{
                    .recv = recv,
                    .args = try args.toOwnedSlice(cc.allocator),
                    .splat = flags.has_splat,
                });
            },
            // A nested destructure holds targets of its own: `a, (b[0], c) = x`.
            c.PM_MULTI_TARGET_NODE => {
                const t: *const c.pm_multi_target_node_t = @ptrCast(@alignCast(target));
                const lefts = if (t.*.lefts.size > 0) t.*.lefts.nodes[0..t.*.lefts.size] else &.{};
                const rights = if (t.*.rights.size > 0) t.*.rights.nodes[0..t.*.rights.size] else &.{};
                try cc.prepareTargets(scope, lefts, t.*.rest, rights, preps);
            },
            else => {},
        }
    }

    fn assignTarget(
        self: *Compiler,
        scope: *Scope,
        target: *const c.pm_node_t,
        value: *Insn,
        preps: *TargetPreps,
    ) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        switch (c.PM_NODE_TYPE(target)) {
            c.PM_LOCAL_VARIABLE_TARGET_NODE => {
                const t: *const c.pm_local_variable_target_node_t = @ptrCast(@alignCast(target));
                try self.writeLocalAt(scope, t.*.name, @intCast(t.*.depth), value);
            },
            c.PM_INSTANCE_VARIABLE_TARGET_NODE => {
                const t: *const c.pm_instance_variable_target_node_t = @ptrCast(@alignCast(target));
                _ = try self.writeSelfIvar(scope, self.stringFromId(t.*.name), value);
            },
            c.PM_CLASS_VARIABLE_TARGET_NODE => {
                const t: *const c.pm_class_variable_target_node_t = @ptrCast(@alignCast(target));
                const name = self.stringFromId(t.*.name);
                const cref = try scope.readVariable(.cref, scope.currentBlock());
                const target_cls = try scope.pushGetCbase(cref);
                _ = try scope.pushClassVariableWrite(target_cls, name, value);
            },
            c.PM_GLOBAL_VARIABLE_TARGET_NODE => {
                const t: *const c.pm_global_variable_target_node_t = @ptrCast(@alignCast(target));
                try writeGlobalVariable(scope, self.stringFromId(t.*.name), value);
            },
            c.PM_CONSTANT_TARGET_NODE => {
                const t: *const c.pm_constant_target_node_t = @ptrCast(@alignCast(target));
                const cref = try scope.readVariable(.cref, scope.currentBlock());
                const constant_name = self.stringFromId(t.*.name);
                _ = try scope.pushSetConstant(cref, constant_name, value);
            },
            c.PM_CONSTANT_PATH_TARGET_NODE => {
                const t: *const c.pm_constant_path_target_node_t = @ptrCast(@alignCast(target));
                const prep = preps.take();
                _ = try scope.pushSetConstant(prep.recv, self.stringFromId(t.*.name), value);
            },
            // Inside a destructuring parameter the names are parameters, not local
            // targets: `do |(a, b)|` has `a` as a RequiredParameterNode. Binding one
            // is the same write either way.
            c.PM_REQUIRED_PARAMETER_NODE => {
                const t: *const c.pm_required_parameter_node_t = @ptrCast(@alignCast(target));
                const v = try self.localVar(scope, t.*.name);
                try scope.writeVariable(v, scope.currentBlock(), value);
                try self.writeThrough(scope, v, value);
            },
            c.PM_CALL_TARGET_NODE => {
                const t: *const c.pm_call_target_node_t = @ptrCast(@alignCast(target));
                const prep = preps.take();
                const name = self.stringFromId(t.*.name);
                const self_call = (t.*.base.flags & c.PM_CALL_NODE_FLAGS_IGNORE_VISIBILITY) != 0 or
                    c.PM_NODE_TYPE(t.*.receiver) == c.PM_SELF_NODE;
                _ = try scope.pushCallWithBlock(prep.recv, name, &.{value}, null, .{ .self_call = self_call });
            },
            // `a[i] = v` as a target. The receiver and the indexes were evaluated
            // before the right-hand side; all that is left is the store.
            c.PM_INDEX_TARGET_NODE => {
                const prep = preps.take();
                try self.indexWrite(scope, prep.recv, prep.args, .{ .self_call = false, .has_splat = prep.splat }, value);
            },
            // A nested destructure: `do |((a, b), c)|`, or `x, (y, z) = ...`.
            c.PM_MULTI_TARGET_NODE => try self.destructureParam(scope, @ptrCast(@alignCast(target)), value, preps),
            else => {
                return self.notImplemented(target, null);
            },
        }
    }

    fn arrayHasSplat(value: *const c.pm_node_t) bool {
        const arr: *const c.pm_array_node_t = @ptrCast(@alignCast(value));
        if (arr.*.elements.size == 0) return false; // null `nodes`, not sliceable
        for (arr.*.elements.nodes[0..arr.*.elements.size]) |elem| {
            if (c.PM_NODE_TYPE(elem) == c.PM_SPLAT_NODE) return true;
        }
        return false;
    }

    fn compileMultiWriteNode(cc: *Compiler, scope: *Scope, node: *const c.pm_multi_write_node_t) !*Insn {
        // An empty list leaves `nodes` null, and slicing a null [*c] pointer traps
        // even at length zero. `*b = x` has no lefts at all.
        const lefts = if (node.*.lefts.size > 0) node.*.lefts.nodes[0..node.*.lefts.size] else &.{};
        const rights = if (node.*.rights.size > 0) node.*.rights.nodes[0..node.*.rights.size] else &.{};

        // A real splat target (`a, *b = x`) needs the length at run time, so the
        // static path below cannot serve it. An `ImplicitRestNode` (trailing comma,
        // `a, = x`) only discards, and does not count.
        const splat_target = if (node.*.rest) |rest|
            c.PM_NODE_TYPE(rest) != c.PM_IMPLICIT_REST_NODE
        else
            false;

        // Ruby evaluates an index target's receiver and indexes before the
        // right-hand side, so this runs ahead of both paths below.
        var preps: TargetPreps = .{};
        defer preps.deinit(cc.allocator);
        try cc.prepareTargets(scope, lefts, node.*.rest, rights, &preps);

        // Static: an explicit array literal with no splat has a value count
        // known at compile time, so each value goes straight to its target — no
        // array for distribution. The array is still built as the expression's
        // value (`x = (a, b = 1, 2)` is `[1, 2]`); DCE drops it when unused.
        if (!splat_target and rights.len == 0 and
            c.PM_NODE_TYPE(node.*.value) == c.PM_ARRAY_NODE and !arrayHasSplat(node.*.value))
        {
            const rhs: *const c.pm_array_node_t = @ptrCast(@alignCast(node.*.value));
            const elements = if (rhs.*.elements.size > 0) rhs.*.elements.nodes[0..rhs.*.elements.size] else &.{};

            // Evaluate the whole RHS first — that is what makes `a, b = b, a` swap.
            var temps: std.ArrayList(*Insn) = .empty;
            defer temps.deinit(cc.allocator);
            for (elements) |elem| try temps.append(cc.allocator, try cc.compileNode(scope, elem));

            for (lefts, 0..) |target, i| {
                const v = if (i < temps.items.len) temps.items[i] else try scope.pushLoadNil();
                try cc.assignTarget(scope, target, v, &preps);
            }

            const array = try scope.pushNewArray(try scope.pushLoadi(temps.items.len));
            for (temps.items, 0..) |t, i| {
                try scope.pushAset(array, try scope.pushLoadi(i), t);
            }
            return array;
        }

        // Dynamic: a single-expression RHS (`b, c, d = a`), or anything with a splat
        // target, whose section boundaries only the run-time length settles.
        const value = try cc.compileNode(scope, node.*.value);
        try cc.distribute(scope, lefts, if (splat_target) node.*.rest else null, rights, value, &preps);
        // The masgn's value is the RHS as written, not the coerced array.
        return value;
    }

    fn distribute(
        cc: *Compiler,
        scope: *Scope,
        lefts: []const [*c]c.pm_node_t,
        rest: ?*c.pm_node_t,
        rights: []const [*c]c.pm_node_t,
        value: *Insn,
        preps: *TargetPreps,
    ) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        const already = try scope.newBlock();
        const coerce = try scope.newBlock();
        const merge = try scope.newBlock();
        try scope.pushCond(try scope.pushIsType(value, .array), already, coerce);
        try scope.sealBlock(already);
        try scope.sealBlock(coerce);

        // Already an Array: `value` flows straight through.
        scope.setCurrentBlock(already);
        try scope.pushJump(merge);

        scope.setCurrentBlock(coerce);
        const fcore = try scope.pushLoadFrozenCore();
        const coerced = try scope.pushCall(fcore, "coerce_to_ary", &.{value});
        try scope.pushJump(merge);

        try scope.sealBlock(merge);
        scope.setCurrentBlock(merge);
        // Phi operands follow predecessor order: `already` (value), then `coerce`.
        var arr_params: std.ArrayList(*Insn) = .empty;
        try arr_params.appendSlice(cc.allocator, &.{ value, coerced });
        const arr = try scope.pushGuardType(try scope.pushPhi(arr_params), .initOne(.array));

        // The front section counts up from 0, and `aget` answers nil past the end,
        // which is the padding `a, b = [1]` wants.
        for (lefts, 0..) |target, i| {
            const vi = try scope.pushAget(arr, try scope.pushLoadi(i));
            try cc.assignTarget(scope, target, vi, preps);
        }

        if (rest == null and rights.len == 0) return;

        // Where the two fixed sections land is a constant; where the middle starts
        // and stops is not, so both remaining sections are cut at run time.
        const fcore2 = try scope.pushLoadFrozenCore();
        const pre = try scope.pushLoadi(lefts.len);
        const post = try scope.pushLoadi(rights.len);

        if (rest) |rest_node| {
            // A nameless `*` (`a, * = x`) has a section but nothing to assign it to.
            if (try restTarget(rest_node)) |target| {
                const mid = try scope.pushCall(fcore2, "ary_rest", &.{ arr, pre, post });
                try cc.assignTarget(scope, target, mid, preps);
            }
        }

        if (rights.len > 0) {
            // `ary_post` returns exactly `rights.len` elements, so each target reads
            // a constant index out of it rather than one measured from the end.
            const tail = try scope.pushGuardType(
                try scope.pushCall(fcore2, "ary_post", &.{ arr, pre, post }),
                .initOne(.array),
            );
            for (rights, 0..) |target, j| {
                const vj = try scope.pushAget(tail, try scope.pushLoadi(j));
                try cc.assignTarget(scope, target, vj, preps);
            }
        }
    }

    /// What a splat target assigns to, or null for a nameless `*`. A `SplatNode`
    /// either way — `a, *b = x` and `do |(a, *b)|` agree on the spelling.
    fn restTarget(rest: *c.pm_node_t) !?*c.pm_node_t {
        return switch (c.PM_NODE_TYPE(rest)) {
            c.PM_SPLAT_NODE => blk: {
                const splat: *const c.pm_splat_node_t = @ptrCast(@alignCast(rest));
                break :blk splat.*.expression;
            },
            c.PM_IMPLICIT_REST_NODE => null,
            else => error.NotImplementedError,
        };
    }

    /// A destructuring parameter (`do |(a, b), i|`): one argument slot holding an
    /// Array, taken apart into the names inside the parentheses. The parentheses
    /// mean multiple assignment, so that is what this is.
    /// The error set is spelled out because `assignTarget` calls back here for a
    /// nested destructure, and inferring around that cycle is not possible.
    fn destructureParam(
        cc: *Compiler,
        scope: *Scope,
        node: *const c.pm_multi_target_node_t,
        value: *Insn,
        preps: *TargetPreps,
    ) error{ NotImplementedError, OutOfMemory, SyntaxError, TypeError, UninitializedEnvSlot }!void {
        const lefts = if (node.*.lefts.size > 0) node.*.lefts.nodes[0..node.*.lefts.size] else &.{};
        const rights = if (node.*.rights.size > 0) node.*.rights.nodes[0..node.*.rights.size] else &.{};
        try cc.distribute(scope, lefts, node.*.rest, rights, value, preps);
    }

    /// `next` with no loop around it. Inside a block it ends this call of the block,
    /// which is what the block's natural end does, so it is the same `leave`.
    fn compileBlockNext(cc: *Compiler, scope: *Scope, node: *const c.pm_next_node_t) !*Insn {
        // Outside a block too, this is Ruby's "Invalid next" syntax error.
        if (!scope.is_block) return cc.notImplemented(@ptrCast(node), "`next` outside a block");

        // `next` == nil, `next EXPR` == EXPR, and that is the block's value here.
        const val = if (node.*.arguments) |args_ptr| val_blk: {
            const arg_size = args_ptr.*.arguments.size;
            // `next a, b` would be array-wrapped; not yet handled.
            if (arg_size > 1) return cc.notImplemented(@ptrCast(node), "`next` with several values");
            break :val_blk try cc.compileNode(scope, args_ptr.*.arguments.nodes[0..arg_size][0]);
        } else try scope.pushLoadNil();

        try cc.restoreErrinfo(scope, 0);

        // Same as `return`: `leave` skips every pending `ensure` body, so they run here.
        if (try cc.runPendingEnsures(scope, 0)) return val;

        return try scope.pushLeave(val);
    }

    fn compileNextNode(cc: *Compiler, scope: *Scope, node: *const c.pm_next_node_t) !*Insn {
        const target = findEnclosingTarget(scope) orelse return cc.compileBlockNext(scope, node);

        switch (target) {
            .loop => |l| {
                if (l.scope == scope) {
                    const frame = l.frame;
                    // Ruby: `next VALUE` in a `while` loop does NOT set the loop's
                    // value (that's `break`'s job). Compile for side effects, discard.
                    if (node.*.arguments) |args_ptr| {
                        const arg_size = args_ptr.*.arguments.size;
                        const args = args_ptr.*.arguments.nodes[0..arg_size];
                        for (args) |arg| {
                            _ = try cc.compileNode(scope, arg);
                        }
                    }

                    try cc.restoreErrinfo(scope, frame.rescue_floor);

                    // pushJump fills the block, so any sentinel to hand back must be
                    // pushed BEFORE the jump.
                    const sentinel = try scope.pushLoadNil();

                    // Every `ensure` region opened inside this loop is left without passing its
                    // normal exit, so their bodies are emitted here, on the way out.
                    if (try cc.runPendingEnsures(scope, cc.ensureFloorForLoop(scope))) return sentinel;

                    try cc.reloadCapturedForBackEdge(scope);
                    try scope.pushJump(frame.next_target);
                    return sentinel;
                } else {
                    const val = if (node.*.arguments) |args_ptr| val_blk: {
                        const arg_size = args_ptr.*.arguments.size;
                        const args = args_ptr.*.arguments.nodes[0..arg_size];
                        if (arg_size > 1 or c.PM_NODE_TYPE(args[0]) == c.PM_SPLAT_NODE)
                            break :val_blk try cc.compileArrayElements(scope, args, null);
                        break :val_blk try cc.compileNode(scope, args[0]);
                    } else try scope.pushLoadNil();

                    try cc.restoreErrinfo(scope, 0);
                    if (try cc.runPendingEnsures(scope, 0)) return val;
                    const idx = primitive.indexOf(&primitive.table, "rb_class_next_new").?;
                    const jump_obj = try scope.pushInvokeBuiltin(idx, "rb_class_next_new", &.{val});
                    scope.has_class_jump = true;
                    return try scope.pushLeave(jump_obj);
                }
            },
            .block => |b| {
                if (b.scope == scope) {
                    return cc.compileBlockNext(scope, node);
                } else {
                    const val = if (node.*.arguments) |args_ptr| val_blk: {
                        const arg_size = args_ptr.*.arguments.size;
                        const args = args_ptr.*.arguments.nodes[0..arg_size];
                        if (arg_size > 1 or c.PM_NODE_TYPE(args[0]) == c.PM_SPLAT_NODE)
                            break :val_blk try cc.compileArrayElements(scope, args, null);
                        break :val_blk try cc.compileNode(scope, args[0]);
                    } else try scope.pushLoadNil();

                    try cc.restoreErrinfo(scope, 0);
                    if (try cc.runPendingEnsures(scope, 0)) return val;
                    const idx = primitive.indexOf(&primitive.table, "rb_class_next_new").?;
                    const jump_obj = try scope.pushInvokeBuiltin(idx, "rb_class_next_new", &.{val});
                    scope.has_class_jump = true;
                    return try scope.pushLeave(jump_obj);
                }
            },
        }
    }

    fn compileRedoNode(cc: *Compiler, scope: *Scope, node: *const c.pm_redo_node_t) !*Insn {
        if (scope.currentLoopFrame()) |frame| {
            try cc.restoreErrinfo(scope, frame.rescue_floor);

            const sentinel = try scope.pushLoadNil();
            if (try cc.runPendingEnsures(scope, cc.ensureFloorForLoop(scope))) return sentinel;

            try cc.reloadCapturedForBackEdge(scope);
            try scope.pushJump(frame.redo_target);
            return sentinel;
        }

        const redo_target = scope.block_redo_target orelse
            return cc.notImplemented(@ptrCast(node), "`redo` outside a loop or block");

        try cc.restoreErrinfo(scope, 0);

        const sentinel = try scope.pushLoadNil();
        if (try cc.runPendingEnsures(scope, 0)) return sentinel;

        try cc.reloadCapturedForBackEdge(scope);
        try scope.pushJump(redo_target);
        return sentinel;
    }

    fn compileRequiredParameterNode(cc: *Compiler, scope: *Scope, node: *const c.pm_required_parameter_node) !*Insn {
        _ = cc;
        _ = scope;
        _ = node;
        @panic("FIXME");
    }

    fn compileSourceFileNode(self: *Compiler, scope: *Scope, node: *const c.pm_source_file_node_t) !*Insn {
        const path = self.origins.sources.file(self.file).path;
        // The filesystem encoding, not the script's — `__FILE__` is UTF-8 even under
        // a `# encoding: us-ascii` magic comment.
        const str = try scope.pushLoadString(path, .utf_8);
        if ((node.*.base.flags & c.PM_STRING_FLAGS_FROZEN) != 0) return str;
        return try scope.pushDup(str, .string);
    }

    fn compileSourceLineNode(self: *Compiler, scope: *Scope, node: *const c.pm_source_line_node_t) !*Insn {
        // An `eval` with a line argument starts counting there.
        return try scope.pushLoadi(@bitCast(@as(i64, prism.lineAt(self.parser, node.base.location.start))));
    }

    fn compileSingletonClassNode(self: *Compiler, scope: *Scope, node: *const c.pm_singleton_class_node_t) !*Insn {
        const singleton_of = try self.compileNode(scope, @ptrCast(node.*.expression));
        const cref = try scope.pushLoadCref();

        // A `def` in here is a singleton method, whose self is not an instance of
        // the class around it.
        const saved_self_type = self.enclosing_self_type;
        defer self.enclosing_self_type = saved_self_type;
        self.enclosing_self_type = null;
        const saved_self_class = self.enclosing_self_class;
        defer self.enclosing_self_class = saved_self_class;
        self.enclosing_self_class = null;
        const saved_ivar_decls = self.enclosing_ivar_decls;
        defer self.enclosing_ivar_decls = saved_ivar_decls;
        self.enclosing_ivar_decls = &.{};
        const saved_type_params = self.enclosing_type_params;
        defer self.enclosing_type_params = saved_type_params;
        self.enclosing_type_params = &.{};

        const scope_node = try prism.pmNewScopeNode(@ptrCast(node));
        const class_scope = try self.compileScopeNode(scope, &scope_node);
        const body_cfg = try class_scope.cfg(self.allocator);

        const def_insn = try scope.pushDefineSingletonClass(singleton_of, cref, body_cfg);
        if (c.PM_NODE_TYPE(node.*.expression) == c.PM_LOCAL_VARIABLE_READ_NODE) {
            const lread: *const c.pm_local_variable_read_node_t = @ptrCast(@alignCast(node.*.expression));
            const demoted = try scope.pushDemote(singleton_of);
            try self.writeLocalAt(scope, lread.*.name, @intCast(lread.*.depth), demoted);
        } else if (c.PM_NODE_TYPE(node.*.expression) == c.PM_SELF_NODE) {
            scope.demoteSelf();
        }
        return try self.handleClassJump(scope, class_scope, def_insn);
    }

    fn compileStatementsNode(cc: *Compiler, scope: *Scope, node: *const c.pm_statements_node_t) !*Insn {
        const body = &node.*.body;
        if (body.*.size <= 0) {
            return try scope.pushLoadNil();
        }

        const list = body.*.nodes[0..body.*.size];

        if (list.len > 0) {
            var reg: ?*Insn = null;

            for (list) |item| {
                reg = try cc.compileNode(scope, item);
                if (scope.currentBlock().isTerminated()) break;
            }
            // A popped, if statement is basically a void statement and will return
            // a null operand.
            //
            // For example:
            //   ```ruby
            //   def foo(x); x ? 7 : 8; x; end
            //   ```
            // The if statement is popped and void, and each leg of the if
            // statement has "statement" nodes for children.  That's why
            // it's possible for compiling a statement to return a null value
            return reg.?;
        } else {
            return try scope.pushLoadNil();
        }
    }

    const LoopSense = enum { while_true, until_true };

    fn compileWhileNode(cc: *Compiler, scope: *Scope, node: *const c.pm_while_node_t) !*Insn {
        return try cc.compileLoop(scope, node.*.predicate, node.*.statements, node.*.base.flags, .while_true);
    }

    fn compileUntilNode(cc: *Compiler, scope: *Scope, node: *const c.pm_until_node_t) !*Insn {
        return try cc.compileLoop(scope, node.*.predicate, node.*.statements, node.*.base.flags, .until_true);
    }

    fn reloadCapturedForBackEdge(_: *Compiler, scope: *Scope) !void {
        for (scope.local_vars, 0..) |v, off| {
            if (!scope.isCaptured(v) or !scope.hasDef(v)) continue;
            const env = try scope.readVariable(.ep, scope.currentBlock());
            try scope.bindVariable(v, scope.currentBlock(), try scope.pushGetLocal(env, @intCast(off)));
        }
    }

    fn compileLoop(
        cc: *Compiler,
        scope: *Scope,
        predicate_node: [*c]c.pm_node_t,
        statements: [*c]c.pm_statements_node_t,
        flags: c.pm_node_flags_t,
        sense: LoopSense,
    ) !*Insn {
        // Handle loops with begin / end:
        // begin
        //   puts x
        //   x -= 1
        // end while x > 0
        const cond_check = try scope.newBlock();
        const body = try scope.newBlock();
        const exit = try scope.newBlock();

        // `next` re-evaluates the condition in do-while, so its target
        // is cond_check (NOT the top of body). `break` exits the loop.
        const break_var = try scope.pushLoopFrame(cond_check, body, exit);
        defer scope.popLoopFrame();

        // `while` falls into the body when the predicate holds; `until` exits.
        const on_true, const on_false = switch (sense) {
            .while_true => .{ body, exit },
            .until_true => .{ exit, body },
        };

        if ((flags & c.PM_LOOP_FLAGS_BEGIN_MODIFIER) == c.PM_LOOP_FLAGS_BEGIN_MODIFIER) {
            // Seed break_var on the way in too, as the pre-test header does: a
            // read of it in the body (a `begin` region copies it to its pad)
            // must find a definition on the entry edge, not only the back edge.
            try scope.writeVariable(break_var, scope.currentBlock(), try scope.pushLoadNil());
            try scope.pushJump(body);
            scope.setCurrentBlock(body);

            if (statements) |stmt| {
                _ = try cc.compileNode(scope, @ptrCast(stmt));
            }
            // Body may terminate via `return`/`break`/`next`; skip fallthrough
            // if it did.
            if (!scope.currentBlock().isTerminated()) {
                try scope.pushJump(cond_check);
            }

            scope.setCurrentBlock(cond_check);

            // Seed break_var with nil on the loop-exit edge. Dead if no
            // `break` occurs; picked up by Braun's phi otherwise.
            const nil_natural = try scope.pushLoadNil();
            try scope.writeVariable(break_var, cond_check, nil_natural);

            const cmp = try cc.compilePredicate(scope, predicate_node);
            try cc.reloadCapturedForBackEdge(scope);
            try scope.pushCond(cmp, on_true, on_false);
            try scope.sealBlock(body);
            try scope.sealBlock(cond_check);
        } else { // Regular pre-test loops
            const header = cond_check;
            try scope.pushJump(header);
            scope.setCurrentBlock(header);

            // Seed break_var with nil on the loop-exit edge from header.
            const nil_natural = try scope.pushLoadNil();
            try scope.writeVariable(break_var, header, nil_natural);

            const predicate = try cc.compilePredicate(scope, predicate_node);

            try scope.pushCond(predicate, on_true, on_false);

            // Compile the loop body
            scope.setCurrentBlock(body);
            if (statements) |stmt| {
                _ = try cc.compileNode(scope, @ptrCast(stmt));
            }
            if (!scope.currentBlock().isTerminated()) {
                try cc.reloadCapturedForBackEdge(scope);
                try scope.pushJump(header);
            }

            try scope.sealBlock(body);
            try scope.sealBlock(header);
        }

        try scope.sealBlock(exit);
        scope.setCurrentBlock(exit);

        // If nobody write any value to the break variable, just return nil
        if (scope.currentLoopFrame().?.value_break) {
            return try scope.readVariable(break_var, exit);
        }
        return try scope.pushLoadNil();
    }

    /// A copy of the name, owned by the compiled function. The parser's own copy is
    /// only good while the parser is alive, and a name it synthesized — `x=` for
    /// `o.x = 1` — is freed with it, well before the backend interns the name.
    /// `path`'s text under the body being compiled, or null where that is unknown. Owned
    /// with the names, so it lives as long as the HIR that carries it.
    fn nestedPath(cc: *Compiler, path: *const c.pm_node_t) !?[]const u8 {
        if (!cc.lexical_known) return null;
        const text = prism.text(cc.parser, path.*.location);
        const full = if (std.mem.startsWith(u8, text, "::"))
            try cc.allocator.dupe(u8, text[2..])
        else if (cc.lexical_path) |outer|
            try std.fmt.allocPrint(cc.allocator, "{s}::{s}", .{ outer, text })
        else
            try cc.allocator.dupe(u8, text);
        errdefer cc.allocator.free(full);
        try cc.retired_names.append(cc.allocator, full);
        return full;
    }

    fn stringFromId(cc: *Compiler, id: c.pm_constant_id_t) []const u8 {
        if (cc.names.get(id)) |name| return name;

        const name = prism.constant(cc.parser, id);
        const owned = cc.allocator.dupe(u8, name) catch return name;
        cc.names.put(cc.allocator, id, owned) catch {};
        return owned;
    }
};

fn expectInstructionType(expected: ir.InstructionName, actual: ir.InstructionName) !void {
    try std.testing.expectEqual(expected, actual);
}

pub fn compileString(allocator: std.mem.Allocator, code: []const u8) !*function.Function {
    const parser = try prism.Prism.init(allocator, code, null);
    defer parser.deinit();
    const root = parser.parse();

    var scope_node = try prism.pmNewScopeNode(root);
    const cc = try Compiler.init(allocator, parser, "(test)");
    defer cc.deinit(allocator);
    return try cc.compile(&scope_node, null);
}

fn expectInstructionList(expected: []const ir.InstructionName, actual: ir.InstructionList) !void {
    var insn = actual.first;
    for (expected) |expected_insn| {
        try expectInstructionType(expected_insn, @as(*ir.InstructionListNode, @fieldParentPtr("node", insn.?)).data);
        insn = insn.?.next;
    }
}

const testing = std.testing;

/// The first instruction of the given kind, in block order.
fn findInsn(cfg: *function.Function, name: ir.InstructionName) ?*Insn {
    for (cfg.blocks) |bb| {
        var it = bb.instructionIter(.{});
        while (it.next()) |insn| {
            if (insn.alias == null and insn.data == name) return insn;
        }
    }
    return null;
}

test "a #: after new binds one type argument at a time before initialize" {
    const cfg = try compileString(testing.allocator,
        \\x = Box.new(1) #: Box[Integer, Foo?]
        \\y = Box.new(1) #: Box
        \\z = other #: Box[Integer]
    );
    defer cfg.deinit();
    // `y`'s binds nothing and `z`'s isn't a `new`.
    try testing.expectEqual(2, countInsn(cfg, .bindtype));
    try testing.expect(findInsn(cfg, .bindtype).?.data.bindtype.class == null);
}

test "a call to new tests for the builtin Class#new and inlines it" {
    const cfg = try compileString(testing.allocator,
        \\Foo.new(1)
        \\foo&.new
        \\Foo.new { 2 }
        \\Foo.allocate
    );
    defer cfg.deinit();
    // `&.new` too, past its nil test, but not with a block, and `allocate` isn't `new`.
    try testing.expectEqual(2, countInsn(cfg, .isbuiltin));
    try testing.expectEqual(2, countInsn(cfg, .allocate));
}

/// How many instructions of the given kind the whole CFG holds.
fn countInsn(cfg: *function.Function, name: ir.InstructionName) usize {
    var n: usize = 0;
    for (cfg.blocks) |bb| {
        var it = bb.instructionIter(.{});
        while (it.next()) |insn| {
            if (insn.alias == null and insn.data == name) n += 1;
        }
    }
    return n;
}

test "the frozen_string_literal comment decides whether a literal is copied" {
    // `loadstr` hands back the ISeq's own frozen object, so a mutable literal is that
    // load *plus* a `dup`. Which shape the compiler picks is the whole feature:
    // under the comment a literal costs a load, without it a load and an allocation.
    const frozen = try compileString(testing.allocator,
        \\# frozen_string_literal: true
        \\"x"
    );
    defer frozen.deinit();
    try testing.expectEqual(1, countInsn(frozen, .loadstr));
    try testing.expectEqual(0, countInsn(frozen, .dup));

    const mutable = try compileString(testing.allocator, "\"x\"");
    defer mutable.deinit();
    try testing.expectEqual(1, countInsn(mutable, .loadstr));
    try testing.expectEqual(1, countInsn(mutable, .dup));

    // Spelled out rather than left to the default, since the two are separate values
    // in prism and only one of them is the absence of the comment.
    const disabled = try compileString(testing.allocator,
        \\# frozen_string_literal: false
        \\"x"
    );
    defer disabled.deinit();
    try testing.expectEqual(1, countInsn(disabled, .dup));
}

test "adjacent literals are joined at compile time, so the frozen one is shareable" {
    // `"a" "b"` parses as an interpolated string with two literal parts and nothing to
    // interpolate. Folding it with `concatstring` would allocate at runtime and could
    // never produce a frozen result — the only frozen strings are pool literals — so
    // the bytes are joined here instead.
    const frozen = try compileString(testing.allocator,
        \\# frozen_string_literal: true
        \\"a" "b"
    );
    defer frozen.deinit();
    try testing.expectEqual(0, countInsn(frozen, .concatstring));
    try testing.expectEqual(0, countInsn(frozen, .dup));
    try testing.expectEqualStrings("ab", findInsn(frozen, .loadstr).?.data.loadstr.val);

    const mutable = try compileString(testing.allocator, "\"a\" \"b\"");
    defer mutable.deinit();
    try testing.expectEqual(0, countInsn(mutable, .concatstring));
    try testing.expectEqual(1, countInsn(mutable, .dup));
    try testing.expectEqualStrings("ab", findInsn(mutable, .loadstr).?.data.loadstr.val);
}

test "a literal in a source with a legacy magic comment is transcoded to UTF-8" {
    const latin = try Compiler.compileCFG(testing.allocator, "# encoding: iso-8859-1\n\"caf\xe9\"", "(test)", .{});
    defer latin.deinit();
    const insn = findInsn(latin, .loadstr).?;
    try testing.expectEqual(encoding.Enc.utf_8, insn.data.loadstr.enc);
    try testing.expectEqualStrings("caf\u{00e9}", insn.data.loadstr.val);

    const default = try compileString(testing.allocator, "\"abc\"");
    defer default.deinit();
    try testing.expectEqual(encoding.Enc.utf_8, findInsn(default, .loadstr).?.data.loadstr.enc);
}

test "a literal is UTF-8 whatever its escapes or the magic comment say" {
    const unicode = try Compiler.compileCFG(testing.allocator,
        \\# encoding: us-ascii
        \\"\u00e9"
    , "(test)", .{});
    defer unicode.deinit();
    try testing.expectEqual(encoding.Enc.utf_8, findInsn(unicode, .loadstr).?.data.loadstr.enc);

    const high = try Compiler.compileCFG(testing.allocator,
        \\# encoding: iso-8859-1
        \\"\xff"
    , "(test)", .{});
    defer high.deinit();
    try testing.expectEqual(encoding.Enc.utf_8, findInsn(high, .loadstr).?.data.loadstr.enc);
    try testing.expectEqualStrings("\xff", findInsn(high, .loadstr).?.data.loadstr.val);
}

test "__ENCODING__ is UTF-8 even under a legacy magic comment" {
    const cfg = try Compiler.compileCFG(testing.allocator,
        \\# encoding: koi8-r
        \\__ENCODING__
    , "(test)", .{});
    defer cfg.deinit();
    try testing.expectEqual(encoding.Index.utf_8, findInsn(cfg, .loadencoding).?.data.loadencoding.enc);
}

test "an interpolation allocates whatever the comment says" {
    // Ruby's `"#{x}"` is always a fresh mutable String. The single-part case is the one
    // that needs saying so: nothing on the String path copies, so without the `dup`
    // this would hand back `s` itself — and under the comment, hand back the frozen
    // literal `s` is bound to.
    //
    // Proving the type makes that the *only* thing standing in the way: the lattice
    // folds the test, the branch, and `anytostring` out, so the copy is load-bearing on
    // its own. Under the comment `s = "q"` needs no copy of its own, so the one `dup`
    // left is the interpolation's.
    const cfg = try compileString(testing.allocator,
        \\# frozen_string_literal: true
        \\s = "q"
        \\"#{s}"
    );
    defer cfg.deinit();
    try testing.expectEqual(0, countInsn(cfg, .anytostring));
    try testing.expectEqual(1, countInsn(cfg, .dup));
}

test "an interpolated part tests for a String before it dispatches to_s" {
    // CRuby's `objtostring` returns a String receiver untouched without looking `to_s`
    // up at all, so the dispatch has to sit behind a runtime type test rather than in
    // front of every part.
    //
    // A global read, so the type lattice cannot prove anything about the part and the
    // whole diamond survives to be counted. `get_global` also keeps the `call` count
    // honest — a receiverless `something` would add a dispatch of its own.
    const cfg = try compileString(testing.allocator,
        \\x = $x
        \\"a#{x}b"
    );
    defer cfg.deinit();
    try testing.expectEqual(1, countInsn(cfg, .istype));
    try testing.expectEqual(1, countInsn(cfg, .cond));
    try testing.expectEqual(1, countInsn(cfg, .phi));
    // Both halves of CRuby's pair survive: the dispatch on the not-a-String side, and
    // `anytostring` for a `to_s` that answered with a non-String.
    try testing.expectEqual(1, countInsn(cfg, .call));
    try testing.expectEqual(1, countInsn(cfg, .anytostring));

    // Two parts, two tests — the guard is per-part, not per-string.
    const two = try compileString(testing.allocator,
        \\x = $x
        \\"a#{x}b#{x}c"
    );
    defer two.deinit();
    try testing.expectEqual(2, countInsn(two, .istype));

    // Literal parts are Strings by construction, so they never get the test.
    const literal = try compileString(testing.allocator, "\"a\" \"b\"");
    defer literal.deinit();
    try testing.expectEqual(0, countInsn(literal, .istype));
}

test "the type lattice folds a type test it can decide" {
    // A String part needs no test at all: the lattice proves `isstring` true, the fold
    // rewrites it to `true`, and the branch, the dispatch, `anytostring` and the merge
    // phi all go with it. This is what `x = "foo"; puts "hello #{x} world"` compiles to.
    const known = try compileString(testing.allocator,
        \\x = "foo"
        \\"hello #{x} world"
    );
    defer known.deinit();
    for ([_]ir.InstructionName{ .istype, .cond, .phi, .call, .anytostring }) |name| {
        try testing.expectEqual(0, countInsn(known, name));
    }
    // What is left is the concatenation itself.
    try testing.expectEqual(2, countInsn(known, .concatstring));

    // The other direction, which is the half a yes/no/maybe answer would get wrong: an
    // Integer part proves the test *false*, so the check disappears but the dispatch
    // it was guarding stays.
    const refuted = try compileString(testing.allocator, "\"a#{1}b\"");
    defer refuted.deinit();
    try testing.expectEqual(0, countInsn(refuted, .istype));
    try testing.expectEqual(0, countInsn(refuted, .cond));
    try testing.expectEqual(0, countInsn(refuted, .phi));
    try testing.expectEqual(1, countInsn(refuted, .call));
    try testing.expectEqual(1, countInsn(refuted, .anytostring));
}

test "the type lattice folds a branch on a condition it can decide" {
    // Truthiness is not an atom — it is a question asked of the atom set — so every one
    // of these folds for the same reason: the set is disjoint from {nil, false}, or
    // contained in it.
    const truthy = [_][]const u8{
        "x = true\nif x then 1 else 2 end",
        "x = \"s\"\nif x then 1 else 2 end",
        // 0 is truthy in Ruby, and the lattice never had to be told.
        "x = 0\nif x then 1 else 2 end",
        ":sym && 1",
    };
    for (truthy) |src| {
        const cfg = try compileString(testing.allocator, src);
        defer cfg.deinit();
        for ([_]ir.InstructionName{ .tst, .cond, .phi }) |name| {
            try testing.expectEqual(0, countInsn(cfg, name));
        }
        try testing.expectEqual(1, countInsn(cfg, .loadi));
    }

    const falsy = [_][]const u8{
        "x = nil\nif x then 1 else 2 end",
        "x = false\nif x then 1 else 2 end",
    };
    for (falsy) |src| {
        const cfg = try compileString(testing.allocator, src);
        defer cfg.deinit();
        for ([_]ir.InstructionName{ .tst, .cond, .phi }) |name| {
            try testing.expectEqual(0, countInsn(cfg, name));
        }
        try testing.expectEqual(1, countInsn(cfg, .loadi));
    }

    // A short-circuit hands `cond` a raw value with no `tst` in front of it, so this
    // only folds if the fold asks the lattice rather than looking for a `true` operand.
    const short_circuit = try compileString(testing.allocator, "x = $x\n\"s\" && x");
    defer short_circuit.deinit();
    try testing.expectEqual(0, countInsn(short_circuit, .cond));
    try testing.expectEqual(0, countInsn(short_circuit, .phi));
}

test "the type lattice folds nothing it cannot prove" {
    // A parameter is the top of the lattice, and so is anything a call returns. Nothing
    // here is decidable, so the diamond has to survive intact.
    const outer = try compileString(testing.allocator,
        \\def f(x)
        \\  if x then 1 else 2 end
        \\end
    );
    defer outer.deinit();
    const body = outer.children[0];
    try testing.expectEqual(1, countInsn(body, .tst));
    try testing.expectEqual(1, countInsn(body, .cond));
    try testing.expectEqual(1, countInsn(body, .phi));

    // A String on one path and an Integer on the other meets to {string, fixnum},
    // which proves neither answer. The loop matters: on the first round the back edge
    // is still bottom, so an analysis that stopped there would wrongly conclude
    // {string} and fold the test to `true`.
    const loop = try compileString(testing.allocator,
        \\x = "a"
        \\i = 0
        \\while i < 3
        \\  x = 1
        \\  i = i + 1
        \\end
        \\"v#{x}"
    );
    defer loop.deinit();
    try testing.expectEqual(1, countInsn(loop, .istype));
    try testing.expectEqual(1, countInsn(loop, .anytostring));

    // Same loop with both paths agreeing folds, which is what makes the case above a
    // statement about the meet rather than about loops being opaque.
    const agreeing = try compileString(testing.allocator,
        \\x = "a"
        \\i = 0
        \\while i < 3
        \\  x = "b"
        \\  i = i + 1
        \\end
        \\"v#{x}"
    );
    defer agreeing.deinit();
    try testing.expectEqual(0, countInsn(agreeing, .istype));
    try testing.expectEqual(0, countInsn(agreeing, .anytostring));
}

test "store to load forwarding replaces a read of an ivar just written" {
    // The whole point of the pass, and what `test.rb` compiles to: the store's value
    // is already in a register, so the read is a load of something we are holding.
    const outer = try compileString(testing.allocator,
        \\class Foo
        \\  def initialize x
        \\    @x = x
        \\    puts @x
        \\  end
        \\end
    );
    defer outer.deinit();
    const initialize = outer.children[0].children[0];
    try testing.expectEqual(1, countInsn(initialize, .setselfiv));
    try testing.expectEqual(0, countInsn(initialize, .getselfiv));
}

test "store to load forwarding walks past a store it can prove misses" {
    // Every ivar shares one abstract heap leaf, so the `@b` store is the `@a` read's
    // reaching def. Different names are different slots, so the walk steps over it —
    // without that, no constructor that stores two ivars forwards either of them.
    //
    // Note the read has to come before any call: `puts` clobbers memory, which is
    // what the next test pins down.
    const outer = try compileString(testing.allocator,
        \\class Foo
        \\  def initialize a, b
        \\    @a = a
        \\    @b = b
        \\    puts @a
        \\  end
        \\end
    );
    defer outer.deinit();
    const initialize = outer.children[0].children[0];
    try testing.expectEqual(2, countInsn(initialize, .setselfiv));
    try testing.expectEqual(0, countInsn(initialize, .getselfiv));
}

test "load to load forwarding reads an ivar once" {
    // No store in sight, so there is no reaching def to hop to: the second read is
    // redundant because the first one already has the value at that memory version.
    const outer = try compileString(testing.allocator,
        \\class Foo
        \\  def sum
        \\    @x + @x
        \\  end
        \\end
    );
    defer outer.deinit();
    const sum = outer.children[0].children[0];
    try testing.expectEqual(1, countInsn(sum, .getselfiv));
}

test "self is loaded once, even across a call" {
    const outer = try compileString(testing.allocator,
        \\class Foo
        \\  def f
        \\    a = self
        \\    bar
        \\    [a, self]
        \\  end
        \\end
    );
    defer outer.deinit();
    try testing.expectEqual(1, countInsn(outer.children[0].children[0], .loadself));
}

test "forwarding stops where the memory version does" {
    // A call can assign the ivar itself, so the read after it stands.
    const clobbered = try compileString(testing.allocator,
        \\class Foo
        \\  def f
        \\    @x = 1
        \\    bar
        \\    @x
        \\  end
        \\end
    );
    defer clobbered.deinit();
    try testing.expectEqual(1, countInsn(clobbered.children[0].children[0], .getselfiv));

    // Stores on both arms of a branch meet in a memory phi, and the walk stops at a
    // phi: the two arms store different values, so there is no single one to forward.
    const merged = try compileString(testing.allocator,
        \\class Foo
        \\  def f
        \\    if $c then @x = 1 else @x = 2 end
        \\    @x
        \\  end
        \\end
    );
    defer merged.deinit();
    try testing.expectEqual(1, countInsn(merged.children[0].children[0], .getselfiv));
}

test "forwarding does not cross an exception edge" {
    // An `ensure` body runs on the exception path too, where control arrives from an
    // unmodeled point inside the protected region — so the store to `@x` may or may
    // not have happened. Forwarding the read to the load before the `begin` would
    // print the pre-`begin` value after `@x` was assigned 99.
    //
    // `rescue` hides this: prizm emits a `StandardError === e` dispatch at the top of
    // every rescue handler, and that call clobbers memory. An `ensure` handler starts
    // with `getexc`, which only touches Control.
    const outer = try compileString(testing.allocator,
        \\class Foo
        \\  def f
        \\    a = @x
        \\    begin
        \\      @x = 99
        \\      raise "x"
        \\    ensure
        \\      puts @x
        \\    end
        \\    a
        \\  end
        \\end
    );
    defer outer.deinit();
    const body = outer.children[0].children[0];

    // The read before the `begin`, plus one in each of the ensure body's two copies
    // (normal exit and exception path) — none of them folded into another.
    try testing.expectEqual(3, countInsn(body, .getselfiv));
}

fn locationOf(cfg: *function.Function, name: ir.InstructionName) !source.Location {
    const insn = findInsn(cfg, name) orelse return error.NoSuchInstruction;
    const table = cfg.origins orelse return error.NoOriginTable;
    return table.locate(insn.origin) orelse return error.NoOrigin;
}

test "an instruction carries the position of the expression it came from" {
    // Both literals are live (`x` is read on line 2), so neither is swept before
    // the origins can be checked.
    const cfg = try compileString(testing.allocator, "x = 1\nx + 22\n");
    defer cfg.deinit();

    // Two literals on two lines: the columns are what catch an origin that
    // resolved against the wrong file offset but happened to land on the right
    // line.
    const first = findInsn(cfg, .loadi).?;
    const table = cfg.origins.?;
    const loc = table.locate(first.origin).?;
    try testing.expectEqualStrings("(test)", loc.path);
    try testing.expectEqual(source.LineColumn{ .line = 1, .column = 4 }, loc.pos);
    try testing.expectEqualStrings("1", table.snippet(first.origin));

    // The second literal, on the next line: `22` starts at column 4 there too, so
    // the line is what separates them.
    const second = findInsn(cfg, .call).?.data.call.params[0];
    try testing.expectEqual(source.LineColumn{ .line = 2, .column = 4 }, table.locate(second.origin).?.pos);
    try testing.expectEqualStrings("22", table.snippet(second.origin));
}

test "a parent's origin is restored once its children are compiled" {
    const cfg = try compileString(testing.allocator, "puts(1)");
    defer cfg.deinit();

    // The argument is compiled between setting the call's origin and pushing the
    // call, so this is the case a set-without-restore gets wrong: the `call` would
    // inherit the argument's position and a backtrace would point at `1`.
    try testing.expectEqual(source.LineColumn{ .line = 1, .column = 5 }, (try locationOf(cfg, .loadi)).pos);
    try testing.expectEqual(source.LineColumn{ .line = 1, .column = 0 }, (try locationOf(cfg, .callself)).pos);
}

test "instructions sharing an expression share one interned origin" {
    // `x[0] += 2` is one operator-write node that emits several instructions, so it is
    // where sharing shows up: they all resolve to its one interned origin.
    const cfg = try compileString(testing.allocator, "x = foo\nx[0] += 2\nputs(x)\n");
    defer cfg.deinit();

    // The point of the side table: an `OriginId` on an instruction stays 4 bytes
    // because origins are interned per Prism node, not per instruction. Counting the
    // distinct origins the instructions carry is what checks that — more instructions
    // than distinct origins means several of them shared one node's row.
    //
    // (The table itself holds a few more rows than that: interning is keyed on the
    // node, so wrapper nodes like the program and its statements get their own rows
    // even when no surviving instruction points at them.)
    var insns: usize = 0;
    var seen = std.AutoHashMap(source.OriginId, void).init(testing.allocator);
    defer seen.deinit();
    for (cfg.blocks) |bb| {
        var it = bb.instructionIter(.{});
        while (it.next()) |insn| {
            if (insn.alias == null and !insn.origin.isNone()) {
                insns += 1;
                try seen.put(insn.origin, {});
            }
        }
    }
    try testing.expect(insns > seen.count());
}

test "a method body resolves through the same table as its caller" {
    const cfg = try compileString(testing.allocator,
        \\def foo(a)
        \\  a + 1
        \\end
        \\foo(2)
    );
    defer cfg.deinit();

    // One table for the whole compile, so a child function's instructions resolve
    // without the child carrying its own copy of the file.
    try testing.expectEqual(1, cfg.children.len);
    const body = cfg.children[0];
    try testing.expectEqual(cfg.origins.?, body.origins.?);

    // The body's `+`, on line 2.
    try testing.expectEqual(source.LineColumn{ .line = 2, .column = 2 }, (try locationOf(body, .call)).pos);
    // The call in the root, on line 4.
    try testing.expectEqual(source.LineColumn{ .line = 4, .column = 0 }, (try locationOf(cfg, .callself)).pos);
}

test "a function's prologue is attributed to its definition" {
    const cfg = try compileString(testing.allocator,
        \\def foo(a)
        \\  a
        \\end
    );
    defer cfg.deinit();

    // Parameter binds are pushed before any node in the body is walked, so
    // without a seed from the scope node they would be the only instructions in
    // the function with no position at all.
    const body = cfg.children[0];
    try testing.expectEqual(source.LineColumn{ .line = 1, .column = 0 }, (try locationOf(body, .getparam)).pos);
}

test "printOrigins annotates each instruction with its position" {
    const cfg = try compileString(testing.allocator, "x = 1\nputs x\n");
    defer cfg.deinit();

    var buf: [4096]u8 = undefined;
    var w = std.Io.Writer.fixed(&buf);
    try @import("../printers/ascii.zig").printOrigins(cfg, &w);
    const out = w.buffered();

    try testing.expect(std.mem.indexOf(u8, out, "; (test):1:4") != null);
    try testing.expect(std.mem.indexOf(u8, out, "; (test):2:0") != null);
}

test "eval of a literal string is compiled in place, as a block over the caller's locals" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // Reads and writes of the caller's locals, the string's own locals staying its
    // own, `self`, `return` out of the method, a heredoc, a block inside the string,
    // and a string that does not parse raising only when it runs.
    const v = try vm.evalString(mem,
        \\class Foo
        \\  def initialize = @v = 3
        \\  def helper = :h
        \\  def run
        \\    x = 10
        \\    a = eval "x + @v"
        \\    eval "x = 20"
        \\    b = eval "helper"
        \\    eval "fresh = 1"
        \\    [a, x, b, defined?(fresh)]
        \\  end
        \\  def early
        \\    eval "return :from_eval"
        \\    :not_reached
        \\  end
        \\end
        \\def bad(flag)
        \\  eval "1 +" if flag
        \\  :ok
        \\end
        \\collector = []
        \\eval <<~RUBY
        \\  3.times { |i| collector << i }
        \\RUBY
        \\err = begin
        \\  bad(true)
        \\rescue SyntaxError => e
        \\  e.message.start_with?("(eval at ")
        \\end
        \\[Foo.new.run, Foo.new.early, eval("1 + 2"), collector, bad(false), err].inspect
    );
    try testing.expectEqualStrings("[[13, 20, :h, nil], :from_eval, 3, [0, 1, 2], :ok, true]", v.cast(RString).slice());
}

test "eval of a string built at run time sees the caller's locals through its env" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // Locals of the method and of the blocks around the call, writes that land back
    // in them, a `return` and a `yield` from the string, an `eval` that refuses because
    // it isn't called by name, and the file and line arguments.
    const v = try vm.evalString(mem,
        \\class Foo
        \\  def run(a)
        \\    b = 2
        \\    code = "a + b"
        \\    sum = eval(code)
        \\    eval("b = " + "5")
        \\    [sum, b]
        \\  end
        \\  def early
        \\    code = "return :from_eval"
        \\    eval code
        \\    :not_reached
        \\  end
        \\  def gives = eval("yield" + "")
        \\  def hidden
        \\    x = 1
        \\    __send__(:eval, "x")
        \\  rescue NotImplementedError
        \\    :refused
        \\  end
        \\end
        \\x = 1
        \\3.times { |i| eval("x += i" + "") }
        \\where = eval("[__FILE__, __LINE__]" + "", nil, "f.rb", 10)
        \\[Foo.new.run(1), Foo.new.early, Foo.new.gives { :y }, x, Foo.new.hidden, where].inspect
    );
    try testing.expectEqualStrings("[[3, 5], :from_eval, :y, 4, :refused, [\"f.rb\", 10]]", v.cast(RString).slice());
}

test "a binding keeps its frame's locals, and an eval through it adds its own" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // A binding outliving its method, and one inside a block; locals an eval
    // defines staying in the binding; a write after the binding was made; `yield`
    // reaching the creator's block; and the local-variable accessors.
    const v = try vm.evalString(mem,
        \\class Foo
        \\  def frame
        \\    a = :ok
        \\    binding
        \\  end
        \\  def nested
        \\    v = 10
        \\    [1].each { |i| w = 20; return binding }
        \\  end
        \\  def gives = binding
        \\end
        \\b = Foo.new.frame
        \\eval("c = :defined", b)
        \\x = 1
        \\here = binding
        \\x = 2
        \\here.local_variable_set(:y, 3)
        \\[
        \\  eval("[a, c, self.class]", b),
        \\  eval("v + w + i", Foo.new.nested),
        \\  Foo.new.gives { :y }.eval("yield"),
        \\  here.local_variable_get(:x),
        \\  here.local_variable_get(:y),
        \\  here.local_variable_defined?(:z),
        \\  eval("self", TOPLEVEL_BINDING).to_s,
        \\].inspect
    );
    try testing.expectEqualStrings("[[:ok, :defined, Foo], 31, :y, 2, 3, false, \"main\"]", v.cast(RString).slice());
}

test "Kernel#binding is a method, but only a `binding` call site may take it" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // A Method for it can be made but not called, and an alias or `send` raises too,
    // even in a frame that has a real call site later. A `super` from an override
    // captures the override's frame, and a class's own `binding` is called like any
    // other method.
    const v = try vm.evalString(mem,
        \\def t
        \\  yield
        \\rescue NotImplementedError
        \\  :refused
        \\end
        \\class Object
        \\  alias aliased binding
        \\end
        \\class Over
        \\  def binding
        \\    w = 5
        \\    super
        \\  end
        \\end
        \\class Own
        \\  def binding = :own
        \\  def go = binding
        \\  alias other binding
        \\end
        \\def early
        \\  q = 7
        \\  r = t { send(:binding) }
        \\  binding
        \\  r
        \\end
        \\m = method(:binding)
        \\[
        \\  m.owner, t { m.call }, t { Kernel.instance_method(:binding).bind_call(self) },
        \\  t { send(:binding) }, t { __send__(:binding) }, t { aliased }, early,
        \\  self.binding.class, Over.new.binding.local_variable_get(:w),
        \\  Own.new.go, Own.new.other, Own.new.method(:binding).call,
        \\].inspect
    );
    try testing.expectEqualStrings("[Kernel, :refused, :refused, :refused, :refused, :refused, :refused, Binding, 5, :own, :own, :own]", v.cast(RString).slice());
}

test "an eval of a String sees the caller's locals only from a call site of that eval" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // A block made by the eval sees writes after it. An alias, `send` or Method
    // raises, but not one given a binding, and a `super` from an override hands
    // the override's locals on.
    const v = try vm.evalString(mem,
        \\def t
        \\  yield
        \\rescue NotImplementedError
        \\  :refused
        \\end
        \\module Kernel
        \\  alias hello eval
        \\end
        \\class Wrap
        \\  def instance_eval(*a)
        \\    z = 9
        \\    super
        \\  end
        \\end
        \\def later(s)
        \\  x = 1
        \\  l = instance_eval(s)
        \\  x = 3
        \\  l.call
        \\end
        \\def direct
        \\  x = 1
        \\  [eval("x"), self.eval("x + 1"), instance_eval("x + 2"), Object.class_eval("x + 3"), [1].map { eval("x") }.first]
        \\end
        \\def indirect
        \\  x = 1
        \\  [t { hello("x") }, t { send(:eval, "x") }, t { method(:eval).call("x") }, t { Object.send(:class_eval, "x") }]
        \\end
        \\b = binding
        \\[direct, indirect, later("-> { x }"), send(:eval, "1", b), Wrap.new.instance_eval("z")].inspect
    );
    try testing.expectEqualStrings("[[1, 2, 3, 4, 1], [:refused, :refused, :refused, :refused], 3, 1, 9]", v.cast(RString).slice());
}

test "instance_eval and module_eval run a String in the caller's locals under another self and scope" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // A String is written inside the receiver, so its constants and `def`s are the
    // receiver's; a block keeps the constants of where it was written. An immediate
    // has no singleton class to define anything on.
    const v = try vm.evalString(mem,
        \\Const = :top
        \\class C
        \\  Const = :C
        \\end
        \\class Integer
        \\  Const = :int
        \\end
        \\x = 5
        \\o = Object.new
        \\C.class_eval %{ def from_string = Const }
        \\C.class_eval { def from_block = Const }
        \\o.instance_eval "def single = x"
        \\refused = begin
        \\  1.instance_eval "Nope = 1"
        \\rescue TypeError => e
        \\  e.message
        \\end
        \\[
        \\  C.new.from_string, C.new.from_block, C.module_eval { Const },
        \\  o.instance_eval("[equal?(o), x + 1]"), 1.instance_eval("Const"),
        \\  o.respond_to?(:single), refused,
        \\].inspect
    );
    try testing.expectEqualStrings("[:C, :top, :top, [true, 6], :int, true, \"can't define singleton\"]", v.cast(RString).slice());
}

test "a for loop is each with a block whose locals are the enclosing scope's" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // The loop variable and the body's locals outlive the loop, one variable shared
    // by every iteration; `break`, `next` and `return` act as in a block; the index
    // can be any assignment target.
    const v = try vm.evalString(mem,
        \\def first_even(xs)
        \\  for x in xs
        \\    return x if x.even?
        \\  end
        \\  :none
        \\end
        \\sum = 0
        \\for x in [1, 2, 3]
        \\  sum += x
        \\  seen = x
        \\end
        \\pairs = []
        \\for a, b in [[1, 2], [3, 4]]
        \\  pairs << a + b
        \\end
        \\fs = []
        \\for i in [1, 2]
        \\  fs << -> { i }
        \\end
        \\skipped = []
        \\for n in [1, 2, 3]
        \\  next if n == 2
        \\  skipped << n
        \\end
        \\broke = for n in [1, 2, 3]
        \\  break n * 10 if n == 2
        \\end
        \\h = []
        \\for h[0] in [7]; end
        \\[sum, x, seen, pairs, fs.map(&:call), skipped, broke, first_even([1, 4]), h].inspect
    );
    try testing.expectEqualStrings("[6, 3, 3, [3, 7], [2, 2], [1, 3], 20, 4, [7]]", v.cast(RString).slice());
}

test "rescue modifier handles exceptions and supports retry" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def retry_test
        \\  retried = false
        \\  (raise "err" if !retried; :success) rescue (retried = true; retry)
        \\end
        \\non_standard = begin
        \\  (raise Exception rescue :caught)
        \\rescue Exception
        \\  :uncaught
        \\end
        \\[
        \\  (1 rescue 2),
        \\  (raise "boom" rescue 2),
        \\  non_standard,
        \\  retry_test,
        \\].inspect
    );
    try testing.expectEqualStrings("[1, 2, :uncaught, :success]", v.cast(RString).slice());
}

test "call target node in multiple write and for loop" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\class Box
        \\  attr_accessor :val
        \\end
        \\b1 = Box.new
        \\b2 = Box.new
        \\b1.val, b2.val = 10, 20
        \\
        \\class MultiSelf
        \\  attr_accessor :x, :y
        \\  def run
        \\    self.x, self.y = :xval, :yval
        \\  end
        \\end
        \\ms = MultiSelf.new
        \\ms.run
        \\
        \\for b1.val in [99]; end
        \\
        \\[b1.val, b2.val, ms.x, ms.y].inspect
    );
    try testing.expectEqualStrings("[99, 20, :xval, :yval]", v.cast(RString).slice());
}

test "numbered parameters bind _1.._9 in blocks and lambdas" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def catch_err
        \\  yield
        \\rescue Exception => e
        \\  e.message
        \\end
        \\def syntax_err(code)
        \\  eval(code)
        \\  false
        \\rescue SyntaxError
        \\  true
        \\end
        \\b9 = proc { [_1, _2, _3, _4, _5, _6, _7, _8, _9] }
        \\[
        \\  [-> { _1 }.parameters, -> { _2 }.parameters, proc { _1 }.parameters, proc { _2 }.parameters, proc { _1 }.parameters(lambda: true), -> { _1 }.parameters(lambda: false)],
        \\  [-> { _1 }.arity, -> { _2 }.arity, proc { _9 }.arity],
        \\  [-> { _1 }.call("a"), proc { [_1, _2] }.call("a"), proc { [_1, _2] }.call("a", "b"), proc { [_1, _2] }.call([1, 2]), [[10, 20]].map { _1 + _2 }.first],
        \\  b9.call(1, 2, 3, 4, 5, 6, 7, 8, 9),
        \\  -> { _2; binding.local_variables }.call(1, 2),
        \\  proc { _2; binding.implicit_parameters }.call(1, 2),
        \\  proc { _2; [binding.implicit_parameter_defined?(:_1), binding.implicit_parameter_defined?("_2"), binding.implicit_parameter_defined?(:_3)] }.call(1, 2),
        \\  proc { _2; [binding.implicit_parameter_get(:_1), binding.implicit_parameter_get("_2")] }.call(10, 20),
        \\  [
        \\    catch_err { proc { _1; binding.local_variable_get(:_1) }.call(1) },
        \\    catch_err { proc { _1; binding.local_variable_set(:_1, 2) }.call(1) },
        \\    catch_err { proc { _1; binding.local_variable_defined?(:_1) }.call(1) },
        \\    catch_err { proc { _2; binding.implicit_parameter_get(:_3) }.call(1, 2) },
        \\    catch_err { proc { _1; binding.implicit_parameter_get(:a) }.call(1) },
        \\    catch_err { proc { _1; binding.implicit_parameter_get(1) }.call(1) },
        \\  ],
        \\  [
        \\    syntax_err("-> { _1; -> { _2 } }"),
        \\    syntax_err("_1 = 0"),
        \\    syntax_err("-> () { _1 }"),
        \\    syntax_err("-> (x) { _1 }"),
        \\    syntax_err("proc { || _1 }"),
        \\    syntax_err("proc { |x| _1 }"),
        \\  ],
        \\  proc { _1; eval("-> { _1 }.call(99)") }.call(1),
        \\  -> { defined?(_1) }.call(1),
        \\].inspect
    );
    try testing.expectEqualStrings(
        \\[[[[:req, :_1]], [[:req, :_1], [:req, :_2]], [[:opt, :_1]], [[:opt, :_1], [:opt, :_2]], [[:req, :_1]], [[:opt, :_1]]], [1, 2, 9], ["a", ["a", nil], ["a", "b"], [1, 2], 30], [1, 2, 3, 4, 5, 6, 7, 8, 9], [:b9], [:_1, :_2], [true, true, false], [10, 20], ["numbered parameter '_1' is not a local variable", "numbered parameter '_1' is not a local variable", "numbered parameter '_1' is not a local variable", "implicit parameter '_3' is not defined for binding", "'a' is not an implicit parameter", "1 is not a symbol nor a string"], [true, true, true, true, true, true], 99, "local-variable"]
    , v.cast(RString).slice());
}

test "it binds a block's one implicit parameter" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def it = :method
        \\[
        \\  [1, 2].map { it * 2 },
        \\  [[1, 2]].map { it },
        \\  [proc { it }.call(1, 2), proc { it }.call, -> { it }.call(3)],
        \\  [proc { it }.arity, -> { it }.arity, proc { it }.parameters, -> { it }.parameters],
        \\  [1].map { [1].map { it + 10 } + [it] },
        \\  [5].map { for x in [1]; y = it; end; y },
        \\  [1].map { it; it = 2; it },
        \\  proc { [it, defined?(it), binding.local_variables, binding.implicit_parameters] }.call(4),
        \\  proc { it; b = binding; [b.implicit_parameter_get(:it), b.implicit_parameter_defined?(:it), b.implicit_parameter_defined?(:_1)] }.call(3),
        \\  (-> { it }.call(1, 2) rescue $!.message),
        \\].inspect
    );
    try testing.expectEqualStrings(
        \\[[2, 4], [[1, 2]], [1, nil, 3], [1, 1, [[:opt]], [[:req]]], [[11, 1]], [5], [2], [4, "local-variable", [], [:it]], [3, true, false], "wrong number of arguments (given 2, expected 1)"]
    , v.cast(RString).slice());
}

test "begin-while with unconditionally terminating body returns cleanly" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def f
        \\  x = 1
        \\  begin
        \\    return 42
        \\  end while x
        \\end
        \\
        \\def g
        \\  x = 1
        \\  begin
        \\    break 99
        \\  end until x
        \\end
        \\
        \\[f, g].inspect
    );
    try testing.expectEqualStrings("[42, 99]", v.cast(RString).slice());
}

test "begin-while with a conditional break before a begin/ensure compiles" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\x = true
        \\a = (begin
        \\  break :broke if x
        \\  begin
        \\  ensure
        \\  end
        \\end while false)
        \\b = (begin
        \\  break :broke unless x
        \\  begin
        \\  rescue
        \\  end
        \\end until true)
        \\[a, b].inspect
    );
    try testing.expectEqualStrings("[:broke, nil]", v.cast(RString).slice());
}

test "Binding#dup and Binding#clone copy the binding and keep new locals separate" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\a = 1
        \\b1 = binding
        \\b1.instance_variable_set(:@tag, :ok)
        \\def b1.extra = :hi
        \\b1.freeze
        \\
        \\b2 = b1.dup
        \\b3 = b1.clone
        \\
        \\eval("a = 2", b2)
        \\eval("only_dup = 10", b2)
        \\b3.local_variable_set(:only_clone, 20)
        \\
        \\[
        \\  b1 != b2,
        \\  b1 != b3,
        \\  b2.frozen?,
        \\  b3.frozen?,
        \\  b2.instance_variable_get(:@tag),
        \\  b3.instance_variable_get(:@tag),
        \\  b2.respond_to?(:extra),
        \\  b3.respond_to?(:extra),
        \\  eval("a", b1),
        \\  eval("a", b3),
        \\  b1.local_variable_defined?(:only_dup),
        \\  b2.local_variable_get(:only_dup),
        \\  b3.local_variable_defined?(:only_dup),
        \\  b1.local_variable_defined?(:only_clone),
        \\  b3.local_variable_get(:only_clone),
        \\].inspect
    );
    try testing.expectEqualStrings("[true, true, false, true, :ok, :ok, false, true, 2, 2, false, 10, false, false, 20]", v.cast(RString).slice());
}

test "Kernel#__method__ and __callee__ return the enclosing method name" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\top = [__method__, __callee__]
        \\class C
        \\  @@cls = [__method__, __callee__]
        \\  def self.cls = @@cls
        \\  def orig = [__method__, __callee__]
        \\  alias aliased orig
        \\  def in_block = [1].map { [__method__, __callee__] }
        \\  def in_eval = eval("[__method__, __callee__]")
        \\  def in_send = [send(:__method__), send(:__callee__)]
        \\  def make_binding = binding
        \\  define_method(:dm) { [__method__, __callee__] }
        \\  alias_method :dm2, :dm
        \\end
        \\c = C.new
        \\[
        \\  top,
        \\  C.cls,
        \\  c.orig,
        \\  c.aliased,
        \\  c.in_block,
        \\  c.in_eval,
        \\  c.in_send,
        \\  c.make_binding.eval("[__method__, __callee__]"),
        \\  c.dm,
        \\  c.dm2,
        \\].inspect
    );
    try testing.expectEqualStrings(
        "[[nil, nil], [nil, nil], [:orig, :orig], [:orig, :aliased], [[:in_block, :in_block]], [:in_eval, :in_eval], [:in_send, :in_send], [:make_binding, :make_binding], [:dm, :dm], [:dm, :dm2]]",
        v.cast(RString).slice(),
    );
}
