const ir = @import("ir.zig");
const Insn = ir.InstructionListNode;
const DefinedKind = ir.DefinedKind;
const std = @import("std");
const spill_captured = @import("spill_captured.zig");
const encoding = @import("../encoding.zig");
const regexp = @import("../regexp.zig");
const function = @import("function.zig");
const Function = function.Function;
const type_lattice = @import("type_lattice.zig");
const BasicBlock = @import("basic_block.zig").BasicBlock;
const RPO = @import("basic_block.zig").RPO;
const source = @import("../source.zig");
const objm = @import("../object.zig");
const Layout = objm.Layout;
const TypeSet = objm.TypeSet;
const Atom = objm.Atom;
const assert = @import("std").debug.assert;
const rbs = @import("rbs.zig");
const PassLog = @import("../printers/iongraph.zig").PassLog;

const prism_c = @import("prism_c");

/// Variable type for Braun construction. Either a Ruby local from source, or
/// one the compiler generates.
pub const Var = enum(u32) {
    self,
    cref,
    ep,
    fwd_block,
    _,

    const fixed = @typeInfo(Var).@"enum".field_names.len;
};

pub const Local = struct {
    name: []const u8,
    /// Prism's constant id for the name, 0 for a local no parse named.
    id: prism_c.pm_constant_id_t = 0,
};

pub const Scope = struct {
    const VarInfo = struct {
        defined: bool = false,
        /// The env slot, when this is one of `locals`.
        slot: ?u16 = null,
        captured: bool = false,
        /// Captured before the body was compiled, so every write to it went to the
        /// env and the env is never behind its SSA value. A spill would only undo
        /// what a closure wrote.
        env_resident: bool = false,
        /// Assignments compiled anywhere, parameters counting as one. Two means
        /// the local may be reassigned, so a shareable Proc can't read it.
        writes: u2 = 0,
        /// A temporary whose construct is finished (a loop's break value, a
        /// flip-flop's result). It is undefined on paths that skipped the construct,
        /// so nothing reads it any more.
        retired: bool = false,
    };

    const PendingPhi = struct { v: Var, phi: *Insn };

    /// Compile-time loop context. `break` jumps to `break_target` and
    /// `next` jumps to `next_target`. `break_var` is a fake-local that
    /// carries the loop's exit value through Braun's phi construction: each
    /// break site does `writeVariable(break_var, current, value)` before
    /// jumping, and the loop's natural cond-false predecessor seeds it with
    /// nil. compileWhileNode reads it back at the exit block.
    ///
    /// `value_break` records whether any `break EXPR` (a break carrying a real
    /// value) was seen. When it stays false — no break at all, or only bare
    /// `break`s (which yield nil, same as a natural exit) — the loop's value is
    /// unconditionally nil, so compileWhileNode skips the `break_var` read and
    /// just emits a fresh nil at the exit; the now-unused seed is left for DCE.
    pub const LoopFrame = struct {
        next_target: *BasicBlock,
        redo_target: *BasicBlock,
        break_target: *BasicBlock,
        break_var: Var,
        value_break: bool = false,
        /// The height of `rescue_saved` when this loop opened. A `break` or `next`
        /// leaves every `rescue` region opened above it, so it has to put back the
        /// exception those regions' normal exits would have restored.
        rescue_floor: usize,
    };

    pub const RetryTarget = struct {
        body: *BasicBlock,
        saved: *Insn,
    };

    /// An `ensure` region the node being compiled sits inside. `leave`, `break` and
    /// `next` walk out of such a region without passing its normal exit, so each one
    /// re-compiles the bodies it skips at the jump site; that is what this records.
    pub const EnsureFrame = struct {
        /// The `ensure` body itself, re-compiled once per exit that skips it.
        node: *const prism_c.pm_ensure_node_t,
        /// The handler in force outside this region. A raise from the body belongs
        /// there, not to this region's own pad, which the exit has already left.
        outer_handler: ?*BasicBlock,
        /// The height of `loop_stack` when the region opened, so a `break` or `next`
        /// can tell which regions lie between it and the loop it jumps to.
        loop_floor: usize,
    };

    insn_id: usize = 0,
    block_name: usize = 0,
    id: u32,
    name: []const u8,
    /// This scope's Ruby locals in env-slot order, the order Prism lists them.
    /// `local_ids` and `local_vars` run parallel to it.
    locals: []const []const u8 = &.{},
    local_ids: []const prism_c.pm_constant_id_t = &.{},
    local_vars: []const Var = &.{},
    /// The parse `local_ids` come from, null when nothing parsed this scope.
    parser: ?*const prism_c.pm_parser_t = null,
    any_captured: bool = false,
    /// Locals of enclosing scopes this one or a scope inside it reaches, plus
    /// "yield" for a `yield` to the method's block. In the scope arena.
    outer_vars: std.ArrayList([]const u8) = .empty,
    /// The `outer_vars` this scope or a scope inside it assigns.
    outer_writes: std.ArrayList([]const u8) = .empty,
    /// Set by a lift, which has no assignments to count: the locals that may be
    /// reassigned.
    lifted_reassigned: ?[]const []const u8 = null,
    arity: function.Arity = .{},
    /// Track locals so we can forward all to a bare super. The `_vars` run
    /// parallel to the `_names`.
    required_names: []const []const u8 = &.{},
    optional_names: []const []const u8 = &.{},
    rest_name: ?[]const u8 = null,
    kwrest_name: ?[]const u8 = null,
    post_names: []const []const u8 = &.{},
    kw_names: []const []const u8 = &.{},
    required_vars: []const Var = &.{},
    optional_vars: []const Var = &.{},
    rest_var: ?Var = null,
    kwrest_var: ?Var = null,
    post_vars: []const Var = &.{},
    kw_vars: []const Var = &.{},
    is_block: bool = false,
    is_method: bool = false,
    qualify_owner: bool = false,
    block_level: u8 = 0,
    /// The atoms the entry guard on `self` asserts. See `Function.self_types`.
    self_types: TypeSet = .bottom,
    self_guard: ?TypeSet = null,
    exact_self_guards: std.ArrayList(*Insn) = .empty,
    /// The return type a user method declares, checked wherever it returns. With
    /// overloads, the one whose copy of the body is compiling.
    return_check: ?rbs.Check = null,
    /// Each flip-flop's state slot, by node: every copy of an overloaded body shares it.
    flip_flops: std.AutoHashMapUnmanaged(usize, u16) = .empty,
    param_checks: []const rbs.Param = &.{},
    /// Builtins the method's annotations name without `::`.
    builtin_type_names: []const []const u8 = &.{},
    lock: rbs.Lock = .none,
    self_class: ?[]const u8 = null,
    trusted: bool = false,
    sealed: bool = false,
    /// Keep the graph after each pass, for `--cfg iongraph`.
    record_passes: bool = false,
    is_lambda: bool = false,
    /// The body of a `for` loop: a block, but one Prism doesn't count as a scope, so
    /// its local depths are one short. See `Compiler.realDepth`.
    is_for: bool = false,
    is_post_execution: bool = false,
    is_eval: bool = false,
    has_class_jump: bool = false,
    /// This scope is `def foo(...)`: its `...` args stay unreified (bound to the
    /// `%fwd_arg_*`/`%fwd_ci`/`%fwd_block` synthetic locals) so a forwarding call
    /// can pass them on without building an Array. `forward_first` is the first
    /// forwarded parameter index (`required + 1`), matching `gather_rest`'s `first`.
    is_forwarding: bool = false,
    forward_first: u16 = 0,
    /// Set when a block in this `def foo(...)` passes `...` on: the slot of the first
    /// of three hidden locals the args are reified into at entry, the rest Array, the
    /// keyword Hash and the block, in that order.
    forward_env: ?u16 = null,
    /// The register-window incoming args of a `def foo(...)`, kept live so a
    /// forwarding call can pass them on. `forward_ci` is the `param_layout` value
    /// (the caller's CallInfo), used only when a call site has to reify them.
    forward_slots: []const *Insn = &.{},
    forward_ci: ?*Insn = null,

    locals_in_env: bool = false,
    // `eval` or `binding` is called here, which can refer to locals
    locals_escape: bool = false,
    /// The innermost landing pad, while a protected region is being compiled.
    handler: ?*BasicBlock = null,
    /// The `ensure` regions enclosing the node being compiled, outermost first.
    ensure_stack: std.ArrayList(EnsureFrame) = .empty,
    parent: ?*Scope,
    allocator: std.mem.Allocator,
    arena: std.heap.ArenaAllocator,

    origins: ?*source.OriginTable = null,
    type_error_out: ?*?type_lattice.TypeError = null,

    current_origin: source.OriginId = .none,
    children: std.ArrayList(*Function) = .empty,
    entry_block: *BasicBlock,
    current_block: *BasicBlock,
    blocks: std.ArrayList(*BasicBlock),
    vars: std.ArrayList(VarInfo) = .empty,
    incomplete_phis: std.AutoHashMapUnmanaged(*BasicBlock, std.ArrayList(PendingPhi)) = .empty,
    loop_stack: std.ArrayList(LoopFrame) = .empty,
    block_redo_target: ?*BasicBlock = null,
    rescue_saved: std.ArrayList(*Insn) = .empty,
    retry_stack: std.ArrayList(RetryTarget) = .empty,

    pub fn getName(self: *Scope) []const u8 {
        return self.name;
    }

    // Get the blocks in RPO form
    // TODO: we should remove callers of this eventually, I think.
    // Ideally we only calculate RPO once, but it seems like we have a few
    // places that do it.
    pub fn reversePostOrder(self: *Scope) !RPO {
        return Function.reversePostOrder(self.allocator, self.entry_block, self.block_name);
    }

    fn setDef(self: *Scope, v: Var, block: *BasicBlock, value: *Insn) !void {
        const i = @backingInt(v);
        if (i >= block.defs.items.len) try block.defs.appendNTimes(self.allocator, null, i + 1 - block.defs.items.len);
        block.defs.items[i] = value;
        self.info(v).defined = true;
    }

    fn markLocalDirty(self: *Scope, block: *BasicBlock, slot: u16, dirty: bool) !void {
        if (dirty) {
            if (slot >= block.dirty_locals.bit_length) try block.dirty_locals.resize(self.allocator, slot + 1, false);
            block.dirty_locals.set(slot);
        } else if (slot < block.dirty_locals.bit_length) {
            block.dirty_locals.unset(slot);
        }
    }

    pub fn writeVariable(self: *Scope, v: Var, block: *BasicBlock, value: *Insn) !void {
        try self.setDef(v, block, value);
        if (self.info(v).slot) |slot| try self.markLocalDirty(block, slot, true);
    }

    /// Record a definition without marking the local's env slot stale — for
    /// Braun memoization and reloads straight from the env.
    pub fn bindVariable(self: *Scope, v: Var, block: *BasicBlock, value: *Insn) !void {
        try self.setDef(v, block, value);
    }

    fn tryRemoveTrivialPhi(phi: *Insn) !*Insn {
        var same: ?*Insn = null;
        for (phi.data.phi.params.items) |raw_op| {
            // Resolve through prior aliases so a phi whose operand-of-record
            // is now forwarded compares equal to whatever it forwards to.
            const op = raw_op.resolve();
            if (op == same or op == phi) continue; // dup or self-ref
            if (same != null) return phi; // merges >=2 distinct values
            same = op;
        }

        // Trivial: `same` is the sole real operand. Forward the phi via
        // aliasing — no use-list walk needed. If `same` is null the phi has
        // no non-self operands (undef case); leave it alone.
        const target = same orelse return phi;
        if (target != phi) phi.alias = target;
        return target;
    }

    fn addPhiOperands(self: *Scope, v: Var, block: *BasicBlock, phi: *Insn) !*Insn {
        for (block.predecessors.items) |pred| {
            const operand = try self.readVariable(v, pred);
            try phi.data.phi.params.append(self.allocator, operand);
        }
        std.debug.assert(phi.data.phi.params.items.len > 0);
        return try tryRemoveTrivialPhi(phi);
    }

    fn readVariableRecursive(self: *Scope, v: Var, block: *BasicBlock) error{OutOfMemory}!*Insn {
        var val: *Insn = undefined;

        if (!block.sealed) {
            // Incomplete CFG
            val = try self.newPhiAtStart(block);
            const outer = try self.incomplete_phis.getOrPut(self.allocator, block);
            if (!outer.found_existing) outer.value_ptr.* = .empty;
            try outer.value_ptr.append(self.allocator, .{ .v = v, .phi = val });
        } else if (block.predecessors.items.len == 1) {
            // Common case of 1 predecessor
            val = try self.readVariable(v, block.predecessors.items[0]);
        } else if (block.predecessors.items.len == 0) {
            if (!block.dead) unreachable;
            // Nothing runs this, so any value will do.
            val = try self.makeInsn(.{ .loadnil = .{} });
            block.insns.prepend(&val.node);
        } else {
            // Break potential cycles with operandless phi
            val = try self.newPhiAtStart(block);
            try self.bindVariable(v, block, val);
            val = try self.addPhiOperands(v, block, val);
        }

        try self.bindVariable(v, block, val);
        return val;
    }

    pub fn readVariable(self: *Scope, v: Var, block: *BasicBlock) error{OutOfMemory}!*Insn {
        if (!self.hasDef(v)) @panic("FIXME");
        const i = @backingInt(v);
        if (i < block.defs.items.len) if (block.defs.items[i]) |def| return def;
        return try self.readVariableRecursive(v, block);
    }

    /// A fresh load each time: `self` lives in the frame, and load elimination
    /// merges any load that another one dominates.
    pub fn readSelf(self: *Scope) !*Insn {
        const loaded = try self.pushInsn(.{ .loadself = .{} });
        const types = self.self_guard orelse return loaded;
        const guard = try self.pushGuardType(loaded, types);
        if (types.exactClassName() != null) try self.exact_self_guards.append(self.arena.allocator(), guard);
        return guard;
    }

    /// `self` took a singleton method or class, so no read of it in this scope,
    /// earlier ones included (a loop can come back round), may claim an exact class.
    pub fn demoteSelf(self: *Scope) void {
        const types = self.self_guard orelse return;
        const name = types.exactClassName() orelse return;
        self.self_guard = types.withClass(name);
        for (self.exact_self_guards.items) |g| g.data.guardtype.types = g.data.guardtype.types.withClass(name);
        self.exact_self_guards.clearRetainingCapacity();
    }

    pub fn insnCount(self: *Scope) usize {
        var count: usize = 0;
        for (self.blocks.items) |block| {
            count += block.insnCount();
        }
        return count;
    }

    fn makeInsn(self: *Scope, insn: ir.Instruction) !*Insn {
        const node = try self.arena.allocator().create(ir.InstructionListNode);
        node.* = .{
            .node = .{},
            .id = self.insn_id,
            .data = insn,
            .origin = self.current_origin,
        };
        self.insn_id += 1;
        return node;
    }

    pub fn pushAliasMethod(self: *Scope, cref: *Insn, new_name: *Insn, old_name: *Insn) !void {
        _ = try self.pushInsn(.{ .alias = .{
            .cref = cref,
            .new_name = new_name,
            .old_name = old_name,
        } });
    }

    fn pushVoidInsn(self: *Scope, insn: ir.Instruction) !void {
        const node = try self.makeInsn(insn);
        self.current_block.pushVoidInsn(node);
    }

    fn pushInsn(self: *Scope, insn: ir.Instruction) !*Insn {
        const node = try self.makeInsn(insn);
        return self.current_block.pushInsn(node);
    }

    /// Fixed-point trivial-phi elimination. Braun's algorithm cascades via
    /// use-lists; we don't have those, so we re-scan every phi until no new
    /// alias is created. Each phi can be aliased at most once, so this
    /// terminates in O(phis * passes) with passes bounded by phi count.
    pub fn simplifyPhis(blocks: []const *BasicBlock) !void {
        var changed = true;
        while (changed) {
            changed = false;
            for (blocks) |block| {
                var it = block.instructionIter(.{});
                while (it.next()) |insn| {
                    if (insn.data != .phi) continue;
                    if (insn.alias != null) continue;
                    _ = try tryRemoveTrivialPhi(insn);
                    if (insn.alias != null) changed = true;
                }
            }
        }
    }

    /// One-shot: rewrite every operand pointer through resolve(), so the
    /// mid-end / interpreter / printer see a clean pointer graph with no
    /// forwarding to chase. Aliased phis are left in the insn list as dead
    /// code (nothing references them anymore) for a future sweep.
    pub fn resolveAllOperands(blocks: []const *BasicBlock) void {
        for (blocks) |block| {
            var it = block.instructionIter(.{});
            while (it.next()) |insn| {
                insn.data.mapOperands({}, resolveOperand);
            }
        }
    }

    fn resolveOperand(_: void, op: *Insn) *Insn {
        return op.resolve();
    }

    /// Finalize this scope into a CFG. Transfers arena / blocks / children
    /// into the new CFG, then calls the regular `deinit` on the now-empty
    /// scope. No special teardown logic here — `deinit` handles everything.
    pub fn cfg(self: *Scope, mem: std.mem.Allocator) !*Function {
        errdefer self.deinit();
        for (self.blocks.items) |block| {
            assert(block.sealed);
            assert(block.filled or block.dead);
        }

        assert(self.incomplete_phis.count() == 0);
        assert(self.loop_stack.items.len == 0);
        assert(self.rescue_saved.items.len == 0);

        // The one RPO of the finished graph, which the CFG goes on to own: nothing
        // below adds a block, so every step shares it.
        const order = try Function.reversePostOrder(mem, self.entry_block, self.block_name);
        var owns_order = true;
        errdefer if (owns_order) order.deinit(mem);
        const blocks = order.numbered.blocks;

        const pass_log: ?*PassLog = if (self.record_passes) try PassLog.create(mem) else null;
        var owns_log = true;
        errdefer if (owns_log) if (pass_log) |log| log.destroy(mem);
        if (pass_log) |log| try log.record("built", .{}, blocks);

        try spill_captured.run(self, order.numbered);
        if (pass_log) |log| try log.record("spill captured locals", .{}, blocks);
        for (self.blocks.items) |block| {
            block.defs.clearAndFree(self.allocator);
            block.dirty_locals.deinit(self.allocator);
        }

        // Drop blocks unreachable from the entry, detaching each dead block from
        // its live successors and dropping the matching phi operands. Takes
        // ownership of `self.blocks`, so clear the field to avoid a double-free
        // in `deinit`.
        Function.sweepUnreachableBlocks(self.allocator, order.numbered, &self.blocks);
        self.blocks = .empty;

        // Clean phis *after* the sweep: dropping a dead predecessor's operand
        // can leave a phi with a single real input, which simplifyPhis then
        // folds away. Resolve operands last so nothing points at a folded phi.
        try simplifyPhis(blocks);
        resolveAllOperands(blocks);
        const insn_count = try Function.numberInsns(blocks);
        if (pass_log) |log| try log.record("sweep unreachable, simplify phis", .{}, blocks);

        const reassigned = self.lifted_reassigned orelse try self.reassignedLocals();

        // Move the arena out. Replace with a fresh empty one so the
        // subsequent `deinit()` finds nothing to free.
        const arena_out = self.arena;
        self.arena = std.heap.ArenaAllocator.init(self.allocator);

        // toOwnedSlice on children leaves it an empty ArrayList, so deinit's
        // loop walks zero elements.
        owns_order = false;
        owns_log = false;
        const cfg_ptr = try Function.init(
            mem,
            self.name,
            arena_out,
            order,
            insn_count,
            try self.children.toOwnedSlice(self.allocator),
            self.locals,
            self.locals_in_env,
            self.arity,
            self.trusted,
            self.sealed,
            self.self_guard orelse .top,
            self.type_error_out,
            pass_log,
        );

        cfg_ptr.origins = self.origins;
        cfg_ptr.kw_names = self.kw_names;
        cfg_ptr.self_types = self.self_types;
        cfg_ptr.lock = self.lock;
        cfg_ptr.locals_escape = self.locals_escape;
        cfg_ptr.is_method = self.is_method;
        cfg_ptr.qualify_owner = self.qualify_owner;
        cfg_ptr.block_level = self.block_level;
        cfg_ptr.outer_vars = self.outer_vars.items;
        cfg_ptr.outer_writes = self.outer_writes.items;
        cfg_ptr.reassigned = reassigned;

        self.deinit();
        return cfg_ptr;
    }

    pub fn pushDefineMethod(self: *Scope, name: []const u8, func: *Function) !*Insn {
        try self.children.append(self.allocator, func);
        return try self.pushInsn(.{ .define_method = .{
            .name = name,
            .func = func,
        } });
    }

    pub fn pushDefinedNode(self: *Scope, on: *Insn, caller: *Insn, what: []const u8, kind: DefinedKind) !*Insn {
        return try self.pushInsn(.{ .defined = .{ .on = on, .caller = caller, .what = what, .kind = kind } });
    }

    pub fn pushDefinesMethod(self: *Scope, recv: *Insn, name: []const u8, cref: *Insn, func: *Function) !*Insn {
        try self.children.append(self.allocator, func);
        return try self.pushInsn(.{ .definesmethod = .{
            .recv = recv,
            .name = name,
            .cref = cref,
            .func = func,
        } });
    }

    pub fn pushDefineClass(self: *Scope, cbase: *Insn, name: []const u8, cref: *Insn, superclass: *Insn, func: *Function) !*Insn {
        try self.children.append(self.allocator, func);
        return try self.pushInsn(.{ .define_class = .{
            .cbase = cbase,
            .name = name,
            .cref = cref,
            .superclass = superclass,
            .func = func,
        } });
    }

    pub fn pushDefineSingletonClass(self: *Scope, recv: *Insn, cref: *Insn, func: *Function) !*Insn {
        try self.children.append(self.allocator, func);
        return try self.pushInsn(.{ .define_sclass = .{
            .recv = recv,
            .cref = cref,
            .func = func,
        } });
    }

    pub fn pushDefineModule(self: *Scope, cbase: *Insn, name: []const u8, cref: *Insn, func: *Function) !*Insn {
        try self.children.append(self.allocator, func);
        return try self.pushInsn(.{ .define_module = .{
            .cbase = cbase,
            .name = name,
            .cref = cref,
            .func = func,
        } });
    }

    pub fn pushCall(self: *Scope, recv: *Insn, name: []const u8, args: []const *Insn) !*Insn {
        return try self.pushCallWithBlock(recv, name, args, null, .{});
    }

    pub fn pushMakeBlock(self: *Scope, self_op: *Insn, cref: *Insn, ep: *Insn, func: *Function) !*Insn {
        try self.children.append(self.allocator, func);
        return try self.pushInsn(.{ .makeblock = .{
            .self = self_op,
            .cref = cref,
            .ep = ep,
            .func = func,
        } });
    }

    pub fn pushEscapeEnv(self: *Scope, cur: *Insn) !*Insn {
        return try self.pushInsn(.{ .escape_env = .{ .cur = cur } });
    }

    pub fn pushEscapeBlock(self: *Scope, block: *Insn) !*Insn {
        return try self.pushInsn(.{ .escape_block = .{ .block = block } });
    }

    pub fn pushCheckBlock(self: *Scope, block: *Insn) !*Insn {
        return try self.pushInsn(.{ .checkblock = .{ .block = block } });
    }

    pub fn pushBlockSelf(self: *Scope, block: *Insn) !*Insn {
        return try self.pushInsn(.{ .blockself = .{ .block = block } });
    }

    pub fn pushInstanceVariableRead(self: *Scope, recv: *Insn, name: []const u8) !*Insn {
        return try self.pushInsn(.{ .getiv = .{ .recv = recv, .name = name } });
    }

    pub fn pushInstanceVariableWrite(self: *Scope, recv: *Insn, name: []const u8, value: *Insn) !*Insn {
        return try self.pushInsn(.{ .setiv = .{ .recv = recv, .name = name, .value = value } });
    }

    pub fn pushSelfInstanceVariableRead(self: *Scope, name: []const u8) !*Insn {
        return try self.pushInsn(.{ .getselfiv = .{ .name = name } });
    }

    pub fn pushSelfInstanceVariableWrite(self: *Scope, name: []const u8, value: *Insn) !*Insn {
        return try self.pushInsn(.{ .setselfiv = .{ .name = name, .value = value } });
    }

    pub fn pushClassVariableRead(self: *Scope, recv: *Insn, name: []const u8) !*Insn {
        return try self.pushInsn(.{ .getclassiv = .{ .recv = recv, .name = name } });
    }

    pub fn pushClassVariableWrite(self: *Scope, recv: *Insn, name: []const u8, value: *Insn) !*Insn {
        return try self.pushInsn(.{ .setclassiv = .{ .recv = recv, .name = name, .value = value } });
    }

    pub fn pushIntern(self: *Scope, recv: *Insn) !*Insn {
        return try self.pushInsn(.{ .intern = .{ .recv = recv } });
    }

    pub fn pushInvokeBlock(self: *Scope, block: *Insn, self_op: *Insn, args: []const *Insn, pair: bool, splat: bool, kwsplat: bool) !*Insn {
        return try self.pushInsn(.{ .invokeblock = .{
            .block = block,
            .self = self_op,
            .params = try self.arena.allocator().dupe(*Insn, args),
            .pair = pair,
            .splat = splat,
            .kwsplat = kwsplat,
        } });
    }

    pub fn pushInvokeBuiltin(self: *Scope, index: u16, name: []const u8, args: []const *Insn) !*Insn {
        return try self.pushInsn(.{ .invokebuiltin = .{
            .index = index,
            .name = name,
            .params = try self.arena.allocator().dupe(*Insn, args),
        } });
    }

    pub fn pushSaturatingAdd(self: *Scope, src: *Insn, imm: i16) !*Insn {
        return try self.pushInsn(.{ .saturating_add = .{ .src = src, .imm = imm } });
    }

    pub fn pushCallWithBlock(self: *Scope, recv: *Insn, name: []const u8, args: []const *Insn, block: ?*Insn, flags: ir.CallFlags) !*Insn {
        return try self.pushInsn(.{ .call = .{
            .recv = recv,
            .name = name,
            .params = try self.arena.allocator().dupe(*Insn, args),
            .block = block,
            .flags = flags,
        } });
    }

    /// Who a call is made on.
    pub const Receiver = union(enum) { self, value: *Insn };

    pub fn pushSend(self: *Scope, recv: Receiver, name: []const u8, args: []const *Insn, block: ?*Insn, flags: ir.CallFlags) !*Insn {
        return switch (recv) {
            .self => try self.pushSelfCall(name, args, block, flags),
            .value => |v| try self.pushCallWithBlock(v, name, args, block, flags),
        };
    }

    pub fn pushSelfCall(self: *Scope, name: []const u8, args: []const *Insn, block: ?*Insn, flags: ir.CallFlags) !*Insn {
        return try self.pushInsn(.{ .callself = .{
            .name = name,
            .params = try self.arena.allocator().dupe(*Insn, args),
            .block = block,
            .flags = flags,
        } });
    }

    pub fn pushPhi(self: *Scope, params: std.ArrayList(*Insn)) !*Insn {
        // Phi keeps its ArrayList: Braun appends operands during sealing, and the
        // explicit-phi builders hand over a list they own.
        return try self.pushInsn(.{ .phi = .{ .params = params } });
    }

    pub fn pushGetParam(self: *Scope, index: usize) !*Insn {
        return try self.pushInsn(.{ .getparam = .{ .index = index } });
    }

    pub fn pushParamLayout(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .param_layout = .{} });
    }

    pub fn pushParamGiven(self: *Scope, raw: *Insn) !*Insn {
        return try self.pushInsn(.{ .param_given = .{ .raw = raw } });
    }

    pub fn pushGatherRest(self: *Scope, layout: *Insn, first: u16, slots: []const *Insn) !*Insn {
        return try self.pushInsn(.{ .gather_rest = .{
            .layout = layout,
            .first = first,
            .slots = try self.arena.allocator().dupe(*Insn, slots),
        } });
    }

    pub fn pushGetEp(self: *Scope, depth: u16) !*Insn {
        return try self.pushInsn(.{ .get_ep = .{ .depth = depth } });
    }

    pub fn pushGetLocal(self: *Scope, ep: *Insn, offset: u16) !*Insn {
        return try self.pushInsn(.{ .getlocal = .{ .ep = ep, .offset = offset } });
    }

    pub fn pushSetLocal(self: *Scope, ep: *Insn, offset: u16, value: *Insn) !void {
        _ = try self.pushInsn(.{ .setlocal = .{ .ep = ep, .offset = offset, .value = value } });
        if (offset < self.locals.len and !(ep.data == .get_ep and ep.data.get_ep.depth > 0)) {
            try self.markLocalDirty(self.currentBlock(), offset, false);
        }
    }

    pub fn envSize(self: *Scope) u16 {
        return if (self.locals_in_env) @intCast(self.locals.len) else 0;
    }

    /// Add an instruction to a finished block, ahead of its terminator.
    pub fn insertBeforeTerminator(self: *Scope, block: *BasicBlock, insn: ir.Instruction) !*Insn {
        const val = try self.makeInsn(insn);
        block.insns.insertBefore(&block.finishInsn().?.node, &val.node);
        return val;
    }

    // For hidden flip flop locals
    pub fn seedHiddenLocalFalse(self: *Scope, slot: u16) !void {
        const val = try self.makeInsn(.{ .loadfalse = .{} });
        const eb = self.entry_block;
        if (eb.isTerminated()) {
            eb.insns.insertBefore(&eb.finishInsn().?.node, &val.node);
        } else {
            eb.insns.append(&val.node);
        }
        try self.writeVariable(self.local_vars[slot], eb, val);
    }

    /// A new env-resident local no source names, returning its slot.
    pub fn reserveHiddenLocal(self: *Scope) !u16 {
        const slot: u16 = @intCast(self.locals.len);
        const name = try std.fmt.allocPrint(self.arena.allocator(), "%ff{d}", .{slot});
        try self.appendLocals(&.{.{ .name = name }});
        self.locals_in_env = true;
        return slot;
    }

    /// Give the scope `more` locals after the ones it has, each a fresh `Var`.
    pub fn appendLocals(self: *Scope, more: []const Local) !void {
        const arena = self.arena.allocator();
        const n = self.locals.len + more.len;
        const names = try arena.alloc([]const u8, n);
        const ids = try arena.alloc(prism_c.pm_constant_id_t, n);
        const vars = try arena.alloc(Var, n);
        @memcpy(names[0..self.locals.len], self.locals);
        @memcpy(ids[0..self.locals.len], self.local_ids);
        @memcpy(vars[0..self.locals.len], self.local_vars);
        for (more, self.locals.len..) |l, slot| {
            names[slot] = l.name;
            ids[slot] = l.id;
            vars[slot] = try self.freshVar();
            self.info(vars[slot]).slot = @intCast(slot);
        }
        self.locals = names;
        self.local_ids = ids;
        self.local_vars = vars;
    }

    pub fn freshVar(self: *Scope) !Var {
        try self.vars.append(self.allocator, .{});
        return @fromBackingInt(@intCast(self.vars.items.len - 1));
    }

    pub fn varCount(self: *Scope) usize {
        return self.vars.items.len;
    }

    fn info(self: *Scope, v: Var) *VarInfo {
        return &self.vars.items[@backingInt(v)];
    }

    /// The env slot of the local Prism calls `id`, or null if it is not this scope's.
    pub fn localSlot(self: *Scope, id: prism_c.pm_constant_id_t) ?u16 {
        assert(id != 0);
        return @intCast(std.mem.findScalar(prism_c.pm_constant_id_t, self.local_ids, id) orelse return null);
    }

    pub fn localSlotNamed(self: *Scope, name: []const u8) ?u16 {
        for (self.locals, 0..) |l, i| {
            if (std.mem.eql(u8, l, name)) return @intCast(i);
        }
        return null;
    }

    pub fn localVar(self: *Scope, id: prism_c.pm_constant_id_t) ?Var {
        return self.local_vars[self.localSlot(id) orelse return null];
    }

    /// The env slot `v` lives in, when it is a local.
    pub fn slotOf(self: *Scope, v: Var) ?u16 {
        return self.info(v).slot;
    }

    /// The scope `depth` levels out, or null if the chain is too short.
    pub fn ancestor(self: *Scope, depth: u16) ?*Scope {
        var s: *Scope = self;
        for (0..depth) |_| s = s.parent orelse return null;
        return s;
    }

    /// A nested scope reaching this local means it is captured, so its owner
    /// keeps it env-resident.
    pub fn markCaptured(self: *Scope, slot: u16) void {
        self.info(self.local_vars[slot]).captured = true;
        self.any_captured = true;
    }

    /// Records `name` as an outer variable of this scope and the next `levels - 1`
    /// out, each of which the access passes through.
    pub fn noteOuter(self: *Scope, name: []const u8, levels: u16, write: bool) !void {
        var s = self;
        for (0..levels) |_| {
            try addName(s, &s.outer_vars, name);
            if (write) try addName(s, &s.outer_writes, name);
            s = s.parent orelse return;
        }
    }

    fn addName(s: *Scope, list: *std.ArrayList([]const u8), name: []const u8) !void {
        for (list.items) |n| {
            if (std.mem.eql(u8, n, name)) return;
        }
        const arena = s.arena.allocator();
        try list.append(arena, try arena.dupe(u8, name));
    }

    pub fn noteWrite(self: *Scope, slot: u16) void {
        const i = self.info(self.local_vars[slot]);
        i.writes +|= 1;
    }

    fn reassignedLocals(self: *Scope) ![]const []const u8 {
        var out: std.ArrayList([]const u8) = .empty;
        for (self.local_vars, 0..) |v, slot| {
            if (self.info(v).writes >= 2) try out.append(self.arena.allocator(), self.locals[slot]);
        }
        return out.items;
    }

    pub fn markAllCaptured(self: *Scope) void {
        for (0..self.locals.len) |slot| self.markCaptured(@intCast(slot));
    }

    pub fn isCaptured(self: *Scope, v: Var) bool {
        return self.info(v).captured;
    }

    /// A block or lambda in the body reaches this local, found before the body
    /// was compiled.
    pub fn markEnvResident(self: *Scope, slot: u16) void {
        self.markCaptured(slot);
        self.info(self.local_vars[slot]).env_resident = true;
    }

    pub fn isEnvResident(self: *Scope, v: Var) bool {
        return self.info(v).env_resident;
    }

    pub fn hasDef(self: *Scope, v: Var) bool {
        return self.info(v).defined;
    }

    pub fn retireVar(self: *Scope, v: Var) void {
        self.info(v).retired = true;
    }

    pub fn isRetired(self: *Scope, v: Var) bool {
        return self.info(v).retired;
    }

    /// The parameter `name` names, as `rbs.Shape` lists them.
    pub fn paramVar(self: *Scope, name: []const u8) ?Var {
        const lists = .{
            .{ self.required_names, self.required_vars },
            .{ self.optional_names, self.optional_vars },
            .{ self.post_names, self.post_vars },
            .{ self.kw_names, self.kw_vars },
        };
        inline for (lists) |l| {
            for (l[0], l[1]) |n, v| if (std.mem.eql(u8, n, name)) return v;
        }
        return null;
    }

    pub fn pushJump(self: *Scope, target: *BasicBlock) !void {
        // A sealed block's predecessors are final; its phis and `dead` were decided on them.
        assert(!target.sealed);
        try self.pushVoidInsn(.{ .jump = .{ .target = target } });
        try target.addPredecessor(self.allocator, self.current_block);
        self.current_block.filled = true;
    }

    pub fn pushCond(self: *Scope, cond: *Insn, truthy: *BasicBlock, falsy: *BasicBlock) !void {
        assert(!truthy.sealed and !falsy.sealed);
        try self.pushVoidInsn(.{ .cond = .{ .condition = cond, .truthy = truthy, .falsy = falsy } });
        try truthy.addPredecessor(self.allocator, self.current_block);
        try falsy.addPredecessor(self.allocator, self.current_block);
        self.current_block.filled = true;
    }

    pub fn pushNewHash(self: *Scope, size: *Insn) !*Insn {
        return try self.pushInsn(.{ .new_hash = .{ .size = size } });
    }

    pub fn pushNewRange(self: *Scope, begin: *Insn, end: *Insn, exclude: bool) !*Insn {
        return try self.pushInsn(.{ .newrange = .{ .begin = begin, .end = end, .exclude = exclude } });
    }

    pub fn pushNewArray(self: *Scope, size: *Insn) !*Insn {
        return try self.pushInsn(.{ .new_array = .{ .size = size } });
    }

    pub fn pushAset(self: *Scope, obj: *Insn, key: *Insn, value: *Insn) !void {
        _ = try self.pushInsn(.{ .aset = .{ .recv = obj, .key = key, .value = value } });
    }

    pub fn pushAget(self: *Scope, obj: *Insn, key: *Insn) !*Insn {
        return try self.pushInsn(.{ .aget = .{ .recv = obj, .key = key } });
    }

    pub fn pushHset(self: *Scope, obj: *Insn, key: *Insn, value: *Insn) !void {
        _ = try self.pushInsn(.{ .hset = .{ .recv = obj, .key = key, .value = value } });
    }

    pub fn pushHget(self: *Scope, obj: *Insn, key: *Insn) !*Insn {
        return try self.pushInsn(.{ .hget = .{ .recv = obj, .key = key } });
    }

    pub fn pushCset(self: *Scope, obj: *Insn, key: *Insn, value: *Insn) !void {
        _ = try self.pushInsn(.{ .cset = .{ .recv = obj, .key = key, .value = value } });
    }

    pub fn pushCget(self: *Scope, obj: *Insn, key: *Insn) !*Insn {
        return try self.pushInsn(.{ .cget = .{ .recv = obj, .key = key } });
    }

    pub fn pushGetConstant(self: *Scope, cref: *Insn, name: []const u8) !*Insn {
        return try self.pushInsn(.{ .get_constant = .{ .owner = cref, .name = name } });
    }

    pub fn pushSetConstant(self: *Scope, owner: *Insn, name: []const u8, value: *Insn) !*Insn {
        return try self.pushInsn(.{ .set_constant = .{ .owner = owner, .name = name, .value = value } });
    }

    pub fn pushSetGlobalVariable(self: *Scope, name: []const u8, value: *Insn) !void {
        _ = try self.pushInsn(.{ .set_global = .{ .name = name, .value = value } });
    }

    pub fn pushGetGlobalVariable(self: *Scope, name: []const u8) !*Insn {
        return try self.pushInsn(.{ .get_global = .{ .name = name } });
    }

    pub fn pushGetCbase(self: *Scope, cref: *Insn) !*Insn {
        return try self.pushInsn(.{ .get_cbase = .{ .cref = cref } });
    }

    pub fn pushTest(self: *Scope, in: *Insn) !*Insn {
        return try self.pushInsn(.{ .tst = .{ .in = in } });
    }

    pub fn pushGuardType(self: *Scope, in: *Insn, types: TypeSet) !*Insn {
        return try self.pushInsn(.{ .guardtype = .{ .in = in, .types = types } });
    }

    pub fn pushBindType(self: *Scope, obj: *Insn, class: ?*Insn, atoms: TypeSet, index: u8, count: u8) !*Insn {
        return try self.pushInsn(.{ .bindtype = .{ .obj = obj, .class = class, .atoms = atoms, .index = index, .count = count } });
    }

    pub fn pushIsBuiltin(self: *Scope, recv: *Insn, name: []const u8, owner: ir.BuiltinOwner) !*Insn {
        return try self.pushInsn(.{ .isbuiltin = .{ .recv = recv, .name = name, .owner = owner } });
    }

    pub fn pushAllocate(self: *Scope, class: *Insn) !*Insn {
        return try self.pushInsn(.{ .allocate = .{ .class = class } });
    }

    pub fn pushDemote(self: *Scope, in: *Insn) !*Insn {
        return try self.pushInsn(.{ .demote = .{ .in = in } });
    }

    pub fn pushCheckDecl(self: *Scope, in: *Insn, types: TypeSet, class: ?*Insn, bound_type: ?*Insn) !*Insn {
        return try self.pushInsn(.{ .checkdecl = .{ .in = in, .types = types, .class = class, .bound_type = bound_type } });
    }

    pub fn pushGetBoundType(self: *Scope, recv: *Insn, index: u8) !*Insn {
        return try self.pushInsn(.{ .getboundtype = .{ .recv = recv, .index = index } });
    }

    pub fn pushGetSelfBoundType(self: *Scope, index: u8) !*Insn {
        return try self.pushInsn(.{ .getselfboundtype = .{ .index = index } });
    }

    pub fn pushCheckType(self: *Scope, in: *Insn, types: TypeSet) !*Insn {
        return try self.pushInsn(.{ .checktype = .{ .in = in, .types = types } });
    }

    pub fn pushCheckCmp(self: *Scope, in: *Insn, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .checkcmp = .{ .in = in, .lhs = lhs, .rhs = rhs } });
    }

    pub fn pushFixSign(self: *Scope, in: *Insn) !*Insn {
        return try self.pushInsn(.{ .fixsign = .{ .in = in } });
    }

    /// `pushIsType` for a caller that already has the whole set — a reader
    /// rebuilding an `istype` gets one, since that is what the instruction stores.
    pub fn pushIsTypeSet(self: *Scope, in: *Insn, types: TypeSet, class: ?*Insn) !*Insn {
        return try self.pushInsn(.{ .istype = .{ .in = in, .types = types, .class = class } });
    }

    pub fn pushNot(self: *Scope, in: *Insn) !*Insn {
        return try self.pushInsn(.{ .not = .{ .in = in } });
    }

    pub fn pushGte(self: *Scope, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .gte = .{ .lhs = lhs, .rhs = rhs } });
    }

    pub fn pushGt(self: *Scope, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .gt = .{ .lhs = lhs, .rhs = rhs } });
    }

    pub fn pushLte(self: *Scope, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .lte = .{ .lhs = lhs, .rhs = rhs } });
    }

    pub fn pushLt(self: *Scope, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .lt = .{ .lhs = lhs, .rhs = rhs } });
    }

    /// `add`, `sub`, `mul` or `div`.
    pub fn pushArith(self: *Scope, comptime op: ir.InstructionName, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(@unionInit(ir.Instruction, @tagName(op), .{ .lhs = lhs, .rhs = rhs }));
    }

    pub fn pushIsType(self: *Scope, in: *Insn, atom: Atom) !*Insn {
        return try self.pushInsn(.{ .istype = .{ .in = in, .types = .initOne(atom) } });
    }

    pub fn pushLeave(self: *Scope, in: *Insn) !*Insn {
        const insn = try self.pushInsn(.{ .leave = .{ .in = in } });
        self.current_block.filled = true;
        return insn;
    }

    pub fn pushThrow(self: *Scope, in: *Insn, kind: ir.ThrowKind) !*Insn {
        const insn = try self.pushInsn(.{ .throw = .{ .in = in, .kind = kind } });
        self.current_block.filled = true;
        return insn;
    }

    pub fn pushLoadi(self: *Scope, val: u64) !*Insn {
        return try self.pushInsn(.{ .loadi = .{ .val = val } });
    }

    pub fn pushLoadFloat(self: *Scope, val: f64) !*Insn {
        return try self.pushInsn(.{ .loadfloat = .{ .val = val } });
    }

    pub fn pushAnyToString(self: *Scope, recv: *Insn, str: *Insn) !*Insn {
        return try self.pushInsn(.{ .anytostring = .{ .recv = recv, .str = str } });
    }

    pub fn pushConcatString(self: *Scope, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .concatstring = .{ .lhs = lhs, .rhs = rhs } });
    }

    pub fn pushEql(self: *Scope, lhs: *Insn, rhs: *Insn) !*Insn {
        return try self.pushInsn(.{ .eql = .{ .lhs = lhs, .rhs = rhs } });
    }

    pub fn pushAlen(self: *Scope, ary: *Insn) !*Insn {
        return try self.pushInsn(.{ .alen = .{ .ary = ary } });
    }

    pub fn pushLoadBignum(self: *Scope, digits: []const u64, negative: bool) !*Insn {
        return try self.pushInsn(.{ .loadbig = .{
            .digits = try self.arena.allocator().dupe(u64, digits),
            .negative = negative,
        } });
    }

    pub fn pushLoadString(self: *Scope, val: []const u8, enc: encoding.Enc) !*Insn {
        return try self.pushInsn(.{ .loadstr = .{
            .val = try self.arena.allocator().dupe(u8, val),
            .enc = enc,
        } });
    }

    pub fn pushDup(self: *Scope, val: *Insn, layout: Layout) !*Insn {
        return try self.pushInsn(.{ .dup = .{ .in = val, .layout = layout } });
    }

    pub fn pushLoadEncoding(self: *Scope, enc: encoding.Index) !*Insn {
        return try self.pushInsn(.{ .loadencoding = .{ .enc = enc } });
    }

    pub fn pushLoadRegexp(self: *Scope, val: []const u8, enc: encoding.Enc, options: regexp.Options) !*Insn {
        return try self.pushInsn(.{ .loadregexp = .{
            .val = try self.arena.allocator().dupe(u8, val),
            .enc = enc,
            .options = options,
        } });
    }

    pub fn pushGetBackref(self: *Scope, which: regexp.Backref) !*Insn {
        return try self.pushInsn(.{ .getbackref = .{ .which = which } });
    }

    pub fn pushToRegexp(self: *Scope, val: *Insn, options: regexp.Options, enc: ?encoding.Enc) !*Insn {
        return try self.pushInsn(.{ .toregexp = .{ .val = val, .options = options, .enc = enc } });
    }

    pub fn pushLoadSymbol(self: *Scope, name: []const u8) !*Insn {
        return try self.pushInsn(.{ .loadsym = .{
            .name = try self.arena.allocator().dupe(u8, name),
        } });
    }

    pub fn pushLoadNil(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .loadnil = .{} });
    }

    pub fn pushLoadCref(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .loadcref = .{} });
    }

    pub fn pushLoadFrozenCore(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .loadfrozencore = .{} });
    }

    pub fn pushLoadRootCbase(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .loadrootcbase = .{} });
    }

    pub fn pushLoadBlock(self: *Scope) !*Insn {
        return try self.pushLoadBlockAs(self.is_block);
    }

    pub fn pushLoadBlockAs(self: *Scope, maybe_bmethod: bool) !*Insn {
        return try self.pushInsn(.{ .loadblock = .{ .maybe_bmethod = maybe_bmethod } });
    }

    pub fn pushLoadTrue(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .loadtrue = .{} });
    }

    pub fn pushLoadFalse(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .loadfalse = .{} });
    }

    pub fn pushGetException(self: *Scope) !*Insn {
        return try self.pushInsn(.{ .getexception = .{} });
    }

    pub fn pushSetException(self: *Scope, in: *Insn) !void {
        _ = try self.pushInsn(.{ .setexception = .{ .in = in } });
    }

    pub fn newBlock(self: *Scope) !*BasicBlock {
        defer self.block_name += 1;
        const bb = try BasicBlock.initBlock(self.allocator, self.block_name, false);
        bb.handler = self.handler;
        try self.blocks.append(self.allocator, bb);
        return bb;
    }

    pub fn setCurrentBlock(self: *Scope, block: *BasicBlock) void {
        self.current_block = block;
    }

    pub fn currentBlock(self: *Scope) *BasicBlock {
        return self.current_block;
    }

    /// Enter a loop context. Returns the frame's `break_var` so the caller can
    /// seed it into the natural cond-false predecessor.
    pub fn pushLoopFrame(self: *Scope, next_target: *BasicBlock, redo_target: *BasicBlock, break_target: *BasicBlock) !Var {
        const v = try self.freshVar();
        try self.loop_stack.append(self.allocator, .{
            .next_target = next_target,
            .redo_target = redo_target,
            .break_target = break_target,
            .break_var = v,
            .rescue_floor = self.rescue_saved.items.len,
        });
        return v;
    }

    pub fn popLoopFrame(self: *Scope) void {
        const frame = self.loop_stack.pop().?;
        self.retireVar(frame.break_var);
    }

    /// The innermost loop frame, or null outside any loop. Returns a pointer so
    /// callers can flip `value_break` on the live frame (returning a copy would
    /// silently drop the mutation).
    pub fn currentLoopFrame(self: *Scope) ?*LoopFrame {
        if (self.loop_stack.items.len == 0) return null;
        return &self.loop_stack.items[self.loop_stack.items.len - 1];
    }

    /// How many `ensure` regions enclose the node being compiled.
    pub fn ensureDepth(self: *Scope) usize {
        return self.ensure_stack.items.len;
    }

    /// The height of `loop_stack` when the innermost enclosing `ensure` opened, or
    /// 0 outside any. A loop that opened at or below this is outside that region.
    pub fn ensureLoopFloor(self: *Scope) usize {
        const items = self.ensure_stack.items;
        if (items.len == 0) return 0;
        return items[items.len - 1].loop_floor;
    }

    pub fn sealBlock(self: *Scope, block: *BasicBlock) !void {
        block.dead = !block.entry and !block.landing_pad and for (block.predecessors.items) |p| {
            if (!p.dead) break false;
        } else true;

        // Out of the map before filling them in: an operand read can open phis on
        // other blocks, and growing the map would move this list from under us. A
        // phi opened on this block meanwhile comes round on the next pass.
        while (self.incomplete_phis.fetchRemove(block)) |kv| {
            var pending = kv.value;
            defer pending.deinit(self.allocator);
            const inner = &pending;
            if (block.predecessors.items.len == 0) {
                std.debug.assert(block.dead);
                for (inner.items) |entry| {
                    // Unreachable block: replace the operandless phi with nil,
                    // matching readVariableRecursive's sealed 0-pred path.
                    const nil_insn = try self.makeInsn(.{ .loadnil = .{} });
                    block.insns.prepend(&nil_insn.node);
                    entry.phi.alias = nil_insn;
                    block.insns.remove(&entry.phi.node);
                    const i = @backingInt(entry.v);
                    if (i < block.defs.items.len and block.defs.items[i] == entry.phi) {
                        block.defs.items[i] = nil_insn;
                    }
                }
            } else {
                for (inner.items) |entry| {
                    _ = try self.addPhiOperands(entry.v, block, entry.phi);
                }
            }
        }

        block.sealed = true;
    }

    fn newPhiAtStart(self: *Scope, block: *BasicBlock) !*Insn {
        const node = try self.makeInsn(.{ .phi = .{ .params = .empty } });
        block.insns.prepend(&node.node);
        return node;
    }

    pub fn init(alloc: std.mem.Allocator, id: u32, name: []const u8, parent: ?*Scope, locals: []const Local) !*Scope {
        const scope = try alloc.create(Scope);

        const entry_block = try BasicBlock.initBlock(alloc, 0, true);

        scope.* = Scope{
            .id = id,
            .name = name,
            .parent = parent,
            .blocks = .empty,
            .allocator = alloc,
            .entry_block = entry_block,
            .current_block = entry_block,
            .arena = std.heap.ArenaAllocator.init(alloc),
        };

        // Invariant: `self.blocks` owns every block including the entry.
        // `Scope.deinit` frees each block from this list.
        try scope.blocks.append(alloc, entry_block);

        scope.block_name += 1;

        errdefer scope.deinit();
        try scope.vars.appendNTimes(alloc, .{}, Var.fixed);
        try scope.appendLocals(locals);

        return scope;
    }

    pub fn deinit(self: *Scope) void {
        self.vars.deinit(self.allocator);

        // On the success path sealBlock has drained these, and `cfg()` asserts
        // as much. On an error path they may still hold entries, so drain the
        // owned inner maps rather than assuming they are empty.
        var ip_it = self.incomplete_phis.iterator();
        while (ip_it.next()) |entry| entry.value_ptr.deinit(self.allocator);
        self.incomplete_phis.deinit(self.allocator);

        self.loop_stack.deinit(self.allocator);
        self.ensure_stack.deinit(self.allocator);
        self.rescue_saved.deinit(self.allocator);
        self.retry_stack.deinit(self.allocator);

        // Blocks and children are typically owned by a CFG at this point
        // (both moved out via toOwnedSlice in `cfg()`), leaving empty
        // ArrayLists here. If cfg() never ran (a pre-CFG unit test, or a compile
        // error) the scope still owns them: any child Functions already built
        // into `children` are standalone trees, so free them too.
        for (self.children.items) |child| child.deinit();
        for (self.blocks.items) |block| {
            block.deinit(self.allocator);
        }
        self.blocks.deinit(self.allocator);
        self.children.deinit(self.allocator);
        self.arena.deinit();
        self.allocator.destroy(self);
    }
};

test "instructions are numbered at push time" {
    const alloc = std.testing.allocator;

    const scope = try Scope.init(alloc, 0, "test", null, &.{});
    defer scope.deinit();

    const a = try scope.pushLoadi(123);
    const b = try scope.pushLoadi(456);
    const c = try scope.pushLoadi(789);

    // Each push should assign the next sequential id.
    try std.testing.expectEqual(0, a.id);
    try std.testing.expectEqual(1, b.id);
    try std.testing.expectEqual(2, c.id);
}

test "sealing a block survives the phis its own operands open on other blocks" {
    const Process = @import("../process.zig").Process;
    const RString = @import("../string.zig").RString;
    const mem = std.testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\[].each do |k0|
        \\  if k0
        \\    w0 = 0
        \\    until w0
        \\      begin
        \\        if c
        \\          begin
        \\            -> { }
        \\          end while w1
        \\        end
        \\      rescue ZeroDivisionError
        \\      end
        \\    end
        \\  end
        \\end
        \\:compiled.inspect
    );
    try std.testing.expectEqualStrings(":compiled", v.cast(RString).slice());
}
