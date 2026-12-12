// Forward env reads back up scopes.
//
// For example:
//
// ```
// x = 1; yo { x } if flag; x
// ```
//
// `x` may or may not be in the env and we need to know
const std = @import("std");
const ir = @import("ir.zig");
const Insn = ir.InstructionListNode;
const BasicBlock = @import("basic_block.zig").BasicBlock;
const Scope = @import("scope.zig").Scope;
const Function = @import("function.zig").Function;
const verify = @import("verify.zig");
const BitSet = std.DynamicBitSetUnmanaged;
const Numbered = @import("basic_block.zig").Numbered;

pub fn run(scope: *Scope, order: Numbered) error{OutOfMemory}!void {
    if (!scope.any_captured or scope.locals.len == 0) return;
    while (try syncOnce(scope, order)) {}
}

/// Per block: the slots it leaves synced in the env, the ones it leaves stale
/// (written in SSA without a later store), and the ones it reads before storing.
const Facts = struct {
    stores: BitSet,
    kills: BitSet,
    reads: BitSet,
};

fn syncOnce(scope: *Scope, order: Numbered) error{OutOfMemory}!bool {
    const mem = scope.allocator;
    const n = scope.locals.len;

    const rpo = order.blocks;

    var own: verify.OwnEnv = .{ .mem = mem };
    defer own.memo.deinit(mem);

    var arena = std.heap.ArenaAllocator.init(mem);
    defer arena.deinit();
    const a = arena.allocator();

    const facts = try a.alloc(Facts, rpo.len);
    var needs = try BitSet.initEmpty(a, n);
    for (rpo, facts) |bb, *f| {
        f.* = .{
            .stores = try BitSet.initEmpty(a, n),
            .kills = try BitSet.initEmpty(a, n),
            .reads = try BitSet.initEmpty(a, n),
        };
        var it = bb.instructionIter(.{});
        while (it.next()) |insn| {
            if (insn.alias != null) continue;
            switch (insn.data) {
                .setlocal => |x| if (x.offset < n and try own.is(x.ep)) f.stores.set(x.offset),
                .getlocal => |x| if (x.offset < n and try own.is(x.ep) and !f.stores.isSet(x.offset)) f.reads.set(x.offset),
                .makeblock => |m| if (verify.isEscaped(m.ep) and try own.is(m.ep)) {
                    try closureReads(a, m.func, &needs, f);
                },
                else => {},
            }
            if (verify.blockOperand(insn)) |blk| {
                const made = blk.resolve();
                if (made.data == .makeblock and !verify.isEscaped(made.data.makeblock.ep) and try own.is(made.data.makeblock.ep)) {
                    try closureReads(a, made.data.makeblock.func, &needs, f);
                }
            }
        }
        // An SSA-only write after the block's last store leaves the env slot stale at exit.
        var dirty = bb.dirty_locals.iterator(.{});
        while (dirty.next()) |k| {
            if (k < n) {
                f.kills.set(k);
                f.stores.unset(k);
            }
        }
    }

    // Forward: stored on every path (`must`), on some path (`may`). A landing pad
    // meets the entry state of what it protects, since a raise can precede its stores.
    const must_in = try a.alloc(BitSet, rpo.len);
    const must_out = try a.alloc(BitSet, rpo.len);
    const may_in = try a.alloc(BitSet, rpo.len);
    const may_out = try a.alloc(BitSet, rpo.len);
    for (0..rpo.len) |i| {
        must_in[i] = try BitSet.initFull(a, n);
        must_out[i] = try BitSet.initFull(a, n);
        may_in[i] = try BitSet.initEmpty(a, n);
        may_out[i] = try BitSet.initEmpty(a, n);
    }
    must_in[0].unsetAll();
    var tmp = try BitSet.initEmpty(a, n);
    var tmp2 = try BitSet.initEmpty(a, n);
    var changed = true;
    while (changed) {
        changed = false;
        for (rpo, 0..) |bb, i| {
            if (i != 0) {
                tmp.setAll();
                tmp2.unsetAll();
                for (rpo, 0..) |from, j| {
                    for (from.allSuccessors()) |edge| {
                        if (edge.block != bb) continue;
                        const pad = edge.kind == .exception_handler;
                        tmp.setIntersection(if (pad) must_in[j] else must_out[j]);
                        tmp2.setUnion(if (pad) may_in[j] else may_out[j]);
                    }
                }
                changed = assign(&must_in[i], tmp) or changed;
                changed = assign(&may_in[i], tmp2) or changed;
            }
            tmp.unsetAll();
            tmp.setUnion(facts[i].kills);
            tmp.toggleAll();
            tmp.setIntersection(must_in[i]);
            tmp.setUnion(facts[i].stores);
            changed = assign(&must_out[i], tmp) or changed;
            tmp.unsetAll();
            tmp.setUnion(facts[i].kills);
            tmp.toggleAll();
            tmp.setIntersection(may_in[i]);
            tmp.setUnion(facts[i].stores);
            changed = assign(&may_out[i], tmp) or changed;
        }
    }

    // Backward: read before being stored again. A protected block needs whatever its
    // landing pad does from its start, since a raise can come before its stores.
    const needed_in = try a.alloc(BitSet, rpo.len);
    for (needed_in) |*s| s.* = try BitSet.initEmpty(a, n);
    changed = true;
    while (changed) {
        changed = false;
        var i = rpo.len;
        while (i > 0) {
            i -= 1;
            const bb = rpo[i];
            tmp.unsetAll();
            for (bb.successors()) |maybe| {
                const succ = maybe orelse continue;
                tmp.setUnion(needed_in[order.indexOf(succ).?]);
            }
            tmp2.unsetAll();
            tmp2.setUnion(facts[i].stores);
            tmp2.setUnion(facts[i].kills);
            tmp2.toggleAll();
            tmp.setIntersection(tmp2);
            tmp.setUnion(facts[i].reads);
            if (bb.handler) |pad| if (order.indexOf(pad)) |p| tmp.setUnion(needed_in[p]);
            changed = assign(&needed_in[i], tmp) or changed;
        }
    }

    // A predecessor gets a store where its successor needs the slot, not every path
    // in stored it, and no path into the predecessor did.
    const Fix = struct { block: *BasicBlock, slot: usize };
    var fixes: std.ArrayList(Fix) = .empty;
    for (rpo, 0..) |bb, i| {
        tmp.unsetAll();
        tmp.setUnion(needed_in[i]);
        tmp2.unsetAll();
        tmp2.setUnion(must_in[i]);
        tmp2.toggleAll();
        tmp.setIntersection(tmp2);
        var slots = tmp.iterator(.{});
        while (slots.next()) |k| {
            for (bb.predecessors.items) |pred| {
                const p = order.indexOf(pred) orelse continue;
                if (may_out[p].isSet(k)) continue;
                for (fixes.items) |fx| {
                    if (fx.block == pred and fx.slot == k) break;
                } else try fixes.append(a, .{ .block = pred, .slot = k });
            }
        }
    }
    if (fixes.items.len == 0) return false;

    for (fixes.items) |fx| {
        const v = scope.local_vars[fx.slot];
        const value = if (scope.hasDef(v))
            try scope.readVariable(v, fx.block)
        else
            try scope.insertBeforeTerminator(fx.block, .{ .loadnil = .{} });
        const ep = if (scope.hasDef(.ep))
            try scope.readVariable(.ep, fx.block)
        else
            try scope.insertBeforeTerminator(fx.block, .{ .get_ep = .{ .depth = 0 } });
        _ = try scope.insertBeforeTerminator(fx.block, .{ .setlocal = .{ .ep = ep, .offset = @intCast(fx.slot), .value = value } });
        if (fx.slot < fx.block.dirty_locals.bit_length) fx.block.dirty_locals.unset(fx.slot);
    }
    scope.locals_in_env = true;
    return true;
}

/// Add what a closure reads of this frame to `f.reads`, where it is not stored yet.
fn closureReads(a: std.mem.Allocator, func: *Function, needs: *BitSet, f: *Facts) error{OutOfMemory}!void {
    needs.unsetAll();
    verify.outerReads(a, func, 1, needs) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.UninitializedEnvSlot => unreachable,
    };
    var it = needs.iterator(.{});
    while (it.next()) |k| if (!f.stores.isSet(k)) f.reads.set(k);
}

fn assign(dst: *BitSet, src: BitSet) bool {
    if (dst.eql(src)) return false;
    dst.unsetAll();
    dst.setUnion(src);
    return true;
}

const testing = std.testing;
const Process = @import("../process.zig").Process;
const RString = @import("../string.zig").RString;

test "a local captured on one branch is stored on the others before the frame reads it from its env" {
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def yo = yield
        \\def b(flag)
        \\  x = "x"
        \\  yo { x } if flag
        \\  x.length
        \\end
        \\def m2(flag)
        \\  example = "ex2"
        \\  l = -> { example } if flag
        \\  example.length
        \\end
        \\# The store on the path without the lambda must not clobber what it writes later.
        \\def w(flag)
        \\  x = 1
        \\  l = -> { x = 5 } if flag
        \\  l.call if l
        \\  x
        \\end
        \\def bw(flag)
        \\  x = 1
        \\  yo { x = 7 } if flag
        \\  x
        \\end
        \\def other(flag)
        \\  x = 3
        \\  if flag
        \\    yo { x }
        \\  else
        \\    x + 1
        \\  end
        \\end
        \\[b(true), b(false), m2(true), m2(false), w(true), w(false), bw(true), bw(false), other(true), other(false)].inspect
    );
    try testing.expectEqualStrings("[1, 1, 3, 3, 5, 1, 7, 1, 3, 4]", v.cast(RString).slice());
}

test "a loop header compiled before its local was captured sees the frame's own writes to it" {
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def yo = yield
        \\def lp
        \\  i = 0
        \\  r = []
        \\  while i < 3
        \\    r << yo { i }
        \\    i += 1
        \\  end
        \\  [r, i]
        \\end
        \\def blk_loop
        \\  i = 0
        \\  while i < 3
        \\    yo { i += 1 }
        \\  end
        \\  i
        \\end
        \\[lp, blk_loop].inspect
    );
    try testing.expectEqualStrings("[[[0, 1, 2], 3], 3]", v.cast(RString).slice());
}

test "a lambda's write reaches the loop header through the back edge's env reload" {
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    // Each loop's condition was compiled before `i` was captured, so it reads the
    // header phi; only the reload before the back edge brings the lambda's write in.
    const v = try vm.evalString(mem,
        \\def lam_loop
        \\  i = 0
        \\  while i < 3
        \\    l = -> { i += 1 }
        \\    l.call
        \\  end
        \\  i
        \\end
        \\def do_while
        \\  i = 0
        \\  begin
        \\    -> { i += 1 }.call
        \\  end while i < 3
        \\  i
        \\end
        \\def with_next
        \\  i = 0
        \\  n = 0
        \\  while i < 5
        \\    n += 1
        \\    l = -> { i += 1 }
        \\    l.call
        \\    next if i.odd?
        \\    l.call
        \\  end
        \\  [i, n]
        \\end
        \\def nested
        \\  out = []
        \\  i = 0
        \\  while i < 2
        \\    j = 0
        \\    while j < 2
        \\      -> { j += 1 }.call
        \\      out << [i, j]
        \\    end
        \\    -> { i += 1 }.call
        \\  end
        \\  out
        \\end
        \\[lam_loop, do_while, with_next, nested].inspect
    );
    try testing.expectEqualStrings("[3, 3, [5, 3], [[0, 1], [0, 2], [1, 1], [1, 2]]]", v.cast(RString).slice());
}

test "an SSA write after an earlier non-capturing block spill is synced before a later env read" {
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def assign_from_block flag
        \\  x = [1].map { |e| e }
        \\  1.times { x } if flag
        \\  x
        \\end
        \\def overwrite_after_block flag
        \\  x = 1
        \\  1.times {}
        \\  x = 2
        \\  1.times { x } if flag
        \\  x
        \\end
        \\def nested_branches a, b
        \\  x = 1
        \\  1.times {}
        \\  x = 2
        \\  if a
        \\    1.times {}
        \\    x = 3
        \\  end
        \\  1.times { x } if b
        \\  x
        \\end
        \\def opt_param a = [7].map { |e| e }, flag = false
        \\  1.times { a } if flag
        \\  a
        \\end
        \\[
        \\  assign_from_block(true), assign_from_block(false),
        \\  overwrite_after_block(true), overwrite_after_block(false),
        \\  nested_branches(true, true), nested_branches(true, false),
        \\  nested_branches(false, true), nested_branches(false, false),
        \\  opt_param, opt_param([9], false),
        \\].inspect
    );
    try testing.expectEqualStrings("[[1], [1], 2, 2, 3, 3, 2, 2, [7], [9]]", v.cast(RString).slice());
}

test "a block made after a lambda call keeps the lambda's write to a captured local" {
    const mem = testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);

    const v = try vm.evalString(mem,
        \\def called_at_once
        \\  v = 1
        \\  -> { v = 7 }.call
        \\  [].each { }
        \\  v
        \\end
        \\def called_after_a_write
        \\  v = 1
        \\  l = -> { v = 7 }
        \\  v = 2
        \\  l.call
        \\  [].each { }
        \\  v
        \\end
        \\w = 1
        \\-> { w = 7 }.call
        \\[].each { }
        \\def stored_on_the_other_branch flag
        \\  v = 1
        \\  if flag
        \\    -> { }
        \\  else
        \\    -> { v = 7 }.call
        \\  end
        \\  v
        \\end
        \\def a_parameter v
        \\  -> { v = 7 }.call
        \\  [].each { }
        \\  v
        \\end
        \\def lambda_in_a_branch flag
        \\  v = 1
        \\  if flag
        \\    -> { v = 7 }.call
        \\  end
        \\  [].each { }
        \\  v
        \\end
        \\[
        \\  called_at_once, called_after_a_write, w,
        \\  stored_on_the_other_branch(false), stored_on_the_other_branch(true),
        \\  lambda_in_a_branch(true), lambda_in_a_branch(false), a_parameter(1),
        \\].inspect
    );
    try testing.expectEqualStrings("[7, 7, 7, 7, 1, 7, 1, 7]", v.cast(RString).slice());
}
