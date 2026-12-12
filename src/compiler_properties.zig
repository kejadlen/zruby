//! Property-based tests of the compiler and interpreter: generated Integer
//! programs, with locals, branches, loops, blocks, multiple assignment and
//! helper methods, run by ZRuby and by a reference evaluator here. The two
//! must agree on every local's final value.
//!
//! The same program runs at the top level, in a method, in a method whose
//! locals are its (optionally typed) parameters, in a block and in a lambda,
//! so locals live in registers, in spilled slots and in captured envs.
//!
//! Set `ZRUBY_PROPERTY_TRACE` to print each program before it runs, to find
//! the input behind a crash, which libhegel cannot shrink.

const std = @import("std");
const hegel = @import("hegel.zig");
const Process = @import("process.zig").Process;
const RString = @import("string.zig").RString;

/// The evaluator's Integer. A program whose values leave it is rejected
/// before ZRuby runs it, so Fixnum overflow into Bignum is covered while
/// runaway growth is not.
const Int = i128;

/// More than the interpreter's 16 allocatable registers.
const max_locals = 24;

const Unary = enum { neg, inv, abs, succ, pred, to_i, to_f, floor, ceil, round };

/// A Ruby number: an Integer, as far as `Int` reaches, or a Float.
const Num = union(enum) {
    int: Int,
    float: f64,

    fn toFloat(n: Num) f64 {
        return switch (n) {
            .int => |i| @floatFromInt(i),
            .float => |x| x,
        };
    }
};
const BinOp = enum { add, sub, mul, div, mod, band, bor, bxor, shl, shr, cmp };
const CmpOp = enum { lt, le, gt, ge, eq, ne };
const Pred = enum { zero, even, odd, positive, negative };

const Expr = union(enum) {
    lit: Num,
    /// `v<n>`
    local: u8,
    /// `k<n>`, the parameter of the block `n` deep.
    param: u8,
    /// `a` or `b`, inside a helper.
    arg: u1,
    unary: struct { op: Unary, e: *const Expr },
    bin: struct { op: BinOp, l: *const Expr, r: *const Expr },
    pow: struct { e: *const Expr, k: u8 },
    cond: struct { c: *const Cond, t: *const Expr, e: *const Expr },
    minmax: struct { max: bool, l: *const Expr, r: *const Expr },
    /// `r` is null where the helper's default fills `b`; `splat` passes
    /// `*[l, r]`; a yielder's call carries the block it yields to.
    call: struct { h: u8, l: *const Expr, r: ?*const Expr, splat: bool = false, block: ?Block = null },
    /// `(GC.start; e)`: a collection, which moves every object, while the
    /// operands before `e` are held.
    gc: *const Expr,
    assign: struct { v: u8, e: *const Expr },
    /// `->(k<depth>) { body }.call(arg)`
    lambda: struct { depth: u8, arg: *const Expr, body: *const Expr },
    /// `a<a>[k]`, `k` in -3..2: every array keeps at least three elements.
    aref: struct { a: u8, k: i8 },
    asize: u8,
    /// `(a<a>[k] = e)`
    aset: struct { a: u8, k: i8, e: *const Expr },
    /// `b<b>.x`
    bget: u8,
    /// `(b<b>.x = e)`
    bset: struct { b: u8, e: *const Expr },
};

const Cond = union(enum) {
    lit: bool,
    cmp: struct { op: CmpOp, l: *const Expr, r: *const Expr },
    pred: struct { p: Pred, e: *const Expr },
    not: *const Cond,
    logic: struct { @"and": bool, l: *const Cond, r: *const Cond },
};

const When = struct { lits: []const Int, body: []const Stmt };

const IfForm = enum { @"if", unless, modifier };

/// How a loop of `n` iterations is spelled. `do_while` runs at least once.
const LoopForm = enum { @"while", until, loop, do_while };

const Stmt = union(enum) {
    assign: struct { v: u8, e: *const Expr },
    op_assign: struct { v: u8, op: BinOp, e: *const Expr },
    multi: struct { vs: []const u8, es: []const *const Expr },
    @"if": struct { c: *const Cond, t: []const Stmt, e: []const Stmt, form: IfForm },
    case: struct { e: *const Expr, whens: []const When, els: []const Stmt },
    /// `w<depth> = 0; while w<depth> < n; w<depth> += 1; ...; end`, or as
    /// `form` spells it.
    @"while": struct { depth: u8, n: u8, form: LoopForm, body: []const Stmt },
    /// `[items].each do |k<depth>| ... end`
    each: struct { depth: u8, items: []const *const Expr, body: []const Stmt },
    /// Rescues ZeroDivisionError. Has a `rescue`, an `ensure`, or both.
    begin: struct { body: []const Stmt, rescue: ?[]const Stmt, ensure: ?[]const Stmt },
    @"break": *const Cond,
    next: *const Cond,
    /// Only where `return` ends the program: in a method or a lambda.
    @"return": *const Cond,
    /// `a<a> << e`
    apush: struct { a: u8, e: *const Expr },
    aassign: struct { dst: u8, src: ArraySrc },
    bassign: struct { dst: u8, src: BoxSrc },
    /// `a<a>.map! { |k<depth>| body }`
    amap: struct { a: u8, depth: u8, body: *const Expr },
};

/// `a1 = a0`, `a1 = a0.dup` or `a1 = [e, e, e]`.
const ArraySrc = union(enum) { alias: u8, dup: u8, new: [3]*const Expr };

/// `b1 = b0` or `b1 = Box.new(e)`.
const BoxSrc = union(enum) { alias: u8, new: *const Expr };

const Context = enum { top, method, params, typed, block, lambda };

/// `{ |k<depth>, k<depth + 1>| body }`
const Block = struct { depth: u8, body: *const Expr };

/// How a helper takes `b`, or that it yields `a` and `b` to its block.
const HelperKind = enum { plain, optional, keyword, splat, yielder };

const Helper = struct {
    kind: HelperKind,
    /// What it answers, over `a` and `b`. A yielder answers its block's value.
    body: *const Expr,
    /// `b`'s default, over `a`, for an optional or keyword `b`.
    default: *const Expr,
};

const Program = struct {
    helpers: []const Helper,
    init: []const Num,
    body: []const Stmt,
    context: Context,
    /// The arrays `a0`... start as, and the `x` the boxes `b0`... start with.
    arrays: []const [3]Num,
    boxes: []const Num,
};

const op_assign_ops = [_]BinOp{ .add, .sub, .mul, .div, .mod, .band, .bor, .bxor, .shl, .shr };

/// Float values where formatting, rounding and Integer conversion change
/// behavior.
const float_edges = [_]f64{
    0.0,                     -0.0,                   0.1,                 0.5,
    -0.5,                    2.5,                    0.49999999999999994, 1e15,
    1e16,                    0x1p53,                 0x1p53 + 2.0,        0x1p62,
    0x1p63,                  0x1p64,                 1e300,               5e-324,
    2.2250738585072014e-308, 1.7976931348623157e308, 4503599627370497.0,  1e-5,
    std.math.inf(f64),       -std.math.inf(f64),     std.math.nan(f64),
};
/// Fixnum and machine-word edges, where fast paths hand off to Bignum.
const edges = [_]Int{
    0,       1,          -1,             2,
    1 << 30, 1 << 31,    1 << 32,        (1 << 61) - 1,
    1 << 61, -(1 << 61), -(1 << 61) - 1, (1 << 62) - 1,
    1 << 62, -(1 << 62), -(1 << 62) - 1, (1 << 63) - 1,
    1 << 63, -(1 << 63), -(1 << 63) - 1, (1 << 64) - 1,
    1 << 64, -(1 << 64),
};

const Gen = struct {
    tc: *hegel.TestCase,
    a: std.mem.Allocator,
    nlocals: u8 = 0,
    nhelpers: u8 = 0,
    in_helper: bool = false,
    /// In a default for `b`, where only `a` is bound.
    only_a: bool = false,
    helper_kinds: []const HelperKind = &.{},
    /// Block parameters in scope: `k0` to `k<blocks - 1>`.
    blocks: u8 = 0,
    whiles: u8 = 0,
    /// Loops of either kind around this point, for `break` and `next`.
    loops: u8 = 0,
    stmts_left: u16 = 40,
    can_return: bool = false,
    /// Float literals and `to_f`. Off in the typed context, where a Float in
    /// an Integer slot is a fatal error rather than an exception.
    floats: bool = true,
    narrays: u8 = 0,
    nboxes: u8 = 0,

    fn new(g: *Gen, v: anytype) !*const @TypeOf(v) {
        const p = try g.a.create(@TypeOf(v));
        p.* = v;
        return p;
    }

    fn pick(g: *Gen, comptime E: type) !E {
        return @fromBackingInt(@intCast(try g.tc.int(u8, 0, @typeInfo(E).@"enum".field_names.len - 1)));
    }

    fn literal(g: *Gen) !Num {
        if (g.floats and try g.tc.int(u8, 0, 5) == 0) return .{ .float = try g.floatLiteral() };
        return .{ .int = switch (try g.tc.int(u8, 0, 2)) {
            0 => try g.tc.int(i64, -10, 10),
            1 => edges[try g.tc.int(usize, 0, edges.len - 1)],
            else => try g.tc.int(Int, -(1 << 70), 1 << 70),
        } };
    }

    fn floatLiteral(g: *Gen) !f64 {
        return switch (try g.tc.int(u8, 0, 2)) {
            0 => @as(f64, @floatFromInt(try g.tc.int(i64, -20, 20))) / 4.0,
            1 => float_edges[try g.tc.int(usize, 0, float_edges.len - 1)],
            else => @bitCast(try g.tc.int(u64, 0, std.math.maxInt(u64))),
        };
    }

    fn leaf(g: *Gen) !*const Expr {
        switch (try g.tc.int(u8, 0, 3)) {
            1 => if (!g.in_helper and g.nlocals > 0)
                return g.new(Expr{ .local = try g.tc.int(u8, 0, g.nlocals - 1) }),
            2 => if (g.blocks > 0)
                return g.new(Expr{ .param = try g.tc.int(u8, 0, g.blocks - 1) }),
            3 => if (g.in_helper)
                return g.new(Expr{ .arg = if (g.only_a) 0 else try g.tc.int(u1, 0, 1) }),
            else => {},
        }
        return g.new(Expr{ .lit = try g.literal() });
    }

    fn expr(g: *Gen, depth: u8) anyerror!*const Expr {
        if (depth == 0 or try g.tc.int(u8, 0, 2) == 0) return g.leaf();
        const d = depth - 1;
        switch (try g.tc.int(u8, 0, 11)) {
            0 => return g.new(Expr{ .unary = .{ .op = try g.unaryOp(), .e = try g.expr(d) } }),
            7 => return g.new(Expr{ .gc = try g.expr(d) }),
            8 => if (!g.in_helper) switch (try g.tc.int(u8, 0, 2)) {
                0 => if (g.narrays > 0) return g.new(Expr{ .aref = .{ .a = try g.array(), .k = try g.index() } }),
                1 => if (g.narrays > 0) return g.new(Expr{ .asize = try g.array() }),
                else => if (g.nboxes > 0) return g.new(Expr{ .bget = try g.box() }),
            },
            9 => if (!g.in_helper) switch (try g.tc.int(u8, 0, 1)) {
                0 => if (g.narrays > 0) return g.new(Expr{ .aset = .{ .a = try g.array(), .k = try g.index(), .e = try g.expr(d) } }),
                else => if (g.nboxes > 0) return g.new(Expr{ .bset = .{ .b = try g.box(), .e = try g.expr(d) } }),
            },
            1 => {
                const k = g.blocks;
                const arg = try g.expr(d);
                g.blocks += 1;
                defer g.blocks -= 1;
                return g.new(Expr{ .lambda = .{ .depth = k, .arg = arg, .body = try g.expr(d) } });
            },
            2 => return g.new(Expr{ .pow = .{ .e = try g.expr(d), .k = try g.tc.int(u8, 0, 4) } }),
            3 => return g.new(Expr{ .cond = .{ .c = try g.cond(d), .t = try g.expr(d), .e = try g.expr(d) } }),
            4 => return g.new(Expr{ .minmax = .{ .max = try g.tc.boolean(), .l = try g.expr(d), .r = try g.expr(d) } }),
            5 => if (g.nhelpers > 0) {
                const h = try g.tc.int(u8, 0, g.nhelpers - 1);
                const kind = g.helper_kinds[h];
                const l = try g.expr(d);
                const r: ?*const Expr = switch (kind) {
                    .optional, .keyword => if (try g.tc.boolean()) null else try g.expr(d),
                    else => try g.expr(d),
                };
                const splat = kind == .splat and try g.tc.boolean();
                var blk: ?Block = null;
                if (kind == .yielder) {
                    const k = g.blocks;
                    g.blocks += 2;
                    defer g.blocks -= 2;
                    blk = .{ .depth = k, .body = try g.expr(d) };
                }
                return g.new(Expr{ .call = .{ .h = h, .l = l, .r = r, .splat = splat, .block = blk } });
            },
            6 => if (!g.in_helper) return g.new(Expr{ .assign = .{
                .v = try g.tc.int(u8, 0, g.nlocals - 1),
                .e = try g.expr(d),
            } }),
            else => {},
        }
        return g.new(Expr{ .bin = .{ .op = try g.pick(BinOp), .l = try g.expr(d), .r = try g.expr(d) } });
    }

    fn cond(g: *Gen, depth: u8) anyerror!*const Cond {
        const d = depth -| 1;
        switch (try g.tc.int(u8, 0, if (depth == 0) 2 else 4)) {
            0 => return g.new(Cond{ .lit = try g.tc.boolean() }),
            2 => return g.new(Cond{ .pred = .{ .p = try g.pick(Pred), .e = try g.expr(d) } }),
            3 => return g.new(Cond{ .not = try g.cond(d) }),
            4 => return g.new(Cond{ .logic = .{ .@"and" = try g.tc.boolean(), .l = try g.cond(d), .r = try g.cond(d) } }),
            else => {},
        }
        return g.new(Cond{ .cmp = .{ .op = try g.pick(CmpOp), .l = try g.expr(d), .r = try g.expr(d) } });
    }

    fn local(g: *Gen) !u8 {
        return g.tc.int(u8, 0, g.nlocals - 1);
    }

    fn block(g: *Gen, max: u8) anyerror![]const Stmt {
        var list: std.ArrayList(Stmt) = .empty;
        const n = try g.tc.int(u8, 0, max);
        for (0..n) |_| {
            if (g.stmts_left == 0) break;
            g.stmts_left -= 1;
            try list.append(g.a, try g.stmt());
        }
        return list.items;
    }

    fn stmt(g: *Gen) anyerror!Stmt {
        const nest = g.blocks + g.whiles < 3;
        switch (try g.tc.int(u8, 0, 11)) {
            2 => return .{ .op_assign = .{
                .v = try g.local(),
                .op = op_assign_ops[try g.tc.int(usize, 0, op_assign_ops.len - 1)],
                .e = try g.expr(2),
            } },
            3 => {
                const n = try g.tc.int(u8, 2, 3);
                const vs = try g.a.alloc(u8, n);
                const es = try g.a.alloc(*const Expr, n);
                for (vs) |*v| v.* = try g.local();
                for (es) |*e| e.* = try g.expr(2);
                return .{ .multi = .{ .vs = vs, .es = es } };
            },
            4 => {
                const c = try g.cond(2);
                const t = try g.block(3);
                const e: []const Stmt = if (try g.tc.boolean()) try g.block(3) else &.{};
                var form = try g.pick(IfForm);
                if (form == .modifier and !(e.len == 0 and t.len == 1 and (t[0] == .assign or t[0] == .op_assign)))
                    form = .@"if";
                return .{ .@"if" = .{ .c = c, .t = t, .e = e, .form = form } };
            },
            5 => {
                const e = try g.expr(2);
                const whens = try g.a.alloc(When, try g.tc.int(u8, 1, 3));
                for (whens) |*w| {
                    const lits = try g.a.alloc(Int, try g.tc.int(u8, 1, 2));
                    for (lits) |*l| l.* = try g.tc.int(i8, -3, 3);
                    w.* = .{ .lits = lits, .body = try g.block(2) };
                }
                return .{ .case = .{ .e = e, .whens = whens, .els = try g.block(2) } };
            },
            6 => if (nest) {
                const depth = g.whiles;
                const n = try g.tc.int(u8, 0, 4);
                const form = try g.pick(LoopForm);
                g.whiles += 1;
                g.loops += 1;
                defer g.whiles -= 1;
                defer g.loops -= 1;
                return .{ .@"while" = .{ .depth = depth, .n = n, .form = form, .body = try g.block(4) } };
            },
            7 => if (nest) {
                const depth = g.blocks;
                const items = try g.a.alloc(*const Expr, try g.tc.int(u8, 0, 3));
                for (items) |*e| e.* = try g.expr(2);
                g.blocks += 1;
                g.loops += 1;
                defer g.blocks -= 1;
                defer g.loops -= 1;
                return .{ .each = .{ .depth = depth, .items = items, .body = try g.block(4) } };
            },
            8 => if (g.loops > 0) {
                const c = try g.cond(1);
                return if (try g.tc.boolean()) .{ .@"break" = c } else .{ .next = c };
            },
            9 => if (nest) {
                const body = try g.block(3);
                const rescue: ?[]const Stmt = if (try g.tc.boolean()) try g.block(2) else null;
                const ensure: ?[]const Stmt = if (rescue == null or try g.tc.boolean()) try g.block(2) else null;
                return .{ .begin = .{ .body = body, .rescue = rescue, .ensure = ensure } };
            },
            10 => if (g.can_return) return .{ .@"return" = try g.cond(1) },
            11 => switch (try g.tc.int(u8, 0, 3)) {
                0 => if (g.narrays > 0) return .{ .apush = .{ .a = try g.array(), .e = try g.expr(2) } },
                1 => if (g.narrays > 0) {
                    const dst = try g.array();
                    const src: ArraySrc = switch (try g.tc.int(u8, 0, 2)) {
                        0 => .{ .alias = try g.array() },
                        1 => .{ .dup = try g.array() },
                        else => .{ .new = .{ try g.expr(1), try g.expr(1), try g.expr(1) } },
                    };
                    return .{ .aassign = .{ .dst = dst, .src = src } };
                },
                2 => if (g.nboxes > 0) {
                    const dst = try g.box();
                    const src: BoxSrc = if (try g.tc.boolean()) .{ .alias = try g.box() } else .{ .new = try g.expr(1) };
                    return .{ .bassign = .{ .dst = dst, .src = src } };
                },
                else => if (g.narrays > 0) {
                    const a = try g.array();
                    const k = g.blocks;
                    g.blocks += 1;
                    defer g.blocks -= 1;
                    return .{ .amap = .{ .a = a, .depth = k, .body = try g.expr(2) } };
                },
            },
            else => {},
        }
        return .{ .assign = .{ .v = try g.local(), .e = try g.expr(3) } };
    }

    fn program(g: *Gen) !Program {
        // First, so the typed context can turn Floats off before any are drawn.
        const context = try g.pick(Context);
        g.floats = context != .typed;
        const n = try g.tc.int(u8, 0, 3);
        const helpers = try g.a.alloc(Helper, n);
        const kinds = try g.a.alloc(HelperKind, n);
        g.helper_kinds = kinds;
        g.in_helper = true;
        for (helpers, kinds, 0..) |*h, *kind, i| {
            g.nhelpers = @intCast(i);
            kind.* = try g.pick(HelperKind);
            g.only_a = true;
            const default = try g.expr(2);
            g.only_a = false;
            h.* = .{ .kind = kind.*, .body = try g.expr(3), .default = default };
        }
        g.in_helper = false;
        g.nhelpers = @intCast(helpers.len);
        const init = try g.a.alloc(Num, try g.tc.int(u8, 1, max_locals));
        for (init) |*v| v.* = try g.literal();
        g.nlocals = @intCast(init.len);
        const arrays = try g.a.alloc([3]Num, try g.tc.int(u8, 0, 3));
        for (arrays) |*arr| for (arr) |*v| {
            v.* = try g.literal();
        };
        g.narrays = @intCast(arrays.len);
        const boxes = try g.a.alloc(Num, try g.tc.int(u8, 0, 2));
        for (boxes) |*v| v.* = try g.literal();
        g.nboxes = @intCast(boxes.len);
        g.can_return = switch (context) {
            .top, .block => false,
            .method, .params, .typed, .lambda => true,
        };
        return .{
            .helpers = helpers,
            .init = init,
            .body = try g.block(8),
            .context = context,
            .arrays = arrays,
            .boxes = boxes,
        };
    }

    fn unaryOp(g: *Gen) !Unary {
        const op = try g.pick(Unary);
        return if (op == .to_f and !g.floats) .neg else op;
    }

    fn array(g: *Gen) !u8 {
        return g.tc.int(u8, 0, g.narrays - 1);
    }

    fn box(g: *Gen) !u8 {
        return g.tc.int(u8, 0, g.nboxes - 1);
    }

    fn index(g: *Gen) !i8 {
        return g.tc.int(i8, -3, 2);
    }
};

const Printer = struct {
    out: std.ArrayList(u8) = .empty,
    a: std.mem.Allocator,
    /// What `return` says: in a method, the program's answer.
    ret: []const u8 = "return",
    helpers: []const Helper = &.{},
    /// The typed context: its arrays are `Array[Integer]` and its boxes `TBox`,
    /// whose `x` is an Integer.
    typed: bool = false,
    box_class: []const u8 = "Box",

    fn p(pr: *Printer, comptime fmt: []const u8, args: anytype) !void {
        try pr.out.print(pr.a, fmt, args);
    }

    fn indent(pr: *Printer, n: usize) !void {
        try pr.out.appendNTimes(pr.a, ' ', n * 2);
    }

    fn binText(op: BinOp) []const u8 {
        return switch (op) {
            .add => "+",
            .sub => "-",
            .mul => "*",
            .div => "/",
            .mod => "%",
            .band => "&",
            .bor => "|",
            .bxor => "^",
            .shl => "<<",
            .shr => ">>",
            .cmp => "<=>",
        };
    }

    fn lit(pr: *Printer, v: Int) !void {
        if (v < 0) try pr.p("({d})", .{v}) else try pr.p("{d}", .{v});
    }

    /// A Float as Ruby source that reads back as the same double.
    fn num(pr: *Printer, v: Num) !void {
        const f = switch (v) {
            .int => |i| return pr.lit(i),
            .float => |f| f,
        };
        if (std.math.isNan(f)) return pr.p("Float::NAN", .{});
        if (std.math.isInf(f)) return pr.p("{s}", .{if (f < 0) "(-Float::INFINITY)" else "Float::INFINITY"});
        const neg = std.math.signbit(f);
        if (neg) try pr.p("(", .{});
        try inspectFloat(pr.a, &pr.out, f);
        if (neg) try pr.p(")", .{});
    }

    fn expr(pr: *Printer, e: *const Expr) anyerror!void {
        switch (e.*) {
            .lit => |v| try pr.num(v),
            .local => |v| try pr.p("v{d}", .{v}),
            .param => |k| try pr.p("k{d}", .{k}),
            .arg => |x| try pr.p("{s}", .{if (x == 0) "a" else "b"}),
            .unary => |u| {
                try pr.p("(", .{});
                switch (u.op) {
                    .neg => try pr.p("-", .{}),
                    .inv => try pr.p("~", .{}),
                    else => {},
                }
                try pr.expr(u.e);
                switch (u.op) {
                    .neg, .inv => {},
                    else => try pr.p(".{t}", .{u.op}),
                }
                try pr.p(")", .{});
            },
            .bin => |b| {
                try pr.p("(", .{});
                try pr.expr(b.l);
                try pr.p(" {s} ", .{binText(b.op)});
                try pr.expr(b.r);
                try pr.p(")", .{});
            },
            .pow => |x| {
                try pr.p("(", .{});
                try pr.expr(x.e);
                try pr.p(" ** {d})", .{x.k});
            },
            .cond => |c| {
                try pr.p("(", .{});
                try pr.cond(c.c);
                try pr.p(" ? ", .{});
                try pr.expr(c.t);
                try pr.p(" : ", .{});
                try pr.expr(c.e);
                try pr.p(")", .{});
            },
            .minmax => |m| {
                try pr.p("[", .{});
                try pr.expr(m.l);
                try pr.p(", ", .{});
                try pr.expr(m.r);
                try pr.p("].{s}", .{if (m.max) "max" else "min"});
            },
            .call => |c| {
                try pr.p("h{d}(", .{c.h});
                if (c.splat) try pr.p("*[", .{});
                try pr.expr(c.l);
                if (c.r) |r| {
                    try pr.p(", {s}", .{if (pr.helpers[c.h].kind == .keyword) "b: " else ""});
                    try pr.expr(r);
                }
                if (c.splat) try pr.p("]", .{});
                try pr.p(")", .{});
                if (c.block) |b| {
                    try pr.p(" {{ |k{d}, k{d}| ", .{ b.depth, b.depth + 1 });
                    try pr.expr(b.body);
                    try pr.p(" }}", .{});
                }
            },
            .gc => |inner| {
                try pr.p("(GC.start; ", .{});
                try pr.expr(inner);
                try pr.p(")", .{});
            },
            .assign => |x| {
                try pr.p("(v{d} = ", .{x.v});
                try pr.expr(x.e);
                try pr.p(")", .{});
            },
            .lambda => |x| {
                try pr.p("->(k{d}) {{ ", .{x.depth});
                try pr.expr(x.body);
                try pr.p(" }}.call(", .{});
                try pr.expr(x.arg);
                try pr.p(")", .{});
            },
            .aref => |x| try pr.p("a{d}[{d}]", .{ x.a, x.k }),
            .asize => |a| try pr.p("a{d}.size", .{a}),
            .aset => |x| {
                try pr.p("(a{d}[{d}] = ", .{ x.a, x.k });
                try pr.expr(x.e);
                try pr.p(")", .{});
            },
            .bget => |b| try pr.p("b{d}.x", .{b}),
            .bset => |x| {
                try pr.p("(b{d}.x = ", .{x.b});
                try pr.expr(x.e);
                try pr.p(")", .{});
            },
        }
    }

    fn cond(pr: *Printer, c: *const Cond) anyerror!void {
        switch (c.*) {
            .lit => |b| try pr.p("{s}", .{if (b) "true" else "false"}),
            .cmp => |x| {
                try pr.p("(", .{});
                try pr.expr(x.l);
                try pr.p(" {s} ", .{switch (x.op) {
                    .lt => "<",
                    .le => "<=",
                    .gt => ">",
                    .ge => ">=",
                    .eq => "==",
                    .ne => "!=",
                }});
                try pr.expr(x.r);
                try pr.p(")", .{});
            },
            .pred => |x| {
                try pr.p("(", .{});
                try pr.expr(x.e);
                try pr.p(".{t}?)", .{x.p});
            },
            .not => |x| {
                try pr.p("(!", .{});
                try pr.cond(x);
                try pr.p(")", .{});
            },
            .logic => |x| {
                try pr.p("(", .{});
                try pr.cond(x.l);
                try pr.p(" {s} ", .{if (x.@"and") "&&" else "||"});
                try pr.cond(x.r);
                try pr.p(")", .{});
            },
        }
    }

    fn stmts(pr: *Printer, list: []const Stmt, ind: usize) anyerror!void {
        for (list) |s| {
            try pr.indent(ind);
            try pr.stmt(s, ind);
            try pr.p("\n", .{});
        }
    }

    fn stmt(pr: *Printer, s: Stmt, ind: usize) anyerror!void {
        switch (s) {
            .assign => |x| {
                try pr.p("v{d} = ", .{x.v});
                try pr.expr(x.e);
            },
            .op_assign => |x| {
                try pr.p("v{d} {s}= ", .{ x.v, binText(x.op) });
                try pr.expr(x.e);
            },
            .multi => |x| {
                for (x.vs, 0..) |v, i| try pr.p("{s}v{d}", .{ if (i > 0) ", " else "", v });
                try pr.p(" = ", .{});
                for (x.es, 0..) |e, i| {
                    if (i > 0) try pr.p(", ", .{});
                    try pr.expr(e);
                }
            },
            .@"if" => |x| {
                if (x.form == .modifier) {
                    try pr.stmt(x.t[0], ind);
                    try pr.p(" if ", .{});
                    try pr.cond(x.c);
                    return;
                }
                try pr.p("{s} ", .{if (x.form == .unless) "unless" else "if"});
                try pr.cond(x.c);
                try pr.p("\n", .{});
                // `unless` runs its first branch when the condition is false.
                const first, const second = if (x.form == .unless) .{ x.e, x.t } else .{ x.t, x.e };
                try pr.stmts(first, ind + 1);
                if (second.len > 0) {
                    try pr.indent(ind);
                    try pr.p("else\n", .{});
                    try pr.stmts(second, ind + 1);
                }
                try pr.indent(ind);
                try pr.p("end", .{});
            },
            .case => |x| {
                try pr.p("case ", .{});
                try pr.expr(x.e);
                try pr.p("\n", .{});
                for (x.whens) |w| {
                    try pr.indent(ind);
                    try pr.p("when ", .{});
                    for (w.lits, 0..) |l, i| {
                        if (i > 0) try pr.p(", ", .{});
                        try pr.lit(l);
                    }
                    try pr.p("\n", .{});
                    try pr.stmts(w.body, ind + 1);
                }
                if (x.els.len > 0) {
                    try pr.indent(ind);
                    try pr.p("else\n", .{});
                    try pr.stmts(x.els, ind + 1);
                }
                try pr.indent(ind);
                try pr.p("end", .{});
            },
            .@"while" => |x| {
                const w = x.depth;
                try pr.p("w{d} = 0\n", .{w});
                try pr.indent(ind);
                switch (x.form) {
                    .@"while" => try pr.p("while w{d} < {d}\n", .{ w, x.n }),
                    .until => try pr.p("until w{d} >= {d}\n", .{ w, x.n }),
                    .loop => try pr.p("loop do\n", .{}),
                    .do_while => try pr.p("begin\n", .{}),
                }
                try pr.indent(ind + 1);
                try pr.p("w{d} += 1\n", .{w});
                if (x.form == .loop) {
                    try pr.indent(ind + 1);
                    try pr.p("break if w{d} > {d}\n", .{ w, x.n });
                }
                try pr.stmts(x.body, ind + 1);
                try pr.indent(ind);
                if (x.form == .do_while) try pr.p("end while w{d} < {d}", .{ w, x.n }) else try pr.p("end", .{});
            },
            .begin => |x| {
                try pr.p("begin\n", .{});
                try pr.stmts(x.body, ind + 1);
                if (x.rescue) |r| {
                    try pr.indent(ind);
                    try pr.p("rescue ZeroDivisionError\n", .{});
                    try pr.stmts(r, ind + 1);
                }
                if (x.ensure) |e| {
                    try pr.indent(ind);
                    try pr.p("ensure\n", .{});
                    try pr.stmts(e, ind + 1);
                }
                try pr.indent(ind);
                try pr.p("end", .{});
            },
            .@"return" => |c| {
                try pr.p("{s} if ", .{pr.ret});
                try pr.cond(c);
            },
            .apush => |x| {
                try pr.p("a{d} << ", .{x.a});
                try pr.expr(x.e);
            },
            .aassign => |x| switch (x.src) {
                .alias => |src| try pr.p("a{d} = a{d}", .{ x.dst, src }),
                .dup => |src| try pr.p("a{d} = a{d}.dup", .{ x.dst, src }),
                .new => |es| {
                    try pr.p("a{d} = [", .{x.dst});
                    for (es, 0..) |e, i| {
                        if (i > 0) try pr.p(", ", .{});
                        try pr.expr(e);
                    }
                    try pr.p("]", .{});
                },
            },
            .bassign => |x| switch (x.src) {
                .alias => |src| try pr.p("b{d} = b{d}", .{ x.dst, src }),
                .new => |e| {
                    try pr.p("b{d} = {s}.new(", .{ x.dst, pr.box_class });
                    try pr.expr(e);
                    try pr.p(")", .{});
                },
            },
            .amap => |x| {
                try pr.p("a{d}.map! {{ |k{d}| ", .{ x.a, x.depth });
                try pr.expr(x.body);
                try pr.p(" }}", .{});
            },
            .each => |x| {
                try pr.p("[", .{});
                for (x.items, 0..) |e, i| {
                    if (i > 0) try pr.p(", ", .{});
                    try pr.expr(e);
                }
                try pr.p("].each do |k{d}|\n", .{x.depth});
                try pr.stmts(x.body, ind + 1);
                try pr.indent(ind);
                try pr.p("end", .{});
            },
            .@"break" => |c| {
                try pr.p("break if ", .{});
                try pr.cond(c);
            },
            .next => |c| {
                try pr.p("next if ", .{});
                try pr.cond(c);
            },
        }
    }

    fn locals(pr: *Printer, n: usize) !void {
        for (0..n) |i| try pr.p("{s}v{d}", .{ if (i > 0) ", " else "", i });
    }

    /// What the program answers with: its locals, arrays and boxes' `x`.
    fn answer(pr: *Printer, prog: Program) !void {
        try pr.locals(prog.init.len);
        for (0..prog.arrays.len) |j| try pr.p(", a{d}", .{j});
        for (0..prog.boxes.len) |j| try pr.p(", b{d}.x", .{j});
    }

    fn heapInits(pr: *Printer, prog: Program, ind: usize) !void {
        for (prog.arrays, 0..) |arr, j| {
            try pr.indent(ind);
            try pr.p("a{d} = [", .{j});
            for (arr, 0..) |v, i| {
                if (i > 0) try pr.p(", ", .{});
                try pr.num(v);
            }
            // A typed array checks every store.
            try pr.p("]{s}\n", .{if (pr.typed) " #: Array[Integer]" else ""});
        }
        for (prog.boxes, 0..) |v, j| {
            try pr.indent(ind);
            try pr.p("b{d} = {s}.new(", .{ j, pr.box_class });
            try pr.num(v);
            try pr.p(")\n", .{});
        }
    }

    fn inits(pr: *Printer, init: []const Num, ind: usize) !void {
        for (init, 0..) |v, i| {
            try pr.indent(ind);
            try pr.p("v{d} = ", .{i});
            try pr.num(v);
            try pr.p("\n", .{});
        }
    }

    fn program(pr: *Printer, prog: Program) !void {
        pr.helpers = prog.helpers;
        try pr.p(
            \\class Box
            \\  attr_accessor :x
            \\  def initialize(x) = @x = x
            \\end
            \\class TBox
            \\  #: Integer
            \\  attr_accessor :x
            \\  def initialize(x) = @x = x
            \\end
            \\
        , .{});
        pr.typed = prog.context == .typed;
        if (pr.typed) pr.box_class = "TBox";
        for (prog.helpers, 0..) |h, i| {
            switch (h.kind) {
                .plain, .yielder => try pr.p("def h{d}(a, b)\n", .{i}),
                .optional, .keyword => {
                    try pr.p("def h{d}(a, b{s}", .{ i, if (h.kind == .optional) " = " else ": " });
                    try pr.expr(h.default);
                    try pr.p(")\n", .{});
                },
                .splat => try pr.p("def h{d}(*r)\n  a, b = r\n", .{i}),
            }
            if (h.kind == .yielder) {
                try pr.p("  yield(a, b)\n", .{});
            } else {
                try pr.p("  ", .{});
                try pr.expr(h.body);
                try pr.p("\n", .{});
            }
            try pr.p("end\n", .{});
        }
        const n = prog.init.len;
        if (prog.context != .lambda) {
            const body = pr.out;
            pr.out = .empty;
            try pr.p("return [", .{});
            try pr.answer(prog);
            try pr.p("]", .{});
            pr.ret = pr.out.items;
            pr.out = body;
        }
        switch (prog.context) {
            .top, .block, .lambda => {
                try pr.p("begin\n", .{});
                try pr.inits(prog.init, 1);
                try pr.heapInits(prog, 1);
                switch (prog.context) {
                    .top => try pr.stmts(prog.body, 1),
                    .block => {
                        try pr.p("  1.times do\n", .{});
                        try pr.stmts(prog.body, 2);
                        try pr.p("  end\n", .{});
                    },
                    else => {
                        try pr.p("  -> do\n", .{});
                        try pr.stmts(prog.body, 2);
                        try pr.p("  end.call\n", .{});
                    },
                }
                try pr.p("  [", .{});
                try pr.answer(prog);
                try pr.p("].inspect\n", .{});
            },
            .method, .params, .typed => {
                if (prog.context == .typed) {
                    try pr.p("#: (", .{});
                    for (0..n) |i| try pr.p("{s}Integer", .{if (i > 0) ", " else ""});
                    try pr.p(") -> Array[{s}]\n", .{if (prog.arrays.len + prog.boxes.len > 0) "untyped" else "Integer"});
                }
                try pr.p("def run_case", .{});
                if (prog.context == .method) {
                    try pr.p("\n", .{});
                    try pr.inits(prog.init, 1);
                } else {
                    try pr.p("(", .{});
                    try pr.locals(n);
                    try pr.p(")\n", .{});
                }
                try pr.heapInits(prog, 1);
                try pr.stmts(prog.body, 1);
                try pr.p("  [", .{});
                try pr.answer(prog);
                try pr.p("]\nend\nbegin\n  run_case", .{});
                if (prog.context != .method) {
                    try pr.p("(", .{});
                    for (prog.init, 0..) |v, i| {
                        if (i > 0) try pr.p(", ", .{});
                        try pr.num(v);
                    }
                    try pr.p(")", .{});
                }
                try pr.p(".inspect\n", .{});
            },
        }
        try pr.p(
            \\rescue ZeroDivisionError, NoMethodError, TypeError, FloatDomainError => e
            \\  e.class.name
            \\rescue Exception => e
            \\  "raised #{{e.class}}: #{{e.message}}"
            \\end
            \\
        , .{});
    }
};

/// The reference: what Ruby makes of a program, as long as every value fits
/// in an `Int`.
const Eval = struct {
    prog: *const Program,
    locals: []Num,
    params: [16]Num = undefined,
    /// The locals a method's last `return` answered with, which an `ensure`
    /// running after it cannot change.
    returned: [max_locals]Num = undefined,
    args: [2]Num = undefined,
    mem: std.mem.Allocator,
    /// Every array made, by identity; `alocals[j]` is the one `a<j>` holds.
    heap: std.ArrayList(std.ArrayList(Num)) = .empty,
    alocals: [4]usize = undefined,
    /// Every box made; `blocals[j]` is the one `b<j>` holds.
    box_heap: std.ArrayList(Num) = .empty,
    blocals: [4]usize = undefined,
    /// A `return` builds its Array then: of the same arrays, which can still
    /// change, and of the boxes' `x` as they were.
    returned_arrays: [4]usize = undefined,
    returned_boxes: [4]Num = undefined,

    /// Ruby exceptions by class, and `Overflow`, which is the evaluator giving
    /// up: a value past `Int`, or a case it does not model (NaN under `<=>`).
    const Error = error{ ZeroDivision, NoMethod, Type, FloatDomain, Overflow, OutOfMemory };
    const Flow = enum { normal, brk, nxt, ret };

    fn arrayOf(ev: *Eval, j: u8) *std.ArrayList(Num) {
        return &ev.heap.items[ev.alocals[j]];
    }

    fn newArray(ev: *Eval, items: []const Num) Error!usize {
        var arr: std.ArrayList(Num) = .empty;
        try arr.appendSlice(ev.mem, items);
        try ev.heap.append(ev.mem, arr);
        return ev.heap.items.len - 1;
    }

    fn newBox(ev: *Eval, x: Num) Error!usize {
        try ev.box_heap.append(ev.mem, x);
        return ev.box_heap.items.len - 1;
    }

    /// Ruby's index `k` into an array of `len`, which is at least three long.
    fn slot(len: usize, k: i8) usize {
        return if (k < 0) len - @as(usize, @intCast(-k)) else @intCast(k);
    }

    fn shift(l: Int, r: Int) Error!Int {
        if (r >= 0) {
            if (l == 0) return 0;
            if (r >= 127) return error.Overflow;
            const s: u7 = @intCast(r);
            const res = l << s;
            if (res >> s != l) return error.Overflow;
            return res;
        }
        if (r <= -127) return if (l < 0) -1 else 0;
        return l >> @intCast(-r);
    }

    /// Ruby's `%`: the remainder takes the divisor's sign.
    fn floorMod(l: Int, r: Int) Int {
        const rem = @rem(l, r);
        return if (rem != 0 and (rem < 0) != (r < 0)) rem + r else rem;
    }

    /// CRuby's flodivmod, for the modulus alone.
    fn floMod(x: f64, y: f64) Error!f64 {
        if (std.math.isNan(y)) return y;
        if (y == 0.0) return error.ZeroDivision;
        var mod = if (x == 0.0 or (std.math.isInf(y) and !std.math.isInf(x))) x else @rem(x, y);
        if (y * mod < 0) mod += y;
        return mod;
    }

    /// A Float to an Integer the way `round` (or `to_i`, `floor`, `ceil`)
    /// rounds it.
    fn floatToInt(f: f64, comptime how: enum { trunc, floor, ceil, round }) Error!Int {
        if (std.math.isNan(f) or std.math.isInf(f)) return error.FloatDomain;
        const t = switch (how) {
            .trunc => @trunc(f),
            .floor => @floor(f),
            .ceil => @ceil(f),
            .round => @round(f),
        };
        if (@abs(t) >= 0x1p126) return error.Overflow;
        return @intFromFloat(t);
    }

    /// An Integer and a Float compare exactly, as Ruby does, not after the
    /// Integer is rounded to a Float. Null when the Float is NaN.
    fn orderIntFloat(i: Int, f: f64) ?std.math.Order {
        if (std.math.isNan(f)) return null;
        if (std.math.isInf(f)) return if (f > 0) .lt else .gt;
        const fl = @floor(f);
        if (fl >= 0x1p127) return .lt;
        if (fl < -0x1p127) return .gt;
        const fi: Int = @intFromFloat(fl);
        if (i != fi) return std.math.order(i, fi);
        return if (f > fl) .lt else .eq;
    }

    fn order(l: Num, r: Num) ?std.math.Order {
        return switch (l) {
            .int => |x| switch (r) {
                .int => |y| std.math.order(x, y),
                .float => |y| orderIntFloat(x, y),
            },
            .float => |x| switch (r) {
                .int => |y| if (orderIntFloat(y, x)) |o| o.invert() else null,
                .float => |y| if (std.math.isNan(x) or std.math.isNan(y)) null else std.math.order(x, y),
            },
        };
    }

    fn binInt(op: BinOp, l: Int, r: Int) Error!Int {
        const m = std.math;
        return switch (op) {
            .add => m.add(Int, l, r) catch error.Overflow,
            .sub => m.sub(Int, l, r) catch error.Overflow,
            .mul => m.mul(Int, l, r) catch error.Overflow,
            .div => if (r == 0) error.ZeroDivision else if (l == m.minInt(Int) and r == -1) error.Overflow else @divFloor(l, r),
            .mod => if (r == 0) error.ZeroDivision else if (r == -1) 0 else floorMod(l, r),
            .band => l & r,
            .bor => l | r,
            .bxor => l ^ r,
            .shl => shift(l, r),
            .shr => if (r == m.minInt(Int)) shift(l, m.maxInt(Int)) else shift(l, -r),
            .cmp => switch (m.order(l, r)) {
                .lt => -1,
                .eq => 0,
                .gt => 1,
            },
        };
    }

    fn bin(op: BinOp, l: Num, r: Num) Error!Num {
        if (l == .int and r == .int) return .{ .int = try binInt(op, l.int, r.int) };
        switch (op) {
            // A Float has no bitwise operators, and an Integer's refuse one.
            .band, .bor, .bxor => return if (l == .float) error.NoMethod else error.Type,
            // An Integer shifts by a Float's truncation.
            .shl, .shr => {
                if (l == .float) return error.NoMethod;
                const f = r.float;
                if (std.math.isNan(f) or std.math.isInf(f)) return error.FloatDomain;
                const k: Int = @intFromFloat(@max(-200.0, @min(200.0, @trunc(f))));
                return .{ .int = try (if (op == .shl) shift(l.int, k) else shift(l.int, -k)) };
            },
            .cmp => return switch (order(l, r) orelse return error.Overflow) {
                .lt => .{ .int = -1 },
                .eq => .{ .int = 0 },
                .gt => .{ .int = 1 },
            },
            else => {},
        }
        const x = l.toFloat();
        const y = r.toFloat();
        return .{ .float = switch (op) {
            .add => x + y,
            .sub => x - y,
            .mul => x * y,
            .div => x / y,
            .mod => try floMod(x, y),
            else => unreachable,
        } };
    }

    fn unary(op: Unary, v: Num) Error!Num {
        const m = std.math;
        return switch (v) {
            .int => |i| switch (op) {
                .neg => .{ .int = m.negate(i) catch return error.Overflow },
                .inv => .{ .int = ~i },
                .abs => .{ .int = if (i < 0) m.negate(i) catch return error.Overflow else i },
                .succ => .{ .int = m.add(Int, i, 1) catch return error.Overflow },
                .pred => .{ .int = m.sub(Int, i, 1) catch return error.Overflow },
                .to_f => .{ .float = @floatFromInt(i) },
                .to_i, .floor, .ceil, .round => v,
            },
            .float => |f| switch (op) {
                .neg => .{ .float = -f },
                .abs => .{ .float = @abs(f) },
                .inv, .succ, .pred => error.NoMethod,
                .to_f => v,
                .to_i => .{ .int = try floatToInt(f, .trunc) },
                .floor => .{ .int = try floatToInt(f, .floor) },
                .ceil => .{ .int = try floatToInt(f, .ceil) },
                .round => .{ .int = try floatToInt(f, .round) },
            },
        };
    }

    /// A helper is a method of its own: its arguments and block parameters
    /// are not ours.
    fn inHelper(ev: *Eval, args: [2]Num, e: *const Expr) Error!Num {
        const saved_args = ev.args;
        const saved_params = ev.params;
        defer ev.args = saved_args;
        defer ev.params = saved_params;
        ev.args = args;
        return ev.expr(e);
    }

    fn expr(ev: *Eval, e: *const Expr) Error!Num {
        return switch (e.*) {
            .lit => |v| v,
            .local => |v| ev.locals[v],
            .param => |k| ev.params[k],
            .arg => |x| ev.args[x],
            .unary => |u| unary(u.op, try ev.expr(u.e)),
            .bin => |b| {
                const l = try ev.expr(b.l);
                return bin(b.op, l, try ev.expr(b.r));
            },
            .pow => |x| switch (try ev.expr(x.e)) {
                .int => |v| {
                    var res: Int = 1;
                    for (0..x.k) |_| res = std.math.mul(Int, res, v) catch return error.Overflow;
                    return .{ .int = res };
                },
                // Past a square, Float#** is libm's pow, which this does not model.
                .float => |f| switch (x.k) {
                    0 => .{ .float = 1.0 },
                    1 => .{ .float = f },
                    2 => .{ .float = f * f },
                    else => error.Overflow,
                },
            },
            .cond => |c| if (try ev.cond(c.c)) ev.expr(c.t) else ev.expr(c.e),
            // Array#max and #min keep the first of equal elements.
            .minmax => |x| {
                const l = try ev.expr(x.l);
                const r = try ev.expr(x.r);
                const o = order(r, l) orelse return error.Overflow;
                return if (o == (if (x.max) std.math.Order.gt else .lt)) r else l;
            },
            .call => |c| {
                const helper = ev.prog.helpers[c.h];
                const a = try ev.expr(c.l);
                const b = if (c.r) |r| try ev.expr(r) else try ev.inHelper(.{ a, .{ .int = 0 } }, helper.default);
                // `yield(a, b)` runs the block where it was written, among the
                // caller's locals and parameters.
                if (c.block) |blk| {
                    ev.params[blk.depth] = a;
                    ev.params[blk.depth + 1] = b;
                    return ev.expr(blk.body);
                }
                return ev.inHelper(.{ a, b }, helper.body);
            },
            .gc => |inner| ev.expr(inner),
            .assign => |x| {
                const v = try ev.expr(x.e);
                ev.locals[x.v] = v;
                return v;
            },
            .lambda => |x| {
                ev.params[x.depth] = try ev.expr(x.arg);
                return ev.expr(x.body);
            },
            .aref => |x| {
                const arr = ev.arrayOf(x.a);
                return arr.items[slot(arr.items.len, x.k)];
            },
            .asize => |a| .{ .int = @intCast(ev.arrayOf(a).items.len) },
            .aset => |x| {
                const id = ev.alocals[x.a];
                const v = try ev.expr(x.e);
                const arr = &ev.heap.items[id];
                arr.items[slot(arr.items.len, x.k)] = v;
                return v;
            },
            .bget => |b| ev.box_heap.items[ev.blocals[b]],
            .bset => |x| {
                const id = ev.blocals[x.b];
                const v = try ev.expr(x.e);
                ev.box_heap.items[id] = v;
                return v;
            },
        };
    }

    fn cond(ev: *Eval, c: *const Cond) Error!bool {
        return switch (c.*) {
            .lit => |b| b,
            .cmp => |x| {
                const l = try ev.expr(x.l);
                const r = try ev.expr(x.r);
                // Against NaN only `!=` holds.
                const o = order(l, r) orelse return x.op == .ne;
                return switch (x.op) {
                    .lt => o == .lt,
                    .le => o != .gt,
                    .gt => o == .gt,
                    .ge => o != .lt,
                    .eq => o == .eq,
                    .ne => o != .eq,
                };
            },
            .pred => |x| switch (try ev.expr(x.e)) {
                .int => |v| switch (x.p) {
                    .zero => v == 0,
                    .even => v & 1 == 0,
                    .odd => v & 1 == 1,
                    .positive => v > 0,
                    .negative => v < 0,
                },
                .float => |f| switch (x.p) {
                    .zero => f == 0,
                    .even, .odd => error.NoMethod,
                    .positive => f > 0,
                    .negative => f < 0,
                },
            },
            .not => |x| !try ev.cond(x),
            .logic => |x| if (x.@"and")
                try ev.cond(x.l) and try ev.cond(x.r)
            else
                try ev.cond(x.l) or try ev.cond(x.r),
        };
    }

    fn stmts(ev: *Eval, list: []const Stmt) Error!Flow {
        for (list) |s| {
            const flow = try ev.stmt(s);
            if (flow != .normal) return flow;
        }
        return .normal;
    }

    fn stmt(ev: *Eval, s: Stmt) Error!Flow {
        switch (s) {
            .assign => |x| ev.locals[x.v] = try ev.expr(x.e),
            .op_assign => |x| {
                const l = ev.locals[x.v];
                ev.locals[x.v] = try bin(x.op, l, try ev.expr(x.e));
            },
            .multi => |x| {
                var vals: [3]Num = undefined;
                for (x.es, 0..) |e, i| vals[i] = try ev.expr(e);
                for (x.vs, 0..) |v, i| ev.locals[v] = vals[i];
            },
            .@"if" => |x| return ev.stmts(if (try ev.cond(x.c)) x.t else x.e),
            // `when 1` is Integer#===, which is ==: 1.0 matches it.
            .case => |x| {
                const v = try ev.expr(x.e);
                for (x.whens) |w| for (w.lits) |l| {
                    if (order(.{ .int = l }, v) == .eq) return ev.stmts(w.body);
                };
                return ev.stmts(x.els);
            },
            .@"while" => |x| {
                const n = if (x.form == .do_while) @max(x.n, 1) else x.n;
                for (0..n) |_| switch (try ev.stmts(x.body)) {
                    .normal, .nxt => {},
                    .brk => break,
                    .ret => return .ret,
                };
            },
            .each => |x| {
                var items: [3]Num = undefined;
                for (x.items, 0..) |e, i| items[i] = try ev.expr(e);
                for (items[0..x.items.len]) |item| {
                    ev.params[x.depth] = item;
                    switch (try ev.stmts(x.body)) {
                        .normal, .nxt => {},
                        .brk => break,
                        .ret => return .ret,
                    }
                }
            },
            .begin => |x| {
                var res = ev.stmts(x.body);
                if (x.rescue) |r| {
                    if (res) |_| {} else |err| if (err == error.ZeroDivision) {
                        res = ev.stmts(r);
                    }
                }
                // Overflow is the evaluator giving up, not a Ruby exception,
                // so no `ensure` gets to discard it.
                if (res) |_| {} else |err| if (err == error.Overflow or err == error.OutOfMemory) return err;
                // An `ensure` that jumps discards the error or jump pending.
                if (x.ensure) |e| switch (try ev.stmts(e)) {
                    .normal => {},
                    else => |flow| return flow,
                };
                return res;
            },
            .@"break" => |c| if (try ev.cond(c)) return .brk,
            .next => |c| if (try ev.cond(c)) return .nxt,
            .@"return" => |c| if (try ev.cond(c)) {
                @memcpy(ev.returned[0..ev.locals.len], ev.locals);
                ev.returned_arrays = ev.alocals;
                for (0..ev.prog.boxes.len) |j| ev.returned_boxes[j] = ev.box_heap.items[ev.blocals[j]];
                return .ret;
            },
            .apush => |x| {
                const id = ev.alocals[x.a];
                const v = try ev.expr(x.e);
                try ev.heap.items[id].append(ev.mem, v);
            },
            .aassign => |x| ev.alocals[x.dst] = switch (x.src) {
                .alias => |src| ev.alocals[src],
                .dup => |src| try ev.newArray(ev.arrayOf(src).items),
                .new => |es| blk: {
                    var vals: [3]Num = undefined;
                    for (es, &vals) |e, *v| v.* = try ev.expr(e);
                    break :blk try ev.newArray(&vals);
                },
            },
            .bassign => |x| ev.blocals[x.dst] = switch (x.src) {
                .alias => |src| ev.blocals[src],
                .new => |e| try ev.newBox(try ev.expr(e)),
            },
            // As CRuby's map! does: each element and the length read afresh.
            .amap => |x| {
                const id = ev.alocals[x.a];
                var i: usize = 0;
                while (i < ev.heap.items[id].items.len) : (i += 1) {
                    ev.params[x.depth] = ev.heap.items[id].items[i];
                    const v = try ev.expr(x.body);
                    ev.heap.items[id].items[i] = v;
                }
            },
        }
        return .normal;
    }
};

/// What the program answers: the inspected locals, arrays and boxes, or the
/// class of the exception it raised.
fn expected(a: std.mem.Allocator, prog: *const Program) !?[]const u8 {
    const locals = try a.dupe(Num, prog.init);
    var ev: Eval = .{ .prog = prog, .locals = locals, .mem = a };
    for (prog.arrays, 0..) |arr, j| ev.alocals[j] = try ev.newArray(&arr);
    for (prog.boxes, 0..) |x, j| ev.blocals[j] = try ev.newBox(x);
    const flow = ev.stmts(prog.body) catch |err| switch (err) {
        error.ZeroDivision => return "ZeroDivisionError",
        error.NoMethod => return "NoMethodError",
        error.Type => return "TypeError",
        error.FloatDomain => return "FloatDomainError",
        error.Overflow => return null,
        error.OutOfMemory => return error.OutOfMemory,
    };
    // A lambda's `return` leaves the lambda; the locals are read after.
    const returned = flow == .ret and prog.context != .lambda;
    var out: std.ArrayList(u8) = .empty;
    try out.append(a, '[');
    for (if (returned) ev.returned[0..locals.len] else locals, 0..) |v, i| {
        if (i > 0) try out.appendSlice(a, ", ");
        try inspectNum(a, &out, v);
    }
    for (0..prog.arrays.len) |j| {
        try out.appendSlice(a, ", [");
        const id = if (returned) ev.returned_arrays[j] else ev.alocals[j];
        for (ev.heap.items[id].items, 0..) |v, i| {
            if (i > 0) try out.appendSlice(a, ", ");
            try inspectNum(a, &out, v);
        }
        try out.append(a, ']');
    }
    for (0..prog.boxes.len) |j| {
        try out.appendSlice(a, ", ");
        try inspectNum(a, &out, if (returned) ev.returned_boxes[j] else ev.box_heap.items[ev.blocals[j]]);
    }
    try out.append(a, ']');
    return out.items;
}

fn inspectNum(a: std.mem.Allocator, out: *std.ArrayList(u8), v: Num) !void {
    switch (v) {
        .int => |i| try out.print(a, "{d}", .{i}),
        .float => |f| try inspectFloat(a, out, f),
    }
}

/// Float#inspect, as CRuby's flo_to_s: the shortest digits that read back as
/// `f`, fixed when the point falls inside them, or at most fifteen places past
/// them or three before, and `d.ddde+XX` otherwise.
fn inspectFloat(a: std.mem.Allocator, out: *std.ArrayList(u8), f: f64) !void {
    if (std.math.isNan(f)) return out.appendSlice(a, "NaN");
    if (std.math.isInf(f)) return out.appendSlice(a, if (f < 0) "-Infinity" else "Infinity");
    var buf: [64]u8 = undefined;
    var sci: []const u8 = try std.fmt.bufPrint(&buf, "{e}", .{f});
    if (sci[0] == '-') {
        try out.append(a, '-');
        sci = sci[1..];
    }
    const e = std.mem.indexOfScalar(u8, sci, 'e').?;
    const exp = try std.fmt.parseInt(i32, sci[e + 1 ..], 10);
    var digits: [32]u8 = undefined;
    var n: usize = 0;
    for (sci[0..e]) |ch| if (ch != '.') {
        digits[n] = ch;
        n += 1;
    };
    const d = digits[0..n];
    const decpt = exp + 1;
    if (decpt > 0 and decpt < n) {
        const p: usize = @intCast(decpt);
        try out.appendSlice(a, d[0..p]);
        try out.append(a, '.');
        try out.appendSlice(a, d[p..]);
    } else if (decpt > 0 and decpt <= 15) {
        try out.appendSlice(a, d);
        try out.appendNTimes(a, '0', @as(usize, @intCast(decpt)) - n);
        try out.appendSlice(a, ".0");
    } else if (decpt > -4 and decpt <= 0) {
        try out.appendSlice(a, "0.");
        try out.appendNTimes(a, '0', @intCast(-decpt));
        try out.appendSlice(a, d);
    } else {
        try out.append(a, d[0]);
        try out.append(a, '.');
        try out.appendSlice(a, if (n > 1) d[1..] else "0");
        try out.print(a, "e{c}{d:0>2}", .{ @as(u8, if (exp < 0) '-' else '+'), @abs(exp) });
    }
}

fn agrees(vm: *Process, tc: *hegel.TestCase) !void {
    tc.note_draws = false;
    var g: Gen = .{ .tc = tc, .a = tc.arena };
    const prog = try g.program();
    const want = try expected(tc.arena, &prog) orelse return error.Rejected;

    var pr: Printer = .{ .a = tc.arena };
    try pr.program(prog);
    const src = pr.out.items;
    tc.note("{s}", .{src});
    if (std.c.getenv("ZRUBY_PROPERTY_TRACE") != null) std.debug.print("--- case\n{s}# => {s}\n", .{ src, want });

    const out = vm.evalString(std.testing.allocator, src) catch |err| {
        tc.note("evalString: {t}", .{err});
        return error.EvalFailed;
    };
    if (!out.isString()) return error.NotAString;
    const got = out.cast(RString).slice();
    if (std.mem.eql(u8, got, want)) return;
    tc.note("expected {s}\n   found {s}", .{ want, got });
    return error.PropertyFalse;
}

test "property: generated Integer programs agree with a reference evaluator" {
    const mem = std.testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);
    vm.setRelaxed();
    try hegel.check(@src(), .{}, vm, agrees);
}
