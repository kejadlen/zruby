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

const Unary = enum { neg, inv, abs, succ, pred };
const BinOp = enum { add, sub, mul, div, mod, band, bor, bxor, shl, shr, cmp };
const CmpOp = enum { lt, le, gt, ge, eq, ne };
const Pred = enum { zero, even, odd, positive, negative };

const Expr = union(enum) {
    lit: Int,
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
    call: struct { h: u8, l: *const Expr, r: *const Expr },
    assign: struct { v: u8, e: *const Expr },
    /// `->(k<depth>) { body }.call(arg)`
    lambda: struct { depth: u8, arg: *const Expr, body: *const Expr },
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
};

const Context = enum { top, method, params, typed, block, lambda };

const Program = struct {
    helpers: []const *const Expr,
    init: []const Int,
    body: []const Stmt,
    context: Context,
};

const op_assign_ops = [_]BinOp{ .add, .sub, .mul, .div, .mod, .band, .bor, .bxor, .shl, .shr };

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
    /// Block parameters in scope: `k0` to `k<blocks - 1>`.
    blocks: u8 = 0,
    whiles: u8 = 0,
    /// Loops of either kind around this point, for `break` and `next`.
    loops: u8 = 0,
    stmts_left: u16 = 40,
    can_return: bool = false,

    fn new(g: *Gen, v: anytype) !*const @TypeOf(v) {
        const p = try g.a.create(@TypeOf(v));
        p.* = v;
        return p;
    }

    fn pick(g: *Gen, comptime E: type) !E {
        return @fromBackingInt(@intCast(try g.tc.int(u8, 0, @typeInfo(E).@"enum".field_names.len - 1)));
    }

    fn literal(g: *Gen) !Int {
        return switch (try g.tc.int(u8, 0, 2)) {
            0 => try g.tc.int(i64, -10, 10),
            1 => edges[try g.tc.int(usize, 0, edges.len - 1)],
            else => try g.tc.int(Int, -(1 << 70), 1 << 70),
        };
    }

    fn leaf(g: *Gen) !*const Expr {
        switch (try g.tc.int(u8, 0, 3)) {
            1 => if (!g.in_helper and g.nlocals > 0)
                return g.new(Expr{ .local = try g.tc.int(u8, 0, g.nlocals - 1) }),
            2 => if (g.blocks > 0)
                return g.new(Expr{ .param = try g.tc.int(u8, 0, g.blocks - 1) }),
            3 => if (g.in_helper)
                return g.new(Expr{ .arg = try g.tc.int(u1, 0, 1) }),
            else => {},
        }
        return g.new(Expr{ .lit = try g.literal() });
    }

    fn expr(g: *Gen, depth: u8) anyerror!*const Expr {
        if (depth == 0 or try g.tc.int(u8, 0, 2) == 0) return g.leaf();
        const d = depth - 1;
        switch (try g.tc.int(u8, 0, 8)) {
            0 => return g.new(Expr{ .unary = .{ .op = try g.pick(Unary), .e = try g.expr(d) } }),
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
            5 => if (g.nhelpers > 0) return g.new(Expr{ .call = .{
                .h = try g.tc.int(u8, 0, g.nhelpers - 1),
                .l = try g.expr(d),
                .r = try g.expr(d),
            } }),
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
        switch (try g.tc.int(u8, 0, 10)) {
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
            else => {},
        }
        return .{ .assign = .{ .v = try g.local(), .e = try g.expr(3) } };
    }

    fn program(g: *Gen) !Program {
        const helpers = try g.a.alloc(*const Expr, try g.tc.int(u8, 0, 3));
        g.in_helper = true;
        for (helpers, 0..) |*h, i| {
            g.nhelpers = @intCast(i);
            h.* = try g.expr(3);
        }
        g.in_helper = false;
        g.nhelpers = @intCast(helpers.len);
        const init = try g.a.alloc(Int, try g.tc.int(u8, 1, max_locals));
        for (init) |*v| v.* = try g.literal();
        g.nlocals = @intCast(init.len);
        const context = try g.pick(Context);
        g.can_return = switch (context) {
            .top, .block => false,
            .method, .params, .typed, .lambda => true,
        };
        return .{ .helpers = helpers, .init = init, .body = try g.block(8), .context = context };
    }
};

const Printer = struct {
    out: std.ArrayList(u8) = .empty,
    a: std.mem.Allocator,
    /// What `return` says: in a method, the program's answer.
    ret: []const u8 = "return",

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

    fn expr(pr: *Printer, e: *const Expr) anyerror!void {
        switch (e.*) {
            .lit => |v| try pr.lit(v),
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
                    .abs => try pr.p(".abs", .{}),
                    .succ => try pr.p(".succ", .{}),
                    .pred => try pr.p(".pred", .{}),
                    else => {},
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
                try pr.expr(c.l);
                try pr.p(", ", .{});
                try pr.expr(c.r);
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

    fn inits(pr: *Printer, init: []const Int, ind: usize) !void {
        for (init, 0..) |v, i| {
            try pr.indent(ind);
            try pr.p("v{d} = ", .{i});
            try pr.lit(v);
            try pr.p("\n", .{});
        }
    }

    fn program(pr: *Printer, prog: Program) !void {
        for (prog.helpers, 0..) |h, i| {
            try pr.p("def h{d}(a, b)\n  ", .{i});
            try pr.expr(h);
            try pr.p("\nend\n", .{});
        }
        const n = prog.init.len;
        if (prog.context != .lambda) {
            var ret: std.ArrayList(u8) = .empty;
            try ret.appendSlice(pr.a, "return [");
            for (0..n) |i| try ret.print(pr.a, "{s}v{d}", .{ if (i > 0) ", " else "", i });
            try ret.append(pr.a, ']');
            pr.ret = ret.items;
        }
        switch (prog.context) {
            .top, .block, .lambda => {
                try pr.p("begin\n", .{});
                try pr.inits(prog.init, 1);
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
                try pr.locals(n);
                try pr.p("].inspect\n", .{});
            },
            .method, .params, .typed => {
                if (prog.context == .typed) {
                    try pr.p("#: (", .{});
                    for (0..n) |i| try pr.p("{s}Integer", .{if (i > 0) ", " else ""});
                    try pr.p(") -> Array[Integer]\n", .{});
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
                try pr.stmts(prog.body, 1);
                try pr.p("  [", .{});
                try pr.locals(n);
                try pr.p("]\nend\nbegin\n  run_case", .{});
                if (prog.context != .method) {
                    try pr.p("(", .{});
                    for (prog.init, 0..) |v, i| {
                        if (i > 0) try pr.p(", ", .{});
                        try pr.lit(v);
                    }
                    try pr.p(")", .{});
                }
                try pr.p(".inspect\n", .{});
            },
        }
        try pr.p(
            \\rescue ZeroDivisionError
            \\  "ZeroDivisionError"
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
    locals: []Int,
    params: [8]Int = undefined,
    /// The locals a method's last `return` answered with, which an `ensure`
    /// running after it cannot change.
    returned: [max_locals]Int = undefined,
    args: [2]Int = undefined,

    const Error = error{ ZeroDivision, Overflow };
    const Flow = enum { normal, brk, nxt, ret };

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

    fn bin(op: BinOp, l: Int, r: Int) Error!Int {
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

    fn expr(ev: *Eval, e: *const Expr) Error!Int {
        const m = std.math;
        return switch (e.*) {
            .lit => |v| v,
            .local => |v| ev.locals[v],
            .param => |k| ev.params[k],
            .arg => |x| ev.args[x],
            .unary => |u| {
                const v = try ev.expr(u.e);
                return switch (u.op) {
                    .neg => m.negate(v) catch error.Overflow,
                    .inv => ~v,
                    .abs => if (v < 0) m.negate(v) catch error.Overflow else v,
                    .succ => m.add(Int, v, 1) catch error.Overflow,
                    .pred => m.sub(Int, v, 1) catch error.Overflow,
                };
            },
            .bin => |b| {
                const l = try ev.expr(b.l);
                return bin(b.op, l, try ev.expr(b.r));
            },
            .pow => |x| {
                const v = try ev.expr(x.e);
                var res: Int = 1;
                for (0..x.k) |_| res = m.mul(Int, res, v) catch return error.Overflow;
                return res;
            },
            .cond => |c| if (try ev.cond(c.c)) ev.expr(c.t) else ev.expr(c.e),
            .minmax => |x| {
                const l = try ev.expr(x.l);
                const r = try ev.expr(x.r);
                return if (x.max) @max(l, r) else @min(l, r);
            },
            .call => |c| {
                const l = try ev.expr(c.l);
                const r = try ev.expr(c.r);
                // A helper is a method of its own: its block parameters are not ours.
                const saved_args = ev.args;
                const saved_params = ev.params;
                defer ev.args = saved_args;
                defer ev.params = saved_params;
                ev.args = .{ l, r };
                return ev.expr(ev.prog.helpers[c.h]);
            },
            .assign => |x| {
                const v = try ev.expr(x.e);
                ev.locals[x.v] = v;
                return v;
            },
            .lambda => |x| {
                ev.params[x.depth] = try ev.expr(x.arg);
                return ev.expr(x.body);
            },
        };
    }

    fn cond(ev: *Eval, c: *const Cond) Error!bool {
        return switch (c.*) {
            .lit => |b| b,
            .cmp => |x| {
                const l = try ev.expr(x.l);
                const r = try ev.expr(x.r);
                return switch (x.op) {
                    .lt => l < r,
                    .le => l <= r,
                    .gt => l > r,
                    .ge => l >= r,
                    .eq => l == r,
                    .ne => l != r,
                };
            },
            .pred => |x| {
                const v = try ev.expr(x.e);
                return switch (x.p) {
                    .zero => v == 0,
                    .even => v & 1 == 0,
                    .odd => v & 1 == 1,
                    .positive => v > 0,
                    .negative => v < 0,
                };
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
                var vals: [3]Int = undefined;
                for (x.es, 0..) |e, i| vals[i] = try ev.expr(e);
                for (x.vs, 0..) |v, i| ev.locals[v] = vals[i];
            },
            .@"if" => |x| return ev.stmts(if (try ev.cond(x.c)) x.t else x.e),
            .case => |x| {
                const v = try ev.expr(x.e);
                for (x.whens) |w| {
                    if (std.mem.indexOfScalar(Int, w.lits, v) != null) return ev.stmts(w.body);
                }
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
                var items: [3]Int = undefined;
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
                if (res) |_| {} else |err| if (err == error.Overflow) return err;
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
                return .ret;
            },
        }
        return .normal;
    }
};

/// What the program answers: the inspected locals, or the error it raised.
fn expected(a: std.mem.Allocator, prog: *const Program) !?[]const u8 {
    const locals = try a.dupe(Int, prog.init);
    var ev: Eval = .{ .prog = prog, .locals = locals };
    const flow = ev.stmts(prog.body) catch |err| switch (err) {
        error.ZeroDivision => return "ZeroDivisionError",
        error.Overflow => return null,
    };
    var out: std.ArrayList(u8) = .empty;
    try out.append(a, '[');
    // A lambda's `return` leaves the lambda; the locals are read after.
    const answer = if (flow == .ret and prog.context != .lambda) ev.returned[0..locals.len] else locals;
    for (answer, 0..) |v, i| try out.print(a, "{s}{d}", .{ if (i > 0) ", " else "", v });
    try out.append(a, ']');
    return out.items;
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
