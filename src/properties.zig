//! Property-based tests of Ruby behavior: generated values, written as Ruby
//! literals, through invariants that hold on CRuby, such as round trips
//! through `inspect`, `Marshal` and `pack`, or agreement with exact Rational
//! arithmetic. Each property is a Ruby snippet that answers "ok" or says what
//! went wrong.
//!
//! Set `ZRUBY_PROPERTY_TRACE` to print each snippet before it runs, to find
//! the input behind a crash, which libhegel cannot shrink.

const std = @import("std");
const hegel = @import("hegel.zig");
const Process = @import("process.zig").Process;
const RString = @import("string.zig").RString;

const Kind = enum { any, integer, float, string, utf8, hash_ops };

const Options = struct {
    /// What `v` holds.
    kind: Kind = .any,
    /// More than one makes `v` an Array of that many.
    arity: u8 = 1,
    /// Nesting depth for `.any`.
    depth: u8 = 0,
    /// NaN is not == to itself, so properties built on == leave it out.
    nan: bool = false,
    /// Strings in encodings other than UTF-8. A binary String does not ==
    /// the UTF-8 one its inspect reads back as.
    encodings: bool = false,
};

/// Writes Ruby literals for generated values.
const Gen = struct {
    tc: *hegel.TestCase,
    out: *std.ArrayList(u8),
    opts: Options,

    fn print(g: *Gen, comptime fmt: []const u8, args: anytype) !void {
        try g.out.print(g.tc.arena, fmt, args);
    }

    fn top(g: *Gen) !void {
        if (g.opts.arity == 1) return g.ofKind(g.opts.kind, g.opts.depth);
        try g.print("[", .{});
        for (0..g.opts.arity) |i| {
            if (i > 0) try g.print(", ", .{});
            try g.ofKind(g.opts.kind, g.opts.depth);
        }
        try g.print("]", .{});
    }

    fn ofKind(g: *Gen, kind: Kind, depth: u8) !void {
        switch (kind) {
            .any => try g.value(depth),
            .integer => if (try g.tc.boolean()) try g.print("{d}", .{try g.tc.int(i64, -1000, 1000)}) else try g.integer(),
            .float => try g.float(),
            .string => try g.string(),
            .utf8 => try g.chars(),
            .hash_ops => try g.hashOps(),
        }
    }

    fn value(g: *Gen, depth: u8) anyerror!void {
        switch (try g.tc.int(u8, 0, if (depth == 0) 6 else 8)) {
            0 => try g.print("{s}", .{switch (try g.tc.int(u8, 0, 2)) {
                0 => "nil",
                1 => "true",
                else => "false",
            }}),
            1 => try g.print("{d}", .{try g.tc.int(i64, -1000, 1000)}),
            2 => try g.integer(),
            3 => try g.float(),
            4, 5 => try g.string(),
            6 => try g.symbol(),
            7 => {
                try g.print("[", .{});
                const n = try g.tc.int(u8, 0, 4);
                for (0..n) |i| {
                    if (i > 0) try g.print(", ", .{});
                    try g.value(depth - 1);
                }
                try g.print("]", .{});
            },
            else => {
                try g.print("{{", .{});
                const n = try g.tc.int(u8, 0, 4);
                for (0..n) |i| {
                    if (i > 0) try g.print(", ", .{});
                    try g.value(0);
                    try g.print(" => ", .{});
                    try g.value(depth - 1);
                }
                try g.print("}}", .{});
            },
        }
    }

    /// Any width up to 128 bits, so Fixnum and bignum edges both come up.
    fn integer(g: *Gen) !void {
        const bits = try g.tc.int(u7, 0, 127);
        const lim: i128 = @intCast((@as(u128, 1) << bits) - 1);
        try g.print("{d}", .{try g.tc.int(i128, -lim - 1, lim)});
    }

    fn float(g: *Gen) !void {
        const d: f64 = switch (try g.tc.int(u8, 0, 2)) {
            // Any bit pattern.
            0 => @bitCast(try g.tc.int(u64, 0, std.math.maxInt(u64))),
            // Short decimals, where rounding ties live.
            1 => @as(f64, @floatFromInt(try g.tc.int(i32, -100000, 100000))) / std.math.pow(f64, 10, @floatFromInt(try g.tc.int(u8, 0, 6))),
            // Exact halves and the like.
            else => @as(f64, @floatFromInt(try g.tc.int(i32, -4096, 4096))) / 8,
        };
        if (std.math.isNan(d)) return g.print("{s}", .{if (g.opts.nan) "Float::NAN" else "0.0"});
        if (std.math.isInf(d)) return g.print("{s}Float::INFINITY", .{if (d < 0) "-" else ""});
        try g.print("({e})", .{d});
    }

    fn string(g: *Gen) !void {
        if (try g.tc.boolean()) return g.chars();
        // Raw bytes, valid in UTF-8 or not.
        try g.print("\"", .{});
        const n = try g.tc.int(u8, 0, 12);
        for (0..n) |_| try g.print("\\x{x:0>2}", .{try g.tc.int(u8, 0, 255)});
        try g.print("\"", .{});
        if (!g.opts.encodings) return;
        // zruby tags Strings only UTF-8 or binary.
        const encodings = [_][]const u8{ "", "BINARY" };
        const e = encodings[try g.tc.int(usize, 0, encodings.len - 1)];
        if (e.len > 0) try g.print(".dup.force_encoding(\"{s}\")", .{e});
    }

    /// Valid UTF-8, ASCII and not.
    fn chars(g: *Gen) !void {
        try g.print("\"", .{});
        const n = try g.tc.int(u8, 0, 12);
        for (0..n) |_| {
            const cp = switch (try g.tc.int(u8, 0, 4)) {
                0 => try g.tc.int(u21, 0, 0x7f),
                1 => try g.tc.int(u21, 0x80, 0x7ff),
                2 => try g.tc.int(u21, 0x800, 0xd7ff),
                3 => try g.tc.int(u21, 0x10000, 0x10ffff),
                // Separators and regexp syntax, to collide with patterns.
                else => ",.*+?()[]{}|^$\\-/ \n#"[try g.tc.int(usize, 0, 19)],
            };
            try g.print("\\u{{{x}}}", .{cp});
        }
        try g.print("\"", .{});
    }

    fn symbol(g: *Gen) !void {
        try g.print(":", .{});
        const n = try g.tc.int(u8, 1, 8);
        if (try g.tc.boolean()) {
            for (0..n) |i| {
                const alphabet = if (i == 0) "abcxyz_" else "abcxyz_019";
                try g.print("{c}", .{alphabet[try g.tc.int(usize, 0, alphabet.len - 1)]});
            }
        } else {
            try g.print("\"", .{});
            for (0..n) |_| try g.print("\\u{{{x}}}", .{try g.tc.int(u21, 0x20, 0xd7ff)});
            try g.print("\"", .{});
        }
    }

    /// `[[op, key, value], ...]` with keys from a small pool, so they collide.
    fn hashOps(g: *Gen) !void {
        const keys = [_][]const u8{ "0", "1", "-1", "2**64", "-(2**64)", "0.0", "-0.0", "1.0", "Float::NAN", "\"a\"", "\"b\"", "\"\\xff\"", "\"\\xff\".b", ":a", ":b", "nil", "true", "[1]", "[1.0]", "4611686018427387904" };
        try g.print("[", .{});
        const n = try g.tc.int(u8, 0, 30);
        for (0..n) |i| {
            if (i > 0) try g.print(", ", .{});
            const ops = [_][]const u8{ ":set", ":set", ":set", ":delete", ":shift", ":rehash" };
            const op = ops[try g.tc.int(usize, 0, ops.len - 1)];
            try g.print("[{s}, {s}, {d}]", .{ op, keys[try g.tc.int(usize, 0, keys.len - 1)], i });
        }
        try g.print("]", .{});
    }
};

/// Runs `v = <literal>` then `body`; the property holds when it answers "ok".
fn holds(tc: *hegel.TestCase, vm: *Process, opts: Options, body: []const u8) !void {
    tc.note_draws = false;
    var src: std.ArrayList(u8) = .empty;
    var g: Gen = .{ .tc = tc, .out = &src, .opts = opts };
    try g.print("begin\nv = ", .{});
    try g.top();
    try g.print("\n{s}\nrescue Exception => e\n  \"raised #{{e.class}}: #{{e.message}}\"\nend\n", .{body});
    tc.note("{s}", .{src.items});
    if (std.c.getenv("ZRUBY_PROPERTY_TRACE") != null) std.debug.print("--- case\n{s}", .{src.items});

    const out = vm.evalString(std.testing.allocator, src.items) catch |err| {
        tc.note("evalString: {t}", .{err});
        return error.EvalFailed;
    };
    if (!out.isString()) return error.NotAString;
    const text = out.cast(RString).slice();
    if (std.mem.eql(u8, text, "ok")) return;
    tc.note("{s}", .{text});
    return error.PropertyFalse;
}

const Case = struct { vm: *Process, opts: Options, body: []const u8 };

fn run(comptime src: std.builtin.SourceLocation, opts: Options, comptime body: []const u8) !void {
    const mem = std.testing.allocator;
    const vm = try Process.init(mem);
    defer vm.deinit(mem);
    vm.setRelaxed();
    const c: Case = .{ .vm = vm, .opts = opts, .body = body };
    try hegel.check(src, .{}, &c, struct {
        fn prop(cs: *const Case, tc: *hegel.TestCase) !void {
            return holds(tc, cs.vm, cs.opts, cs.body);
        }
    }.prop);
}

test "property: eval(v.inspect) == v" {
    try run(@src(), .{ .depth = 3 },
        \\w = eval(v.inspect)
        \\w == v ? "ok" : "#{v.inspect} read back as #{w.inspect}"
    );
}

test "property: Marshal.load(Marshal.dump(v)) == v" {
    try run(@src(), .{ .depth = 3, .encodings = true },
        \\w = Marshal.load(Marshal.dump(v))
        \\w == v ? "ok" : "#{v.inspect} loaded as #{w.inspect}"
    );
}

test "property: a Float's to_s reads back as the same Float" {
    try run(@src(), .{ .kind = .float, .nan = true },
        \\s = v.to_s
        \\back = v.nan? ? (s == "NaN") : (v.infinite? ? s == (v > 0 ? "Infinity" : "-Infinity") : (s.to_f.eql?(v) && Float(s).eql?(v)))
        \\back ? "ok" : "#{[v].pack('G').unpack1('H*')} printed as #{s}"
    );
}

test "property: String#dump undumps to the same String, in any encoding" {
    try run(@src(), .{ .kind = .string, .encodings = true },
        \\# CRuby's undump refuses a dump that mixes \x and \u escapes too.
        \\if v.dump.include?("\\x") && v.dump.include?("\\u")
        \\  "ok"
        \\else
        \\  w = v.dump.undump
        \\  (w == v && w.encoding == v.encoding) ? "ok" : "#{v.inspect} (#{v.encoding}) dumped as #{v.dump} undumped to #{w.inspect} (#{w.encoding})"
        \\end
    );
}

test "property: valid UTF-8 survives every Unicode encoding and back" {
    try run(@src(), .{ .kind = .utf8 },
        \\bad = %w[UTF-16LE UTF-16BE UTF-32LE UTF-32BE GB18030].find { |e| v.encode(e).encode("UTF-8", e) != v }
        \\bad = "U*" if !bad && v.unpack("U*").pack("U*") != v
        \\bad = "codepoints" if !bad && v.codepoints.pack("U*") != v
        \\bad = "chars" if !bad && v.chars.join != v
        \\bad = "scan" if !bad && v.scan(/./m).join != v
        \\bad = "reverse" if !bad && v.reverse.reverse != v
        \\bad = "length" if !bad && v.length != v.chars.size
        \\bad ? "#{v.inspect} broke under #{bad}" : "ok"
    );
}

test "property: pack and unpack round-trip bytes" {
    try run(@src(), .{ .kind = .string, .encodings = true },
        \\bad = %w[m m0 u a* A*].find do |f|
        \\  w = [v].pack(f).unpack1(f)
        \\  f == "A*" ? w != v.b.sub(/[ \0]+\z/, "") : w != v.b
        \\end
        \\# These read digits, so bytes go out through unpack first.
        \\bad ||= %w[H* h* B* b*].find { |f| [v.unpack1(f)].pack(f) != v.b }
        \\bad ? "#{v.inspect} broke under #{bad}: #{[v].pack(bad).inspect} / #{v.unpack1(bad).inspect}" : "ok"
    );
}

test "property: pack and unpack round-trip integers, wrapped to their width" {
    try run(@src(), .{ .kind = .integer },
        \\fmts = { "c" => 8, "C" => -8, "s" => 16, "S" => -16, "l" => 32, "L" => -32, "q" => 64, "Q" => -64,
        \\         "n" => -16, "N" => -32, "v" => -16, "V" => -32, "s>" => 16, "l<" => 32, "q>" => 64, "j" => 64, "J" => -64 }
        \\bad = fmts.find do |f, bits|
        \\  w = bits.abs
        \\  u = v & ((1 << w) - 1)
        \\  want = bits > 0 && u >= (1 << (w - 1)) ? u - (1 << w) : u
        \\  [v].pack(f).unpack1(f) != want
        \\end
        \\bad = ["w"] if !bad && v >= 0 && [v].pack("w").unpack1("w") != v
        \\bad = ["U"] if !bad && v >= 0 && v < 0x110000 && [v].pack("U").unpack1("U") != v
        \\bad ? "#{v} broke under #{bad[0]}: #{[v].pack(bad[0]).unpack1(bad[0])}" : "ok"
    );
}

test "property: format agrees with to_s and with exact Rational rounding" {
    try run(@src(), .{ .kind = .integer },
        \\bad = { "%d" => 10, "%x" => 16, "%o" => 8, "%b" => 2 }.find do |f, base|
        \\  format(f.sub("%", "%+"), v) != (v < 0 ? "-" : "+") + v.abs.to_s(base) ||
        \\    format(f, v.abs) != v.abs.to_s(base)
        \\end
        \\bad ? "#{v} broke under #{bad[0]}: #{format(bad[0].sub("%", "%+"), v)}" : "ok"
    );
}

test "property: Float formatting rounds as exact Rational arithmetic does" {
    try run(@src(), .{ .kind = .float },
        \\if v.finite?
        \\  r = v.to_r
        \\  neg = v < 0 || (v == 0 && 1 / v < 0)
        \\  bad = (0..20).find do |p|
        \\    n = (r.abs * 10**p).round(half: :even)
        \\    d = n.to_s.rjust(p + 1, "0")
        \\    want = "#{"-" if neg}#{p == 0 ? d : d[0...-p] + "." + d[-p..]}"
        \\    format("%.#{p}f", v) != want
        \\  end
        \\  bad ||= (0..17).find do |p|
        \\    if r == 0
        \\      want = "#{"-" if neg}0#{"." + "0" * p if p > 0}e+00"
        \\    else
        \\      e = 0
        \\      e -= 1 while Rational(10)**e > r.abs
        \\      e += 1 while Rational(10)**(e + 1) <= r.abs
        \\      n = (r.abs / Rational(10)**(e - p)).round(half: :even)
        \\      if n >= 10**(p + 1)
        \\        e += 1
        \\        n = (r.abs / Rational(10)**(e - p)).round(half: :even)
        \\      end
        \\      d = n.to_s
        \\      want = "#{"-" if neg}#{d[0]}#{"." + d[1..] if p > 0}e#{e < 0 ? "-" : "+"}#{e.abs.to_s.rjust(2, "0")}"
        \\    end
        \\    format("%.#{p}e", v) != want ? -p - 1 : nil
        \\  end
        \\  bad = "%a" if !bad && !Float(format("%a", v)).eql?(v)
        \\  bad = "%.17g" if !bad && !format("%.17g", v).to_f.eql?(v)
        \\  bad ? "#{v.inspect} broke under #{bad.is_a?(Integer) ? (bad < 0 ? "%.#{-bad - 1}e" : "%.#{bad}f") : bad}" : "ok"
        \\else
        \\  "ok"
        \\end
    );
}

test "property: Float rounding agrees with its exact Rational" {
    try run(@src(), .{ .kind = .float },
        \\if v.finite?
        \\  r = v.to_r
        \\  bad = "to_r.to_f" unless r.to_f.eql?(v)
        \\  bad ||= "round" unless v.round == r.round
        \\  bad ||= "round(half: :even)" unless v.round(half: :even) == r.round(half: :even)
        \\  bad ||= "round(half: :down)" unless v.round(half: :down) == r.round(half: :down)
        \\  bad ||= "floor" unless v.floor == r.floor
        \\  bad ||= "ceil" unless v.ceil == r.ceil
        \\  bad ||= "to_i" unless v.to_i == r.truncate
        \\  bad ||= "next_float" unless v.next_float.prev_float.eql?(v) || v == Float::MAX
        \\  bad ? "#{v.inspect} broke under #{bad}" : "ok"
        \\else
        \\  "ok"
        \\end
    );
}

test "property: Integer arithmetic laws hold, Fixnum or bignum" {
    try run(@src(), .{ .kind = .integer, .arity = 3 },
        \\a, b, c = v
        \\bad = "sqrt" if a >= 0 && !((s = Integer.sqrt(a)) ** 2 <= a && a < (s + 1) ** 2)
        \\bad ||= "pow mod" if c != 0 && a.pow(b.abs % 64, c) != (a ** (b.abs % 64)) % c
        \\bad ||= "divmod" if b != 0 && ((q, r = a.divmod(b)) && (q * b + r != a || (r != 0 && (r < 0) != (b < 0)) || r.abs >= b.abs))
        \\bad ||= "gcd" if (g = a.gcd(b)) && ((g != 0 && (a % g != 0 || b % g != 0)) || g < 0)
        \\bad ||= "lcm" if a != 0 && b != 0 && a.lcm(b) != (a * b).abs / a.gcd(b)
        \\bad ||= "digits" if a >= 0 && a.digits(c.abs + 2).reverse.inject(0) { |s, d| s * (c.abs + 2) + d } != a
        \\bad ||= "bit_length" if a.bit_length != (a < 0 ? (-a - 1) : a).to_s(2).sub(/\A0\z/, "").size
        \\bad ||= "[]" if (0..70).any? { |i| a[i] != (a >> i) & 1 }
        \\bad ||= "Rational" if b != 0 && ((r = Rational(a, b)) && (r.numerator * b != a * r.denominator || r.denominator <= 0))
        \\bad ||= "fdiv" if b != 0 && a.abs < 2**53 && b.abs < 2**53 && a.fdiv(b) != a.to_f / b.to_f
        \\bad ||= "to_s" if Integer(a.to_s(c.abs % 35 + 2), c.abs % 35 + 2) != a
        \\bad ? "#{[a, b, c].inspect} broke under #{bad}" : "ok"
    );
}

test "property: split and join undo each other" {
    try run(@src(), .{ .kind = .utf8, .arity = 2 },
        \\s, sep = v
        \\bad = "split" if !sep.empty? && s.split(sep, -1).join(sep) != s
        \\bad ||= "escape" unless s =~ Regexp.new(Regexp.escape(s)) and $~[0] == s
        \\bad ||= "union" unless Regexp.union(s).match?(s)
        \\bad ||= "index" if s.include?(sep) != !s.index(sep).nil?
        \\bad ||= "partition" if (p = s.partition(sep)) && (s.include?(sep) ? p.join != s : p != [s, "", ""])
        \\bad ||= "sub" if !sep.empty? && s.include?(sep) && s.sub(sep) { sep } != s
        \\bad ||= "count" if !sep.empty? && !s.empty? && s.scan(sep).size != s.split(sep, -1).size - 1
        \\bad ? "#{[s, sep].inspect} broke under #{bad}" : "ok"
    );
}

test "property: Hash agrees with an Array of pairs" {
    try run(@src(), .{ .kind = .hash_ops },
        \\h = {}
        \\model = []
        \\bad = nil
        \\v.each do |op, k, x|
        \\  case op
        \\  when :set
        \\    h[k] = x
        \\    i = model.index { |(mk, _)| mk.equal?(k) || mk.eql?(k) }
        \\    i ? model[i][1] = x : model << [k, x]
        \\  when :delete
        \\    got = h.delete(k)
        \\    i = model.index { |(mk, _)| mk.equal?(k) || mk.eql?(k) }
        \\    want = i ? model.delete_at(i)[1] : nil
        \\    bad = "delete returned #{got.inspect}" unless got == want
        \\  when :shift
        \\    got = h.shift
        \\    want = model.shift
        \\    bad = "shift returned #{got.inspect}" unless got.eql?(want)
        \\  when :rehash
        \\    h.rehash
        \\  end
        \\  bad ||= "to_a #{h.to_a.inspect}" unless h.to_a.eql?(model)
        \\  bad ||= "size" unless h.size == model.size
        \\  bad ||= "lookup" unless model.all? { |(mk, mx)| h.key?(mk) && h[mk] == mx }
        \\  break if bad
        \\end
        \\bad ? "#{bad}, want #{model.inspect}" : "ok"
    );
}
