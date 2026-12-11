//! Property-based tests, on libhegel (https://hegel.dev).
//!
//! `check` runs a property many times on generated inputs. When it fails,
//! libhegel shrinks the input to a minimal one, and the test fails with the
//! property's own error and prints the values the minimal case drew:
//!
//!     test "addition commutes" {
//!         try hegel.check(@src(), .{}, {}, struct {
//!             fn prop(_: void, tc: *hegel.TestCase) !void {
//!                 const a = try tc.int(i32, -1000, 1000);
//!                 const b = try tc.int(i32, -1000, 1000);
//!                 try tc.expectEqual(a + b, b + a);
//!             }
//!         }.prop);
//!     }
//!
//! A property fails by returning an error. Use `TestCase.expectEqual`, or
//! return an error after a `TestCase.note`, rather than `std.testing.expect*`:
//! those print on every failing run, and shrinking runs many. A panic aborts
//! the whole test binary and cannot be shrunk.
//!
//! Settings come from libhegel's profiles: on a CI server (`CI` and similar
//! are set) runs are derandomized and keep no database; elsewhere failures
//! are saved under `.hegel/` and replayed first next time. `HEGEL_TEST_CASES`,
//! `HEGEL_SEED`, `HEGEL_VERBOSITY` and the other `HEGEL_*` variables override
//! them.
//!
//! libhegel is linked only where it publishes a prebuilt library (see
//! `libhegelAsset` in build.zig). Elsewhere `check` skips the test.

const std = @import("std");
const build_options = @import("build_options");

pub const available = build_options.have_hegel;
const c = if (available) @import("hegel_c") else struct {};

pub const Settings = struct {
    /// Valid test cases to run before the property holds. Null keeps the
    /// profile's (100 unless `HEGEL_TEST_CASES` says otherwise).
    test_cases: ?u64 = null,
    /// Print the minimal failing case. Off only for a property expected to
    /// fail, such as this file's own tests.
    report: bool = true,
};

pub const TestCase = struct {
    ctx: *c.hegel_context_t,
    tc: *c.hegel_test_case_t,
    /// Freed when the test case ends.
    arena: std.mem.Allocator,
    wants_output: bool,
    /// Print each drawn value with a failure. Turn off for a property that
    /// draws too many to read, and `note` a summary instead.
    note_draws: bool = true,
    draws: usize = 0,

    /// The engine ran out of choices for this test case, or the property
    /// rejected its input. Return either unchanged; `check` handles both.
    pub const Error = error{ StopTest, Rejected };

    /// An integer in `[min, max]`, inclusive.
    pub fn int(self: *TestCase, comptime T: type, min: T, max: T) Error!T {
        const v: T = if (std.math.minInt(T) >= std.math.minInt(i64) and std.math.maxInt(T) <= std.math.maxInt(i64)) v: {
            var out: i64 = undefined;
            try self.call(c.hegel_generate_integer(self.ctx, self.tc, min, max, &out));
            break :v @intCast(out);
        } else try self.bigInt(T, min, max);
        self.noteDraw("{d}", .{v});
        return v;
    }

    fn bigInt(self: *TestCase, comptime T: type, min: T, max: T) Error!T {
        // Two's complement, little-endian, one bit wider than T so an unsigned
        // maximum keeps its sign, rounded up to whole bytes.
        const W = @Int(.signed, (@bitSizeOf(T) + 8) / 8 * 8);
        var lo: [@bitSizeOf(W) / 8]u8 = undefined;
        var hi: [@bitSizeOf(W) / 8]u8 = undefined;
        var out: [@bitSizeOf(W) / 8]u8 = undefined;
        std.mem.writeInt(W, &lo, min, .little);
        std.mem.writeInt(W, &hi, max, .little);
        var out_len: usize = undefined;
        try self.call(c.hegel_generate_integer_big(self.ctx, self.tc, &lo, lo.len, &hi, hi.len, &out, out.len, &out_len));
        return @intCast(std.mem.readInt(W, &out, .little));
    }

    pub fn boolean(self: *TestCase) Error!bool {
        var out: bool = undefined;
        try self.call(c.hegel_generate_boolean(self.ctx, self.tc, 0.5, false, false, &out));
        self.noteDraw("{}", .{out});
        return out;
    }

    /// Between `min_len` and `max_len` bytes, owned by `arena`.
    pub fn bytes(self: *TestCase, min_len: usize, max_len: usize) (Error || error{OutOfMemory})![]u8 {
        var res: c.hegel_generate_bytes_result_t = undefined;
        try self.call(c.hegel_generate_bytes(self.ctx, self.tc, min_len, max_len, &res));
        defer c.hegel_generate_bytes_result_free(res);
        const out = try self.arena.dupe(u8, res.data[0..res.len]);
        self.noteDraw("{x}", .{out});
        return out;
    }

    /// Reject this input: it is outside what the property is about. Prefer
    /// drawing in range to rejecting, which the engine has to work around.
    pub fn assume(_: *TestCase, cond: bool) error{Rejected}!void {
        if (!cond) return error.Rejected;
    }

    /// Print a line with the failure report, as the draws are.
    pub fn note(self: *TestCase, comptime fmt: []const u8, args: anytype) void {
        if (!self.wants_output) return;
        const text = std.fmt.allocPrint(self.arena, fmt, args) catch return;
        _ = c.hegel_note(self.ctx, self.tc, str(text));
    }

    /// `std.testing.expectEqual`, but quiet until the failure is reported.
    pub fn expectEqual(self: *TestCase, expected: anytype, actual: @TypeOf(expected)) error{TestExpectedEqual}!void {
        if (std.meta.eql(expected, actual)) return;
        self.note("expected {any}, found {any}", .{ expected, actual });
        return error.TestExpectedEqual;
    }

    fn noteDraw(self: *TestCase, comptime fmt: []const u8, args: anytype) void {
        self.draws += 1;
        if (!self.note_draws) return;
        self.note("draw_{d} = " ++ fmt, .{self.draws} ++ args);
    }

    fn call(self: *TestCase, rc: c.hegel_result_t) Error!void {
        switch (rc) {
            c.HEGEL_OK => {},
            c.HEGEL_E_STOP_TEST => return error.StopTest,
            else => std.debug.panic("libhegel draw failed: rc={d}: {s}", .{ rc, lastError(self.ctx) }),
        }
    }
};

/// Run `prop(context, tc)` on generated test cases until it fails or the
/// budget is spent. On failure, prints the minimal counterexample and returns
/// the error `prop` returned for it.
pub fn check(
    /// The calling test's `@src()`, which names the property.
    comptime src: std.builtin.SourceLocation,
    settings: Settings,
    context: anytype,
    comptime prop: fn (@TypeOf(context), *TestCase) anyerror!void,
) anyerror!void {
    if (!available) return error.SkipZigTest;

    const ctx = c.hegel_context_new() orelse return error.OutOfMemory;
    defer _ = c.hegel_context_free(ctx);

    var s: ?*c.hegel_settings_t = null;
    try ok(ctx, c.hegel_settings_new(ctx, &s));
    defer _ = c.hegel_settings_free(ctx, s);
    // The calling test keys the database, so each property replays only its
    // own saved failures.
    const key = src.file ++ ":" ++ src.fn_name;
    try ok(ctx, c.hegel_settings_set_database_key(ctx, s, &str(key)));
    try ok(ctx, c.hegel_settings_set_test_location(ctx, s, str(src.file), src.line, str(src.module), str(src.fn_name)));
    if (settings.test_cases) |n| try ok(ctx, c.hegel_settings_set_test_cases(ctx, s, n));

    var run: ?*c.hegel_run_t = null;
    try ok(ctx, c.hegel_run_start(ctx, s, c.hegel_output_stderr, null, &run));
    defer _ = c.hegel_run_free(ctx, run);

    var arena_state = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    // The error of the last failing case the engine reported on, per the
    // `hegel_test_case_wants_output` contract: that is the one it shows.
    var reported: anyerror = error.PropertyFailed;

    while (true) {
        var tc_ptr: ?*c.hegel_test_case_t = null;
        try ok(ctx, c.hegel_next_test_case(ctx, run, &tc_ptr));
        const handle = tc_ptr orelse break;
        defer _ = c.hegel_test_case_free(ctx, handle);
        defer _ = arena_state.reset(.retain_capacity);

        var wants_output = false;
        try ok(ctx, c.hegel_test_case_wants_output(ctx, handle, &wants_output));
        var tc: TestCase = .{ .ctx = ctx, .tc = handle, .arena = arena_state.allocator(), .wants_output = wants_output };

        if (prop(context, &tc)) {
            try ok(ctx, c.hegel_mark_complete(ctx, handle, c.HEGEL_STATUS_VALID, null, null, null));
        } else |err| switch (err) {
            error.StopTest => try ok(ctx, c.hegel_mark_complete(ctx, handle, c.HEGEL_STATUS_OVERRUN, null, null, null)),
            error.Rejected => try ok(ctx, c.hegel_mark_complete(ctx, handle, c.HEGEL_STATUS_INVALID, null, null, null)),
            else => {
                // Failures group by origin, so an error name is one bug.
                const summary = str(@errorName(err));
                try ok(ctx, c.hegel_mark_complete(ctx, handle, c.HEGEL_STATUS_INTERESTING, &summary, &summary, &summary));
                if (wants_output) reported = err;
            },
        }
    }

    var result: ?*c.hegel_run_result_t = null;
    try ok(ctx, c.hegel_run_result(ctx, run, &result));
    defer _ = c.hegel_run_result_free(ctx, result);
    var status: c.hegel_run_status_t = undefined;
    try ok(ctx, c.hegel_run_result_status(ctx, result, &status));
    switch (status) {
        c.HEGEL_RUN_STATUS_PASSED => return,
        c.HEGEL_RUN_STATUS_FAILED => {
            if (settings.report) reportFailures(ctx, result.?);
            return reported;
        },
        else => {
            var msg: ?*const c.hegel_string_t = null;
            try ok(ctx, c.hegel_run_result_error(ctx, result, &msg));
            std.debug.print("hegel: {s} could not run: {s}\n", .{ key, if (msg) |m| slice(m.*) else "unknown error" });
            return error.PropertyErrored;
        },
    }
}

fn reportFailures(ctx: *c.hegel_context_t, result: *c.hegel_run_result_t) void {
    var n: usize = 0;
    _ = c.hegel_run_result_failure_count(ctx, result, &n);
    for (0..n) |i| {
        var f: ?*c.hegel_failure_t = null;
        if (c.hegel_run_result_failure(ctx, result, i, &f) != c.HEGEL_OK) continue;
        defer _ = c.hegel_failure_free(ctx, f);
        var origin: c.hegel_string_t = undefined;
        var output: ?*const c.hegel_string_t = null;
        var blob: ?*const c.hegel_string_t = null;
        _ = c.hegel_failure_origin(ctx, f, &origin);
        _ = c.hegel_failure_output(ctx, f, &output);
        _ = c.hegel_failure_reproduction_blob(ctx, f, &blob);
        std.debug.print("\nproperty failed with error.{s}, minimal case:\n", .{slice(origin)});
        if (output) |o| std.debug.print("{s}\n", .{slice(o.*)});
        if (blob) |b| std.debug.print("reproduce blob: {s}\n", .{slice(b.*)});
    }
}

fn ok(ctx: *c.hegel_context_t, rc: c.hegel_result_t) !void {
    if (rc == c.HEGEL_OK) return;
    std.debug.print("libhegel call failed: rc={d}: {s}\n", .{ rc, lastError(ctx) });
    return error.HegelFailed;
}

fn lastError(ctx: *c.hegel_context_t) []const u8 {
    return slice(c.hegel_context_last_error(ctx));
}

fn str(s: []const u8) c.hegel_string_t {
    return .{ .data = if (s.len == 0) null else s.ptr, .len = s.len };
}

fn slice(s: c.hegel_string_t) []const u8 {
    return if (s.len == 0) "" else s.data[0..s.len];
}

test "a passing property passes" {
    try check(@src(), .{}, {}, struct {
        fn prop(_: void, tc: *TestCase) !void {
            const a = try tc.int(i32, -1000, 1000);
            const b = try tc.int(i32, -1000, 1000);
            try tc.expectEqual(a + b, b + a);
        }
    }.prop);
}

test "a failing property shrinks to its minimal case and returns its error" {
    if (!available) return error.SkipZigTest;
    const Seen = struct { reported: ?u64 = null };
    var seen: Seen = .{};
    const err = check(@src(), .{ .report = false }, &seen, struct {
        fn prop(s: *Seen, tc: *TestCase) !void {
            const n = try tc.int(u64, 0, std.math.maxInt(u64));
            if (n < 1000) return;
            if (tc.wants_output) s.reported = n;
            return error.TooBig;
        }
    }.prop);
    try std.testing.expectError(error.TooBig, err);
    try std.testing.expectEqual(@as(?u64, 1000), seen.reported);
}
