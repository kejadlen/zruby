//! Download one file and check its SHA-256: `fetch <url> <sha256-hex> <out-path>`.
//!
//! For build inputs published as bare files (libhegel's release assets), which
//! `build.zig.zon` cannot pin: Zig's package fetcher only takes archives. The
//! build runs this as a cached step keyed on its arguments, so a file is
//! downloaded once per URL and hash.

const std = @import("std");

pub fn main(init: std.process.Init) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const gpa = arena.allocator();
    const io = init.io;

    var it = try init.minimal.args.iterateAllocator(gpa);
    defer it.deinit();
    _ = it.next();
    const url = it.next() orelse return usage();
    const want_hex = it.next() orelse return usage();
    const out_path = it.next() orelse return usage();

    var client: std.http.Client = .{ .allocator = gpa, .io = io };
    defer client.deinit();

    var body: std.Io.Writer.Allocating = .init(gpa);
    const res = client.fetch(.{ .location = .{ .url = url }, .response_writer = &body.writer }) catch |err| {
        std.debug.print("fetch: downloading {s} failed: {t}\n", .{ url, err });
        return err;
    };
    if (res.status != .ok) {
        std.debug.print("fetch: {s} answered HTTP {d}\n", .{ url, @intFromEnum(res.status) });
        return error.BadStatus;
    }
    const bytes = body.written();

    var digest: [std.crypto.hash.sha2.Sha256.digest_length]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    const got_hex = std.fmt.bytesToHex(digest, .lower);
    if (!std.ascii.eqlIgnoreCase(&got_hex, want_hex)) {
        std.debug.print(
            \\fetch: {s} does not match its pinned hash.
            \\  expected sha256 {s}
            \\  got      sha256 {s}
            \\If the new file is intended, update the hash in build.zig.
            \\
        , .{ url, want_hex, &got_hex });
        return error.HashMismatch;
    }

    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = out_path, .data = bytes });
}

fn usage() error{Usage} {
    std.debug.print("usage: fetch <url> <sha256-hex> <out-path>\n", .{});
    return error.Usage;
}
