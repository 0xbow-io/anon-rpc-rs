# Changelog

## [Unreleased]

### Added

- An `Inflate` decodes the last 280 bytes of each room in a tail loop with the fast loop's tables, not one symbol at a time, which takes an 18 KB body in http1's 4 to 16 KiB rooms from 858,962 to 791,428 instructions in WebAssembly.
- An `Inflate` decodes the code-length code through its distance table, which takes it from 31,184 to 26,376 bytes natively.
- `WINDOW_BYTES`. `Inflate::inflate` needs only the member's last 32 KiB of output in the vector between calls, so a caller can stream a member through a bounded window.
- `decompress`, which decodes one zlib or gzip member of a whole input under an output cap, and returns the output and the bytes after the member. A stream past the cap is `Error::OutputCap` and a cut one `Error::Truncated`; the output grows by doubling, never past one byte more than the cap.
- `Inflate`, which decodes a member as it arrives: each call takes input, writes at most the room the caller grants into the caller's vector, and returns `Status::StreamEnd` or `Status::Pending`. `produced_bytes` counts its output.
- `Error`, with a variant for each fault zlib reports, raised where zlib raises it, and `Error::message`, zlib's message for it. `Error::ALL` lists the variants.
- The decoder comes from the privacy-pools relayer's `http/inflate.rs`, with the Adler-32 and CRC-32 of its `crypto` crate. On little-endian aarch64 with NEON, the checksums run the relayer's NEON Adler-32 kernel and its kernel on the Armv8 CRC32 instructions. Every other target runs the portable code.
- The `std` feature, on by default, which detects the CRC32 instructions at run time on an aarch64 build that doesn't enable them.
- The `checksums` feature, which makes public the `checksums` module: Adler-32 and CRC-32 with and without the CPU kernels.
- One module, `arch::aarch64`, allows `unsafe`, in three blocks with Kani harnesses. The rest of the crate denies it.
- On a WebAssembly build that enables `simd128`, Adler-32 runs on 128-bit vector instructions, in safe Rust.
- The fast loop decodes up to two literals per table lookup through a pair table, which puts the crate ahead of zlib-rs on gzip under WebAssembly. The portable CRC-32 folds seven lanes of 1,024 bytes at a time.
- Known-answer vectors answered by zlib-rs, a Lean specification that gives every answer, a differential against zlib-rs as a libFuzzer target and a seeded replay, a libFuzzer target and a seeded replay that compare the CPU checksum kernels with the portable code, and a benchmark on a Tor consensus natively and under WebAssembly.
- `fuzz/wasi.mjs`, which runs the known answers and the replays as WebAssembly under Node.js.
