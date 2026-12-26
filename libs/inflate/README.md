# inflate-decoder

A decoder of one zlib ([RFC 1950](https://www.rfc-editor.org/rfc/rfc1950)) or gzip ([RFC 1952](https://www.rfc-editor.org/rfc/rfc1952)) member around a deflate stream ([RFC 1951](https://www.rfc-editor.org/rfc/rfc1951)), `no_std` with `alloc` and no dependencies. It reports every fault where zlib does and with zlib's message, and the caller bounds its output: a stream's own claims never size an allocation.

Tor's directory caches answer in `deflate`, which is zlib framing, or `identity`. The Tor client asks for both and decodes the first with this crate.

## Use

`decompress` decodes one member of a whole input, with an output cap in bytes. It returns the output and whatever follows the member:

```rust
use inflate_decoder::{decompress, Error, Wrapper};

// "hello" in one fixed-code block, as zlib writes it.
let stream = [
    0x78, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x06, 0x2c, 0x02, 0x15,
];
let (bytes, rest) = decompress(Wrapper::Zlib, &stream, 64).expect("a stream of 5 bytes");
assert_eq!(bytes, b"hello");
assert!(rest.is_empty());
assert_eq!(decompress(Wrapper::Zlib, &stream, 4), Err(Error::OutputCap));
assert_eq!(decompress(Wrapper::Zlib, &stream[..9], 64), Err(Error::Truncated));
```

The output grows by doubling from 4 KiB, and never past one byte more than the cap. A stream that decodes to more than the cap is `Error::OutputCap`, unless zlib would report a fault first. Input that ends before the member does is `Error::Truncated`.

`Inflate` decodes a member as it arrives. Each call to `Inflate::inflate` takes what it can of the input, advancing the slice past it, and writes at most `room_bytes` more bytes to the output. It returns `Status::StreamEnd` at the end of the member's trailer, leaving any later bytes in the input, and `Status::Pending` when it needs more input or more room:

```rust
use inflate_decoder::{Inflate, Status, Wrapper};

let stream = [
    0x78, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x06, 0x2c, 0x02, 0x15,
];
let mut inflate = Inflate::new(Wrapper::Zlib);
let mut out = Vec::new();
let mut status = Status::Pending;
for piece in stream.chunks(4) {
    let mut input = piece;
    status = inflate.inflate(&mut input, &mut out, 64).expect("a valid stream");
}
assert_eq!(status, Status::StreamEnd);
assert_eq!(out, b"hello");
assert_eq!(inflate.produced_bytes(), 5);
```

The output vector is the decoder's window: a match reads the bytes before it there, so between calls the caller keeps at least the member's last `WINDOW_BYTES` (32 KiB) of output in it, or all of it while it is shorter, and `inflate` asserts as much. A caller that streams the output hands on the bytes before that window and drains them, so the decoder holds 32 KiB and the room, however long the member. Each call reserves exactly `room_bytes`, so a caller that writes into the same vector grows its room geometrically, as `decompress` does. A caller bounds a member by the room it grants and by `produced_bytes`.

Each member decodes on its own. Arti's directory client decodes consecutive zlib members of one response as one body; a caller that wants that starts a new `Inflate` on the bytes after each `StreamEnd`.

## Features

The crate has three features:

- `std`, on by default, detects the Armv8 CRC32 instructions at run time on an aarch64 build that doesn't enable them. Without it, the crate uses only the instructions the build enables.
- `checksums` makes public the `checksums` module, which gives Adler-32 and CRC-32 with and without the CPU kernels. The fuzz targets that compare the two turn it on.
- `fuzz` turns on the fast loop's check that each code takes only held bits. The libFuzzer targets turn it on.

A WebAssembly build that enables `simd128` computes Adler-32 with 128-bit vector instructions.

## Conformance

The decoder gives zlib's verdict on every stream, which the differential in `fuzz/` checks against zlib-rs 0.6.9, a port of zlib's inflate, through flate2 1.1.11. For each stream it compares, call by call with random input pieces and output room, and with the output drained to a random length of at least the window between calls, the bytes each call takes and writes and the status or fault it returns. It also compares `decompress` at a random cap with zlib-rs decoding the whole input in room for one byte more than the cap. zlib-rs has no `Truncated` or `OutputCap`: the oracle reads them as a pass that makes no progress, and as output past the cap. The streams are zlib-rs's at every level, with gzip headers of each optional field, and the same with a bit flipped, a byte replaced, the end cut, random bits after a valid header, any zlib header, a crafted dynamic block header, or the fuzzer's bytes.

zlib's choices where the RFCs leave room are the decoder's too, and the known-answer vectors pin each one:

- An incomplete code is refused, except a literal/length or distance code of one one-bit code. Its other bit pattern is an invalid code.
- A code-length code with no codes stands: each length it decodes reads one bit and is 0.
- A distance code with no codes stands, and a match refuses its distance after one bit. A literal/length code always has a code, for end-of-block.
- The fixed code's literal/length symbols 286 and 287 and distance symbols 30 and 31 are invalid codes.
- A match may reach back to the first byte of the member, and a distance is at most 32768.
- A zlib header with a preset dictionary is `Error::Dictionary`, after its 4 bytes of dictionary ID. A gzip header's CRC-16 is checked when the header has one.

The decoder reads no raw deflate stream, which Tor doesn't send, and no `x-tor-lzma` or `x-zstd`.

## Verification

`lean/` proves the following of the crate's code, extracted with Charon and Aeneas:

- `decompress_spec`: `decompress` gives the specification's output and the bytes after the member, or its fault, for any input and any cap below `isize::MAX`.
- `inflate_fed` and `inflate_fed_ok`: every call of `Inflate::inflate` agrees with the specification over the whole stream and never panics, however the input is split and whatever room each call has. The first call's buffer is empty. Between calls the caller may drop output from the front of its buffer, down to the last `WINDOW_BYTES`.
- `inflate_fed_panic`: a room that would take the buffer past `isize::MAX` bytes panics in `Vec::reserve_exact`, before the call reads a byte.
- `adler32_rfc1950` and `crc32_rfc1952`: the checksums are the RFCs', from the CPU kernels and from the portable code.

The theorems hold on `aarch64`, `x86_64`, `i686` and `armv7`, and on `wasm32` with `simd128`. On the 32-bit targets, where `isize::MAX` is 2^31 - 1, they cover streams and buffers below 2 GiB. They assume that memory allocation succeeds, and that the models of the Arm and WebAssembly instructions in the repository's `lean/arm-a64` and `lean/wasm-simd128` are right. Known answers from real CPUs and from Node.js check those models.

## Checks

- `tests/kat.rs` runs the known answers in `vectors/inflate.txt` through `decompress`, and every case with no cap through `Inflate` in pieces of 1, 7, 64 and 4096 bytes. `vectors/generate.py` writes the cases: zlib's own streams at every level, window, memory level and strategy, with flushes between blocks; gzip headers with each optional field; streams written bit by bit for each fault and each of zlib's choices above; the prefixes of short streams; caps around each stream's length; and mutated streams. zlib-rs answers them through `fuzz/examples/answer.rs`, since the zlib that macOS's Python links reports some faults under other messages.
- `lean/` holds a specification in Lean, written from the RFCs rather than from the Rust, a runner that checks it against every known answer, and the proof that the decoder meets it. The specification reads the input one bit at a time and states where zlib raises each fault, where it stops for output room, and when a truncated stream is `OutputCap` rather than `Truncated`. [Verification](#verification) says what is proved.
- `fuzz/` holds the differential as a libFuzzer target and as a seeded replay that runs each seed twice and checks that the runs agree. Four planted bugs check the comparator: an output byte changed, a count of trailing bytes off by one, a fault renamed, and the cap ignored. Each must fire wherever it is armed. A bug planted in the decoder, a pair table kept from the block before a new dynamic table, must change the output of some seed. The seeds include bodies of fixed-code blocks alone, written by the generator, and bodies flushed into many blocks, each over an alphabet of its own; their blocks are short, or long enough to build the pair table partway through. A second libFuzzer target, `checksums`, compares Adler-32 and CRC-32 from the CPU kernels with the portable code, on any starting value and at each of the first four offsets into the input. `fuzz/examples/checksums.rs` makes the same comparison as a seeded replay, with a planted bit flip that must fire, so that it also runs as WebAssembly, where libFuzzer doesn't.
- `fuzz/wasi.mjs` runs the known answers and both replays as WebAssembly under Node.js, with and without `simd128`. Each replay gives the same digest there as natively.
- Release builds keep every assertion but one: the fast loop's check that each code takes only held bits runs only with the `fuzz` feature. A debug build without it catches the same fault as an overflow in the subtraction that follows. Constant assertions show that a refill always leaves enough bits for the codes that follow it.
- `src/arch/aarch64/proofs.rs` holds Kani harnesses for the `unsafe` blocks, which the [Safety](#safety) section describes.
- Miri runs the known answers through the CPU kernels, and `--cfg inflate_portable` runs them through the portable code alone.

Run them from the repository root:

```sh
cargo test -p inflate-decoder
RUSTFLAGS="--cfg inflate_portable" cargo test -p inflate-decoder
cargo +nightly miri test -p inflate-decoder
bash libs/inflate/lean/check.sh
cargo run --release --manifest-path libs/inflate/fuzz/Cargo.toml --example replay -- --seed 1 --inputs 1000000
cargo run --release --manifest-path libs/inflate/fuzz/Cargo.toml --example checksums -- --seed 1 --inputs 100000
(cd libs/inflate && cargo +nightly fuzz run --fuzz-dir fuzz differential)
(cd libs/inflate && cargo +nightly fuzz run --fuzz-dir fuzz checksums -- -max_len=40000 -len_control=0)
(cd libs/inflate && cargo kani)
```

To run the known answers and the checksum replay as WebAssembly with `simd128`, from the repository root:

```sh
RUSTFLAGS="-C target-feature=+simd128" cargo test -p inflate-decoder --release --target wasm32-wasip1 \
  --config "target.wasm32-wasip1.runner=['node','--no-warnings','$PWD/libs/inflate/fuzz/wasi.mjs']"
(cd libs/inflate/fuzz && RUSTFLAGS="-C target-feature=+simd128" cargo build --release --example checksums --target wasm32-wasip1 \
  && node wasi.mjs target/wasm32-wasip1/release/examples/checksums.wasm --seed 1 --inputs 100000)
```

## Speed and memory

`bench/` times the decoder and zlib-rs 0.6.9 on a Tor microdescriptor consensus, and counts the peak heap of each. It compresses the consensus with zlib at levels 1, 6 and 9, and with gzip at level 6. Each round runs every decoder once, in turn, and the bench reports the median and the minimum of 41 rounds:

```sh
cargo run --release --manifest-path libs/inflate/bench/Cargo.toml -- CONSENSUS_PATH
```

Replace `CONSENSUS_PATH` with the path to a consensus. The decoders are:

- `decompress`, on the whole stream.
- `Inflate`, fed 16 KiB pieces into one vector. A call grants the vector's spare capacity when that is at least 64 KiB, and otherwise grows the vector to the next power of two above 64 KiB more than its length.
- zlib-rs's `Decompress` through flate2, on the whole stream into a vector that doubles from 4 KiB.

The machine was an Apple M5 Max with 128 GiB, and the input that day's consensus of 3,594,933 bytes. On 2026-12-19, natively on arm64 at a load average near 11, the medians were:

| Stream | Compressed bytes | `decompress` ms | `Inflate` ms | zlib-rs ms |
| --- | --- | --- | --- | --- |
| zlib level 1 | 1,183,027 | 2.587 | 2.581 | 2.831 |
| zlib level 6 | 879,320 | 2.232 | 2.219 | 2.690 |
| zlib level 9 | 872,818 | 2.447 | 2.425 | 2.749 |
| gzip level 6 | 879,332 | 2.277 | 2.267 | 2.983 |

Given a decoder, a stream and a count, the bench instead decodes that stream the given number of times and exits, so `/usr/bin/time -l` can count retired instructions. Run it with a count of zero and of `N`, and divide the difference by `N`:

```sh
/usr/bin/time -l libs/inflate/bench/target/release/consensus CONSENSUS_PATH ours zlib6 20
```

The decoder is `ours` or `theirs`, and the stream `zlib1`, `zlib6`, `zlib9` or `gzip6`. On 2026-12-20, at load averages from 11 to 24, the instructions per decode were:

| Stream | Ours at `opt-level` 3 | zlib-rs at 3 | Ours at `z` | zlib-rs at `z` |
| --- | --- | --- | --- | --- |
| zlib level 1 | 23,606,267 | 30,802,692 | 61,223,123 | 47,762,497 |
| zlib level 6 | 27,740,782 | 29,522,444 | 63,290,382 | 44,876,891 |
| zlib level 9 | 28,972,217 | 29,467,424 | 66,173,387 | 44,960,532 |
| gzip level 6 | 28,050,051 | 41,381,009 | 63,658,147 | 99,244,874 |

anon-rpc's release build uses `z` for every crate it doesn't list for 3. At `z`, LLVM leaves the bit buffer's refill, the table lookups and the match copy out of line. It also keeps the loops with a constant trip count rolled and outlines repeated sequences into calls, so the decoder loses every zlib stream. The crate needs `opt-level = 3`, and the release profile's `[profile.release.package]` table in the root `Cargo.toml` file sets it for `inflate-decoder`.

To run the bench as WebAssembly, build it for `wasm32-wasip1` and run it under Node.js:

```sh
cargo build --release --manifest-path libs/inflate/bench/Cargo.toml --target wasm32-wasip1
node libs/inflate/bench/wasi.mjs libs/inflate/bench/target/wasm32-wasip1/release/consensus.wasm CONSENSUS_PATH
```

Under Node.js 24 on the same machine, at a load average near 10, the medians were:

| Stream | `decompress` ms | `Inflate` ms | zlib-rs ms |
| --- | --- | --- | --- |
| zlib level 1 | 3.804 | 3.904 | 4.333 |
| zlib level 6 | 3.319 | 3.310 | 4.231 |
| zlib level 9 | 3.505 | 3.489 | 4.245 |
| gzip level 6 | 3.405 | 3.398 | 3.916 |

With both crates built for `simd128`, in the same session, the medians were:

| Stream | `decompress` ms | `Inflate` ms | zlib-rs ms |
| --- | --- | --- | --- |
| zlib level 1 | 3.585 | 3.583 | 3.748 |
| zlib level 6 | 2.922 | 2.914 | 3.457 |
| zlib level 9 | 3.132 | 3.106 | 3.501 |
| gzip level 6 | 3.395 | 3.447 | 3.893 |

The peak heap is 6,291,456 bytes for both of the crate's decoders and 6,338,944 bytes for zlib-rs natively, or 6,338,816 bytes under wasm. `decompress` holds nothing on the heap but its output, which ends in a vector of 4 MiB grown from 2 MiB. zlib-rs reads into a vector that grows the same way and keeps its 32 KiB window and state on the heap too, 47,488 bytes in all natively. An `Inflate` is 26,376 bytes natively, 16 KiB of it the pair table, and lives where the caller puts it. It decodes a dynamic block's code-length code through the distance table, which it builds only after the code lengths, so it keeps no third table.

The fast loop reads literals through a pair table of 4,096 entries, indexed by the next 12 bits of input. Each entry holds one literal, or two whose codes fit in those 12 bits together. The loop takes up to four entries, so up to eight literals, from each 64-bit refill of the bit buffer. Building the pair table costs about 100,000 instructions, more than a short block saves with it, so a block builds it only after it has written `PAIRS_AFTER_BYTES`, 8,192 bytes, or at its start when the block before it wrote that much. Until then the block decodes up to four literals per refill from its code's table. Small answers, which arrive as one short block, never build it: a 225-byte answer decodes in about 11,000 instructions against flate2's 17,000. Some literal/length codes pair no literals: the fixed code's literals take 8 or 9 bits. Those decode up to four literals per refill from the code's table of 1,024 entries. Each entry keeps its code length in its low bits, so one shift drops the bits a code used. The low 10 bits of input index the code's table, with no mask kept per code. A complete code writes every entry of that table, so a build marks entries for the slow path first only for an incomplete code. The fixed code's literal/length and distance tables are built at compile time and copied in, which adds 9.5 KB of constants. A code-length code has codes of at most 7 bits, so its build writes only the table's first 128 entries, and its lookup takes the low 7 bits of input. The loop copies a match at least 16 bytes back in 16-byte chunks. The loop is a function of its own, so a WebAssembly engine that compiles a function again once it runs hot replaces the loop on its next call. A match in the loop can write 272 bytes past its stop, so the loop stops 280 bytes short of the room's end. A tail loop decodes the rest of the room with the same bit buffer and tables, up to four literals per refill, and cuts a match at the room's end, leaving the rest of it for the next call. Before it, those last bytes of each call went through the slow path one symbol at a time, which cost about 30,000 instructions a call: an 18 KB body decoded in 4 KiB rooms took 34% more instructions than in one room.

The portable CRC-32 folds seven lanes of 1,024 bytes at a time, then three lanes of 512 bytes, then words and bytes. The lanes run independently, so a CPU or a WebAssembly engine overlaps their table lookups.

The `checksums` binary of `bench/` times the checksums on their own against zlib-rs 0.6.9, `crc32fast` 1.5.6, which flate2 computes gzip's CRC-32 with, and `adler2` 2.0.1, the Adler-32 of `miniz_oxide`. Each round times every implementation once on each length, and the bench reports the best and the median of 21 rounds:

```sh
cargo run --release --manifest-path libs/inflate/bench/Cargo.toml --bin checksums
```

On the same machine on 2026-12-20, natively on arm64 at a load average near 7, the best times in nanoseconds were:

| Checksum | Bytes | `inflate-decoder` | zlib-rs | `crc32fast` or `adler2` |
| --- | ---: | ---: | ---: | ---: |
| CRC-32 | 64 | 7.5 | 7.0 | 10.3 |
| CRC-32 | 509 | 50.0 | 46.5 | 23.1 |
| CRC-32 | 16,384 | 596.3 | 1,452.3 | 158.3 |
| CRC-32 | 1,048,576 | 34,794.2 | 31,583.3 | 9,944.0 |
| Adler-32 | 64 | 6.7 | 22.5 | 12.2 |
| Adler-32 | 509 | 11.8 | 32.0 | 64.4 |
| Adler-32 | 16,384 | 343.6 | 396.5 | 1,828.3 |
| Adler-32 | 1,048,576 | 21,946.6 | 24,894.5 | 124,641.9 |

Adler-32, which a zlib stream ends with, is the fastest of the three at every length. CRC-32, which a gzip stream ends with, runs at about 28 GiB/s on the CRC32 instructions in three lanes, against about 97 GiB/s for `crc32fast`, which folds 16-byte lanes with carry-less multiplies (PMULL) from 64 bytes on. The CRC-32 kernel is the relayer's.

## Safety

The crate denies `unsafe` code, `unsafe_op_in_unsafe_fn`, `clippy::missing_safety_doc`, `clippy::multiple_unsafe_ops_per_block` and `clippy::undocumented_unsafe_blocks`. One module, `arch::aarch64`, allows `unsafe` behind a safe API. It holds the relayer's NEON Adler-32 kernel and its CRC-32 kernel on the Armv8 CRC32 instructions, and builds only for little-endian aarch64 with NEON. The module has three `unsafe` blocks, each one operation with a `// SAFETY:` comment, and no `unsafe fn`:

- A call to the CRC-32 kernel, after the build enables the CRC32 instructions or the CPU reports them.
- A call to the Adler-32 kernel, which enables NEON alone. The module builds only where the target enables NEON.
- A `vld1q_u8` load of 16 bytes from a `&[u8; 16]`.

A second module, `arch::wasm32`, holds the `simd128` Adler-32 kernel and has no `unsafe`. The intrinsics of `core::arch::wasm32` are safe to call where the build enables `simd128`, and the kernel builds each vector from a slice. Every other target, and any build with `--cfg inflate_portable`, uses the portable code, which is safe Rust. The match copy is safe Rust too: it writes whole chunks into slack bytes past the output, which it zeroes first, and asserts that each copy stays within the bytes it readied.

The Kani harnesses run the CRC-32 kernel on any input of up to 63 bytes, and on any input of 1,551 bytes: one block of three 512-byte lanes, then words and bytes. They run the Adler-32 kernel on any input of up to 127 bytes, three 32-byte blocks and a tail, and the load on any 16 bytes. No call panics or reads out of bounds, whatever the instructions return, and the load returns the bytes it was given. Kani has no model of some NEON intrinsics and reports the defined wrap of a lane as an overflow. So the harnesses stub each with any value, as they do the CRC32 instructions and the CPU check. Those values reach only registers and the checksum, and no address or branch depends on them. Miri runs the known answers through both kernels.

Natively, in the same session as the first table of [Speed and memory](#speed-and-memory), a build with `--cfg inflate_portable`, which leaves out the kernels, took these medians:

| Stream | Portable `decompress` ms | With the kernels ms | zlib-rs ms |
| --- | --- | --- | --- |
| zlib level 1 | 2.917 | 2.587 | 2.853 |
| zlib level 6 | 2.543 | 2.232 | 2.717 |
| zlib level 9 | 2.791 | 2.447 | 2.782 |
| gzip level 6 | 2.613 | 2.277 | 2.991 |

The zlib-rs column comes from the portable run, which interleaved it with the portable decoder. The kernels take 11 to 13 percent off the portable decoder's time on every stream, and without them the crate is slower than zlib-rs at level 1 and level 9.

Two designs stay out of the crate:

- WebAssembly's `simd128` has no carry-less multiply, so CRC-32 can't fold 16 bytes at a time there as it does with the Armv8 or x86 instructions. V8 compiles a 64-bit lane multiply, `i64x2.mul`, to seven Arm instructions, and a carry-less multiply built from it costs more per 16 bytes than the seven scalar lanes do.
- The output vector's new room is zeroed before the decoder writes it. Skipping that with `Vec::spare_capacity_mut` and `set_len` needs an `unsafe` block whose precondition, that the decoder wrote every byte up to its position, spans the whole decoder, which no Kani harness can bound. The crate keeps the zeroing.

## Origin

The decoder comes from the privacy-pools relayer's `http/inflate.rs`, with the Adler-32 and CRC-32 of the relayer's `crypto` crate. The crate keeps the relayer's portable code, its NEON Adler-32 kernel, and its CRC-32 kernel on the Armv8 CRC32 instructions with their run-time detection. This crate adds the Kani harnesses, which the relayer lacks.

## License

MIT or Apache-2.0, at your option.
