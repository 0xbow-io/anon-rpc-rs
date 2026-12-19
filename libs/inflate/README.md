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

The output vector is the decoder's window: a match reads the bytes before it there, so the caller keeps every byte the member has produced in it, and `inflate` asserts as much. Each call reserves exactly `room_bytes`, so a caller that writes into the same vector grows its room geometrically, as `decompress` does. A caller bounds a member by the room it grants and by `produced_bytes`.

Each member decodes on its own. Arti's directory client decodes consecutive zlib members of one response as one body; a caller that wants that starts a new `Inflate` on the bytes after each `StreamEnd`.

## Features

The crate has two features:

- `std`, on by default, detects the Armv8 CRC32 instructions at run time on an aarch64 build that doesn't enable them. Without it, the crate uses only the instructions the build enables.
- `checksums` makes public the `checksums` module, which gives Adler-32 and CRC-32 with and without the CPU kernels. The fuzz target that compares the two turns it on.

## Conformance

The decoder gives zlib's verdict on every stream, which the differential in `fuzz/` checks against zlib-rs 0.6.9, a port of zlib's inflate, through flate2 1.1.11. For each stream it compares, call by call with random input pieces and output room, the bytes each call takes and writes and the status or fault it returns. It also compares `decompress` at a random cap with zlib-rs decoding the whole input in room for one byte more than the cap. zlib-rs has no `Truncated` or `OutputCap`: the oracle reads them as a pass that makes no progress, and as output past the cap. The streams are zlib-rs's at every level, with gzip headers of each optional field, and the same with a bit flipped, a byte replaced, the end cut, random bits after a valid header, any zlib header, a crafted dynamic block header, or the fuzzer's bytes.

zlib's choices where the RFCs leave room are the decoder's too, and the known-answer vectors pin each one:

- An incomplete code is refused, except a literal/length or distance code of one one-bit code. Its other bit pattern is an invalid code.
- A code-length code with no codes stands: each length it decodes reads one bit and is 0.
- A distance code with no codes stands, and a match refuses its distance after one bit. A literal/length code always has a code, for end-of-block.
- The fixed code's literal/length symbols 286 and 287 and distance symbols 30 and 31 are invalid codes.
- A match may reach back to the first byte of the member, and a distance is at most 32768.
- A zlib header with a preset dictionary is `Error::Dictionary`, after its 4 bytes of dictionary ID. A gzip header's CRC-16 is checked when the header has one.

The decoder reads no raw deflate stream, which Tor doesn't send, and no `x-tor-lzma` or `x-zstd`.

## Checks

- `tests/kat.rs` runs the known answers in `vectors/inflate.txt` through `decompress`, and every case with no cap through `Inflate` in pieces of 1, 7, 64 and 4096 bytes. `vectors/generate.py` writes the cases: zlib's own streams at every level, window, memory level and strategy, with flushes between blocks; gzip headers with each optional field; streams written bit by bit for each fault and each of zlib's choices above; the prefixes of short streams; caps around each stream's length; and mutated streams. zlib-rs answers them through `fuzz/examples/answer.rs`, since the zlib that macOS's Python links reports some faults under other messages.
- `lean/` holds a specification in Lean, written from the RFCs rather than from the Rust, and a runner that checks it against every known answer. It reads the input one bit at a time and states where zlib raises each fault, where it stops for output room, and when a truncated stream is `OutputCap` rather than `Truncated`. It states no theorem yet.
- `fuzz/` holds the differential as a libFuzzer target and as a seeded replay that runs each seed twice and checks that the runs agree. Four planted bugs check the comparator: an output byte changed, a count of trailing bytes off by one, a fault renamed, and the cap ignored. Each must fire wherever it is armed. A second libFuzzer target, `checksums`, compares Adler-32 and CRC-32 from the CPU kernels with the portable code, on any starting value and at each of the first four offsets into the input.
- Release builds keep every assertion but one. The fast loop's check that each code takes only held bits slowed wasm decoding by a few percent, so it sits behind the `fuzz` feature, which the libFuzzer targets turn on; a debug build still catches the same fault as an overflow in the subtraction that follows. Constant assertions show that a refill always leaves enough bits for the codes that follow it.
- `src/arch/aarch64/proofs.rs` holds Kani harnesses for the `unsafe` blocks, which the [Safety](#safety) section describes.
- Miri runs the known answers through the CPU kernels, and `--cfg inflate_portable` runs them through the portable code alone.

Run them from the repository root:

```sh
cargo test -p inflate-decoder
RUSTFLAGS="--cfg inflate_portable" cargo test -p inflate-decoder
cargo +nightly miri test -p inflate-decoder
bash libs/inflate/lean/check.sh
cargo run --release --manifest-path libs/inflate/fuzz/Cargo.toml --example replay -- --seed 1 --inputs 1000000
(cd libs/inflate && cargo +nightly fuzz run --fuzz-dir fuzz differential)
(cd libs/inflate && cargo +nightly fuzz run --fuzz-dir fuzz checksums -- -max_len=20000)
(cd libs/inflate && cargo kani)
```

## Speed and memory

`bench/` times the decoder and zlib-rs 0.6.9 on a Tor microdescriptor consensus, and counts the peak heap of each. It compresses the consensus with zlib at levels 1, 6 and 9, and with gzip at level 6. Each round runs every decoder once, in turn, and the bench reports the median and the minimum of 41 rounds. The target is for `decompress` and `Inflate` to beat zlib-rs in time and peak heap on every stream, natively and as WebAssembly:

```sh
cargo run --release --manifest-path libs/inflate/bench/Cargo.toml -- CONSENSUS_PATH
```

Replace `CONSENSUS_PATH` with the path to a consensus. The decoders are:

- `decompress`, on the whole stream.
- `Inflate`, fed 16 KiB pieces into one vector. A call grants the vector's spare capacity when that is at least 64 KiB, and otherwise grows the vector to the next power of two above 64 KiB more than its length.
- zlib-rs's `Decompress` through flate2, on the whole stream into a vector that doubles from 4 KiB.

The machine was an Apple M5 Max with 128 GiB, and the input that day's consensus of 3,594,933 bytes. On 2026-12-19, natively on arm64 at a load average near 9, the medians were:

| Stream | Compressed bytes | `decompress` ms | `Inflate` ms | zlib-rs ms |
| --- | --- | --- | --- | --- |
| zlib level 1 | 1,183,027 | 2.632 | 2.630 | 2.940 |
| zlib level 6 | 879,320 | 2.471 | 2.472 | 2.792 |
| zlib level 9 | 872,818 | 2.595 | 2.541 | 2.790 |
| gzip level 6 | 879,332 | 2.513 | 2.488 | 3.019 |

To run the bench as WebAssembly, build it for `wasm32-wasip1` and run it under Node.js:

```sh
cargo build --release --manifest-path libs/inflate/bench/Cargo.toml --target wasm32-wasip1
node libs/inflate/bench/wasi.mjs libs/inflate/bench/target/wasm32-wasip1/release/consensus.wasm CONSENSUS_PATH
```

Under Node.js 24 on the same machine, at a load average near 10, the medians were:

| Stream | `decompress` ms | `Inflate` ms | zlib-rs ms |
| --- | --- | --- | --- |
| zlib level 1 | 4.120 | 4.091 | 4.384 |
| zlib level 6 | 3.920 | 4.067 | 4.227 |
| zlib level 9 | 4.125 | 4.024 | 4.312 |
| gzip level 6 | 4.177 | 4.207 | 3.987 |

zlib-rs keeps the lead on gzip under wasm. There the crate's decode loop runs a few percent slower than zlib-rs's. On zlib streams its Adler-32, which takes half of zlib-rs's time, makes up the gap. On gzip streams its CRC-32 is only slightly faster than zlib-rs's, which leaves the gap open.

The peak heap is 6,291,456 bytes for both of the crate's decoders and 6,338,944 bytes for zlib-rs natively, or 6,338,816 bytes under wasm. `decompress` holds nothing on the heap but its output, which ends in a vector of 4 MiB grown from 2 MiB. zlib-rs reads into a vector that grows the same way and keeps its 32 KiB window and state on the heap too.

The fast loop decodes up to four literals from each 64-bit refill of the bit buffer. Each table entry keeps its code length in its low bits, so one shift drops the bits a code used. The loop copies a match at least 16 bytes back in 16-byte chunks. The loop is a function of its own, so a WebAssembly engine that compiles a function again once it runs hot replaces the loop on its next call.

## Safety

The crate denies `unsafe` code, `unsafe_op_in_unsafe_fn`, `clippy::missing_safety_doc`, `clippy::multiple_unsafe_ops_per_block` and `clippy::undocumented_unsafe_blocks`. One module, `arch::aarch64`, allows `unsafe` behind a safe API. It holds the relayer's NEON Adler-32 kernel and its CRC-32 kernel on the Armv8 CRC32 instructions, and builds only for little-endian aarch64 with NEON. The module has three `unsafe` blocks, each one operation with a `// SAFETY:` comment, and no `unsafe fn`:

- A call to the CRC-32 kernel, after the build enables the CRC32 instructions or the CPU reports them.
- A call to the Adler-32 kernel, which enables NEON alone. The module builds only where the target enables NEON.
- A `vld1q_u8` load of 16 bytes from a `&[u8; 16]`.

Every other target, and any build with `--cfg inflate_portable`, uses the portable code, which is safe Rust. The match copy is safe Rust too: it writes whole chunks into slack bytes past the output, which it zeroes first, and asserts that each copy stays within the bytes it readied.

The Kani harnesses run the CRC-32 kernel on any input of up to 63 bytes, and on any input of 1,551 bytes: one block of three 512-byte lanes, then words and bytes. They run the Adler-32 kernel on any input of up to 127 bytes, three 32-byte blocks and a tail, and the load on any 16 bytes. No call panics or reads out of bounds, whatever the instructions return, and the load returns the bytes it was given. Kani has no model of some NEON intrinsics and reports the defined wrap of a lane as an overflow. So the harnesses stub each with any value, as they do the CRC32 instructions and the CPU check. Those values reach only registers and the checksum, and no address or branch depends on them. Miri runs the known answers through both kernels.

The kernels earn their `unsafe`. Natively, in the same session as the first table of [Speed and memory](#speed-and-memory), a build with `--cfg inflate_portable` took these medians:

| Stream | Portable `decompress` ms | With the kernels ms | zlib-rs ms |
| --- | --- | --- | --- |
| zlib level 1 | 2.889 | 2.632 | 2.857 |
| zlib level 6 | 2.794 | 2.471 | 2.760 |
| zlib level 9 | 2.897 | 2.595 | 2.808 |
| gzip level 6 | 3.389 | 2.513 | 3.035 |

The zlib-rs column comes from the portable run, which interleaved it with the portable decoder. Without the kernels, the crate is slower than zlib-rs at every level.

## Origin

The decoder comes from the privacy-pools relayer's `http/inflate.rs`, with the Adler-32 and CRC-32 of the relayer's `crypto` crate. The crate keeps the relayer's portable code, its NEON Adler-32 kernel, and its CRC-32 kernel on the Armv8 CRC32 instructions with their run-time detection. This crate adds the Kani harnesses, which the relayer lacks.

## License

MIT.
