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
- `fuzz/` holds the differential as a libFuzzer target and as a seeded replay that runs each seed twice and checks that the runs agree. Four planted bugs check the comparator: an output byte changed, a count of trailing bytes off by one, a fault renamed, and the cap ignored. Each must fire wherever it is armed.

Run them from the repository root. The first two need `libs/inflate` among the root workspace's members:

```sh
cargo test -p inflate-decoder
bash libs/inflate/lean/check.sh
cargo run --release --manifest-path libs/inflate/fuzz/Cargo.toml --example replay -- --seed 1 --inputs 1000000
(cd libs/inflate && cargo +nightly fuzz run --fuzz-dir fuzz differential)
```

## Speed and memory

`bench/` times the decoder and zlib-rs's `ZlibDecoder` on a Tor microdescriptor consensus compressed with zlib, and counts the peak heap of each:

```sh
cargo run --release --manifest-path libs/inflate/bench/Cargo.toml -- <consensus>
```

On an Apple M5 Max with 128 GiB, on 2026-12-19 with that day's consensus of 3,594,933 bytes and other work loading the machine, the median of 41 decodes and the peak heap of one were:

| zlib level | Compressed bytes | Decoder | Median ms | MiB/s | Peak heap bytes |
| --- | --- | --- | --- | --- | --- |
| 1 | 1,183,027 | `decompress` | 3.123 | 1098 | 6,291,456 |
| 1 | 1,183,027 | `Inflate`, 16 KiB pieces | 3.439 | 997 | 9,779,752 |
| 1 | 1,183,027 | zlib-rs `ZlibDecoder` | 3.114 | 1101 | 6,371,712 |
| 6 | 879,320 | `decompress` | 3.355 | 1022 | 6,291,456 |
| 6 | 879,320 | `Inflate`, 16 KiB pieces | 3.327 | 1031 | 6,702,022 |
| 6 | 879,320 | zlib-rs `ZlibDecoder` | 2.908 | 1179 | 6,371,712 |
| 9 | 872,818 | `decompress` | 3.555 | 964 | 6,291,456 |
| 9 | 872,818 | `Inflate`, 16 KiB pieces | 3.526 | 972 | 6,751,402 |
| 9 | 872,818 | zlib-rs `ZlibDecoder` | 3.151 | 1088 | 6,371,712 |

`decompress` holds nothing on the heap but its output, which ends in a vector of 4 MiB grown from 2 MiB. zlib-rs reads into a vector that grows the same way and keeps its 32 KiB window and state on the heap too. The streaming caller reuses the vector's spare capacity and grants at least 64 KiB a call. zlib-rs computes Adler-32 with NEON, which accounts for part of its lead: the crate's portable Adler-32 takes 0.29 ms of each decode.

## Safety

The crate forbids `unsafe`. The match copy writes whole words into slack bytes past the output, which it zeroes first, and asserts that each copy stays within the bytes it readied.

## Origin

The decoder comes from the privacy-pools relayer's `http/inflate.rs`, with the Adler-32 and CRC-32 of the relayer's `crypto` crate. This crate keeps their portable code and leaves out the relayer's NEON and CRC32 instruction paths, which need `unsafe`.

## License

MIT.
