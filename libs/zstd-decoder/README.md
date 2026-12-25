# zstd-decoder

A decoder of one zstd frame ([RFC 8878](https://www.rfc-editor.org/rfc/rfc8878)) into memory, with no dependencies. The caller bounds what a frame can make it use: the frame must hold exactly the number of bytes the caller expects, and its window must be within the caller's limit.

`decode` takes the frame, the number of bytes it must hold, and the largest window it may declare. It returns the bytes and whatever follows the frame:

```rust
// A frame of one raw block that holds "hello".
let frame = [0x28, 0xb5, 0x2f, 0xfd, 0x20, 5, 0x29, 0, 0, b'h', b'e', b'l', b'l', b'o'];
let (bytes, rest) = zstd_decoder::decode(&frame, 5, 8 << 20).expect("a frame of 5 bytes");
assert_eq!(bytes, b"hello");
assert!(rest.is_empty());
```

It reserves the expected length and 128 bytes more before it decodes, holds no byte past that length, and reads every match from the bytes already decoded. As libzstd's one-shot decoder does, it lets a match reach past the frame's window to any byte the frame decoded before it. It refuses a frame that needs a dictionary or declares a window past the bound, and it does not verify a frame's checksum. It decodes one frame at a time: whatever follows the frame, another frame included, is returned undecoded.

## Conformance

The decoder refuses every frame that libzstd 1.6.0 refuses, which a seeded differential in `fuzz/` checks against libzstd, along with the bytes of every frame both decode. It also refuses five kinds of frame that libzstd decodes, because RFC 8878 or the zstd format 0.4.8 forbids them and libzstd's encoder never writes them:

- A four-stream literal section with a stream whose bits aren't all spent, that reads past its start, or whose last byte is zero. libzstd's fast four-stream path decodes these; its other path refuses them.
- A Huffman table with codes of 12 bits. RFC 8878 limits codes to 11 bits.
- A declared content size of 2^64-1, which libzstd reads as unknown. The zstd format 0.4.8 reserves it and 2^64-2, and the decoder refuses both as malformed.

The decoder doesn't read skippable frames, which libzstd skips.

A frame need not declare its content size. For such a frame the caller can give a bound, and `decode_up_to` decodes it once into room for that bound. Given the bound as its length, `decode` refuses a frame that holds fewer bytes as `Error::Shorter` with the number of bytes it holds, so the caller has to decode it again:

```rust
let frame = [0x28, 0xb5, 0x2f, 0xfd, 0x00, 0x00, 0x29, 0, 0, b'h', b'e', b'l', b'l', b'o'];
let (bytes, _) = zstd_decoder::decode_up_to(&frame, 64, 8 << 20).expect("at most 64 bytes");
assert_eq!(bytes, b"hello");
```

To decode many frames, keep a `Decoder`. It keeps the memory of its tables and literals from one frame to the next, so that each frame after the first allocates only its output. Each frame still decodes on its own, as `decode` decodes it:

```rust
let frame = [0x28, 0xb5, 0x2f, 0xfd, 0x20, 5, 0x29, 0, 0, b'h', b'e', b'l', b'l', b'o'];
let mut decoder = zstd_decoder::Decoder::new();
for _ in 0..3 {
    let (bytes, _) = decoder.decode(&frame, 5, 8 << 20).expect("a frame of 5 bytes");
    assert_eq!(bytes, b"hello");
}
```

## Specifications

The decoder follows these parts of RFC 8878:

- Section 3.1.1 for the frame: its magic number, header and blocks. A block holds at most 128 KiB, or the window if that is smaller (section 3.1.1.2.4).
- Section 3.1.1.3.2.1 for the sequences section: its tables take at most 9 bits for the lengths and 8 for the offsets, and a block can repeat a table that an earlier block of the frame set.
- Section 3.1.1.5 for repeat offsets, and section 3.1.2.5 for a match, whose bytes each repeat the byte its offset back, so a match nearer than its length repeats its first bytes.
- Section 4.1.1 for FSE table descriptions, where a count of -1 is a symbol of less than one state.
- Section 4.2.1 for Huffman literals, whose codes have at most 11 bits, with section 4.2.1.2's FSE-coded weights of at most 6 bits a state.

## Safety

The crate uses `unsafe` in two places, each with its safety argument stated as assertions:

- `src/output.rs` makes the output vector hold the bytes the decoder wrote through its spare capacity, so that no byte is zeroed first, after asserting that the bytes written in order reach the frame's length. Kani proofs in `src/output/proofs.rs` show that `Out::hold` keeps exactly the bytes its caller wrote through `Out::room`, and that `decode` hands out exactly the bytes of every frame of one raw or RLE block of up to 3 bytes, or of one of 2 bytes then one of 3. Kani proofs in `src/wild/proofs.rs` show that each chunk copy of a compressed block writes every byte of its match or literals as RFC 8878 defines them, at every distance and up to four chunks. They also show that one sequence of each class of match writes its literals and then its match, overlapping them where the match is nearer than its length. That the Huffman decoders write each literal of a block, and that the sequences count the bytes they copy, is checked by the fuzz targets' two decodes over output rooms filled with different bytes.
- `src/wild.rs` copies each sequence's literals and match in whole chunks through raw pointers, after one check of the sequence against the block's bounds, which every chunk keeps within. Kani proofs in `src/wild/proofs.rs` show it for two sequences and the rest of the literals in blocks of up to 130 bytes, with literals apart from the output and in it: no copy reads or writes before or past the block's room and its literals. They also show that a sequence passes the check exactly when its literals, match distance and length lie within the block. It also loads the windows of four Huffman streams with no test of each, after one check of the streams' places for a batch of windows that stays within the frame, which the Kani proofs in `src/wild/proofs.rs` show for every frame length and place.

## Verification

`lean/` holds specifications of the frame header and of the FSE table spread in Lean, written from RFC 8878, and proofs that the code meets them. `lean/check.sh` extracts `Header::read` and `spread` to Lean with Charon and Aeneas, checks that the committed extraction matches the source, and compiles the proofs:

- `ZstdDecoder/Spec/Frame.lean` writes section 3.1.1.1's frame header: the magic number, the frame header descriptor, the window descriptor, the dictionary ID and the frame content size. `zstd_decoder.read_spec` proves that `Header::read` returns for every input without a panic. It gives the window size, content size and checksum flag that the specification reads from the fields, with the reader past the header. Otherwise it refuses with the error the specification names.
- `ZstdDecoder/Spec/Fse.lean` writes section 4.1.1's spread of symbols over an FSE decoding table, `spec.spreadTable`. `spec.table_count` proves that when the counts fill the table, each cell holds one symbol and each symbol takes as many cells as its count, one for a count of -1. `spec.table_low` proves that the symbols with a count of -1 take the top cells, the first symbol the last cell.
- `zstd_decoder.spread_spec` proves that `spread` returns for every list of counts within its assertions. Every index of `lay_out` and `scatter` stays within its array, every assertion holds, and the walk's count of skips lasts to its end. `zstd_decoder.spread_rfc` takes counts of at least -1, as an FSE table description gives them. It proves that `spread` returns `Ok` exactly when the counts fill the table, and that each cell then holds the symbol of `spec.spreadTable`. Otherwise `spread` refuses with `COUNTS`.
- `ZstdDecoder/FunsExternal.lean` defines by hand, as Rust documents them, the seven standard library functions the extraction calls that Aeneas lacks. `ZstdDecoder/Audit.lean` checks that every declaration rests on Lean's three standard axioms alone, and `axioms.expected` lists the headline theorems.

To run the proofs, run `lean/check.sh`. It needs the Charon, Aeneas and Lean versions that `lean/harness/check.sh` pins.

## License

MIT or Apache-2.0, at your option.
