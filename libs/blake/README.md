# blake

Two `no_std` crates that allocate nothing:

- `blake3-hash` (library `blake3`) implements [BLAKE3](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf): `hash`, `keyed_hash`, `derive_key`, `hash_xof`, and an incremental `Hasher` in all three modes whose `OutputReader` reads any number of bytes from any offset. It also has HMAC-BLAKE3 and HKDF-BLAKE3, which give the same bytes as RustCrypto's `SimpleHmac<blake3::Hasher>` and `SimpleHkdf<blake3::Hasher>`, as Nym's gateway handshake uses them. Nox takes its replay tags, delivery IDs and proof of work from it, and LtHash16 takes its 2048-byte extended output.
- `blake2-hash` (library `blake2`) implements BLAKE2b ([RFC 7693](https://www.rfc-editor.org/rfc/rfc7693)) with a key of 0 to 64 bytes and an output of 1 to 64 bytes, and `blake2b_mac_256`, which gives the bytes of `Blake2bMac<U32>` from blake2 0.11 with a 64-byte key: Lioness in sphinx-packet 0.8.0 and lioness-rs 0.2.0 uses it.

Each crate depends only on the ct library: `ct-wipe` in both, and `ct-choice` in `blake3-hash`, which compares HMAC tags in constant time.

This implementation is unaudited. Get an external audit before you use it in production.

## Use

```rust
let digest = blake3::hash(b"message");
let tag = blake3::keyed_hash(&[7; 32], b"message");
let key = blake3::derive_key("nox sphinx v1 replay tag", b"shared secret");

let mut hasher = blake3::Hasher::new_derive_key("lthash16");
hasher.update(b"element");
let mut reader = hasher.finalize_xof();
reader.set_position(4096);
let mut lanes = [0u8; 2048];
reader.fill(&mut lanes).expect("below 2^64 bytes");

let mut okm = [0u8; 64];
blake3::hkdf(None, b"shared secret", b"info", &mut okm).expect("at most 8160 bytes");

let lioness = blake2::blake2b_mac_256(&[1; 64], b"block");
let mut out = [0u8; 20];
blake2::blake2b(&mut out, b"key", b"message").expect("valid lengths");
```

`OutputReader::fill` fails with `OutputExhausted` instead of reading past byte 2^64. `hkdf` fails with `HkdfError::OutputTooLong` above 255 blocks and `TooManyInfoParts` above `HKDF_INFO_PARTS_MAX` info slices. `blake2b` fails with `ParamError` on an output or key length out of range. Keys, chaining values, buffered input and HKDF keys are wiped when a hasher, MAC, `Prk` or reader is dropped, and each public call wipes the stack frames of its compressions.

## Design

### BLAKE3

- **One-shot calls.** An input of at most one chunk goes through `short_root`, which compresses it in one frame. An input of 2 to 16 chunks (`TREE_CHUNKS_MAX`) goes through `tree_root`, which hashes its chunks together and then pairs the chaining values level by level, without the hasher's stack. Longer inputs go through the `Hasher`.
- **Stack wipes.** Each public call wipes the stack below it after its compressions. `wipe.rs` has one size for each depth of call: one chunk, merges, a tree in the many-way kernels, and a hasher in a frame of its own. Finalizing takes the hasher or MAC by reference, because a move would leave a copy that no `Drop` clears.
- **Hasher.** The chaining-value stack holds `CV_STACK_MAX` (54) entries, enough for 2^64 bytes, and merges lazily: before a new chunk starts, the stack is merged down to the number of set bits in the chunk counter. Whole subtrees of up to `SUBTREE_CHUNKS_MAX` (16) chunks are hashed many at a time, and the two halves are pushed. The stack is only created when a second chunk starts, so a hasher on a short input doesn't zero 1728 bytes. An `update` that only buffers bytes wipes nothing, because no compression ran.
- **Kernels.** `kernel.rs` holds the safe dispatch. On aarch64 little-endian, NEON hashes eight chunks, parents or output blocks per call as two four-lane states whose rounds interleave, then four. Five to seven chunks fill one eight-way call and three fill one four-way call, with lanes repeated. Two chunks take less time in the portable compression. Two interleaved four-lane states hide the two-cycle latency of NEON on Apple cores, which a single four-lane state leaves idle. `rot16` is `rev32`, `rot8` is one `tbl`, and `rot12` and `rot7` are `ushr` with `sli`, which takes one cycle less per rotation than `shl` with `usra` (measured on an M5 Max). On x86_64, SSE4.1 hashes four at a time, detected at run time with `std` and taken from the build's target features without it. Everything else, and every other target, uses the portable compression.
- **Unsafe code** lives in `simd/neon.rs` and `simd/sse41.rs` only: each `#[target_feature]` call from code without the attribute, and each vector load and store, is one unsafe operation with a `// SAFETY:` comment. An SSE4.1 kernel can only be called with an `sse41::Detected`, which exists only after detection.
- **HMAC** pads the key into one 64-byte block, hashing a longer key first. A message of up to 960 bytes stays in one chunk with the inner pad, so the one-shot `hmac` and each block of HKDF output run in a `ChunkState` without a hasher. HKDF pads its key once and clones that state for each block. The outer hash is always one chunk of 96 bytes.

### BLAKE2b

- `compress` runs the 12 rounds on 16 words and loads the IV from memory through `black_box`, which saves the 24 `movk` instructions that rebuild it in every block.
- The one-call `blake2b`, `blake2b_512` and `blake2b_mac_256` run in `oneshot_unwiped` without the hasher's buffer: the key block, every whole block but the last, and the last block padded in a local array. The frames of that path and of `compress` are 0x110 and 0x140 bytes, and the call wipes 640 bytes of stack. `Blake2b` holds the last block back for the finalization flag.
- blake2 0.11's `Blake2bMac::new_from_slice(&[])` hashes a block of zeros with key length 0, which RFC 7693 doesn't. This crate follows the RFC: an empty key is no key.

## Checks

| Check | Command | What it covers |
| --- | --- | --- |
| Known answers | `cargo test -p blake3-hash -p blake2-hash --release` | `vectors/blake3.txt`: the official test-vector recipe (input `i % 251`, key `whats the Elvish word for friend`, its derive-key context, 131 bytes of output) at 35 lengths up to 102,400 bytes, through every one-shot call, the hasher in all modes, splits and reads from offsets. `vectors/blake3-mac.txt`: 49 HMAC and 16 HKDF answers from RustCrypto over the official crate. `vectors/blake2b.txt`: 1,161 BLAKE2b answers with keys of 0 to 64 bytes and outputs of 1 to 64 bytes. RFC 7693 Appendix A and the Appendix E self-test, whose answer is printed in the RFC. |
| Regenerate the vectors | `cargo run --release --example vectors` in `fuzz/` | Writes the three files in `vectors/` from the official blake3 1.8.9, hmac 0.13, hkdf 0.13 and blake2b_simd 1.0.5. |
| Seeded replay | `cargo run --release --example replay -- --seed N --inputs M` in `fuzz/` | Runs the 16 differential checks of the fuzz target on M inputs drawn from seed N, twice, and checks that both runs give the same digest. It fails unless every check ran and every one of the 8 planted canaries was armed and caught. |
| Differential fuzzing | `cargo +nightly fuzz run differential --fuzz-dir fuzz` | Compares every call with the official blake3, blake2 and blake2b_simd crates and with RustCrypto's HMAC and HKDF, on messages of up to 72 KiB, with splits, output offsets below 2^62 and HKDF outputs up to 8160 bytes. |
| Stack residue | `cargo run --release -p ct-wipe --example residue` | Runs 18 hash, MAC and key derivation calls on two secrets each, and fails when the stacks they leave differ. |
| Kani | `cargo kani` in `crates/blake3` | The NEON byte and word loads and stores round-trip every value. |
| x86_64 under Rosetta | `cargo test --target x86_64-apple-darwin` and the replay built for it | Runs the SSE4.1 kernels, which Rosetta reports. |
| Benchmarks | `cargo run --release --bin blake-measure` in `bench/` | Instructions, cycles, heap peak, footprint and wall time against the official crates, as the median of interleaved runs under `/usr/bin/time -l`. |

The canaries plant a dropped byte in `update`, keyed hashing as unkeyed, an output position off by one, a longer derive-key context, an HMAC key hashed twice, dropped HKDF info, an ignored BLAKE2b key and a truncated long BLAKE2b output. To hunt for fresh seeds, run the replay with new seeds or the fuzz target for longer; a failing seed or input reproduces with the same command.

Kani doesn't model `sli`, `tbl` or the x86 intrinsics, so the rotations and the kernels are checked by the vectors and the differential runs instead.
