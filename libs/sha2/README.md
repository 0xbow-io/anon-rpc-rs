# sha2

The SHA-2 hashes and the functions built on them, in four `no_std` crates that allocate nothing and depend only on each other and the ct library:

- `sha2-hmac`: SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224 and SHA-512/256 with their compression functions ([FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)), HMAC ([RFC 2104](https://www.rfc-editor.org/rfc/rfc2104), [FIPS 198-1](https://csrc.nist.gov/pubs/fips/198-1/final)) and MGF1 ([RFC 8017](https://www.rfc-editor.org/rfc/rfc8017), appendix B.2.1). `ct-wipe` wipes its secrets and `ct-choice` compares HMAC tags.
- `hkdf` (package `provisional-hkdf`): HKDF ([RFC 5869](https://www.rfc-editor.org/rfc/rfc5869)) over any of sha2-hmac's hashes: HKDF-Extract (section 2.2), which reads an absent salt as `HashLen` zeros, and HKDF-Expand (section 2.3).
- `pbkdf2` (package `provisional-pbkdf2`): PBKDF2 ([RFC 8018](https://www.rfc-editor.org/rfc/rfc8018), section 5.2) with HMAC over any of sha2-hmac's hashes as its PRF.
- `scrypt` (package `provisional-scrypt`): scrypt ([RFC 7914](https://www.rfc-editor.org/rfc/rfc7914)) over the `pbkdf2` crate's PBKDF2-HMAC-SHA256, in memory its caller lends: Salsa20/8, `scryptBlockMix`, `scryptROMix` and scrypt itself follow sections 3 to 6.

This implementation is unaudited. Get an external audit before you use it in production.

## Hash, authenticate and derive

```rust
use hkdf::Hkdf;
use sha2_hmac::{Sha256, hmac, sha256};

let digest = sha256(b"abc");
assert_eq!(digest[..4], [0xba, 0x78, 0x16, 0xbf]);

let tag = hmac::<Sha256>(b"key", b"message");

let mut okm = [0u8; 42];
Hkdf::<Sha256>::new(Some(b"salt"), b"input key material")
    .expand(b"info", &mut okm)
    .expect("42 octets is within 255 hash outputs");
```

Every hash has an incremental type (`new`, `update`, `finalize`) and a one-call function. `HashFunction` is the trait that HMAC, MGF1 and the `hkdf` and `pbkdf2` crates take, implemented for the six hashes. `Hmac` keeps its keyed inner and outer states, so a clone authenticates another message without hashing the key again. Its `verify` and `verify_truncated` compare tags in time independent of the tag's bytes. `verify_truncated` checks a tag against the leftmost bytes of the full tag (FIPS 198-1, section 5) and refuses an empty tag or one longer than the hash's output. Every hasher wipes its state and buffer when it is dropped, because HMAC keys and HKDF pseudorandom keys pass through them. `HashFunction` is sealed because HMAC keys through block-level operations that reach a hash value without its padding, and those stay out of callers' reach. SHA-224 and SHA-256 hash a message of 2^61 bytes or more, past FIPS 180-4's bound, with its bit length taken modulo 2^64.

`sha256_compress` and `sha512_compress` apply the compression function to whole blocks, as FIPS 205's SHA-2 parameter sets need. `sha256_compress_pair` compresses one block into each of two independent states. On aarch64 with the SHA-256 instructions, it issues both compressions' rounds in one loop, so one chain's latency overlaps the other's; elsewhere it makes two `sha256_compress` calls. `from_state` resumes a hash from a hash value after a count of whole blocks.

The `pbkdf2` crate's `pbkdf2` derives a key with HMAC over any of the six hashes as its PRF. The `scrypt` crate's `scrypt` runs RFC 7914 over PBKDF2-HMAC-SHA256 in memory its caller lends: `ScryptCost::scratch_blocks` gives the length of the `ScryptBlock` slice it takes, `128 * r * (p + N + 1)` octets, and `scrypt` zeroes the slice before it returns. RFC 7914, section 2 also asks for `N < 2^(128 * r / 8)`, which `scrypt` doesn't check: the errata to RFC 7914 report the condition as misstated, and the SDK's sealed storage accepts `r = 1` with `N` above `2^15`. `Integerify` reads the last block's first 64 bits, which is enough for every `N` that `scratch_blocks` accepts, because it refuses a `log_n` as wide as `usize`. A `ScryptBlock` holds a Salsa20 block as four rows in diagonal order, words `(0, 5, 10, 15)`, `(4, 9, 14, 3)`, `(8, 13, 2, 7)` and `(12, 1, 6, 11)` of RFC 7914, section 3's `x`, so each quarter-round step updates a whole row and vectorizes.

HKDF, MGF1, PBKDF2 and scrypt refuse the requests their standards bound, with a typed error:

- `Hkdf::expand` returns `HkdfError::OutputTooLong` for more than `255 * HashLen` octets (RFC 5869, section 2.3), because the block counter is one octet.
- `Hkdf::from_prk` returns `HkdfError::PrkTooShort` for a pseudorandom key shorter than `HashLen` octets, the length RFC 5869, section 2.3 requires.
- `mgf1` and `mgf1_xor` return `MaskTooLong` for a mask longer than `2^32 * hLen` octets (RFC 8017, appendix B.2.1, step 1), because the counter is four octets.
- `pbkdf2` returns `Pbkdf2Error::OutputTooLong` for a key longer than `(2^32 - 1) * hLen` octets (RFC 8018, section 5.2, step 1), because the block index `INT(i)` is four octets, and `Pbkdf2Error::NoIterations` for an iteration count of zero.
- `scrypt` returns `ScryptError::Cost` for `N` below 2, `r` or `p` of zero, `p * 128 * r` octets past PBKDF2's bound, or memory past `usize`; `ScryptError::ScratchLength` for a scratch of another length; and `ScryptError::OutputTooLong` for a key past PBKDF2's bound.

## Fast paths

The portable compression functions are safe Rust in the form Charon and Aeneas extract. Behind them:

- **aarch64:** the SHA-256 instructions (`FEAT_SHA256`) and the SHA-512 instructions (`FEAT_SHA512`). `aarch64-apple-darwin` enables both at compile time; on iOS and Android the `std` feature (on by default) detects them at run time. Without them, the portable code runs.
- **x86_64:** the SHA-256 instructions (SHA-NI, on Intel from Ice Lake and Goldmont and AMD from Zen), detected at run time under `std`.
- **wasm32 with `simd128`:** the message schedules of SHA-256 and SHA-512 in vectors, four words or two to a vector, with scalar rounds. The SDK's web builds enable `simd128`; without it, the portable code runs.

The aarch64 and x86_64 backends hold the only `unsafe` code: one call into each `#[target_feature]` compression, behind a check that the CPU has the feature, and the NEON loads of message blocks and round constants.

Two callers compress independent blocks in pairs where that pays:

- **HMAC over the SHA-512 family** keys its inner and outer pads in one aarch64 kernel that interleaves the two compressions' rounds, so the latency of one chain of SHA-512 instructions overlaps the other's. A SHA-512 compression is about 490 instructions, too many for a core's out-of-order window to overlap two of them unaided. HMAC-SHA-256 keys its pads one after the other, because the core already overlaps those two shorter compressions.
- **MGF1** builds the padded counter block once, changes only the counter for each output, and compresses two counters at a time. On aarch64 the pairs go through the interleaved kernels; on wasm32 with `simd128`, the two compressions run one after the other.

The Lean proofs cover both callers: HMAC, HKDF and MGF1 equal the spec whether or not the CPU check picks the pairs, and each paired kernel returns the spec's compression of each state and block.

HMAC-SHA-256 finishes in one pass when the inner hasher holds fewer than 56 bytes, so that the padding fits its last block. The finish under `Hmac::finalize`, its unwiped form and the one-call `hmac` passes the buffered bytes, the bit length and both keyed states to `Sealed::finish_tail`, which writes the tag into the buffer the general path would. The one-pass finish then copies the tag out and wipes that buffer, so the kernel's tag leaves no moved copy in the caller's frame; the general path returns the buffer as before. On aarch64 with the SHA-256 instructions, one kernel builds the padded block in registers, as the buffered words XOR a `0x80` mask loaded at an offset, with the bit length inserted into the last two lanes. It then compresses that block into the inner state and the inner digest into the outer state. Elsewhere the portable function writes the same block into a copy of the buffer. The Lean proofs show that both equal the spec's HMAC (`C256.finish_tail_spec`, `C256.tail_tag_eq`).

The two key derivations the SDK's storage runs have paths of their own:

- **PBKDF2-HMAC-SHA256** runs every iteration after the first through `Hmac::chain`. Each iteration compresses the padded `U` once from the inner pad's state and once from the outer pad's, and XORs the result into `T`, with no `Hmac` clone, buffer or byte copy. On aarch64 one NEON kernel keeps both pad states, `U` and `T` in registers for the whole loop. Elsewhere the loop works on words, and on wasm32 with `simd128` it compresses those words without converting them to bytes. The other hashes, and a state that has absorbed more than its key, take the general loop.
- **scrypt** runs Salsa20/8 on scalar words on every target. BlockMix is a chain of Salsa20/8 calls, each on the output of the one before, so its speed is the latency of the scalar add, rotate and XOR steps; vectors add shuffles and lane moves to that chain. On wasm32 with `simd128`, BlockMix stores each output block with vector stores, which keeps the compiler from vectorizing the chain itself.

The Lean proofs cover the chain: `Hmac::chain` either returns the PBKDF2 iterations of the spec or leaves `U` and `T` alone, and the aarch64 kernel and the word loop equal the spec's two compressions per iteration.

### Code-shape decisions

Each of these choices has a reason that the code doesn't show:

- `ch` has two forms. On ARM, which has an and-not instruction, the equation's form takes three instructions; elsewhere `((y ^ z) & x) ^ z` takes three where the equation's form takes four or five.
- On ARM the portable rounds read `K` through `black_box`, because building a constant takes two instructions (`u32`) or four (`u64`) and a load from the table takes one. x86 and wasm take the constants as immediates.
- Each portable round computes Maj as `((a ^ b) & (b ^ c)) ^ b` and carries `b ^ c` from the previous round's `a ^ b`, so Maj costs one XOR a round. Each schedule word is computed at its round in `w[t mod 16]`, so few words are live at once.
- In the aarch64 kernels, `K256` is a `static`, so the vector loads of a block share a base register; slices of a `const` table would be copied first. The SHA-512 kernel takes the address of `K512` through `black_box` once per block, so the loads stay in the loop: hoisted, the 40 vectors don't fit the registers and spill to the stack on every call.
- The aarch64 round groups are functions, not macros, and the range check of a 16-byte load stays outside `load_u8x16`, so the Lean proofs state each group once and model the load as LD1 alone.
- `Hmac::new` copies a digest-length key, such as HKDF's PRK, at a constant length, which compiles to register moves; a variable-length copy calls `memcpy` on the latency chain from the extract. `Engine::update` is inlined so that a short update of known length, such as hashing a 32-byte digest, folds to a copy into the buffer.
- scrypt's `block_mix` and `block_mix_masked` stay out of line, because a WebAssembly engine optimizes only a function called often, and one derivation is one call.
- `Sealed::hmac_chain` is a required method, which each SHA-2 type implements, rather than a provided one. The crates that share sha2-hmac's extraction declare the trait's required methods, so their instances stay the same Lean values as sha2-hmac's.
- `Sealed::finish_tail` is a required method for the same reason. The SHA-512 family's returns `false`, which sends the finish down the general path.
- On wasm32 with `simd128`, scrypt's BlockMix writes each output block through `v128_store`. With plain stores, LLVM's SLP vectorizer turns the last Salsa20/8 addition and the next XOR into vector operations. Each word then moves back to a scalar register inside the chain.

### Measured levers

Each lever in the following table was measured against the incumbent and a byte-identical copy of it, in rounds with the order rotated. The aarch64 figures are the median ratio of cycles per call on Apple M-series; the wasm32 figures are wasmtime fuel (instructions executed) and Node.js wall time with `simd128`.

| Lever | aarch64 | wasm32 | Verdict |
| --- | --- | --- | --- |
| HMAC-SHA-512 keying, both pads in one interleaved kernel | keying 0.81 to 0.83 times the cycles, a chain of HMACs 0.93 to 0.95 | not applied: the backend has no instruction latency to overlap | kept |
| HMAC-SHA-256 keying, both pads in one interleaved kernel | a chain of HMACs 1.03 times the cycles, the payment-request key 1.07 | not applied | rejected: the core overlaps the two pads unaided and finishes the inner one first |
| MGF1 counter blocks built once, compressed in pairs | SHA-256 masks of 223 and 1,024 bytes 0.60 to 0.71 times the cycles, SHA-512 masks of 446 and 1,024 bytes 0.54 to 0.61, with 13 to 19% fewer instructions | masks of 128 to 1,024 bytes 0.85 to 0.93 times the fuel; the 223-byte SHA-256 mask and the 446- and 1,024-byte SHA-512 masks 0.86 to 0.93 times the Node.js time | kept |
| SHA-256 pair kernel with SHA-NI on x86_64 | not measured: it matches the portable path under QEMU, but no host with SHA-NI was available to time it | not applicable | left out |
| SHA-512 message schedule across two blocks, one per `i64x2` lane | not applicable | 1.36 to 1.53 times the fuel, 1.46 times the Node.js time for 16 KiB | rejected: each round extracts its lane's word from an 80-vector array in memory, and those loads cost more than the shuffles of the in-block schedule |
| The same across-block schedule with AVX2 on x86_64 without SHA-NI | not measured: no such host was available | not applicable | not built |

Without `simd128`, wasm32 runs the portable code, and every measured lever leaves it unchanged. No lever allocates. For SHA-512 on aarch64, MGF1's counter loop and the pair kernel take 976 bytes of stack together.

### Key-derivation levers

The levers in the following table were measured on an Apple M5 Max (macOS, Darwin 27.2) in December 2026, through the workspace's heavy-slot runner. The machine was shared, with a load average of 12 to 28, so each figure is the least of 3 to 8 interleaved rounds. The aarch64 figures are cycles per derivation from `sha2-measure`; the wasm32 figures are Node.js wall time of `sha2-ops` built for `wasm32-wasip1`. PBKDF2 runs 600,000 iterations and scrypt runs `N = 2^17`, `r = 8`, `p = 1`, the SDK's defaults.

| Lever | aarch64 | wasm32 | Verdict |
| --- | --- | --- | --- |
| PBKDF2 through `finish_second_block` from the keyed pad states, without an `Hmac` clone per iteration | 141.4 million cycles against 163.5 million (0.87) | not measured alone | superseded by the fused chain |
| PBKDF2 chain fused into one NEON kernel, both pad states, `U` and `T` in registers | 100.3 million cycles (0.62) | not applicable | kept |
| PBKDF2 chain on words, with the `simd128` compression of words | not applicable | 143.4 ms against 190.1 ms with `simd128` (0.75), 162.1 ms against 202.6 ms without (0.80) | kept |
| PBKDF2 chain kernel with its loop unrolled twice | 100.1 million cycles against 99.7 million | not applicable | rejected: no change |
| Salsa20/8 on four NEON vectors, rows rotated with `vextq_u32` | 1,325 million cycles against 575 million (2.30) | not applicable | rejected: each step's add, shift-insert and XOR take two cycles each on the chain |
| Salsa20/8 on four `simd128` vectors | not applicable | 281.6 ms against 164.6 ms (1.71) | rejected, for the same reason |
| Salsa20/8 on 16 named scalar words in place of four rows | 565.5 million cycles against 559.3 million (1.01) | 147.8 ms against 152.2 ms with `simd128`, 134.6 ms against 134.3 ms without | rejected: the compiler already keeps the rows in scalar registers |
| Salsa20/8 with its four double rounds unrolled | 553.4 million cycles against 556.2 million (0.99) | no change | rejected: within the run-to-run spread |
| BlockMix touching each 128-byte line of the table's lane before the mix | 564.0 million cycles against 558.8 million (1.01) | not measured | rejected: the core's prefetcher already streams the lane |
| BlockMix output through `v128_store` on wasm32 with `simd128` | not applicable | 149.1 ms against 160.9 ms (0.93) | kept |

Against the other implementations, at the same costs:

| Implementation | PBKDF2, aarch64 | PBKDF2, wasm32 `simd128` | scrypt, aarch64 | scrypt, wasm32 `simd128` |
| --- | --- | --- | --- | --- |
| This library, before | 162.6 million cycles | 190.1 ms | 558.9 million cycles | 160.9 ms |
| This library | 100.3 million cycles | 143.4 ms | 566.3 million cycles | 149.1 ms |
| RustCrypto `pbkdf2` 0.13.0, `scrypt` 0.12.0 | 151.1 million cycles | 164.2 ms | 663.8 million cycles | 328.4 ms |
| ring 0.17.14 | 182.3 million cycles | not built | no scrypt | not built |
| aws-lc-rs 1.19.0, aws-lc's `EVP_PBE_scrypt` | 147.0 million cycles | not built | 565.8 million cycles | not built |

scrypt's aarch64 code is unchanged; its two rows differ by the spread between runs. It ties aws-lc's C scrypt, whose Salsa20/8 runs the same scalar chain. A chained Salsa20/8 written in C and compiled with clang takes about 111 cycles a call on this machine. scrypt's BlockMix takes 117 cycles a call at `N = 2^10`, where the table stays in cache. No x86_64 host was available, and Rosetta 2 doesn't time x86_64 code faithfully, so the SSE2 and AVX2 forms weren't timed. SSE2 has no rotate, which adds a shift and an OR to each step of the same chain.

### Measured residual: HMAC-SHA256 latency on aarch64

On Apple silicon with the SHA-256 instructions, sha2-hmac and the `hkdf` crate retire fewer instructions than RustCrypto's `hmac` and `hkdf` in every HKDF-SHA256 call the SDK makes. They take 2 to 3.5% more cycles in most of them, and 9% in the payment-request key, whose 86-byte info makes the inner hash two blocks. The cost is latency, not work:

- A chain of SHA-256 hashes, each of the 32-byte digest before it, takes 124 cycles a link against 121 with the `sha2` crate, and retires 3 more instructions a link.
- A chain of HMACs, each keyed with the tag before it, takes 440 cycles a link against 377.
- Independent compressions tie, at about 93 cycles a block.

A cycle profile puts both libraries' time in the `sha256h` and `sha256h2` chain, with no load stall in the block function. Four changes left the chains unchanged:

- loading the round constants from their address
- assembling the final block's padding in NEON registers
- copying short message tails without `memcpy`
- aligning functions and loops to 64 bytes

The gap is at most 0.5% of the SDK's key derivation from a wallet signature, and 0.02 to 0.23% of the other operations that derive keys. The final quiet benchmark run rechecks it.

A single keyed HMAC-SHA256 from a cloned state (`hmac256k-<length>`) takes 148 cycles for 32 bytes and 244 for 80. RustCrypto's `hmac` takes 171 and 252 cycles, and ring 286 and 322. HMAC-SHA256 of 32 bytes takes 296 cycles and of 64 bytes 396, and HKDF-SHA256 of 32 bytes takes 859. RustCrypto takes 352, 396 and 959 cycles for the three, and ring 429, 471 and 1,145. The table gives each lever on an Apple M5 Max, as the least of nine runs in one session. Every build wipes once per call. On aarch64 with the SHA-2 instructions, the keyed state's per-call wipe compiles to nothing, but the one-call `hmac` still wipes the 384 octets of stack its callee `mac` used.

| Lever | Keyed 32 B | Keyed 80 B | HMAC 32 B | HMAC 64 B | HKDF 32 B |
| --- | --- | --- | --- | --- | --- |
| Two-pass finish | 237 | 267 | 371 | 475 | 934 |
| One-pass finish, kernel returns words | 214 | 245 | 337 | 447 | 879 |
| Kernel returns the tag's bytes | 148 | 244 | 296 | 396 | 859 |

The kernel that returned words stored eight words in a buffer, which the finish converted to bytes and then wiped. Returning the bytes from the kernel's registers drops that round trip through memory. Three levers were rejected. Building the padded block in memory in place of registers stalled on store forwarding. Dropping the copy of the tag that `Hmac::tag` wipes took 147 and 395 cycles for keyed 32 B and HMAC 64 B, within noise, so the copy stays. Compiling out the one-call wipe on aarch64 takes HMAC of 64 bytes to 373 cycles. But the residue example then finds 64 octets of keyed state in the frame of `mac`, so the wipe stays. PBKDF2, the one hot path that runs HMAC repeatedly, goes through the chain.

## Verification

- `crates/sha2-hmac/tests/kat.rs` runs the known-answer vectors under `lean/vectors` of the hashes, HMAC and MGF1, and each other crate's `tests/kat.rs` runs those of its functions, all through the reader in `tests/kat_reader.rs`. Each also requires the count of vectors per function that the files held when the test was written, so a truncated or emptied file fails. The Lean spec in `lean/` passes the same vectors: NIST's examples, FIPS 180-4's initial hash values, RustCrypto's and Go's test tables, every message length from 0 to 300 bytes for all six hashes, HMAC keys and texts around each block size, HKDF and MGF1 at their length bounds, and the refusals past them. With `--ignored`, sha2-hmac's also hashes NIST's long messages under `lean/vectors-long`.
- `crates/sha2-hmac/lean/check.sh` extracts the portable core (the compressions, padding and finalization, HMAC, MGF1 and PBKDF2's chain on words) and the aarch64 instruction backend's single-block and paired compressions and its PBKDF2 chain kernel to Lean with Charon and Aeneas. It extracts the same code again as x86_64, wasm32 and wasm32 with `simd128` compile it. It checks that the committed extraction matches the source, and compiles it with the proofs against the Lean spec in `lean/`. Each intrinsic a backend calls is defined as its model in `lean/arm-a64`, `lean/x86-64` or `lean/wasm-simd128`. The wipe functions in each crate's `src/wipe.rs` and HMAC's tag comparison `bytes_equal` stay opaque to the extraction; each crate's `FunsExternal.lean` defines a wipe as the zeros it writes. Whether an aarch64 or x86_64 CPU has the instructions stays unknown to the proofs, so `compress` equals the spec's compression on either path. On the other three targets, the proofs show that each compression, each one-call hash, HMAC and MGF1 equal the function the aarch64 proofs cover. Each hash meets the HMAC laws (`HmacP.Lawful`) on every target, and the HKDF and PBKDF2 proofs take those laws. The `sha2-hmac-lean` gate of `cargo xtask test` runs it.
- `crates/hkdf/lean/check.sh`, `crates/pbkdf2/lean/check.sh` and `crates/scrypt/lean/check.sh` extract each crate with sha2-hmac opaque, and scrypt with `pbkdf2` opaque too. The extracted code calls sha2-hmac's extracted HMAC and SHA-256 by name, so sha2-hmac's theorems apply to it. `HkdfP.hkdf_spec` proves that `Hkdf::new` then `Hkdf::expand` fill the output with RFC 5869's HKDF for a hash with a lawful HMAC, or refuse with the output untouched. It assumes input keying material shorter than 2^63 octets and info shorter than 2^62. `Pbkdf2P.pbkdf2_spec` proves that `pbkdf2` fills its output with RFC 8018's PBKDF2 for a hash with a lawful HMAC, SHA-256 among them, whether `Hmac::chain` runs the iterations or the general loop does, or refuses with the output untouched. `ScryptP.scrypt_spec` proves that `scrypt` fills its output with RFC 7914's scrypt and leaves the scratch all zeros, or refuses with both untouched. Both assume a salt shorter than 2^62 octets, so HMAC's message fits SHA-256's length field. The theorems for BlockMix, Integerify, ROMix and Salsa20/8 state each step against the same spec. The `hkdf-lean`, `pbkdf2-lean` and `scrypt-lean` gates run the three checks.
- `cargo xtask kani --package sha2-hmac` checks the `unsafe` blocks of the aarch64 backend on an aarch64 host. The harnesses in `src/proofs.rs` run each single-block compression over up to two blocks, each paired one, and the PBKDF2 chain kernel over up to two iterations, on any state and message. No call panics or loads out of bounds, whatever the instructions return. Kani has no model of the SHA-2 intrinsics and reports the defined wrap of a `vaddq_u32` or `vaddq_u64` lane as an overflow, so the harnesses stub each with any value. Those values reach only registers and the state written, and no address or branch depends on them. `cargo xtask kani --package provisional-scrypt` runs the harnesses in `crates/scrypt/src/proofs.rs`, which check that `ScryptCost::scratch_blocks` computes `2 * r * (N + 1 + p)` blocks without overflow for every cost it accepts, and that ROMix reads its table in bounds for any lane, with BlockMix replaced by blocks of any value. The ROMix harness takes `r` up to 2 and `N` up to 8, so each loop runs more than once. Kani 0.68.0 compiles only for its host, so it doesn't reach the x86_64 backend, whose one `unsafe` block calls a function that reads memory through references alone. The Lean proofs show that this function returns normally.
- `cargo xtask libs sha2 wasm-differential` runs the wasm32 checks under Node.js, where the fuzz target can't run. It needs Node.js and the wasm32-wasip1 target. It compares the `simd128` compressions with the portable ones, and HMAC and MGF1 with references built on the portable compressions, then runs each crate's known-answer vectors on wasm32 with and without `simd128`. The six MGF1 refusals ask for masks past 2^32 hash outputs, more bytes than a 32-bit `usize` holds, so on wasm32 the vectors name and count them as skipped. The `libs-fuzz-check` gate runs it.
- `cargo xtask libs sha2 lint` runs Clippy on the four crates and the benchmark, with and without `std`, and on the libraries for thumbv7em-none-eabihf, wasm32 with and without `simd128`, aarch64 Android, and x86_64 with and without SHA-NI, then rustdoc, all with warnings denied. It then builds sha2-hmac in release for aarch64 Android, for the host on an aarch64 Mac, and for aarch64 iOS where its target is installed, and counts the modelled SHA-2 instructions (SHA256H, SHA256H2, SHA256SU0, SHA256SU1 and their SHA-512 counterparts) in each proved aarch64 compression. A count that differs from the one the source issues fails the lint, because the proofs then no longer describe the instructions that run. `cargo xtask libs sha2 test` runs the vectors with and without `std`.
- `fuzz/` compares every function with RustCrypto's `sha2` 0.11.3, `hmac` 0.13.0, `hkdf` 0.13.0, `pbkdf2` 0.13.0 and `scrypt` 0.12.0, with ring 0.17.14, and with an MGF1 written from RFC 8017 over `sha2`. It runs scrypt at small costs and checks that the scratch is all zeros afterward. It also compares the dispatched compressions with the portable ones. Planted-bug canaries check that each comparison can fail. Each canary compares at least 8 differing bytes, so a planted answer matches the oracle by chance at most once in 2^64 armings, too rarely to fail a long fuzz run. `cargo xtask libs sha2 replay --oracle`, which the release gate `libs-fuzz-oracles` runs, runs the committed seeds under `fuzz/corpus/differential` and two fixed seeds twice each, against committed digests of every first-party output. `cargo xtask libs sha2 replay`, which the `libs-fuzz-check` gate runs, replays the same seeds and digests without the fuzz crate's `oracle` feature, so it builds none of the six crates, and checks each canary against the first-party answer; `cargo xtask libs sha2 fuzz` runs libFuzzer from the committed seeds.
- `scripts/ct_asm.sh` lists the branches and selects in the compiled code of sha2-hmac and the `hkdf` crate. `crates/sha2-hmac/examples/sha2_hmac_dudect.rs` times the secret-key paths of HMAC and MGF1, and `crates/hkdf/examples/hkdf_dudect.rs` those of HKDF. The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/sha2/constant-time-review) records both.
- `crates/sha2-hmac-bench` counts the instructions, cycles and heap of sha2-hmac and the `hkdf`, `pbkdf2` and `scrypt` crates per operation against `sha2`, `hmac`, `hkdf`, RustCrypto's `pbkdf2` 0.13.0 and `scrypt` 0.12.0 (with the features the released dependency trees enable), and on native targets `ring` 0.17.14 and `aws-lc-rs` 1.19.0. aws-lc-rs has no scrypt, so the scrypt case calls aws-lc's `EVP_PBE_scrypt` through `aws-lc-sys`. It reads `/usr/bin/time -l` on macOS and reports the difference between a run of `--iters` operations and a run of none, the least over `--reps` repetitions: `cargo run --release --manifest-path crates/sha2-hmac-bench/Cargo.toml --bin sha2-measure`. Cases name an implementation (`ours`, `sha2` for RustCrypto, `ring`, `awslc`) and an operation: `pbkdf2-<iterations>` derives a 32-byte PBKDF2-HMAC-SHA256 key, `scrypt-<log N>` derives a 32-byte scrypt key at `r = 8` and `p = 1` in freshly allocated memory, as the SDK's sealed storage does, and `hmac256k-<length>` authenticates a message with a keyed HMAC-SHA256 state cloned for each call. On wasm32, `sha2-ops` builds for `wasm32-wasip1` and runs under `scripts/wasi_run.mjs`, which prints its wall time per operation.

### Expected refusals

The differential expects one class of disagreement with an oracle. `Hkdf::from_prk` refuses a pseudorandom key shorter than `HashLen` octets, as `hkdf` does, because RFC 5869, section 2.3 requires at least that length. ring's `Prk::new_less_safe` and the Lean spec in `lean/` accept a key of any length. The replay counts these inputs and requires at least one.

The crates build with Rust 1.94.1 and later.

## License

Licensed under either of MIT or Apache-2.0 at your option.
