# Changelog

## [Unreleased]

sha2 is the SHA-2 library of the Privacy Pools Rust libraries: sha2-hmac and the `hkdf` crate. It has no release, and its API might change before 0.1.0.

### Removed

- The `pbkdf2` and `scrypt` crates (packages `provisional-pbkdf2` and `provisional-scrypt`), with their Lean packages, tests, Kani harnesses, fuzz comparisons and benchmark cases. The Lean spec and its vectors drop PBKDF2 and scrypt too. anon-rpc-rs uses neither, so its copy of the library leaves them out.
- `Hmac::chain` and `Sealed::hmac_chain`, PBKDF2-HMAC-SHA256's inner loop, which only the `pbkdf2` crate called. Its aarch64 kernel, word loop and `simd128` compression of words go with it, as do their Lean proofs and the kernel's Kani harness. The crates that extract sha2-hmac's types drop `hmac_chain` from their Lean externals.

### Changed

- On x86_64 the wipe after each public compression, hasher, HMAC and MGF1 operation covers 672 octets in place of 512. The portable SHA-512 compression calls nothing, so it keeps its state in the 128-octet red zone below its 544-octet frame. The residue example found SHA-512's state there after the wipe. HKDF's wipe of 1,024 octets is unchanged. aarch64 and wasm32 keep 512.
- The aarch64 HMAC-SHA-256 one-pass kernel returns the tag's bytes in place of eight words that the finish converted and wiped. On an Apple M5 Max a 32-byte HMAC-SHA256 from a keyed state takes 148 cycles in place of 214, and HMAC-SHA256 of 64 bytes 396 in place of 447. RustCrypto's `hmac` takes 171 and 396. `Hw256.hmac_tail_spec` proves the bytes equal to the spec's tag.
- HMAC-SHA-256's `finalize` finishes in one pass when the inner hasher holds fewer than 56 bytes. On aarch64 with the SHA-256 instructions, one kernel builds the padded block in registers and runs the inner and outer compressions back to back. A 32-byte HMAC-SHA256 from a keyed state takes 211 cycles in place of 226 on an Apple M5 Max, and an 80-byte one 246 in place of 266. The one-pass finish copies its tag out and wipes the buffer the kernel wrote. `C256.finish_tail_spec` proves the finish against the spec, and `C256.tail_tag_eq` proves the kernel equal to the portable function.
- `Sealed` has a required `finish_tail` method, which the SHA-512 family implements as a refusal. The crates that extract sha2-hmac's types (ecdsa and tls-client-floor) name it in their Lean externals.
- HKDF moved out of sha2-hmac into a crate of its own beside it: `hkdf` (package `provisional-hkdf`), with its own Lean package and known-answer and RFC tests. sha2-hmac keeps the hashes, HMAC and MGF1. Callers import `Hkdf` from `hkdf`. The outputs, the known-answer vectors and the fuzz replay digests are unchanged.

- The hashers, HMAC, HKDF and MGF1 wipe their secrets with the ct library's `ct-wipe` in place of zeroing followed by `core::hint::black_box`. The Lean extraction keeps the wipes opaque and defines each as the zeros it writes.
- HMAC tag verification compares through the ct library's `ct-choice` in place of an OR loop behind `core::hint::black_box`. The Lean extraction keeps the compare opaque and defines it as byte equality.
- Each public compression, hasher, HMAC and MGF1 operation wipes the frames its compressions leave below it once, when it returns, and the hashers' `finalize` and the one-call functions no longer leave a moved copy of the chaining value. SHA-256 and SHA-512 of a secret leave no state on the stack on aarch64, x86_64 and wasm32. On aarch64 with the SHA-2 instructions the kernels spill nothing, and the wipe compiles to nothing. Hidden `_unwiped` forms of these operations and `wipe_frames_below` let HKDF, `ecc-ecdsa` and `tls-client-floor` wipe once per call.
- `hmac` keys and runs its `Hmac` in a function of its own, builds the keyed states there without moving them, and wipes that frame when the tag returns: 384 octets on aarch64 and 2,048 on the other targets. HMAC-SHA-256 and HMAC-SHA-512 of a secret key leave no keyed state on the stack on aarch64. A keyed `Hmac` that `Hmac::new` returns moves into its caller's frame, where no wipe of the library reaches.
- The wasm32 `simd128` schedules load message blocks and constants with safe code, so only the aarch64 and x86_64 backends hold `unsafe` code.
- Builds outside aarch64 and 32-bit Arm compute Ch as `((y ^ z) & x) ^ z`, which takes one operation fewer. With the message schedules' functions shared between the compressions, one `simd128` compression costs 2% fewer wasmtime fuel units for SHA-256 and 1% fewer for SHA-512, and the portable compressions cost 1% to 3% fewer on wasm32 and x86_64.

### Added

- SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224 and SHA-512/256, each as an incremental type and a one-call function. A hasher can resume from a hash value after a count of whole blocks (`from_state`).
- The bare compression functions `sha256_compress` and `sha512_compress`, with portable variants and the initial hash values as constants.
- `sha256_compress_pair`, which compresses one block into each of two states, both at once through the SHA-256 instructions on aarch64. It's proved equal to the spec's compression of each state and block, and the backend differential checks it against the portable compression.
- HMAC over any of the six hashes (`Hmac`, `hmac`), with whole and truncated tag verification in time independent of the tag's bytes.
- HKDF (`Hkdf`) with RFC 5869's output bound and pseudorandom key length as typed errors, and MGF1 (`mgf1`, `mgf1_xor`) with RFC 8017's mask bound as a typed error.
- The SHA-256 instructions on aarch64 (`FEAT_SHA256`) and `x86_64` (SHA-NI), and the SHA-512 instructions on aarch64 (`FEAT_SHA512`), detected at run time under `std`.
- The known-answer vectors of the Lean spec, RFC 4231's and RFC 5869's test cases, and an instruction, cycle and heap benchmark against `sha2`, `hmac`, `hkdf` and `ring`.
- A differential fuzz target against `sha2`, `hmac`, `hkdf` and ring with committed seeds and replay digests, a dudect timing test of the secret-key paths, and a scan of the compiled code for branches and selects.
- Lean proofs that the aarch64 SHA-256 and SHA-512 instruction compressions, single-block and paired, equal the spec's, with each intrinsic defined by its model in `lean/arm-a64`.
- Lean proofs that the x86_64 SHA-256 instruction compression and the wasm32 `simd128` compressions equal the spec's, with each intrinsic defined by its model in `lean/x86-64` or `lean/wasm-simd128`. The hashes, HMAC, HKDF and MGF1 as x86_64 and wasm32 compile them are proved equal to the aarch64 build's, so the spec theorems hold on every target.
- Kani harnesses for the `unsafe` blocks of the aarch64 backend, which check that no state or message makes a compression panic or load out of bounds.
- A Kani harness for the `unsafe` block of the x86_64 SHA-NI backend, which runs on an x86_64 host and checks the SHA-256 compression over up to two blocks the same way.
- SHA-256 and SHA-512 with their message schedules in vectors on wasm32 builds with `simd128`, and a differential of every dispatched compression against the portable one that runs on wasm32 under Node.js.
- HMAC over the SHA-512 family keys both pads in one interleaved compression on aarch64 with `FEAT_SHA512`, and MGF1 builds its counter blocks once and compresses two counters at a time on aarch64 and on wasm32 with `simd128`. HMAC, HKDF and MGF1 are proved equal to the spec with these paths and without them.
- The portable core's Charon and Aeneas extraction to Lean, with proofs that its six hashes, HMAC, HKDF and MGF1 return normally and equal the Lean spec. `crates/sha2-hmac/lean/check.sh` checks the extraction against the source and compiles the proofs, and `crates/hkdf/lean/check.sh` does the same for HKDF.
