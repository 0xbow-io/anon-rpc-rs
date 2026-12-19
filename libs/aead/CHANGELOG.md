# Changelog

## [Unreleased]

The aead library has no release, and its API might change before 0.1.0.

### Added

- `aead-ciphers`: ChaCha20 and Poly1305 (RFC 8439 sections 2.4 and 2.5); `ChaCha20Poly1305` and `XChaCha20Poly1305`; `Aes128Gcm` and `Aes256Gcm` with a bitsliced AES and a table-free GHASH on every target, and the ARMv8 and x86-64 AES and carry-less multiply instructions where the CPU has them. In-place seal and open with detached tags, and vector-returning seal and open with the `alloc` feature.
- `aead-ciphers`: ChaCha20's keystream on NEON on aarch64 and on WebAssembly's 128-bit SIMD in builds with `+simd128`, and Poly1305's accumulator in two 64-bit limbs on 64-bit targets.
- `aead-ciphers`: on ARMv8, GCM encrypts eight counter blocks per pass under one load of the round keys, and GHASH reduces once per eight blocks. An AES key holds only the round-key form its backend reads.
- `aead-ciphers`: Lean proofs, against the spec package `lean/`, of the Poly1305 MAC, the ChaCha20 block function, the portable, NEON and WebAssembly SIMD ChaCha20 keystreams, `apply_keystream`, HChaCha20, ChaCha20-Poly1305 and XChaCha20-Poly1305 seal and open, the tag compare, the bound on Poly1305's top limb that `Limbs64::block` asserts, and the five-limb Poly1305 accumulator of 32-bit targets. Every AEAD's theorems hold on aarch64, x86_64 and wasm32.
- `aead-ciphers`: Lean proofs that AES-128-GCM and AES-256-GCM seal and open as SP 800-38D specifies, in place and returning a vector, on the portable, Armv8 and x86-64 backends, and Kani bounds proofs of the Armv8 kernels.
- `dudect` example: each class copies its input from a pool of its own before the clock starts. Building the all-zero input inside the timed span, or just before it, made sealing and Poly1305 separate at up to |t| 32 on Apple silicon, with and without `PSTATE.DIT`.

### Changed

- `aes-gcm`: `Gcm::gctr` wipes its copy of the tag mask `CIPH_K(J0)` before it returns the mask, so on x86_64 no copy stays in its frame. The ct library's residue example checks it.
- `aes-gcm`: the bitsliced `encrypt4` wipes the four blocks it unpacks after it copies them out. On wasm32 they stayed in its frame, so one copy of the tag mask outlived each seal and open. The residue example looks for the tag mask on wasm32 too. Sealing on the bitsliced backend takes at most 0.1% more instructions.
- `aes-gcm`: from 512 octets, on the Armv8 AES and PMULL backends, sealing and opening run counter mode and GHASH in one pass over each run of eight blocks. GHASH multiplies by the powers of `H` divided by `x`, so each run reduces with two carry-less multiplies, and sealing hashes each run one run behind the encryption. Lean proves the pass against SP 800-38D (`Armv8.gcm_aes_spec`, `GcmFused.fused_seal_spec`, `GcmFused.fused_open_spec`). On an Apple M5 Max, AES-256-GCM seals 16 KiB in 7,421 cycles instead of 10,683 and 1 KiB in 613 instead of 765. AES-128-GCM opens 16 KiB in 6,242 cycles instead of 9,583. ring 0.17.14 takes 8,675, 720 and 9,031 cycles for the three, and aws-lc-rs 1.19.0 takes 7,436, 684 and 6,534. Messages shorter than 512 octets keep the separate passes: 64 octets take 80 to 111 cycles before and 82 to 109 after.

- The AEADs move out of `aead-ciphers` into two crates: `chacha20-poly1305` (package `provisional-chacha20-poly1305`) with ChaCha20, Poly1305, `ChaCha20Poly1305` and `XChaCha20Poly1305`, and `aes-gcm` (package `provisional-aes-gcm`) with `Aes128Gcm` and `Aes256Gcm`. `aead-ciphers` keeps `Error`, `TAG_BYTES`, the tag compare and the vector forms' buffers, and both crates re-export `Error` and `TAG_BYTES`. The Lean development, the Kani proofs and the known-answer examples split the same way. No benchmark changes by more than 0.1% of its instructions.
- `aead-ciphers` denies indexing, `panic!` and more than one unsafe operation per block across the whole crate. Each function that indexes names the Lean theorem that proves its indices in bounds. The Armv8 key schedule for 24-octet keys and the block-by-block PMULL GHASH, which only the `kat` feature reached, are gone: the known-answer vectors run those keys on the portable backend. No benchmark takes more than 0.05% more instructions.
- `aead-ciphers`: the assertion before each NEON and WebAssembly row load and store no longer wraps for an offset near `usize::MAX`. No caller passes such an offset. Both keystreams now check a whole block's bounds once, not once per row. On Apple silicon, XChaCha20-Poly1305 takes 7.9% fewer instructions to seal 1 KB and 1.6% fewer to seal 128 octets, and ChaCha20-Poly1305 takes 9.3% fewer to seal 16 KB. On WebAssembly the 1 KB and 16 KB seals run 0.6% and 0.7% fewer instructions.
- `aead-ciphers` loads and stores SIMD registers on x86_64 and WebAssembly through integers, without `unsafe`. The instruction counts are unchanged.
- `aead-ciphers` wipes keys and states with the ct library's `ct-wipe` and compares tags with its `ct-choice`, in place of `zeroize` and its own loops. On Apple silicon, ChaCha20-Poly1305 and XChaCha20-Poly1305 take 0.17% to 3.1% fewer instructions, AES-GCM 0.01% to 4.9% fewer, and ChaCha20 and Poly1305 alone the same to within 0.04%.
