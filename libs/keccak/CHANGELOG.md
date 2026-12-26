# Changelog

## [Unreleased]

keccak-kmac is the Keccak library of the Privacy Pools Rust libraries. It has no release, and its API might change before 0.1.0.

### Added

- Keccak-f\[1600\] (`keccak_f1600`, `keccak_f1600_portable`) and Keccak-p\[1600, n_r\] (`keccak_p1600`).
- The sponge as two types, `Absorbing` and `Squeezing`, for any rate and `Domain` byte. Every sponge wipes its state on drop.
- SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128, SHAKE256 and Keccak-256, each as an incremental type and a one-call function.
- cSHAKE128 and cSHAKE256, KMAC128 and KMAC256, and KMACXOF128 and KMACXOF256 (SP 800-185).
- `x2` and `x4`: two and four states per call, with `SpongeX2` and `SpongeX4` for single-block sponges. NEON with `FEAT_SHA3` on aarch64 (detected at run time under `std`), `simd128` on wasm32, and AVX2 on x86_64.
- A differential fuzz target against RustCrypto's crates, tiny-keccak, SP 800-185's KMAC over tiny-keccak's cSHAKE and xwing-mlkem's earlier Keccak, with planted-bug canaries and a seeded replay.
- A Lean proof, over the Charon and Aeneas extraction, that the 64-byte Keccak-256 path equals the portable permutation on Keccak-256's padded block (`lean/kmac`), and that its NEON permutation with `FEAT_SHA3` returns the same four lanes, with each intrinsic defined by its model in `lean/arm-a64`.
- A Lean proof that the portable permutation is FIPS 202's Keccak-p\[1600, 24\] on the specification package's lanes (`lean/kmac/KeccakKmac/Proofs/Spec.lean`), over an extraction of the whole public API with its aarch64 backends.
- A Lean proof that `keccak_p1600` is FIPS 202's Keccak-p\[1600, n_r\] for every round count up to 24 (`lean/kmac/KeccakKmac/Proofs/Spec.lean`).
- A Lean proof that a byte-at-a-time sponge on 64-bit lanes equals FIPS 202's KECCAK\[c\], with SHA-3, SHAKE, Keccak-256, cSHAKE, KMAC and KMACXOF stated through it (`lean/Keccak/SpongeBytes.lean`).
- A Lean proof that the extracted `Absorbing` and `Squeezing` are that sponge, and that `shake128`, `shake256`, the one-call and incremental SHA-3 functions and Keccak-256 compute FIPS 202 (`lean/kmac/KeccakKmac/Proofs/Sponge.lean`). The 64-byte Keccak-256 input takes the node path, which `keccak256_64_eq` covers against the portable permutation.
- A Lean proof that the two- and four-state permutations with the SHA-3 instructions are Keccak-p\[1600, 24\] on each state (`lean/kmac/KeccakKmac/Proofs/NeonX2.lean`), and the same for the plain-NEON permutations without them (`NeonPlain.lean`).
- A Lean proof that the AVX2 and simd128 permutations, extracted for x86_64 and wasm32, are Keccak-p\[1600, 24\] on each state, with the dispatch and the other functions those targets compile differently (`lean/kmac/KeccakKmac/Proofs/Avx2.lean`, `Wasm.lean`).
- A Lean proof that `fips202::keccak256` writes Keccak-256 on a 64-byte input through the node path, and so on every input (`lean/kmac/KeccakKmac/Proofs/Keccak256.lean`).
- A Lean proof that the extracted `left_encode`, `right_encode`, `bytepad` absorption, cSHAKE, KMAC and KMACXOF compute SP 800-185 on bytes (`lean/kmac/KeccakKmac/Proofs/Sp800185.lean`).
- A Lean proof that each lane of `SpongeX2` and `SpongeX4` is an independent single-state sponge over its input, block for block, and so SHAKE128 or SHAKE256 of it with SHAKE's domain, that `Squeezing::squeeze_block` writes the next block of the output stream, and that dropping either sponge zeroes its lanes (`lean/kmac/KeccakKmac/Proofs/Multi.lean`).
- A Lean proof that the XAR-only NEON round's one-, two- and four-state and node permutations are Keccak-p\[1600, 24\] (`lean/kmac/KeccakKmac/Proofs/NeonXar.lean`), with its inline-assembly XAR defined by the instruction's model.
- Kani harnesses (`src/proofs.rs`) for the wipe and for the memory safety of every NEON entry point's `unsafe` intrinsics, loads and stores, with the fused and the XAR-only round.
- A Kani harness for the AVX2 four-state permutation's `unsafe` call and intrinsics, which runs on an x86_64 host.
- A constant-time review, an assembly listing of branches and selects (`scripts/ct_asm.sh`) and a dudect timing test (`examples/keccak_kmac_dudect.rs`).
- The FIPS 202, Keccak-256, SP 800-185 and RFC 9861 known-answer vectors, an instruction, cycle and heap benchmark against `sha3` and `keccak`, and a separate comparison against tiny-keccak and Plonky3's Keccak.
- Lean theorems for the streaming `CShake128`, `CShake256`, `Kmac128` and `Kmac256`: `new`, `update`, `finalize`, `finalize_into`, `finalize_xof` and each reader squeeze, against SP 800-185 on bytes. Also `x4_shake256_blocks`, and `x2_absorb_final_refuses` and `x4_absorb_final_refuses`, which show that `absorb_final` panics on an input as long as the rate.

### Changed

- The permutations leave no lanes of the state in the stack frames below their caller: each kernel is compiled out of line, and each public operation zeroes those frames once with `ct_wipe::wipe_stack` when it returns. Hidden `_unwiped` permutations let `hash-sigs` wipe once per chain or tree walk. `Absorbing::finalize` and the one-call SHAKE, cSHAKE, KMAC and KMACXOF functions no longer leave a copy of the absorbed state, nor the 64-byte Keccak-256 path a copy of the digest. A permutation takes up to 1.3% more instructions, the 64-byte Keccak-256 2.6% more, and the one-call SHAKE256 6% fewer.
- On x86_64 the 64-byte Keccak-256 path wipes 512 octets below its caller in place of 448. `keccak256_64` calls nothing, so it keeps the node hash's state in the 128-octet red zone below its 384-octet frame, and the residue example found the state there after the wipe. aarch64 keeps 448.
- A dropped sponge's state is wiped through the ct library's `ct-wipe` in place of the crate's own volatile writes, with the same instructions per call.
- The Lean extraction keeps `simd::neon::sha3_available` and `simd::avx2::available` opaque, and the x86_64 extraction builds without AVX2. The theorems about `keccak_f1600`, `keccak_f1600_x2`, `keccak_f1600_x4` and the Keccak-256 node path hold whatever the CPU answers, as on iOS, Android, Linux and x86_64, where the crate asks at run time. `x86.x4_dispatch_spec` is folded into `x86.keccak_f1600_x4_spec`.
