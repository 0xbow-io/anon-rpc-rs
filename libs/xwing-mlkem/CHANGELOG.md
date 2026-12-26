# Changelog

## [Unreleased]

### Removed

- The `xwing-mlkem` crate, with its X-Wing and MLKEM1024-P384 hybrid KEMs, their tests, vectors, Lean proofs and specifications, fuzz targets, benchmarks and dudect tests, is gone from this copy, because anon-rpc-rs uses only ML-KEM. `crates/ml-kem` keeps its tests, proofs, vectors and benchmarks. The fuzz workspace moves to `fuzz/` with ml-kem's targets and replay, the ML-KEM dudect tests and the noble vector generator move to `crates/ml-kem/examples`, and the ML-KEM half of `convert.py` moves to `crates/ml-kem/tests/data`. The X25519 tests go with the crate too, and `libs/ecc` keeps its own; `crates/xwing-mlkem-bench` still measures the first-party X25519 against x25519-dalek.

xwing-mlkem holds `ml-kem`, the first-party ML-KEM-768 and ML-KEM-1024 of the Privacy Pools v2 Rust SDK. It has no release, and its API might change before 0.1.0.

### Added

- `keccak`: Keccak-f\[1600\] (`keccak_f1600`), `sha3_256`, `sha3_512`, `shake128`, `shake256`, and the incremental `Sha3_256`, `Sha3_512`, `Shake128` and `Shake256` types, re-exported from keccak-kmac. Every sponge wipes its state on drop. On aarch64 with `FEAT_SHA3` the permutation uses the SHA-3 instructions, and ML-KEM's batched sampling permutes two states together with them or with wasm `simd128`.
- `mlkem768`: ML-KEM-768 per FIPS 203. `DecapsulationKey::from_seed` (key generation from `d || z`), `DecapsulationKey::from_bytes` with the section 7.3 hash check, `EncapsulationKey::from_bytes` with the section 7.2 modulus check, `EncapsulationKey::encapsulate_derand`, and `DecapsulationKey::decapsulate` with implicit rejection. Both key types cache the expanded matrix Â, so repeated decapsulations skip its sampling.
- Test vectors from NIST ACVP and Wycheproof; differential tests against libcrux-ml-kem, RustCrypto and `@noble/post-quantum`; cargo-fuzz targets; a dudect timing test; and an instruction-count benchmark harness.
- `mlkem1024`: ML-KEM-1024 per FIPS 203, with the same API as `mlkem768` and the same code: both parameter sets instantiate one implementation generic over k.
- Test vectors for ML-KEM-1024 from NIST ACVP and Wycheproof; differential tests of ML-KEM-1024 against libcrux-ml-kem and RustCrypto `ml-kem`; the `mlkem1024` fuzz target and its seeded replay, the `replay` example in `fuzz/`; and dudect tests of ML-KEM-1024 decapsulation.

### Changed

- ML-KEM moves into its own crate, `crates/ml-kem`: package `provisional-ml-kem`, library `ml_kem`. `xwing_mlkem::mlkem768` and `xwing_mlkem::mlkem1024` are `ml_kem::mlkem768` and `ml_kem::mlkem1024`, and the items in `xwing_mlkem::mlkem` (`SharedSecret`, `Error`, `SEED_LEN`, `SHARED_SECRET_LEN` and the length functions) are at the root of `ml_kem`. `SharedSecret::new` builds a shared secret from 32 bytes. Outputs, test vectors and the fuzz replay digests are unchanged.
- `crates/ml-kem/lean` extracts ML-KEM with Charon and Aeneas and proves ML-KEM-768 and ML-KEM-1024 against the FIPS 203 specification in `lean/`, on the proofs of `keccak-kmac`.
- Barrett reduction returns the reduced value for every `i16`. For inputs above 31625 in magnitude the product inside it overflowed `i16`; every caller's input stays within 26625 (the NTT's output bound), so no output changes, and the Lean proof now covers the whole range.
- Secrets are wiped with ct-wipe's `Wipe` in place of `zeroize`, and the implicit rejection selects with ct-choice's `Choice` and `CtSelect` in place of the crate's own `ct` module. Instruction counts are unchanged within 0.7%.
- On aarch64, decapsulation's ciphertext comparison and the compression in its re-encryption pass each secret word through ct-choice's register barrier, so no secret leaves a vector register through `FMOV` (general), which Arm doesn't list among the instructions with data-independent timing; ct-taint finds no such instruction on secret data in either decapsulation. ML-KEM-768 decapsulation with an expanded key takes 2.9% more instructions, ML-KEM-1024 0.8%; encapsulation keeps the vectorized compression.
- `SampleNTT` squeezes at most five SHAKE128 blocks per polynomial, the bound of FIPS 203 Appendix B, and panics past it, which happens with probability below 2^-261. The loop was unbounded.
- The ML-KEM-768 API moves from `mlkem` to `mlkem768`: `mlkem::DecapsulationKey` is `mlkem768::DecapsulationKey`, and the encapsulation key, `Ciphertext` and the length constants move with it. The items both parameter sets share are at the root of `ml_kem`: `SharedSecret`, `Error`, `SEED_LEN`, `SHARED_SECRET_LEN`, and the length functions of k.
