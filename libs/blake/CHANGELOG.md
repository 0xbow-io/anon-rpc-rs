# Changelog

## [Unreleased]

blake3-hash and blake2-hash are the BLAKE libraries of the Privacy Pools Rust libraries. They have no release, and their APIs might change before 0.1.0.

### Added

- `blake3-hash`: `hash`, `keyed_hash`, `derive_key`, `hash_xof`, and `Hasher` in all three modes with an `OutputReader` that reads from any offset up to 2^64 bytes.
- `blake3-hash`: `hmac`, `hmac_verify` and `Hmac`, with the bytes of RustCrypto's `SimpleHmac<blake3::Hasher>` and tags compared in constant time, and `hkdf`, `hkdf_extract` and `Prk`, with the bytes of `SimpleHkdf<blake3::Hasher>`.
- `blake3-hash`: NEON kernels for eight and four chunks, parents and output blocks on aarch64, and SSE4.1 kernels for four on x86_64, detected at run time under `std`.
- `blake2-hash`: BLAKE2b with keys of 0 to 64 bytes and outputs of 1 to 64 bytes (RFC 7693), as `Blake2b` and the one-call `blake2b`, plus `blake2b_512` and `blake2b_mac_256` for Lioness.
- Known-answer files from the official BLAKE3 recipe, RustCrypto's HMAC and HKDF and blake2b_simd, and RFC 7693's Appendix A and Appendix E self-test.
- A differential fuzz target against the official blake3, blake2 and blake2b_simd crates and RustCrypto's HMAC and HKDF, with eight planted-bug canaries and a seeded replay.
- Kani proofs that the NEON loads and stores round-trip every value.
