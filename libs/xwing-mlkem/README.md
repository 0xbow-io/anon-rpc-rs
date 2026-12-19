# xwing-mlkem

xwing-mlkem implements post-quantum KEMs with first-party code: ML-KEM-768 and ML-KEM-1024 (FIPS 203) on one implementation, X25519 (RFC 7748), the X-Wing hybrid KEM over ML-KEM-768 and X25519, and the MLKEM1024-P384 hybrid KEM over ML-KEM-1024 and P-384. It has two crates: `crates/ml-kem` (package `provisional-ml-kem`, library `ml_kem`) holds ML-KEM, and `crates/xwing-mlkem` holds the two hybrid KEMs over it and re-exports its `keccak` module. The Keccak functions they use (SHA3-256, SHA3-512, SHAKE128, SHAKE256) come from the first-party [keccak-kmac](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/keccak) library, and X25519 and P-384 come from the first-party `x25519` and `ecc-p384` crates of [ecc](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ecc), and this crate re-exports `x25519`. The Privacy Pools v2 Rust SDK uses X-Wing for its note and ASP-registration ciphertexts and scans notes by trial decapsulation. It is `no_std` with an optional `std` feature and allocates nothing. Its own code contains no `unsafe`. The `unsafe` it links sits in keccak-kmac's SIMD permutations and in the guard of the `ecc-field` crate that sets the Arm data-independent timing flag (PSTATE.DIT) around P-384's secret-scalar operations.

This implementation is unaudited. Get an external audit before you use it in production.

X-Wing follows [draft-connolly-cfrg-xwing-kem-11](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/11/) (September 2026), which the `xwing::DRAFT` constant also records, and passes that draft's test vectors. MLKEM1024-P384 follows [draft-irtf-cfrg-concrete-hybrid-kems-04](https://datatracker.ietf.org/doc/draft-irtf-cfrg-concrete-hybrid-kems/04/) section 4.3, the CG framework of [draft-irtf-cfrg-hybrid-kems-12](https://datatracker.ietf.org/doc/draft-irtf-cfrg-hybrid-kems/12/) section 5.5, and passes the concrete draft's test vectors.

## Decapsulate with a cached key

Scanning many ciphertexts under one key is the case the API is built for. `DecapsulationKey::from_seed` expands the key once, including the matrix Â in the NTT domain, and each `decapsulate` call reuses it:

```rust
use ml_kem::mlkem768::DecapsulationKey;

let dk = DecapsulationKey::from_seed(&[7; 64]);
let (ct, sender) = dk.encapsulation_key().encapsulate_derand(&[9; 32]);
let receiver = dk.decapsulate(&ct);
assert_eq!(sender.as_bytes(), receiver.as_bytes());
```

ml-kem's `mlkem768` and `mlkem1024` modules have the same API. It is derandomized: the caller passes the 64-byte seed `d || z` and the 32-byte encapsulation randomness, which must come from a cryptographically secure generator. `EncapsulationKey::from_bytes` runs the modulus check of FIPS 203 section 7.2, and `DecapsulationKey::from_bytes` runs the hash check of section 7.3. Decapsulation rejects implicitly, so it returns a shared secret for every ciphertext.

xwing-mlkem's `xwing` module has the same shape: `xwing::DecapsulationKey::from_seed` expands the 32-byte X-Wing seed once, and the expanded key decapsulates many ciphertexts. Its X25519 is the first-party `x25519` crate; `xwing::DecapsulationKeyWith` and `xwing::EncapsulationKeyWith` accept another implementation of the `xwing::X25519` trait, which the fuzz crate's tests use to cross-check against `x25519-dalek`.

`mlkem1024_p384::DecapsulationKey::from_seed` expands the 32-byte MLKEM1024-P384 seed into the ML-KEM-1024 key and the P-384 key pair. `decapsulate` returns `Error::InvalidCiphertext` when the ciphertext's P-384 half isn't a point on the curve, the explicit rejection of hybrid-kems-12 section 4.2. To try one key on many ciphertexts, `decapsulate_batch` decapsulates an array of them with one field inversion for all the P-384 halves, and each result equals what `decapsulate` returns for that ciphertext.

## Specifications

| Module | Specification |
|---|---|
| `ml_kem::mlkem768`, `mlkem1024` | FIPS 203 section 8, ranks 3 and 4. |
| `ml_kem` core | K-PKE and ML-KEM internals, FIPS 203 Algorithms 13 to 18, with section 7.2's encapsulation key check and section 7.3's decapsulation key check. |
| `ml_kem` encoding | FIPS 203 section 4.2.1 and Algorithms 5 and 6. |
| `ml_kem` sampling | `SampleNTT` and `SamplePolyCBD_2`, FIPS 203 Algorithms 7 and 8. |
| `ml_kem` polynomials | The NTT and its products, FIPS 203 Algorithms 9 to 12. |
| `ml_kem::keccak` | SHA3-256, SHA3-512, SHAKE128 and SHAKE256, FIPS 202. |
| `xwing` | draft-connolly-cfrg-xwing-kem-11: key expansion (section 5.5.1), `EncapsulateDerand` (section 5.4.1), whose 64-byte `eseed` is 32 bytes of ML-KEM randomness then the ephemeral X25519 scalar, and `Decapsulate` (section 5.5). |
| `mlkem1024_p384` | draft-irtf-cfrg-concrete-hybrid-kems-04 section 4.3 over the CG framework of draft-irtf-cfrg-hybrid-kems-12 section 5.5, with `expandDecapsKeyG` (section 5.1.1). The 80 bytes of encapsulation randomness are ML-KEM's `m` then the 48-byte seed of the ephemeral P-384 scalar, as the concrete draft's Appendix A states, and a seed that isn't a valid scalar returns `Error::RejectionSamplingFailed`. The P-384 shared secret is the x-coordinate of SEC 1 section 2.3.3's uncompressed point. |

## Differences from the drafts

`mlkem1024_p384::EncapsulationKey::from_bytes` runs FIPS 203's modulus check on the key's ML-KEM-1024 half and refuses a key that fails it with `Error::InvalidEncapsulationKey`. The concrete draft's `EncapsDerand` skips input checks, so for such a key the draft's composition returns a ciphertext where this crate returns the error. The crate checks because a recipient's encapsulation key can come from anyone. The differential fuzzing counts these inputs as the one expected refusal class, `modulus-check-refusals`, and requires every other output to match.

`SampleNTT` (FIPS 203, Algorithm 7) squeezes at most five SHAKE128 blocks, 840 bytes, per polynomial and panics if they leave the polynomial unfilled. FIPS 203 leaves the loop unbounded and its Appendix B allows this bound of 280 iterations, which fails with probability below 2^-261 for each polynomial. The loop reads only the public rho, so the bound changes no output for any key that can occur in practice, and the API is unchanged.

## Performance

Cached ML-KEM-768 decapsulation takes 88,704 instructions on an Apple silicon Mac, against 94,813 for libcrux-ml-kem's NEON code and 246,510 for its portable code; cached ML-KEM-1024 decapsulation takes 123,367 against 129,249 and 327,703. On wasm32 with simd128, cached ML-KEM-768 decapsulation takes 357,175 wasmtime fuel units against 590,860 for libcrux. Cached MLKEM1024-P384 decapsulation takes 3.61 million instructions against 5.07 million for the draft's composition of libcrux-ml-kem, RustCrypto `p384` and `sha3`, and batches of 16 take 3.47 million a ciphertext. [Performance](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/xwing-mlkem/performance) has every operation, the method, and the measured effect of each optimization; [`docs/unsafe-question.md`](https://github.com/0xbow-io/privacy-pools-sdk-rs-v2/blob/main/libs/xwing-mlkem/docs/unsafe-question.md) explains the remaining aarch64 gap on uncached decapsulation.

## Verification

The tests in `crates/ml-kem/tests` and `crates/xwing-mlkem/tests` check:

- the ML-KEM-768 and ML-KEM-1024 NIST ACVP key generation, encapsulation, decapsulation and key-check vectors, and the Wycheproof ML-KEM-768 and ML-KEM-1024 vectors (sources and SHA-256 digests are in each file's header under `crates/ml-kem/tests/data`);
- the X-Wing draft-11 test vectors, and the concrete-hybrid-kems-04 vectors for MLKEM1024-P384 and MLKEM768-X25519 (which is X-Wing), including the intermediate keys and the batch decapsulation.

The tests in `crates/xwing-mlkem/fuzz/tests`, a workspace with its own lockfile, check SHAKE256 absorbed and squeezed in two pieces against `shake`, and X25519 of the base point on edge scalars against `curve25519-dalek`. They also pass the X-Wing draft-11 vectors through `x-wing`, and hold the dudect timing tests of X25519.

`cargo xtask libs xwing-mlkem lint` runs Clippy on both crates and the benchmarks, on the library for thumbv7em-none-eabihf and for wasm32 with and without simd128, and rustdoc, all with warnings denied; `cargo xtask libs xwing-mlkem test` runs the library's tests, and `cargo xtask libs xwing-mlkem oracles` the fuzz crate's, which `cargo xtask release` runs as the `libs-oracles` gate. `crates/xwing-mlkem/fuzz` has cargo-fuzz targets against the same Rust implementations, and its `mlkem1024_p384` target compares ML-KEM-1024 with libcrux-ml-kem and RustCrypto `ml-kem`, and MLKEM1024-P384 with the draft's composition of an ML-KEM-1024 oracle, RustCrypto `p384` and `sha3`, with planted bugs that the comparison must catch. `cargo xtask libs xwing-mlkem replay --oracle` runs that comparison on 2,000 generated inputs for each of two seeds and checks the digest of the first-party outputs; the release gate `libs-fuzz-oracles` runs it. `cargo xtask libs xwing-mlkem replay`, which the `libs-fuzz-check` gate runs, replays the same inputs without the fuzz crate's `oracle` feature: it builds none of those crates, puts the library's own answers where theirs went, and checks the same digests and canaries. `scripts/noble-differential.sh` compares against `@noble/post-quantum` 0.7.1.

`crates/ml-kem/lean/check.sh` extracts ml-kem's ML-KEM core, ML-KEM-768 and ML-KEM-1024 to Lean with Charon and Aeneas, and `crates/xwing-mlkem/lean/check.sh` extracts xwing-mlkem's X-Wing and MLKEM1024-P384 on top of that extraction. Each fails on any warning or on a difference from the committed extraction, and checks the proofs against the specification in `lean`. They prove, for every input, that Montgomery and Barrett reduction, the NTT and inverse NTT, base multiplication, the byte encodings, Compress and Decompress, the rejection sampling of `SampleNTT`, the centered binomial sampling, key expansion, the encapsulation key check, K-PKE encryption and decryption, and ML-KEM encapsulation and decapsulation with implicit rejection compute what FIPS 203 specifies. They prove X-Wing's key expansion, encapsulation and decapsulation against its draft, and MLKEM1024-P384's, batched decapsulation included, against the CG framework of the hybrid KEM drafts, with an error exactly where the framework has one. The hashes, X25519 and the P-384 group rest on the proofs of `keccak-kmac`, `x25519` and `ecc-p384`, and the hybrids' ML-KEM on ml-kem's, which each check compiles with its crate's. One hypothesis is left, `Fills`: key expansion from a seed or from an encoded key assumes that every `SampleNTT` run for the key's matrix ends within the 280 passes the code allows, past which the code panics. A run fails with probability 2^-261.2, the chance that 560 candidates, each below q with probability 3329/4096, hold fewer than 256 below q, so a key's matrix fails with probability below 2^-258 for ML-KEM-768 and 2^-257 for ML-KEM-1024. A peer chooses the seed of an encoded key, and finding one that fails takes about 2^257 SHAKE128 runs. The batched decapsulation theorems also take at most 256 ciphertexts, which `decapsulate_batch` asserts. `--regen` rewrites the extraction and `axioms.expected`.

`cargo run --release -p xwing-mlkem --example xwing_mlkem_dudect` runs a Welch t-test timing check on ML-KEM-768 and ML-KEM-1024 decapsulation with implicit rejection, key expansion, X-Wing decapsulation, MLKEM1024-P384 decapsulation (single and batched), and its P-384 half alone. A quiet run on 9 and 10 December 2026 took 5,000,000 samples per test with three seeds on an Apple silicon Mac. It repeated the four ML-KEM decapsulation tests that an earlier run under load took past the 4.5 threshold. With DIT off the largest |t| was 2.54, and a null test, whose two classes share their inputs, reached 2.35. The control with a known leak reached 7,988 or more. [Constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/xwing-mlkem/constant-time-review) reviews every branch and table lookup on secret data and has the results for every test.

The crate builds with Rust 1.94.1 and later for aarch64 (macOS, iOS, Android), armv7 Android, x86_64 (Linux, macOS, Android), and wasm32 with and without simd128.

## License

Licensed under either of MIT or Apache-2.0 at your option.
