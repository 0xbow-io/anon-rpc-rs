# xwing-mlkem

This directory holds `crates/ml-kem` (package `provisional-ml-kem`, library `ml_kem`): ML-KEM-768 and ML-KEM-1024 (FIPS 203) on one first-party implementation. anon-rpc-rs uses it for the hybrid key shares of `tls-client-floor`. The Keccak functions it uses (SHA3-256, SHA3-512, SHAKE128, SHAKE256) come from the first-party [keccak-kmac](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/keccak) library. It is `no_std` with an optional `std` feature and allocates nothing. Its own code contains no `unsafe`; the `unsafe` it links sits in keccak-kmac's SIMD permutations.

The directory keeps the name of the Privacy Pools v2 Rust SDK library it was copied from, whose `xwing-mlkem` crate also held the X-Wing and MLKEM1024-P384 hybrid KEMs. anon-rpc-rs uses only ML-KEM, so this copy leaves that crate out; [CHANGELOG.md](CHANGELOG.md) records what went with it.

This implementation is unaudited. Get an external audit before you use it in production.

## Decapsulate with a cached key

Decapsulating many ciphertexts under one key is the case the API is built for. `DecapsulationKey::from_seed` expands the key once, including the matrix Â in the NTT domain, and each `decapsulate` call reuses it:

```rust
use ml_kem::mlkem768::DecapsulationKey;

let dk = DecapsulationKey::from_seed(&[7; 64]);
let (ct, sender) = dk.encapsulation_key().encapsulate_derand(&[9; 32]);
let receiver = dk.decapsulate(&ct);
assert_eq!(sender.as_bytes(), receiver.as_bytes());
```

The `mlkem768` and `mlkem1024` modules have the same API. It is derandomized: the caller passes the 64-byte seed `d || z` and the 32-byte encapsulation randomness, which must come from a cryptographically secure generator. `EncapsulationKey::from_bytes` runs the modulus check of FIPS 203 section 7.2, and `DecapsulationKey::from_bytes` runs the hash check of section 7.3. Decapsulation rejects implicitly, so it returns a shared secret for every ciphertext.

## Specifications

| Module | Specification |
|---|---|
| `ml_kem::mlkem768`, `mlkem1024` | FIPS 203 section 8, ranks 3 and 4. |
| `ml_kem` core | K-PKE and ML-KEM internals, FIPS 203 Algorithms 13 to 18, with section 7.2's encapsulation key check and section 7.3's decapsulation key check. |
| `ml_kem` encoding | FIPS 203 section 4.2.1 and Algorithms 5 and 6. |
| `ml_kem` sampling | `SampleNTT` and `SamplePolyCBD_2`, FIPS 203 Algorithms 7 and 8. |
| `ml_kem` polynomials | The NTT and its products, FIPS 203 Algorithms 9 to 12. |
| `ml_kem::keccak` | SHA3-256, SHA3-512, SHAKE128 and SHAKE256, FIPS 202. |

## Difference from FIPS 203

`SampleNTT` (FIPS 203, Algorithm 7) squeezes at most five SHAKE128 blocks, 840 bytes, per polynomial and panics if they leave the polynomial unfilled. FIPS 203 leaves the loop unbounded and its Appendix B allows this bound of 280 iterations, which fails with probability below 2^-261 for each polynomial. The loop reads only the public rho, so the bound changes no output for any key that can occur in practice, and the API is unchanged.

## Performance

Cached ML-KEM-768 decapsulation takes 88,704 instructions on an Apple silicon Mac, against 94,813 for libcrux-ml-kem's NEON code and 246,510 for its portable code; cached ML-KEM-1024 decapsulation takes 123,367 against 129,249 and 327,703. On wasm32 with simd128, cached ML-KEM-768 decapsulation takes 357,175 wasmtime fuel units against 590,860 for libcrux. [Performance](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/xwing-mlkem/performance) has every operation, the method, and the measured effect of each optimization; [`docs/unsafe-question.md`](docs/unsafe-question.md) explains the remaining aarch64 gap on uncached decapsulation.

`crates/xwing-mlkem-bench` measures each operation against libcrux-ml-kem and RustCrypto `ml-kem`, natively and on wasm32 under its `wasm-fuel` host, and ML-KEM-768 natively against aws-lc-rs; `scripts/bench.sh` runs it. Its `x25519_insns` benchmark measures the first-party `x25519` crate of `libs/ecc` against `x25519-dalek`, and `scripts/x25519_wasm_insns.sh` runs that benchmark on wasm32. [`docs/unsafe-question-x25519.md`](docs/unsafe-question-x25519.md) records the open question about SIMD lanes for that crate.

## Verification

The tests in `crates/ml-kem/tests` check the ML-KEM-768 and ML-KEM-1024 NIST ACVP key generation, encapsulation, decapsulation and key-check vectors, and the Wycheproof ML-KEM-768 and ML-KEM-1024 vectors. Each file under `crates/ml-kem/tests/data` names its source and SHA-256 digest in its header, and `crates/ml-kem/tests/data/convert.py` writes the files from those sources.

`fuzz` is a cargo workspace with its own lockfile. Its targets compare ml-kem with the releases it replaces:

- `mlkem_encaps` and `mlkem_decaps` compare ML-KEM-768 encapsulation, the encapsulation key check, decapsulation and key reloading with libcrux-ml-kem.
- `mlkem1024` compares ML-KEM-1024 key generation, encapsulation, decapsulation of a corrupted ciphertext, key reloading and the key check with libcrux-ml-kem and RustCrypto `ml-kem`. Two planted bugs, a skipped implicit rejection and a skipped modulus check, must each be caught.
- `keccak` compares SHA3-256 and SHAKE128 absorbed in two pieces, SHA3-512 and SHAKE256 with RustCrypto's `sha3` and `shake`.

The workspace's test checks SHAKE256 absorbed and squeezed in two pieces against `shake`. Its replay runs the `mlkem1024` checks on 2,000 generated inputs from a seed, twice, and requires equal counts and digests, each check on at least nine in ten inputs, and every armed canary fired. The digest covers the first-party outputs only:

```sh
cd libs/xwing-mlkem/fuzz
cargo run --release --example replay -- --seed 1 --digest a109267b33ac70b7
```

Without the `oracle` feature (`--no-default-features`), the replay builds none of the oracle crates, puts the library's own answers where theirs went, and checks the same digest and canaries. `scripts/noble-differential.sh` compares ML-KEM-768 with `@noble/post-quantum` 0.7.1.

`crates/ml-kem/lean/check.sh` extracts ml-kem's ML-KEM core, ML-KEM-768 and ML-KEM-1024 to Lean with Charon and Aeneas. It fails on any warning or on a difference from the committed extraction, and checks the proofs against the specification in `lean`, whose own `lean/check.sh` runs the specification on the vectors in `crates/ml-kem/tests/data` and on the NIST ACVP and Wycheproof sets that `lean/vectors-official/official.py` writes. The proofs show, for every input, that Montgomery and Barrett reduction, the NTT and inverse NTT, base multiplication, the byte encodings, Compress and Decompress, the rejection sampling of `SampleNTT`, the centered binomial sampling, key expansion, the encapsulation key check, K-PKE encryption and decryption, and ML-KEM encapsulation and decapsulation with implicit rejection compute what FIPS 203 specifies. The hashes rest on the proofs of `keccak-kmac`, which the check compiles with the crate's. The check also extracts the crate as wasm32 with simd128, 32-bit ARM, i686 and x86_64 compile it, each over keccak-kmac's build for the same target, and proves every function equal to the host's, the fused `decompress10` and the barrier-free `opaque` that every target but aarch64 runs included, so the API theorems hold on each. `Proofs/External.lean` proves the hand-written ct-choice and ct-wipe operations equal to those crates' extractions. One hypothesis is left, `Fills`: key expansion from a seed or from an encoded key assumes that every `SampleNTT` run for the key's matrix ends within the 280 passes the code allows, past which the code panics. A run fails with probability 2^-261.2, the chance that 560 candidates, each below q with probability 3329/4096, hold fewer than 256 below q, so a key's matrix fails with probability below 2^-258 for ML-KEM-768 and 2^-257 for ML-KEM-1024. A peer chooses the seed of an encoded key, and finding one that fails takes about 2^257 SHAKE128 runs. `--regen` rewrites the extraction and `axioms.expected`.

`cargo run --release -p provisional-ml-kem --example mlkem_dudect` runs a Welch t-test timing check on ML-KEM-768 and ML-KEM-1024 decapsulation with implicit rejection and on key expansion. A quiet run on 9 and 10 December 2026, when the check also covered the hybrid KEMs, took 5,000,000 samples per test with three seeds on an Apple silicon Mac. With DIT off, the largest |t| over all its tests was 2.54, and a null test, whose two classes share their inputs, reached 2.35. The control with a known leak reached 7,988 or more. The program holds PSTATE.DIT unless its third argument is `nodit`. It gives both classes of a test one aligned slot, and each sample reads the entries of both classes and picks one with a mask. An earlier harness flagged the one-rho key checks with DIT off, at up to 13.75 over 1,000,000 samples, because its fixed class repeated the same work before the clock. With one slot they pass with DIT on and off over seeds 1 to 3. Their null checks pass too: one repeats a key in both classes, and one varies a pool. [Constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/xwing-mlkem/constant-time-review) reviews every branch and table lookup on secret data and has the results for every test. `scripts/mlkem_ct_asm.sh` lists the conditional branches and selects that release codegen emits in the decapsulation path on aarch64.

The crate builds with Rust 1.94.1 and later for aarch64 (macOS, iOS, Android), armv7 Android, x86_64 (Linux, macOS, Android), and wasm32 with and without simd128.

## License

Licensed under either of MIT or Apache-2.0 at your option.
