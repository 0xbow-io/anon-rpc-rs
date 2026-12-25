# ml-dsa

ML-DSA signature verification (FIPS 204) in the `no_std` crate `ml-dsa-verify`, with no dependencies outside this repository. It verifies ML-DSA-44, ML-DSA-65 and ML-DSA-87 signatures:

- ML-DSA.Verify (FIPS 204 Algorithm 3), with a context string of up to 255 bytes.
- HashML-DSA.Verify (Algorithm 5) with any of 12 pre-hash functions, the ones ACVP tests: SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224, SHA-512/256, SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128 and SHAKE256.

```rust
use ml_dsa_verify::{ParameterSet, VerifyingKey};

# let (encoded, message, signature) = ([0u8; 1312], b"message", [0u8; 2420]);
let key = VerifyingKey::decode(ParameterSet::MlDsa44, &encoded)?;
let verdict = key.verify(message, b"", &signature);
# assert!(verdict.is_err());
# Ok::<(), ml_dsa_verify::KeyError>(())
```

`VerifyingKey::decode` decodes the public key and computes `tr = H(pk, 64)` and `NTT(t1 · 2^d)` once, so each verification under the key starts from them. `verify_prehash` takes a `PreHash` and hashes the message with it. `ParameterSet::oid` and `ParameterSet::from_oid` convert between a parameter set and the DER encoding of its object identifier, which RFC 9881 uses in X.509. The crate doesn't sign or generate keys, and it doesn't allocate.

`keccak-kmac` provides SHAKE128, SHAKE256 and SHA-3, and `sha2-hmac` provides SHA-2. With the `std` feature, which is on by default, both detect the processor's SHA-3, SHA-2 and AVX2 instructions at run time.

## Specifications

| Module | FIPS 204 |
|---|---|
| `verify` | ML-DSA.Verify, HashML-DSA.Verify and ML-DSA.Verify_internal (Algorithms 3, 5 and 8). |
| `prehash` | Section 5.4.1. Algorithm 4 names SHA-256, SHA-512 and SHAKE128, and the section allows any approved hash or XOF; SHAKE128's output is 256 bits and SHAKE256's 512. |
| `encode` | Sections 7.1 and 7.2: SimpleBitUnpack, BitUnpack, HintBitUnpack and w1Encode (Algorithms 16, 18, 19, 21, 23, 27 and 28), little-endian bits read lowest first (Algorithms 12 and 13). |
| `sample` | Section 7.3: SampleInBall, RejNTTPoly and ExpandA (Algorithms 29, 30 and 32), bounded as Appendix C and Table 3 allow. |
| `ntt` | Algorithms 41, 42 and 45, with Appendix B's twiddles in Montgomery form. |
| `rounding` | Decompose, HighBits and UseHint (Algorithms 36, 37 and 40). |
| `params` | Tables 1 and 2, and the object identifiers of RFC 9881 section 2. |
| `kat` | Section 6's internal functions, for testing only, and the external `μ` that Algorithm 8 line 7 allows. |

## Verdicts

A verification returns `Ok(())` for a valid signature, or a `Refusal` that gives the first check that failed:

| Refusal | Check |
|---|---|
| `ContextTooLong` | The context is longer than 255 bytes. ML-DSA.Verify returns `⊥` (Algorithm 3 line 1) and HashML-DSA.Verify returns `false` (Algorithm 5 line 2). |
| `SignatureLength` | The signature isn't the parameter set's length: 2,420, 3,309 or 4,627 bytes. |
| `Hint` | HintBitUnpack returns `⊥` (Algorithm 21 lines 4, 9 and 17): a count that decreases or exceeds `ω`, positions in a row that don't strictly increase, or a nonzero byte after the last position. |
| `ZTooLarge` | `‖z‖∞ >= γ1 - β` (Algorithm 8 line 13). |
| `ChallengeMismatch` | The recomputed commitment hash `c̃'` differs from `c̃` (Algorithm 8 line 13). |
| `SamplingBound` | SampleInBall or RejNTTPoly reached its limit on SHAKE output, which Appendix C allows (see Limits). |

Every refusal other than `ContextTooLong` from `verify` is FIPS 204's `false`. `VerifyingKey::decode` returns `KeyError::Length` for a public key that isn't the parameter set's length: 1,312, 1,952 or 2,592 bytes. FIPS 204 section 3.6.2 returns `false` for every signature under such a key.

## Limits

FIPS 204 writes RejNTTPoly and SampleInBall as unbounded loops. Appendix C lets an implementation bound them, at no less than the limits of its Table 3, which a correct implementation reaches with probability about `2^-256` or less:

| Loop | Table 3's lowest limit | Limit in `ml-dsa-verify` |
|---|---|---|
| RejNTTPoly | 298 iterations, or 894 bytes of SHAKE128 | 6 SHAKE128 blocks: 1,008 bytes, 336 iterations |
| SampleInBall | 221 bytes of SHAKE256, its 8 sign bytes included | 2 SHAKE256 blocks: 272 bytes, its 8 sign bytes included |

A loop that needs to read past its limit refuses with `SamplingBound`, however it got there, as Appendix C requires. Compile-time assertions hold each limit at or over Table 3's.

The Lean specification states the same limits. `Bounds.fips204` leaves both loops unbounded, and `Bounds.profile` sets the limits of `ml-dsa-verify`. Under `Bounds.profile`, a loop that needs to read past its limit returns `SamplingBound.reached`. The Lean runner checks that `Bounds.profile` meets Table 3 and gives the unbounded verdict on every verification vector. It also checks that a limit one draw short of what every RejNTTPoly or SampleInBall needs returns `SamplingBound.reached`.

`ml-dsa-verify` tests `z` against `γ1 - β` before it samples, where the specification follows FIPS 204 and tests it last. A signature whose `z` is out of range and whose sampling reaches a limit is refused with `ZTooLarge` by the crate and with `SamplingBound.reached` by the specification. Both refuse it, and finding one means finding a seed that reaches a limit.

## Arithmetic

Coefficients are signed 32-bit integers modulo `q = 8,380,417`, in Montgomery form with `R = 2^32`. The forward and inverse transforms run the eight Cooley-Tukey and Gentleman-Sande layers of FIPS 204 Algorithms 41 and 42 on twiddle factors the compiler computes from `ζ = 1753`. Decompose divides without a division instruction, as the reference implementation of Dilithium does. ML-KEM's arithmetic in `xwing-mlkem` works modulo 3,329 on 16-bit coefficients, so the two libraries share no function.

`Â` has 16, 30 or 56 entries, and each one comes from a SHAKE128 stream of its own. Verification samples four entries at a time on the four-state Keccak permutation of `keccak-kmac`, and two at a time for the remainder. It multiplies each entry into `w` when it is sampled, and it absorbs each row of `w1` into the hash of `c̃'` when it is computed, so it never holds `Â` or `w1` whole.

Decompose takes the multiply-and-shift form of the Dilithium reference's `rounding.c` instead of FIPS 204's division by `2γ2`. A division whose time depends on its operand is the timing leak of RUSTSEC-2025-0144 in signing. Verification decomposes only public values, but this form is also the faster one.

## Constant time

Verification reads only public values: the public key, the message, the context and the signature. Its time depends on them, which reveals nothing that an observer doesn't already hold. The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ml-dsa/constant-time-review) confirms that no secret enters any function.

## Test vectors

`crates/ml-dsa-verify/tests/kat/` runs every vector of the Lean specification's files under `lean/vectors/` through the crate, 10,549 of them in 23 files, and requires each file's count to match the Lean runner's:

- FIPS 204's table of `zetas`, the boundaries of Decompose, UseHint and Power2Round, and fingerprints of each over all of `Z_q`.
- Hint encodings that HintBitUnpack accepts and each case it refuses.
- ACVP's sigVer cases and the Lean oracle's ML-DSA.Verify and HashML-DSA.Verify cases, each with its expected verdict.
- ACVP's keyGen and sigGen cases, the oracle's signing cases, libcrux's ML-DSA and HashML-DSA known answers, and RFC 9881's example keys.

The `kat` feature exposes FIPS 204's internal functions to the test, among them NTT, ExpandA, SampleInBall, HintBitUnpack and Verify_internal. The key generation and signing vectors give only the SHA3-256 digests of keys and signatures. To check them, the test builds KeyGen_internal and Sign_internal from FIPS 204's steps on top of those functions. Each key and signature must match its digest, and `ml-dsa-verify` must accept each signature. Power2Round, which verification doesn't use, runs only in that test-side signer.

```sh
cargo test -p ml-dsa-verify --test kat
```

The full sets of NIST's ACVP server and Wycheproof aren't committed. `lean/vectors-official/official.py` writes them into `lean/vectors-full/`, and the same test then runs those 2,467 cases too, external-μ cases included:

```sh
python3 -I libs/ml-dsa/lean/vectors-official/official.py DOWNLOAD_DIR
ML_DSA_REQUIRE_VECTORS_FULL=1 cargo test --release --locked -p ml-dsa-verify --test kat official_vector_sets -- --nocapture
```

Replace `DOWNLOAD_DIR` with the directory that holds the downloaded sources. `official.py` lists the files it reads and checks each one's SHA-256 digest before it writes anything.

## Differences from the incumbents

The differential fuzz target in `fuzz/` compares `ml-dsa-verify` with three verifiers: RustCrypto's `ml-dsa` 0.1.2, `libcrux-ml-dsa` 0.0.12 and `fips204` 0.5.2. The Lean specification's vector oracle writes its vectors with `fips204` and checks the other two against them. Each input picks a parameter set and generates a key pair from a seed with RustCrypto's KeyGen_internal. Then RustCrypto's Sign_internal signs one of four inputs:

- ML-DSA's `M'`, with a context of up to 255 bytes.
- HashML-DSA's `M'`, with one of the 12 pre-hashes.
- The message as `M'`, for Verify_internal.
- A message representative `μ`.

The harness formats `M'` from the text of FIPS 204, with the pre-hashes of RustCrypto's `sha2` and `sha3` crates, so it shares no code with `ml-dsa-verify`.

At most one mutation then changes what the verifiers receive:

- The signature: a bit anywhere, a bit of `c̃`, a coefficient of `z` set at or next to `γ1 - β` or at `±γ1`, its length, or all of it.
- The hint: each of HintBitUnpack's three refusals, or one extra position, which is a valid encoding of a different hint.
- The message, the context, the pre-hash, a context of 256 bytes, a bit of the public key, or its length.

An unmutated signature must verify, and every oracle that takes the input must give the verdict `ml-dsa-verify` gives. ML-DSA.Verify's `⊥` counts as a refusal. The public keys that libcrux and fips204 generate from the seed must equal RustCrypto's, and so must the ML-DSA signature that libcrux makes with the same randomness.

The verdicts agree on every input an oracle takes. Some inputs have no counterpart in an oracle's API, and the target counts each of these classes and asserts the verdict of `ml-dsa-verify`:

| Class | Oracles not compared | `ml-dsa-verify` | Why |
|---|---|---|---|
| Signature of the wrong length | libcrux, fips204 | refuses, as RustCrypto does | Both take a signature only as an array of the parameter set's length. |
| Public key of the wrong length | all three | `KeyError::Length` | All three take a public key only as an array of the parameter set's length. |
| An interface the oracle lacks | libcrux, fips204 | compared with RustCrypto | libcrux's HashML-DSA takes only SHAKE128, and fips204's takes all twelve pre-hash functions. Neither takes `μ`, and fips204 has no Verify_internal. RustCrypto has no HashML-DSA, so the target runs its Verify_internal on the `M'` the harness formats. |

No input reaches `SamplingBound`, so the bounded loops of `ml-dsa-verify` and the unbounded loops of the oracles never give different verdicts in practice.

When the caller gives `μ`, a public key with a different `t1` can verify the same signature, and every verifier agrees on that. FIPS 204 binds the public key through `tr` inside `μ`, so a caller that computes `μ` itself must compute it from the right key. A flip of bit `k` of a coefficient of `t1` moves at most `τ` coefficients of `w'_Approx` by `2^(13+k)`. For a low bit that is far less than `2γ2`, so UseHint often gives the same `w1'`.

Four canaries stand in for a broken verifier, and the harness must tell each one from RustCrypto's verdicts:

- A verifier that accepts every signature.
- A verifier that leaves the context out of `M'`.
- A verifier that leaves the pre-hash's object identifier out of HashML-DSA's `M'`.
- A verifier that skips HintBitUnpack's check that the bytes after the last hint position are zero.

The replay runs the target on 2,000 inputs generated from each of two seeds, twice per seed. It fails unless the two runs agree on every count and every check and class is reached. It also fails unless every canary fires each time it is armed and each seed's digest of the verdicts equals the committed one. The digest covers the first-party verdicts only. Without the fuzz crate's `oracle` feature, the replay builds neither `libcrux-ml-dsa` nor `fips204`, and uses RustCrypto's `ml-dsa` only to make the keys and signatures. It then checks each verdict against the committed digest, and each canary against the first-party verdict. Run both seeds from the repository root:

```sh
cargo run --release --locked --manifest-path libs/ml-dsa/fuzz/Cargo.toml --example replay --no-default-features -- --seed 1 --digest b6b1a54b2a2c8df2
cargo run --release --locked --manifest-path libs/ml-dsa/fuzz/Cargo.toml --example replay --no-default-features -- --seed 2 --digest e5273c5b5e8b7806
```

With the oracles, the same seeds must give the same digests:

```sh
cargo run --release --locked --manifest-path libs/ml-dsa/fuzz/Cargo.toml --example replay -- --seed 1 --digest b6b1a54b2a2c8df2
cargo run --release --locked --manifest-path libs/ml-dsa/fuzz/Cargo.toml --example replay -- --seed 2 --digest e5273c5b5e8b7806
```

## Benchmarks

`bench/` counts the instructions retired, cycles and heap allocations of a verification under `/usr/bin/time -l` on macOS. It compares `ml-dsa-verify` with RustCrypto's `ml-dsa` 0.1.2, `libcrux-ml-dsa` 0.0.12 with its default features, and `fips204` 0.5.2. Each verification decodes the public key from its bytes. Then it checks one ML-DSA.Verify signature over a 130-byte message with an empty context, the length of a TLS 1.3 `CertificateVerify` over SHA-256. The benchmark is a workspace of its own, so the other verifiers stay out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/ml-dsa/bench/Cargo.toml
libs/ml-dsa/bench/target/release/measure
```

On an Apple M5 Max, a verification takes these instructions per operation, the least of three runs on a loaded machine:

| Parameter set | `ml-dsa-verify` | `libcrux-ml-dsa` | RustCrypto's `ml-dsa` | `fips204` |
|---|---:|---:|---:|---:|
| ML-DSA-44 | 485,311 | 489,829 | 1,353,143 | 1,170,193 |
| ML-DSA-65 | 742,410 | 777,257 | 2,067,806 | 1,857,219 |
| ML-DSA-87 | 1,156,982 | 1,193,572 | 3,096,725 | 3,020,711 |

`ml-dsa-verify` retires 1% to 4% fewer instructions than `libcrux-ml-dsa` and 0.36 to 0.37 times those of RustCrypto's `ml-dsa`. Decoding the public key takes 87,857, 130,587 and 173,243 of them, which a caller that keeps the `VerifyingKey` spends once per key. `ml-dsa-verify`, `libcrux-ml-dsa` and `fips204` allocate nothing on the heap, and RustCrypto's `ml-dsa` allocates 8 to 12 times per verification. A stripped program that verifies one ML-DSA-65 signature has this much code in its `__text` section:

| Verifier | `__text` bytes |
|---|---:|
| `ml-dsa-verify` | 219,564 |
| `libcrux-ml-dsa` | 272,620 |
| RustCrypto's `ml-dsa` | 205,164 |
| `fips204` | 202,092 |

`ops stack` measures the stack one verification writes, key decoding included. It paints the stack under its own frame with a pattern, runs the verification, and finds the lowest word that changed. The count leaves out the 512 bytes nearest the measuring frame, and it is the most of three runs after a first:

| Parameter set | `ml-dsa-verify` | `libcrux-ml-dsa` | RustCrypto's `ml-dsa` | `fips204` |
|---|---:|---:|---:|---:|
| ML-DSA-44 | 33,232 | 40,592 | 61,880 | 96,680 |
| ML-DSA-65 | 33,232 | 63,408 | 76,840 | 151,320 |
| ML-DSA-87 | 33,232 | 97,488 | 109,272 | 249,368 |

`ml-dsa-verify` sizes its buffers for ML-DSA-87, so every parameter set takes the same stack. The decoded key holds 8 KiB of `t1` in the NTT domain. Verification adds 20 KiB of polynomials: 7 for `z`, 8 for `w`, 4 for the entries of `Â` it samples at once, and 1 for `c`. SHAKE states, buffers and call frames make up the rest, about 4.5 KiB. The bench runs on the main thread, so its counts are native ones.

## Proofs

The Lean specification is under `lean/`. `crates/ml-dsa-verify/lean/check.sh` extracts the whole crate apart from the `kat` feature to Lean with Charon and Aeneas, checks that the committed extraction matches the source, and compiles it with the proofs in `crates/ml-dsa-verify/lean/MlDsaVerify/Proofs`. Nothing in the crate is opaque.

`verify_correct` is the main theorem. It covers every public key, message, context and signature, of any length. Decoding the key and calling `verify` finishes without a panic, and it accepts exactly when FIPS 204's ML-DSA.Verify returns true under `Bounds.profile`. `verify_prehash_correct` proves the same for `verify_prehash` and HashML-DSA.Verify with each of the 12 pre-hash functions. Both theorems also cover the algorithms without limits: the crate accepts only signatures those accept, and it refuses a signature they accept only when a sampling loop reaches its limit. Each theorem rests on Lean's three standard axioms.

The main theorems build on a proof for each part of the crate. Those proofs show that Montgomery reduction, `reduce32` and the conditional addition of `q` return the representatives their callers rely on, for every input in the range each documents. They show that the division-free Decompose equals FIPS 204's Decompose on all of `[0, q)` for both values of `γ2`, so `high_bits` and `use_hint_row` compute HighBits and UseHint. `ntt` computes FIPS 204's NTT and `invntt_tomont` computes NTT⁻¹ times `2^32`, both modulo `q` and within the bounds their comments give, and the pointwise products are MultiplyNTT times `2^-32`. `unpack_t1` and `unpack_z` read the same coefficients as pkDecode's SimpleBitUnpack and sigDecode's BitUnpack, and `pack_bits` writes the bytes of SimpleBitPack. `hint_is_valid` accepts exactly the hints HintBitUnpack accepts, and `hint_row` returns the strictly increasing positions of the ones in each row of the hint it returns. `rej_ntt_poly` and its two- and four-lane forms return RejNTTPoly's coefficients for each seed, or refuse exactly when RejNTTPoly needs more than six SHAKE128 blocks. `sample_in_ball` returns SampleInBall's challenge, or refuses exactly when SampleInBall needs more than two SHAKE256 blocks. `ParameterSet::oid` writes RFC 9881's algorithm identifiers, `from_oid` returns the parameter set whose identifier it is given and no other, and `PreHash::oid` and `PreHash::digest` give the OID and the digest of each pre-hash function in the specification. `VerifyingKey::decode` refuses every length but the one in Table 2, and otherwise holds what pkDecode returns. The Rust parameter sets carry the values of FIPS 204 Table 1.

The functions the crate calls in `keccak-kmac` and `sha2-hmac` are external declarations in the extraction. `MlDsaVerify/FunsExternal.lean` takes each from that crate's own extraction, where its proofs show the sponges equal FIPS 202 and the hashes equal FIPS 180-4. The check also extracts the crate as wasm32 with simd128, 32-bit ARM, i686 and x86_64 compile it, each over those crates' builds for the same target, and proves every function equal to the host's (`MlDsaVerify/Proofs/<target>.lean`), so `decode_spec`, `verify_outcome` and `verify_correct` hold on each.

## License

MIT or Apache-2.0, at your option.
