# rsa

RSA signature verification in the `no_std` crate `rsa-verify`, with no dependencies outside this repository:

- RSASSA-PSS and RSASSA-PKCS1-v1_5 verification (RFC 8017 sections 8.1.2 and 8.2.2), with section 3.1's checks on the public key.
- The algorithm identifier constraints of RFC 4055 for RSA keys and signatures in X.509, in `x509`, over the decoded values of `asn1`.
- The RSA signature schemes of TLS 1.3 (RFC 8446 section 4.2.3), in `tls`.

```rust
use rsa_verify::{PublicKey, tls};

# let (n, e, message, signature) = (&[0xc5u8; 256][..], &[1u8, 0, 1][..], b"", &[0u8; 256][..]);
let key = PublicKey::new(n, e)?;
let verdict = tls::RSA_PSS_RSAE_SHA256.verify(&key, message, signature);
# assert!(verdict.is_err());
# Ok::<(), rsa_verify::KeyError>(())
```

`verify_pss` and `verify_pkcs1v15` take the hash functions as a `Hashes` provider. `Sha2` provides the six SHA-2 functions of `sha2-hmac`. A caller that must check a SHA-1 signature provides its own, and without one the verdict is `Refusal::UnsupportedHash`. The crate doesn't allocate, and it reads no ASN.1: `asn1` holds values a caller's DER decoder has already read, and `x509` checks them.

## Specifications

| Module | Specification |
|---|---|
| `public_key` | RFC 8017 section 3.1. |
| `integer` | RFC 8017 section 4: OS2IP and I2OSP. |
| `primitive` | RSAVP1, RFC 8017 section 5.2.2. |
| `verify` | RSASSA-PSS-VERIFY and RSASSA-PKCS1-V1_5-VERIFY, RFC 8017 sections 8.1.2 and 8.2.2. |
| `pss` | EMSA-PSS verification, RFC 8017 section 9.1.2, with MGF1 (appendix B.2.1). |
| `pkcs1` | EMSA-PKCS1-v1_5, RFC 8017 section 9.2: verification re-encodes and compares (section 8.2.2 step 3), with the DigestInfo prefixes of section 9.2's note 1. |
| `hash_id` | The hash functions of RFC 8017 appendix B.1 other than MD2 and MD5. SHA-1 stays because RFC 8017 and RFC 4055 still name it as the `RSASSA-PSS-params` default. |
| `asn1`, `oids`, `x509` | RFC 8017 appendices A.1.1, A.2.1, A.2.3, A.2.4 and B.1, and RFC 4055 sections 1.2, 2, 3 and 5, with section 3.3's check of a signature algorithm against its key. |
| `tls` | RFC 8446 section 4.2.3: a PSS salt as long as the digest and MGF1 on the signed digest, an `rsae` scheme's key under the rsaEncryption OID and a `pss` scheme's under the RSASSA-PSS OID, and the RSASSA-PKCS1-v1_5 schemes for certificates only, never in `CertificateVerify`. |

## Verdicts

A verification returns `Ok(())` for "valid signature" or a `Refusal` that names the step that stopped it. `Refusal::output` maps each refusal to RFC 8017's outputs: "invalid signature", "message too long" or "modulus too short". `Refusal::Inconsistent` names the step of EMSA-PSS-VERIFY (section 9.1.2) that output "inconsistent".

## Limits

| Check | Rule | Refusal |
|---|---|---|
| Modulus `n` | odd (section 3.1), at most 8,192 bits | `KeyError::ModulusEven`, `Refusal::ModulusTooLarge` |
| Exponent `e` | odd, and `3 <= e <= n - 1` (section 3.1), with no smaller upper bound | `KeyError::ExponentEven`, `ExponentTooSmall`, `ExponentTooLarge` |
| Signature | exactly `k` octets, the length of `n` (sections 8.1.2 and 8.2.2, step 1), and below `n` as an integer (section 5.2.2) | `Refusal::SignatureLength`, `RepresentativeOutOfRange` |
| PSS representative | fits in `emLen = ⌈(modBits - 1) / 8⌉` octets, one fewer than `k` when `modBits` is one more than a multiple of 8 (section 8.1.2, step 2c) | `Refusal::IntegerTooLarge` |
| PSS salt | any length the encoding holds; MGF1's hash may differ from the message's | `Inconsistent::EmLenTooShort` |

Section 3.1 also asks that `n` be a product of distinct odd primes and that `GCD(e, λ(n)) = 1`, which a verifier holding only `(n, e)` can't test. Because `λ(n)` is even, a GCD of 1 needs an odd `e`, so `PublicKey::new` checks that instead. `PublicKey::new` reads `n` and `e` as big-endian integers and drops their leading zero octets, as OS2IP does. The modulus limit is checked after the signature length, as the specification orders them, so a signature of the wrong length is `SignatureLength` whatever the modulus. The limit is 8,192 bits because ring's vectors include a valid 4,104-bit key and aws-lc-rs verifies up to 8,192 bits.

## Arithmetic

RSAVP1 runs on `pow_vartime` of `ecc-field`, Montgomery exponentiation left to right modulo a public modulus. It forms each full product or square before it reduces it, reduces eight limbs at a time, and converts the signature into Montgomery form by long division. The limb count is a const generic, and the crate compiles seven instantiations, at 8, 16, 32, 48, 64, 96 and 128 limbs, the sizes of the common moduli from 512 to 8,192 bits. Each modulus runs at the smallest that holds it: a 2,048-bit modulus at 32 limbs, a 2,049-bit one at 48. Seven copies keep the program that verifies one signature smaller than one with `rsa`.

## Constant time

Verification handles only public values: the key, the message and the signature. Its time depends on them, which reveals nothing that isn't already public.

## Test vectors

`crates/rsa-verify/tests/kat.rs` runs every vector of the Lean specification's files under `lean/vectors/` through the crate, 2,318 of them in 16 files: RFC 8017's `pss-vect` examples, the vector files of ring, RustCrypto and Chromium, the DigestInfo prefixes, public keys that section 3.1 accepts and refuses, the crafted PSS, PKCS1, X.509 and TLS cases, and Tor's signatures without a DigestInfo. Each vector's expected verdict must match the one the crate returns, refusals included, and each file's count must match the Lean runner's. SHA-1 signatures run through a SHA-1 the test supplies, which `sha1.txt` checks first.

```sh
cargo test -p rsa-verify --test kat
```

## Differences from the incumbents

The differential fuzz target in `fuzz/` compares `rsa-verify` with `aws-lc-rs` 1.19.0, which verifies RSA signatures for rustls-webpki, and with RustCrypto's `rsa` 0.10.0. Each input signs a message under RSASSA-PSS or RSASSA-PKCS1-v1_5 with one of seven keys of 1,024 to 8,192 bits, including a 2,049-bit key, where `emLen` is `k - 1`, and a 3,072-bit key with `e = 3`. The hash is SHA-1, SHA-224, SHA-256, SHA-384 or SHA-512, and a PSS salt is empty, as long as the digest, or up to 63 octets. The harness encodes the message itself and signs through RustCrypto's private-key operation. Then at most one mutation changes the encoding before signing, or the signature, message, key presentation or parameters the verifiers receive. An unmutated signature must verify, an unmutated RSASSA-PKCS1-v1_5 signature must equal RustCrypto's, and each oracle must give the verdict `rsa-verify` gives.

The verdicts agree everywhere except in the classes below, where an oracle's policy refuses what RFC 8017 allows. The target asserts the oracle's verdict in each class, so a class can't hide any other difference. `rsa-verify` follows RFC 8017 and the Lean specification in every one:

| Class | `rsa-verify` | Oracle | Why |
|---|---|---|---|
| Modulus below 2,048 bits, or below 1,024 bits with the legacy RSASSA-PKCS1-v1_5 parameters of `aws-lc-rs` | verifies | `aws-lc-rs` refuses | The key-size policy of `aws-lc-rs`. RFC 8017 sets no minimum beyond what the encoding needs, and a caller that wants one checks `PublicKey::modulus_bits`. |
| Modulus or exponent with leading zero octets | reads them as integers | `aws-lc-rs` refuses | `RsaPublicKeyComponents` requires minimal encodings. OS2IP reads leading zeros as zero digits. |
| Exponent above `2^33 - 1` | verifies | both refuse | Both libraries cap `e` at 33 bits. Section 3.1 bounds `e` only by `n - 1`. |

`aws-lc-rs` has no parameters for RSASSA-PSS with SHA-1 or SHA-224, or with a salt other than the digest's length, nor for RSASSA-PKCS1-v1_5 with SHA-224, so the target doesn't compare those inputs with it. Both oracles refuse `e = 1`, as `rsa-verify` does. `rsa` 0.10.0 refuses an RSASSA-PSS signature `s >= n`, and a representative with a nonzero octet above `emLen = k - 1`, as `rsa-verify` does, and the target holds it to that.

The replay runs the target on 2,000 inputs generated from each of two seeds, twice per seed. It requires the two runs to agree on every count, every check and class to be reached, every planted bug to be caught, and each seed's digest of the verdicts to equal the committed one. The digest covers the first-party verdicts only. Without the fuzz crate's `oracle` feature, the replay doesn't build `aws-lc-rs` and uses `rsa` only to make the keys and signatures. It then checks each verdict against the committed digest, and each canary against the first-party verdict. Run both seeds from the repository root:

```sh
cargo run --release --locked --manifest-path libs/rsa/fuzz/Cargo.toml --example replay --no-default-features -- --seed 1 --digest 77535481658f0c93
cargo run --release --locked --manifest-path libs/rsa/fuzz/Cargo.toml --example replay --no-default-features -- --seed 2 --digest 8cd14dde6794f250
```

With the oracles, the same seeds must give the same digests:

```sh
cargo run --release --locked --manifest-path libs/rsa/fuzz/Cargo.toml --example replay -- --seed 1 --digest 77535481658f0c93
cargo run --release --locked --manifest-path libs/rsa/fuzz/Cargo.toml --example replay -- --seed 2 --digest 8cd14dde6794f250
```

## Benchmarks

`bench/` counts the instructions retired, cycles and heap allocations of a verification against `aws-lc-rs` 1.19.0, `ring` 0.17.14 and RustCrypto's `rsa` 0.10.0, under `/usr/bin/time -l` on macOS. Each verification builds its key from the modulus and exponent octets and checks one SHA-256 signature over a 130-octet message, as a TLS 1.3 client checks `CertificateVerify`, with `e = 65537`. The benchmark is a workspace of its own, so `aws-lc-rs`, `ring` and `rsa` stay out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/rsa/bench/Cargo.toml
libs/rsa/bench/target/release/measure
```

On an Apple M5 Max in December 2026, under a load average of 1.4 to 3, an RSASSA-PSS verification takes these instructions and cycles, the median of five runs:

| Modulus | `rsa-verify` | `aws-lc-rs` | `ring` | `rsa` |
|---|---|---|---|---|
| 2,048 bits | 201,863 instructions, 36,723 cycles | 222,277 instructions, 39,059 cycles | 253,718 instructions, 46,039 cycles | 897,529 instructions, 152,769 cycles |
| 3,072 bits | 408,054 instructions, 70,816 cycles | 448,765 instructions, 78,969 cycles | 546,087 instructions, 99,022 cycles | 2,103,526 instructions, 332,985 cycles |
| 4,096 bits | 690,045 instructions, 117,261 cycles | 758,112 instructions, 133,673 cycles | 950,597 instructions, 172,774 cycles | 3,659,905 instructions, 582,392 cycles |
| 8,192 bits | 2,535,671 instructions, 414,583 cycles | 2,853,189 instructions, 495,693 cycles | 3,689,716 instructions, 676,716 cycles | 14,202,431 instructions, 2,335,332 cycles |

An RSASSA-PKCS1-v1_5 verification retires within 3% of the instructions of an RSASSA-PSS one in each library. `aws-lc-rs` multiplies in ARMv8 assembly and takes 1.06 to 1.20 times the cycles of `rsa-verify`. `rsa-verify` and `aws-lc-rs` allocate nothing on the heap, `ring` allocates 5 times per verification, and `rsa` allocates 45 to 72 times per verification. A stripped program that verifies one signature with `rsa-verify` is 335,824 bytes, against 352,336 with `rsa` and 1,034,800 with `aws-lc-rs`.

On wasm32 with `simd128`, which `aws-lc-rs` and `ring` don't build for, an RSASSA-PSS verification costs 2,321,538 units of wasmtime fuel and 54,852 ns under Node at 2,048 bits, against 8,126,243 and 167,762 ns with `rsa`, and 8,562,460 and 177,853 ns at 4,096 bits, against 34,918,000 and 610,704 ns.

`unprefixed-1024` and `unprefixed-2048` verify a signature from `tor-unprefixed.txt` over 32 octets of data, as a Tor client checks an RSA-to-Ed25519 cross-certificate or a consensus signature, against `rsa` with `Pkcs1v15Sign::new_unprefixed`. `aws-lc-rs` has no verification without a `DigestInfo`. On the same machine and load:

| Modulus | `rsa-verify` | `rsa` |
|---|---|---|
| 1,024 bits | 61,359 instructions, 11,728 cycles, no allocations | 280,655 instructions, 43,720 cycles, 41 allocations |
| 2,048 bits | 196,115 instructions, 34,815 cycles, no allocations | 891,892 instructions, 150,936 cycles, 43 allocations |

The benchmark also counts the parts of a verification by `rsa-verify`. `key` is the checks of `PublicKey::new`, and `power` the exponentiation with its conversions into and out of Montgomery form. What remains is the conversions of octets, the encoding and the hashes:

| Modulus | `key` | `power` | RSASSA-PSS verification |
|---|---:|---:|---:|
| 2,048 bits | 62 | 187,435 | 201,863 |
| 3,072 bits | 62 | 386,414 | 408,054 |
| 4,096 bits | 63 | 661,612 | 690,045 |
| 8,192 bits | 62 | 2,486,743 | 2,535,671 |

Reading a certificate's RSASSA-PSS key and signature identifiers and checking one against the other takes 714 instructions.

`ops stack` measures the stack one verification writes. It paints the stack under its own frame with a pattern, runs the verification, and finds the lowest word that changed. The count leaves out the 512 bytes nearest the measuring frame, and it is the most of three runs after a first. An RSASSA-PSS verification writes this many bytes, the median of five runs of `measure`:

| Modulus | `rsa-verify` | `aws-lc-rs` | `rsa` |
|---|---:|---:|---:|
| 2,048 bits | 6,624 | 4,160 | 6,096 |
| 3,072 bits | 7,632 | 4,416 | 18,464 |
| 4,096 bits | 9,160 | 4,672 | 13,200 |
| 8,192 bits | 15,320 | 5,696 | 27,872 |

The seven copies of the exponentiation in `rsa-verify` stay out of line, so each verification takes the stack of its own size. The counting allocator and the stack painter are the crate `rsa-bench-meter` in `bench/meter`, the library's only `unsafe` code.

## Proofs

The Lean specification is under `lean/`. `crates/rsa-verify/lean/check.sh` extracts the whole crate to Lean with Charon and Aeneas, checks that the committed extraction matches the source, and compiles it with the proofs in `crates/rsa-verify/lean/RsaVerify/Proofs`. Each theorem rests on Lean's three standard axioms.

`verify_pss_correct` and `verify_pkcs1v15_correct` are the main theorems. They cover every modulus, exponent, message and signature, of any length, and every hash and PSS parameter. Building the `PublicKey` from its octets and verifying with `Sha2` finishes without a panic and returns the verdict of the specification's RSASSA-PSS-VERIFY or RSASSA-PKCS1-V1_5-VERIFY. A refusal is the specification's refusal, at the same step. The crate refuses two inputs that RFC 8017 allows, and the theorems state both exactly: SHA-1, which `Sha2` doesn't compute, and a modulus above 8,192 bits whose signature has the right length.

`verify_pkcs1v15_unprefixed_correct` proves the same for `verify_pkcs1v15_unprefixed` against `Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed`, which pads the data as section 9.2 pads a DigestInfo. It covers every modulus, exponent and signature, and any data shorter than `usize::MAX - 10` octets, which every slice is, since Rust caps a slice at `isize::MAX` octets. Its one refusal beyond the specification is the modulus above 8,192 bits.

`certificate_verify_correct` proves that the `x509` module reads a certificate's key and signature identifiers, checks one against the other and verifies as the specification's `Rsa.Spec.X509` does. `pss_schemes_spec`, `pkcs1_schemes_spec` and `key_allowed_spec` prove that the `tls` module's schemes carry the code points, hashes and key rules of `Rsa.Spec.Tls`.

The main theorems build on a proof for each part of the crate: the conversions OS2IP and I2OSP, the checks of section 3.1, RSAVP1, MGF1, EMSA-PSS-VERIFY and EMSA-PKCS1-v1_5. The Montgomery exponentiation comes from `ecc-field`, whose proofs cover its 64-bit and WebAssembly forms. The hashes come from `sha2-hmac`, whose proofs show its portable and aarch64 code equal to FIPS 180-4, and its `x86_64` and WebAssembly SIMD code equal to the portable code. This crate's theorems are stated for the aarch64 build and carried to the others. `check.sh` extracts the crate again for wasm32 with `simd128`, 32-bit ARM, i686 and x86_64, each over that target's builds of `ecc-field` and `sha2-hmac`. `RsaVerify/Transport.lean` replays every proof on the first three, and on x86_64, where `ecc-field` compiles the aarch64 code, sha2-hmac's `carry` proves each function equal to the aarch64 one (`Proofs/X86.lean`). Each target's `Statements` file, and `Proofs/X86.lean`, states the main theorems there.

Kani proves every `unsafe` block of `rsa-bench-meter` with the three harnesses in its `counting` and `stack` modules.

## License

MIT or Apache-2.0, at your option.
