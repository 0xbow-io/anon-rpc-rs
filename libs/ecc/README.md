# ecc

Elliptic-curve arithmetic in `no_std` crates, with no dependency outside this repository's first-party libraries:

- `ecc-field`: prime fields in Montgomery form over a limb count the caller fixes, for every scalar field in this library and the base fields of P-384 and P-256, with a constant-time safegcd inversion for moduli below `2^384`. The other base fields call its four-limb form.
- `ecc-p384`: the NIST curve P-384, with SEC 1 point encoding, public-key validation and ECDH as SP 800-56A Rev. 3 states them, ECDSA verification for TLS certificate chains, and the nominal group that the MLKEM1024-P384 hybrid KEM of `draft-irtf-cfrg-concrete-hybrid-kems-04` uses. Its `vartime::verify_prehash` verifies a signature in variable time, because the key, the digest and the signature are all public. It keeps the constant-time field of `ecc-field` and computes `u1 G + u2 Q` with width-7 and width-5 NAFs over one chain of doublings in Jacobian coordinates, reading the odd multiples of `G` from a table built at compile time. ECDH, key generation and `ecdsa::verify_prehash` stay on the constant-time code.
- `ecc-p256`: the NIST curve P-256, with SEC 1 point encoding, public-key validation and ECDH, ECDSA verification and deterministic signing by RFC 6979, and the nominal group that the MLKEM768-P256 hybrid KEM of `draft-irtf-cfrg-concrete-hybrid-kems-04` uses. Its `vartime::verify_prehash` verifies a signature in variable time, because the key, the digest and the signature are all public. It reduces with the shape of P-256's prime, and it computes `u1 G + u2 Q` with width-7 and width-5 NAFs over one chain of doublings, reading the odd multiples of `G` from a table built at compile time. Signing, ECDH and key generation stay on the constant-time code.
- `ecc-k256`: the curve secp256k1, with SEC 1 point encoding and ECDSA: deterministic signing by RFC 6979, EIP-2's low-s form, verification and public-key recovery.
- `ecc-25519`: Curve25519 and Edwards25519: the base field, the scalars modulo the group order, and the Edwards group with point encoding and scalar multiplication, which the `x25519` and `ed25519` crates build on. Its base field uses radix 2^51 on 64-bit targets, and radix 2^25.5 in 32-bit limbs on the others, wasm32 among them, rather than the Montgomery form of `ecc-field`, which took about 1.8 times the instructions and 2.2 times the cycles of a radix-2^51 multiplication on this field. Its scalars keep the Montgomery form of `ecc-field`, but a 64-octet SHA-512 digest reduces modulo the group order `L` by folding with `2^252 ≡ −c (mod L)` for the 125-bit `c = L − 2^252`. The folds replace the Montgomery multiplications that wasm32 forms from 32-bit halves. On wasm32 under Node, `scalar::from_wide_bytes` takes 58 ns against 81 ns for `Scalar::from_bytes_mod_order_wide` in `curve25519-dalek`, and `scalar::reduce_wide_bytes`, the encoding without Montgomery form that verification uses for `k`, takes 42 ns.
- `x25519` (package `provisional-x25519`): X25519 as RFC 7748 states it. `x25519_batch` evaluates many u-coordinates under one scalar, as a scanner does, with one field inversion for every 32 points, and on wasm32 with `simd128` it runs four ladders at once in the lanes of `v128` values. `x25519_unclamped` and `x25519_base_unclamped` multiply by a scalar modulo `L` without clamping, for Nox.
- `ed25519` (package `provisional-ed25519`): Ed25519 signing and verification as RFC 8032 states them, plus the stricter verification that `verify_strict` in the `ed25519-dalek` crate performs, and `verify_strict_secret`, the same verification in constant time for a signature that is secret.
- `ecc-ecdsa`: the parts of ECDSA that don't depend on the curve: RFC 6979 nonces over HMAC-SHA-256 from the `sha2-hmac` library, and the DER encoding of a signature.

```rust
use ecc_field::{Fe, FieldParams, Modulus};

struct F7;
impl FieldParams<1> for F7 {
    const MODULUS: Modulus<1> = Modulus::new([7]);
}

let three = Fe::<1, F7>::from_canonical_const(&[3]);
assert_eq!(three.mul(&three.invert()).to_canonical(), [1]);
```

Every field operation runs in time that depends only on the limb count, except `Fe::pow_vartime`, whose time also depends on its exponent. Inversion up to six limbs is the constant-time safegcd of Bernstein and Yang, which runs 590 division steps for up to four limbs and 885 for five or six. Above six limbs it is `pow_vartime` with the public exponent `p - 2`, so it is constant time in the element either way.

For a public modulus known only at run time, such as an RSA key's, `Modulus::new_public` derives the Montgomery constants of an odd modulus of up to `MAX_PUBLIC_LIMBS` limbs (8,192 bits), and `Modulus::pow_public` exponentiates by a public exponent. Its Montgomery multiplication adds each digit's product and reduction in one pass over the limbs, two digits per pass, because at RSA's limb counts the curves' multiplication spends more time copying limbs than multiplying them. Both take time that depends on their inputs, so they suit public values only. `pow_vartime` exponentiates by a public exponent modulo a public modulus of 8 to 128 limbs, a multiple of 8, without a `Modulus`: it forms each full product before it reduces it, squares with a dedicated squaring that computes each product of two different limbs once, reduces eight limbs at a time, and converts the base into Montgomery form by long division. `rsa-verify` checks signatures with it.

On aarch64, P-384's key generation, ECDH and hybrid-group operations, P-256's key generation, ECDH, scalar multiplication, signing and hybrid-group operations, secp256k1's key generation, scalar multiplication and signing, and Curve25519's X25519, Ed25519 key generation and signing set the CPU's data-independent timing mode (PSTATE.DIT) while they run, where the CPU has it. They restore the caller's mode after. The `dit::Guard` type of the `ecc-field` crate sets it for every curve crate. On iOS, Android and Linux the library asks the operating system once whether the CPU has `FEAT_DIT`. The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/ecc/constant-time-review) says why. The guard covers those operations only, so a caller that does its own arithmetic on a secret scalar must hold a `dit::Guard` around it. The Tor client and the TLS client hold one too, around all their secret work. On an Apple M5 Max the write to PSTATE.DIT takes about 43 cycles, because it serializes the core, so a guard writes it only when DIT is off: a guard inside another costs about 3 cycles, and an outermost one about 85 for its two writes. `dit::holds` tells whether PSTATE.DIT is set, or whether the CPU lacks it, for an assertion where a secret operation runs.

An ECDH exchange on P-384 validates the peer's public key when it decodes it, so `diffie_hellman` only ever takes a validated key:

```rust
use ecc_p384::{PublicKey, SecretKey};

let alice = SecretKey::from_bytes(&[0x11; 48])?;
let bob = SecretKey::from_bytes(&[0x22; 48])?;
let to_bob = alice.public_key().point().to_uncompressed();
let shared = bob.diffie_hellman(&PublicKey::from_sec1(&to_bob)?)?;
assert_eq!(shared.as_bytes(), alice.diffie_hellman(&bob.public_key())?.as_bytes());
# Ok::<(), ecc_p384::Error>(())
```

An ECDSA signature on secp256k1 draws its RFC 6979 nonce with HMAC-SHA-256 from the `sha2-hmac` library, and recovery gives back the signer's key:

```rust
use ecc_k256::{SecretKey, ecdsa};

let key = SecretKey::from_bytes(&[0x11; 32])?;
let digest = [0x22; 32];
let (signature, recovery) = ecdsa::sign_prehash(&key, &digest)?;
let signer = ecdsa::recover_prehash(&digest, &signature, recovery)?;
ecdsa::verify_prehash_low_s(&signer, &digest, &signature)?;
# Ok::<(), ecc_k256::Error>(())
```

Scalar multiplication, ECDH and the hybrid group's `random_scalar` take the same steps and read the same addresses for every secret scalar. The group law uses the complete formulas of Renes, Costello and Batina for `a = -3`, and every table lookup reads each entry. A point's decoding is public work, and its time depends on the encoding.

Secret keys and signing keys wipe their secrets when dropped. Points, field elements and scalars are `Copy`, so they implement no `Drop`. A caller that holds one derived from a secret, such as an ECDH shared point, calls its `wipe` method when done with it. `wipe` overwrites the value with a public constant (zero, the identity or the base point) in volatile stores, which the compiler keeps although nothing reads the value afterwards. The same types implement `ct_wipe::Wipe`, so a `ct_wipe::Secret` can hold one and wipe it when dropped. Copies that the compiler made earlier, in registers or on the stack, are out of the wipe's reach.

## Unclamped X25519

Nox's and Nym's Sphinx packets blind keys with scalars that X25519 would clamp. `x25519` gives them unclamped multiplication, with these signatures:

```rust
pub use ecc_25519::Scalar;

pub fn x25519_unclamped(k: &Scalar, u: &[u8; 32]) -> [u8; 32];
pub fn x25519_base_unclamped(k: &Scalar) -> [u8; 32];
pub fn x25519_integer(k: &[u8; 32], u: &[u8; 32]) -> [u8; 32];
pub fn cofactor_integer(k: &Scalar) -> [u8; 32];

pub struct ClampedChain(/* k modulo L, wiped on drop */);
impl ClampedChain {
    pub fn new(private_key: &[u8; 32]) -> Self;
    pub fn blind(&mut self, factor: &[u8; 32]);
    pub fn x25519(&self, u: &[u8; 32]) -> [u8; 32];
}
```

- `x25519_unclamped(k, u)` returns `MontgomeryPoint(u) * k` of `curve25519-dalek` 4.1.3, the release Nox pins, for every `u`. Its ladder reads the 253 bits a scalar modulo `L` has.
- `x25519_base_unclamped(k)` returns `X25519_BASEPOINT * k`. It multiplies on Edwards25519 with the fixed-base comb and maps the result to its u-coordinate, which is `0` for the identity, as the ladder gives.
- `x25519_integer(k, u)` multiplies `u` by `k` read as a 256-bit little-endian integer, bit 255 included, and returns what `MontgomeryPoint(u).mul_bits_be` returns over all 256 bits.
- `cofactor_integer(k)` returns the integer `8k`, below `2^256` because `k < L < 2^253`.
- `ClampedChain` collapses Nym's chain of X25519 calls. `new(x)` holds `k = clamp(x) / 8`, and each `blind(b)` multiplies `k` by `clamp(b)` modulo `L`. `x25519(u)` then runs one ladder with the integer `8k`. Every clamped scalar is a multiple of 8, so for every point on the curve the result equals `x25519(b_n, … x25519(b_1, x25519(x, u)))`, also for a point with a small-order component, which the factor 8 removes. It need not equal the chain for a point on the twist, whose order isn't a divisor of `8L`.

All five run in constant time under the DIT guard, ignore bit 255 of `u`, reduce a `u` in `[p, 2^255)`, and return zero for the point at infinity. `x25519` and `x25519_base` still clamp, with the ladder, speed and proofs they had.

`Scalar` is `ecc_25519::Scalar`, the integers modulo `L`. The `ecc_25519::scalar` module gives what Nox's `derive_keys` and `Scalar::random` need:

| `curve25519-dalek` 4.1.3 | `ecc-25519` |
| --- | --- |
| `Scalar::from_bytes_mod_order(b)`, `b: [u8; 32]` | `scalar::from_bytes_reduced(&b)` |
| `Scalar::from_bytes_mod_order_wide(&w)`, `w: [u8; 64]` | `scalar::from_wide_bytes(&w)` |
| `Scalar::random(rng)` | `scalar::from_wide_bytes` over 64 octets from the caller's generator |
| `Scalar::ONE`, `a * b` | `Scalar::ONE`, `a.mul(&b)` |
| `s.to_bytes()` | `scalar::to_bytes(&s)` |
| `Scalar` dropped with `zeroize` | `ct_wipe::Secret<Scalar>`, which wipes on drop, or `s.wipe()` |

`x25519-unclamped` in `fuzz/` compares the five functions with `curve25519-dalek` 4.1.3 and `x25519-dalek` 3.0.0: `from_wide_bytes`, `from_bytes_reduced` and `mul` with dalek's `Scalar`, `x25519_unclamped` and `x25519_base_unclamped` with `MontgomeryPoint * Scalar`, `x25519_integer` with `mul_bits_be` over 256 bits, and `ClampedChain` with one to five chained `x25519` calls. The u-coordinates cover points of prime order, points with a torsion component, torsion points alone, values from `p` to `2^255` and inputs with bit 255 set. The chain is compared on curve points only, as the twist isn't covered. Three planted bugs must be caught: a clamped scalar, a dropped bit 255 and a skipped last factor.

A batch that runs four ladders of different scalars and points together, as one Nym packet needs, measured no faster than four calls: on an Apple M5 Max, 51,225 to 51,935 ns for four interleaved 256-bit ladders against 51,882 to 53,087 ns for four `x25519_integer` calls, over five rounds at load 5 to 8. The core already overlaps one ladder's multiplications, so `x25519` has no such batch.

## Specifications

Each module follows the specification in this table. The group laws write one line per numbered step of the paper's algorithm, so the code reads against it.

| Crate | Module | Specification |
|---|---|---|
| `ecc-field` | `safegcd` | Bernstein and Yang, "Fast constant-time gcd computation and modular inversion" (TCHES 2019, [eprint 2019/266](https://eprint.iacr.org/2019/266)), as libsecp256k1's `modinv64` writes it with Pornin's and Wuille's refinements |
| `ecc-ecdsa` | `der` | `Ecdsa-Sig-Value` of RFC 3279 §2.2.3, RFC 5480 §2.2 and RFC 8446 §4.2.3, encoded by ITU-T X.690 §8 (lengths §8.1.3, integers §8.3) with the distinguished rules of §10 and §11 |
| `ecc-ecdsa` | `rfc6979` | RFC 6979 §3.2, which FIPS 186-5 §6.3.2 adopts as Appendix A.3.3, with HMAC-SHA-256 (RFC 2104, FIPS 198-1). The caller keeps candidates by §3.4, and no additional data `k'` (§3.6) is taken. |
| `ecc-p384` | `field`, `point` | SP 800-186 §3.2.1.4 |
| `ecc-p256` | `field`, `point` | SP 800-186 §3.2.1.3 |
| `ecc-p384`, `ecc-p256` | `vartime` | The `a = -3` formulas of the Explicit-Formulas Database: `dbl-2001-b`, `add-1998-cmo-2` and `madd`. Width-w NAFs as Hankerson, Menezes and Vanstone, *Guide to Elliptic Curve Cryptography*, Algorithm 3.35, interleaved as Algorithm 3.51. |
| `ecc-k256` | `field`, `point` | SEC 2 v2.0 §2.4.1 |
| `ecc-p384`, `ecc-p256` | `point` | Renes, Costello and Batina, "Complete addition formulas for prime order elliptic curves" (EUROCRYPT 2016, [eprint 2015/1060](https://eprint.iacr.org/2015/1060)), Algorithms 4, 5 and 6 for `a = -3` |
| `ecc-k256` | `point` | The same paper's Algorithms 7, 8 and 9 for `a = 0` |
| `ecc-k256` | `base_field` | libsecp256k1's `field_5x52`: `secp256k1_fe_mul_inner`, `secp256k1_fe_sqr_inner`, and its addition chains for the square root and the inverse |
| `ecc-k256` | `mul` | The endomorphism of Gallant, Lambert and Vanstone (CRYPTO 2001), with libsecp256k1's constants and its `secp256k1_scalar_split_lambda`, and Straus's interleaving for verification's double-base multiplication |
| `ecc-p384` | `point` batch normalization | Montgomery's trick, "Speeding the Pollard and elliptic curve methods of factorization" (Math. Comp. 48, 1987, §10.3.1) |
| `ecc-p384`, `ecc-p256`, `ecc-k256` | `sec1` | SEC 1 v2.0 §2.3.3 and §2.3.4, decompression by §2.3.4 action 2.4.1, and the coordinate range of §2.3.6 |
| `ecc-p384`, `ecc-p256`, `ecc-k256` | `ecdh`, `keys` | SEC 1 v2.0 §3.2.1 and §3.2.2.1, and SP 800-56A Rev. 3: §5.6.2.3.4 partial validation, §5.7.1.2 ECC CDH, and Appendix C.2 for the octets of `Z` |
| `ecc-p384`, `ecc-p256`, `ecc-k256` | `ecdsa` | FIPS 186-5 §6.4.1 and §6.4.2, and the fixed-length form `r ∥ s` of SEC 1 v2.0 §4.1.3 step 7 and IEEE P1363. A hash longer than the group order reduces by RFC 6979 §2.3.2's `bits2int`. |
| `ecc-k256` | `ecdsa` | EIP-2 and BIP 62 for the low-s form, and SEC 1 v2.0 §4.1.6 for public-key recovery |
| `ecc-p384`, `ecc-p256` | `hybrid` | The nominal group of `draft-irtf-cfrg-hybrid-kems-12` §4.2, as `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1 instantiates it |
| `ecc-25519` | `field` | RFC 7748 §4.1 and SP 800-186 §3.2.3.1. Decoding ignores bit 255, as RFC 7748 §5 requires. |
| `ecc-25519` | `edwards` | RFC 8032 §5.1 and SP 800-186 §3.2.3.1. The coordinates and the unified addition (`add-2008-hwcd-3`) are those of Hisil, Wong, Carter and Dawson, "Twisted Edwards curves revisited" (ASIACRYPT 2008). Encoding follows RFC 8032 §5.1.2 (FIPS 186-5 §7.2), decoding §5.1.3 (FIPS 186-5 §7.3), and the map to Montgomery coordinates SP 800-186 Appendix B.1. |
| `ecc-25519` | `scalar` | RFC 8032 §5.1 for `L` and the little-endian encoding |
| `x25519` | | RFC 7748 §5 for `decodeScalar25519` and the ladder, §4.1 for the base point and the birational map, and §6.1 for the all-zero check of `is_contributory` |
| `ed25519` | | RFC 8032 §5.1.5 for key generation, §5.1.6 (FIPS 186-5 §7.6) for signing, and §5.1.7 (FIPS 186-5 §7.7) for `verify` |

## Fault hardening

A fault while a deterministic signer works can give away the private key. A voltage glitch or a flipped bit in memory is enough: a faulted signature and a correct signature of the same message together solve for the key. So these signers check each signature before they return it: `sign_prehash` and `sign_prehash_unnormalized` in `ecc-k256`, `sign_prehash` in `ecc-p256`, and `SigningKey::sign` in `ed25519`.

- They derive the nonce a second time and compare it with the nonce they used. A faulted nonce still gives a signature that verifies, so verification alone misses it.
- They verify the signature under the key's public key, and on secp256k1 also check that the recovery identifier names the signature's `R`.

A signing key holds its public key, computed once when the key is made. `SecretKey::from_bytes` and `from_scalar` in `ecc-k256` and `ecc-p256` compute `dG` twice and return `Error::FaultDetected` when the two differ, because a faulted public key makes every later check fail. The `SigningKey` of `ed25519` keeps the point `A` beside its encoding. A wrong stored key can't release a signature, because the verification equation holds only under the key that matches the private key.

If either check fails, the signer wipes the signature and returns `Error::FaultDetected`. A correct signature passes both, so the signers return the signatures that RFC 6979 and RFC 8032 define, and the known-answer tests and replay digests are unchanged. The check multiplies in constant time, unlike `verify_prehash` and `ed25519::verify`, because a faulted signature is a secret that never leaves the signer. `ecc-p384` doesn't sign.

`sign_prehash_unhardened` in `ecc-k256` and `ecc-p256`, and `SigningKey::sign_unhardened` in `ed25519`, skip the check, for a caller whose platform rules out faults. They return the same signatures.

The signer marks each value it produces with `fault_point!`. The fault sweep, `fuzz/examples/faults.rs`, flips one bit of the value at each such point in each signing crate, for 12 bits of each value and 4 keys. Whenever the fault changes the unhardened signer's signature, the sweep requires the signer to return `Error::FaultDetected` or panic, and each point must have a fault that changes it. In `ecc-k256` and `ecc-p256` the sweep also faults key construction. It flips 12 bits of the private key and 8 of the public key's encoding, and requires `Error::FaultDetected` or a panic for each. The hook exists only in a build with the crate's `sim` feature, and compiles to nothing otherwise. In `ecc-25519` the `sim` and `fuzz` features also compile assertions on secret values, which other builds leave out because an assertion branches on what it checks. The fuzz targets and their replay turn on `fuzz`. The sweep builds with the fuzz crate's `sim` feature, which turns on the signing crates', and the replay runs it after the seeded replays.

The check costs a second nonce derivation and a constant-time verification under the stored public key. The table gives instructions retired and cycles elapsed per signature on aarch64-apple-darwin, on an Apple M5 Max, with the unhardened signer as the baseline. Each cycle count is the median of three runs' medians, at loads 8 to 10:

| Signer | Instructions, unhardened | Instructions, hardened | Ratio | Cycles, unhardened | Cycles, hardened | Ratio |
|---|---:|---:|---:|---:|---:|---:|
| secp256k1 `sign_prehash` | 213,536 | 814,116 | 3.81 | 43,152 | 170,763 | 3.96 |
| P-256 `sign_prehash` | 264,564 | 1,523,435 | 5.76 | 63,362 | 395,303 | 6.24 |
| Ed25519 `SigningKey::sign`, 200-octet message | 130,404 | 688,732 | 5.28 | 27,896 | 143,459 | 5.14 |

For comparison, verification retires 427,881 instructions on secp256k1, by the variable-time `verify_prehash`, and 1,253,121 on P-256, by the constant-time one. `ed25519::verify` retires 388,264. Making a key, with its check, retires 353,824 on secp256k1 and 457,149 on P-256, and `SigningKey::from_seed` retires 126,860 on Ed25519. `public_key` then returns the stored key, in 20 instructions or fewer.

## Differences from the incumbent

The differential fuzz targets in `fuzz/` compare every operation with the crate it replaces, and the field arithmetic with fiat-crypto's as well: `differential` compares `ecc-p384` with `p384` 0.14.0, and `k256` compares `ecc-k256` and `ecc-ecdsa` with `k256` 0.14.0, through key generation, SEC 1, scalar multiplication, RFC 6979 signing, low-s verification, recovery and DER. `p384-ecdsa` compares the ECDSA verification of `ecc-p384` with that of `p384`, through fixed-length and DER decoding, DER encoding, and hashes of 32, 48 and 64 octets. `p256` compares `ecc-p256` with `p256` 0.14.0 through the same operations except recovery, and through ECDH and the nominal group. `c25519` compares `ecc-25519` with `curve25519-dalek` 5.1.0, `x25519-dalek` 3.0.0 and `ed25519-dalek` 3.0.0 through the field, scalar reduction, X25519, point decoding, the small-order test, scalar multiplication, the map to Montgomery coordinates, and Ed25519 key generation, signing and both verifications. RFC 8032's cofactored verification has no incumbent, so its oracle is RFC 8032 §5.1.7 written over the strict decoding and group law of `curve25519-dalek`. `x25519-batch` compares the three batch X25519 functions with one `x25519-dalek` call per point, on up to 40 points.

`ecc-25519`, `x25519` and `ed25519` agree with their oracles on every input. `ecc-p384`, `ecc-p256` and `ecc-k256` refuse every input their incumbents refuse, and one input class that the incumbents accept:

- The encoding with first octet `05` and the x-coordinate alone, the "compact" form, which `p384`, `p256` and `k256` decode as a point. SEC 1 v2.0 §2.3.4 defines no such form, so `ecc-p384`, `ecc-p256` and `ecc-k256` return `Error::InvalidEncoding`.

The replay runs each target on 2,000 inputs generated from each of two seeds, twice per seed. It requires the two runs to agree on every count, every planted bug to be caught, every refused class to be reached, and each seed's digest of the outputs to equal the one in the following table. `fuzz/examples/replay.rs` runs the `differential` target and `fuzz/examples/curves.rs` the others. Each runs natively and again on wasm32 under Node, where the field keeps its multiplication loops and multiplies by 32-bit halves, and the oracles use 32-bit limbs. The `c25519` and `x25519-batch` targets also run on a wasm32 build with `simd128`, where the batch X25519 runs four ladders at once and SHA-512 computes its schedule in vectors. Every build gives the same digests.

| Target | Seed 1 | Seed 2 |
|---|---|---|
| `differential` | `03a21531bcd48007` | `5ff937a9fa53123d` |
| `k256` | `3e53998af5b9fe8b` | `9596ca323ef40ca8` |
| `p256` | `c93e84a2a636501a` | `7980992e13dbcda2` |
| `p384-ecdsa` | `b88134149fd34aab` | `a2ee211ab54e7b6d` |
| `c25519` | `2d9d03890000ccca` | `f025f425494e674d` |
| `x25519-batch` | `d7498b7273033bac` | `57cd638cc0ec6cb1` |
| `x25519-unclamped` | `9f55e2c878f701da` | `9eb29bc3f7fa9792` |

From `libs/ecc`, these commands replay seed 1 of `differential` and `p256` natively, run the fault sweep, and replay `p256` on wasm32 and `c25519` on wasm32 with `simd128`. The other seeds and targets take the same flags:

```sh
cargo run --release --locked --manifest-path fuzz/Cargo.toml --example replay -- \
  --seed 1 --inputs 2000 --digest 03a21531bcd48007
cargo run --release --locked --manifest-path fuzz/Cargo.toml --example curves -- \
  --curve p256 --seed 1 --inputs 2000 --digest c93e84a2a636501a
cargo run --release --locked --manifest-path fuzz/Cargo.toml --features sim --example faults
cargo build --release --locked --manifest-path fuzz/Cargo.toml \
  --example replay --example curves --target wasm32-wasip1
node scripts/wasi.mjs fuzz/target/wasm32-wasip1/release/examples/curves.wasm \
  --curve p256 --seed 1 --inputs 2000 --digest c93e84a2a636501a
RUSTFLAGS=-Ctarget-feature=+simd128 cargo build --release --locked \
  --manifest-path fuzz/Cargo.toml --example curves --target wasm32-wasip1 \
  --target-dir fuzz/target/simd128
node scripts/wasi.mjs fuzz/target/simd128/wasm32-wasip1/release/examples/curves.wasm \
  --curve c25519 --seed 1 --inputs 2000 --digest 2d9d03890000ccca
```

## Test vectors

The known-answer tests in `crates/k256/tests/kat.rs` read the secp256k1 files under `lean/vectors/` that the Lean specification's `curves-vectors` package checks: Wycheproof's ECDSA files in DER, IEEE P1363 and Bitcoin's low-s form, the `k256` crate's group vectors, the EVM's signed transactions and recovery cases, and each suite's check count.

The known-answer tests in `crates/p384/tests/kat.rs` read the official files under `lean/vectors/`, the same files the Lean specification checks: NIST CAVP's ECC CDH, KeyPair and PKV files for P-384, Wycheproof's `ecdh_secp384r1_ecpoint_test.json`, the `kG` table of point-at-infinity.org, and Appendix B.3 of the hybrid KEM draft. The SEC 1 and `random_scalar` edge cases are written for this library.

The tests in `crates/p384/tests/ecdsa.rs` check ECDSA verification against these sources. They are Wycheproof's `ecdsa_secp384r1_sha384_test.json` in DER, as the `p384` crate 0.13.1 carries it in blobby form, NIST CAVP's SigVer file for P-384, the P-384 cases of the `ring` crate's ECDSA files in DER and fixed-length form, and Wycheproof's three P-384 files in the IEEE P1363 form. Those three hash with SHA-384, SHA-512 and SHAKE256 at 512 bits of output, 912 tests in all. `ecc-p384` doesn't sign, because no caller signs with P-384. So CAVP's SigGen file for P-384 and the P-384 lines of the RFC 6979 file go unchecked, as do the retries after `r = 0` or `s = 0` on the toy curve of `rfc6979/toy-retry.txt`.

The known-answer tests in `crates/p256/tests/kat.rs` read the P-256 files under `lean/vectors/`. Those are the `kG` table of point-at-infinity.org, NIST CAVP's KeyPair, PKV, ECC CDH, SigGen and SigVer files, Wycheproof's ECDSA file in DER, the P-256 cases of the `ring` crate's ECDSA files, the P-256 lines of the RFC 6979 file, and Appendix B.1 of the hybrid KEM draft. CAVP's SigGen gives each nonce `k`, and the library signs only by RFC 6979, so the test computes `(r, s)` with that `k` from the library's group and scalar arithmetic.

The known-answer tests in `crates/curve25519/tests/kat.rs` read the Curve25519 files under `lean/vectors/`: RFC 7748's X25519 vectors, including the iterated ones to 1,000, Wycheproof's X25519 file, the Ed25519 file of the `ring` crate, and the Stellar edge cases for both verifications.

## Proofs

The Lean specification is under `lean/`. The Rust is written so that Charon and Aeneas extract it: `scripts/extract.sh <crate>` runs both, for each crate, and fail on any warning. A limb count given as a const generic extracts as `Array Std.U64 N`, at any size from P-384's 6 limbs to RSA-8192's 128. The script's header lists the loop shapes Aeneas refuses, and the local names that clash with module names in the generated Lean, and how the code avoids them. The fixed-base table in `crates/p384/src/base_table/data.rs` is generated by `scripts/gen_base_table.py`, that of `ecc-p256` by `scripts/gen_weierstrass_tables.py`, those of `ecc-25519` by `scripts/gen_edwards_table.py`, and the extraction treats it as opaque, as it does `ecc_field::dit`, whose inline assembly sets a CPU mode. The four- and six-limb multiplication, squaring and subtraction in `crates/field/src/mont4.rs` and `mont6.rs` are generated by `scripts/gen_mont.py` as straight-line code, which extracts as it is.

`crates/field/lean/check.sh` proves the field operations against the specification's prime field with Lean's three standard axioms, safegcd's inversion at six limbs or fewer included. The inversion's proof uses two bounds in `crates/field/lean/EccField/Proofs/SafegcdBound.lean`. `safegcd_bound` states that after 590 division steps from `zeta = -1`, the step count of `safegcd::invert_four_words`, `f` is a gcd of the inputs, for every odd `f` up to about `2^256.01` and every `g` in `[0, f]`. `safegcd_bound_six` states the same after 885 steps, the count of `safegcd::invert_six_words`, for every odd `f` up to `2^384`. The proofs of the batch updates hold for any number of signed 62-bit limbs up to 17, so both inversions rest on the same theorems.

It also proves that `Modulus::new_public` accepts exactly the odd moduli of 3 or more and derives their Montgomery constants, that `Modulus::pow_public` is exponentiation modulo the public modulus, and that `pow_vartime` is too, for exactly the odd moduli of 3 or more and a base below the modulus (`EccField/Proofs/Wide*.lean`). Its multiplication and squaring are proven against the statement of `public_mul_spec`.

On WebAssembly, `limbs::mac` and the signed product in safegcd multiply 32-bit halves, and multiplication, squaring and subtraction run the generic loops in place of the straight-line code. A second extraction, for `wasm32-unknown-unknown`, covers the crate as that target compiles it. The package proves those five functions by hand. `EccField/Transport.lean` then replays each 64-bit proof on the WebAssembly code for the kernel to check, so every theorem about the field operations, inversion and the public exponentiation holds there too, and `EccField/Proofs/Wasm32.lean` states them. On 32-bit ARM (`armv7-linux-androideabi`), `limbs::mac` and safegcd's product are the 64-bit code, multiplication runs the generic loop and squaring and subtraction stay straight-line at six limbs only. A third extraction covers the crate as that target compiles it, the package proves those three functions by hand, and `EccField/Proofs/Armv7.lean` states every carried theorem there. i686 (`i686-linux-android`) compiles the same functions as 32-bit ARM, so a fourth extraction covers it the same way, and `EccField/Proofs/I686.lean` states every carried theorem there. Charon's toolchain has no standard library for that target, so the extraction builds `core` and `alloc` from source (`Armv7_BUILD_STD` in `check.sh`). x86_64 (`x86_64-apple-darwin`) compiles the 64-bit code, so a fifth extraction carries every proof over unchanged, and `EccField/Proofs/X86.lean` states each theorem there.

The crate's `unsafe` code is the inline assembly of PSTATE.DIT and the operating system's query for `FEAT_DIT`; the optimization barrier is the one in `ct-choice`. `cargo kani -p ecc-field` proves that the DIT guard sets the state for its lifetime only where the CPU has it and restores the caller's value, and that each query passes the operating system a name and a buffer it can use. Kani runs no inline assembly, so models stand in for the DIT instructions, the read included. On Apple silicon the native replay reads PSTATE.DIT back with `mrs` under a guard and under a guard nested in it, which checks the instructions, the bit and the `FEAT_DIT` query themselves.

The proof of the bounds ports Bernstein's 2023 hull-light proof in its rational form, which HOL Light checks as `DIVSTEP_ENDTOEND_BITS_SIMPLE`. Its constants cover `f` up to about `2^256.08` at 590 steps and about `2^384.12` at 885. `scripts/gen_safegcd_hull.py` reads the proof's two stable hulls from `hull-light-20230416.sage` and writes them to `SafegcdHullData.lean` as lists of edge constraints, with a Farkas certificate for each inclusion between them. The kernel checks every certificate and every lattice point the proof enumerates by evaluation, so wrong data fails the proof.

The count of 590 steps is Pieter Wuille's, found by a convex-hull search over the real-valued relaxation of the step. The [safegcd-bounds](https://github.com/sipa/safegcd-bounds) repository publishes the search, and its output, `half_delta_output.txt`, covers `f` up to about `2^256.01` at line 590, which is the limit the theorem states. libsecp256k1's `doc/safegcd_implementation.md` uses the same count. For comparison, Bernstein and Yang prove 741 steps for 256-bit inputs of their original variant, which starts `delta` at 1. Their bound is Theorem 11.2 of "Fast constant-time gcd computation and modular inversion" (TCHES 2019). The count of 885 comes from the hull-light bound, which holds for `f` up to `2^b` after `n` steps when `9437 b + 1 <= 4096 n`: 885 steps are 15 batches of 59, and the bound at `b = 384` needs them all.

`crates/ecdsa/lean/check.sh` proves `ecc-ecdsa` with the same axioms. `decode_signature` returns `(r, s)` exactly when its input is the DER encoding of two non-negative integers that fit the caller's width, for every width from 1 to 32,000 octets. `encode_signature` writes the DER encoding, or refuses a buffer that is too short and leaves it unchanged. `Nonces` runs RFC 6979 §3.2 for a group order of 256 bits, over sha2-hmac's proved HMAC-SHA-256.

`crates/p384/lean/check.sh` proves `ecc-p384` against the specification's curve with Lean's three standard axioms: the group law, both scalar multiplications, SEC 1 encoding and decoding, public-key validation, ECDSA verification, ECDH, and the hybrid group's operations. The proofs show that the curve's group has prime order `n`, so `hybrid::exp` succeeds on every valid element for a scalar in `[1, n - 1]`. They show that `exp_batch` returns, for each element, what `exp` returns for it, and that `random_scalar` returns the scalar of the draft's rejection sampling. For every public-key octet string, every digest and every signature, in the fixed-length form or in DER, decoding the key, decoding the signature and calling `verify_prehash` gives the verdict of FIPS 186-5 §6.4.2 with full public-key validation. `vartime::verify_prehash` gives the same verdict under the same theorem, so the two verifiers return the same result for every key on the curve and every signature in range. The proof of the P-384 signature check in `tls-client-floor` rests on that. It covers the Jacobian formulas over the constant-time field, the two tables of odd multiples, the NAF recoding and the check of `r` and `r + n` against `x`. The Jacobian formulas are proved once for any field and serve P-256's verifier too.

`crates/p256/lean/check.sh` proves `ecc-p256` against the specification's curve with the same axioms: the group law, both scalar multiplications, SEC 1 encoding and decoding, public-key validation, ECDH, the hybrid group's operations, and ECDSA. Verification gives the specification's verdict on every input, as it does for `ecc-p384`, and `vartime::verify_prehash` gives the same verdict under the same theorem. So the two verifiers return the same result for every key on the curve and every signature in range. The proof of the P-256 signature check in `tls-client-floor` rests on that. Its proof covers the variable-time field with P-256's reduction and the Jacobian formulas. It also covers the two tables of odd multiples, the NAF recoding and the final check of `r Z^2` against `X`. `SecretKey::from_bytes` accepts exactly the integers in `[1, n - 1]`. For every such key and every digest, `sign_prehash` and `sign_prehash_unhardened` return the signature of FIPS 186-5 §6.4.1 under RFC 6979's nonce, and `NonceExhausted` only when 64 candidates in a row are refused. The proofs also show that every signature the specification produces verifies under the key's public key, so the checks before release never fail when no fault is injected. The curve has prime order `n`, so checking that a point is on the curve is the full validation. The group law for `a = -3` is the one proved for `ecc-p384`.

`crates/k256/lean/check.sh` proves `ecc-k256` against the specification's secp256k1 with the same axioms. It covers the radix-2^52 base field and the group law for `a = 0`. It covers the fixed-base comb, the variable-base multiplication with its endomorphism split, and the double-base multiplication that verification and recovery run. It also covers SEC 1 encoding and decoding, public-key validation, key derivation, and ECDSA. The map `(x, y) -> (βx, y)` is proved to be multiplication by `λ` on every point of the curve, because the curve has prime order `n`.

For every key and every 32-octet digest, `sign_prehash` returns Ethereum's recoverable signature. That is the signature of FIPS 186-5 §6.4.1 under RFC 6979's nonce, in EIP-2's low-s form, with the recovery identifier of its `R`. `recover_prehash` returns the key of SEC 1 §4.1.6 for all four identifiers, and `RecoveryFailed` exactly when there is none. The key it recovers from what `sign_prehash` returned is the signer's, and every key it returns verifies the signature it came from. `verify_prehash_low_s` refuses `s > n/2`, and gives the verdict of `verify_prehash` on every other signature.

`ecc-p384`, `ecc-p256` and `ecc-k256` extract for `wasm32-unknown-unknown` too, over the WebAssembly functions of `ecc-field`. Only `ecc-k256` and `ecc-p256` have code of their own for that target, the 128-bit product of two limbs, which their packages prove by hand. Every theorem of the three packages about their code is carried over and stated in their `Proofs/Wasm32.lean`. They also extract for 32-bit ARM (`armv7-linux-androideabi`), i686 (`i686-linux-android`) and x86_64 (`x86_64-apple-darwin`), over the functions `ecc-field` and `ecc-ecdsa` have there and the DIT guard of a target without DIT, which does nothing, and carry every theorem over the same way to `Proofs/Armv7.lean`, `Proofs/I686.lean` and `Proofs/X86.lean`. RFC 6979's nonces in these theorems come from `ecc-ecdsa`, whose source is the same on every target. `ecc-ecdsa` extracts for wasm32 with `simd128`, for 32-bit ARM, for i686 and for x86_64, over sha2-hmac's build for each, and carries its theorems to each (`EccEcdsa/Proofs/<target>.lean`) over the HMAC laws that sha2-hmac's package proves for that build's SHA-256. Each curve's target extraction calls those, so its nonces run on the target's SHA-256.

Three Lean packages prove the 64-bit backends against the specification's Edwards25519, X25519 and Ed25519, with Lean's three standard axioms. `crates/curve25519/lean/check.sh` covers `ecc-25519`: the radix-2^51 field, scalar reduction modulo `L`, strict and lenient point decoding, the Edwards group law and `mul`, `mul_base`, whose comb-table entries the kernel checks against multiples of the base point, `mul_base_double_vartime` and `to_montgomery`. `crates/x25519/lean/check.sh` covers `x25519` for every scalar and u-coordinate, `is_contributory` and the batch X25519, and `crates/ed25519/lean/check.sh` covers Ed25519's key generation, signing and verification over sha2-hmac's proved SHA-512, each over the theorems of `ecc-25519`. `from_seed` derives RFC 8032's key, and `sign`, `sign_unchecked` and `sign_unhardened` return RFC 8032's signature, so the fault checks in `sign` never fail when no fault is injected. `verify` is RFC 8032's cofactored check, and `verify_strict` and `verify_strict_secret` accept exactly the signatures that the specification's `verifyStellar` accepts.

Two facts about the curve carry these theorems. The group of Edwards25519's points has `8L` elements: the kernel checks double-and-add chains that give `B` order `L` and another point order 8, and the curve has at most `2p` points. And decoding a point's encoding returns the point, by Fermat's little theorem. The x25519 package proves what the ladder means. For the u-coordinate of a point `P` under RFC 7748's map from Edwards25519 to Curve25519, the specification's `X25519(k, u)` is the u-coordinate of `[k]P`. `B` maps to `u = 9`, so `x25519_base`, which multiplies on Edwards25519, returns `X25519(k, 9)`. `x25519_batch`, `x25519_batch_in_place` and `x25519_batch_array` return, for every point, the output of one `x25519` call on it, low-order points included. The Ed25519 theorems hold for messages shorter than 2^64 − 64 bytes, the bound of the SHA-512 theorems.

The x25519 package proves the unclamped functions too, in `Proofs/UnclampedX25519.lean` and `Proofs/UnclampedGroup.lean`. `x25519_integer_spec`, `x25519_unclamped_spec` and `clamped_chain_x25519_spec` give each output as RFC 7748's ladder over 256 bits of `k`, over 253 bits of `n mod L` and over 256 bits of `8 (m mod L)`. `x25519_base_unclamped_spec` gives the u-coordinate of `[n mod L]B`, and `cofactor_integer_spec` the integer `8 (n mod L)`. `clamped_chain_new_spec` and `clamped_chain_blind_spec` give the scalar `ClampedChain` keeps, and `clamped_chain_drop_spec` that a drop leaves it zero. In the group, `x25519_integer_group`, `x25519_unclamped_group`, `x25519_base_unclamped_group` and `clamped_chain_group` give `u([k]P)` for every point `P` of Edwards25519, and `clamped_chain_matches_chain` proves the collapse: after `new(x)` and `blind` by `b_1` to `b_n`, `ClampedChain::x25519` returns what the chain of `x25519` calls returns. The ladder over a point of the twist isn't covered. Every one of these theorems is carried over to wasm32, 32-bit ARM, i686 and x86_64 and restated in each `CarryOver.lean`.

On 32-bit targets `ecc-25519` runs a radix-2^25.5 field, which a second extraction of each crate, for `wasm32-unknown-unknown`, covers. The `ecc-25519` package proves each of its operations against the same field specification as the radix-2^51 field. That includes the byte conversions, inversion, and the uncarried sums that a product takes, and the column sums of every product stay under `2^63`. The points, scalars, X25519 and Ed25519 are the same Rust on every target, so every theorem about them holds on wasm32 too. The wasm32 extraction calls the WebAssembly functions of `ecc-field`. `EccField/Transport.lean` replays each 64-bit proof on the wasm32 code for the kernel to check, and each package's `Wasm32/Proofs/CarryOver.lean` states the results. 32-bit ARM (`armv7-linux-androideabi`) compiles the same radix-2^25.5 field and the 64-bit scalar arithmetic, a combination no other extraction compiles together, so `ecc-25519` and `x25519` extract for it too. `Ecc25519/Armv7/Transport.lean` replays the wasm32 field's proofs and the 64-bit proofs of everything else on that code, over the 32-bit ARM extraction of `ecc-field`, and each package's `Armv7/Proofs/CarryOver.lean` states the results. i686 (`i686-linux-android`) compiles the same code, so an i686 extraction of each covers it the same way (`I686/Proofs/CarryOver.lean`). x86_64 (`x86_64-apple-darwin`) compiles the aarch64 code but for the DIT guard, which does nothing there, so an x86_64 extraction of each carries the 64-bit proofs over (`X86/Proofs/CarryOver.lean`). `ed25519` extracts for 32-bit ARM, i686 and x86_64 too, over those targets' extractions of `ecc-25519`, `ecc-field` and `sha2-hmac`, and its `Armv7`, `I686` and `X86` transports carry its 64-bit proofs to that code. On each 32-bit target the SHA-512 under the Ed25519 theorems is that target's build of `sha2-hmac`, which its package proves equal to the 64-bit one.

With `simd128`, the batch X25519 runs four ladders at once in the 32-bit lanes of ten `v128` values, and a third extraction of `x25519` covers the batch and the lanes. The package proves that each lane of a product, square, sum, difference or swap is the one-element operation on that lane, so each lane's ladder computes what the one-point ladder does. The batch then returns the output of one `x25519` call for every point. Each intrinsic is defined by its model in the repository's `lean/wasm-simd128`, which that package checks against node. A third extraction of `ed25519` covers Ed25519 over the SHA-512 of a `simd128` build, whose schedule runs in vectors. The sha2-hmac package proves that SHA-512 equal to the portable one, so the theorems on key generation, signing and verification hold for a `simd128` build too.

## Design notes

These notes record the measurements and limits behind choices that the code alone doesn't show.

### Shared field (`ecc-field`)

- `scripts/gen_mont.py` writes `mont4.rs` and `mont6.rs`: Montgomery multiplication `a b R^-1 mod p`, squaring `a^2 R^-1 mod p` and subtraction `a - b mod p`, each for inputs below `p` and `inv = -p^-1 mod 2^64`, as straight-line code that runs in time that depends only on the limb count.
- The generated fixed-base tables hold affine coordinates as 64-bit limbs, least significant first. `BASE_POINTS[i][j]` is `(j + 1) 2^(56 i) G` on P-384, `(j + 1) 256^i G` on P-256 and secp256k1, and `(j + 1) 32^i B` on edwards25519, whose `ODD_POINTS[j]` is `(2 j + 1) B`.
- `MAX_LIMBS` is 64 limbs (4,096 bits), RSA's largest size for a compile-time modulus. `MAX_PUBLIC_LIMBS` is 128 limbs (8,192 bits): the largest RSA modulus that ring and AWS-LC verify with, and one that a published vector uses.
- At four limbs, safegcd replaces Fermat's `a^(p - 2)`, which takes about 250 squarings and multiplications against 590 steps of a few word operations. The gap is wider on wasm32, whose 128-bit products are calls. A run of at most 30 division steps keeps each matrix entry within `±2^30`, so two entries share a 64-bit word.
- At six limbs, safegcd holds each value in seven signed 62-bit limbs and runs 15 batches in place of 10. On an Apple M5 Max, a P-384 field inversion takes about 28,300 instructions, against about 181,900 for `a^(p - 2)` with four-bit windows. Affine conversion on P-384 uses it, and the addition chain for `p - 2` in `ecc-p384` only builds the compile-time table, because safegcd's barrier can't run in a `const` context.
- The six-limb straight-line code of `mont6` runs everywhere but wasm32. On wasm32, inlining it at each step of P-384's group law made a module of key generation and ECDH 339 KB against 99 KB for the loops, and the loops still beat the `p384` crate by 17% in fuel and wall time.
- On 32-bit ARM the six-limb multiplication runs the loop, which takes 2,128 instructions against 2,390 for the straight-line code (`p384`: 2,229). The straight-line squaring stays faster there, at 1,807 against 2,194, and ECDH takes 16.2M instructions against 17.5M.
- `Modulus::new_public` derives `R^2 mod p` by `2N` doublings and five Montgomery squarings. The doublings cost about one multiplication, where each squaring they replace costs one.
- `pow_vartime` forms the whole product or square in `2N` limbs, eight digits of one operand a row, with the eight running sums held in registers. On aarch64 that takes about five instructions a limb product, against about eight for the fused rounds of `public::mul`. The squaring computes the products of distinct limbs once, doubles them and adds the squares, so a squaring costs about 0.6 of a multiplication.
- The reduction in `pow_vartime` takes eight digits of the quotient at a time from `-p^-1 mod 2^512`, which Newton's iteration derives from `-p^-1 mod 2^64` in three steps. The digits then come from one truncated eight-by-eight product in place of eight dependent multiplications.
- `pow_vartime` converts its base into Montgomery form by `N` steps of long division by `p` shifted to fill its top limb, with the quotient word estimated from a reciprocal (Möller and Granlund) and corrected by at most two subtractions. That replaces the `2N` doublings and five squarings of `R^2 mod p`. An estimate that the corrections can't repair falls back to 64 doublings, so the proof doesn't depend on the estimate.

### P-384, P-256 and secp256k1

- secp256k1's base field uses libsecp256k1's five 52-bit limbs, because a four-limb Montgomery multiplication on it takes about 1.5 times the cycles: its carries form one serial chain, where the 52-bit limbs accumulate in 128 bits. Each operation returns limbs 0 to 3 below `2^52` and limb 4 below `2^49`, which keeps every multiplication's 128-bit sums in range. libsecp256k1 allows magnitude 8.
- P-384's fixed-base table has 7 rows of 8 entries, 5,376 octets. With 49 rows it took 37,632 octets, which made the library larger than the `p384` crate natively.
- `hybrid::exp_batch` in `ecc-p384` takes at most `MAX_BATCH` (256) elements, because its working arrays live on the stack at about 550 octets an element, about 140 KiB for the largest batch. It panics above that.
- `random_scalar` reads every window of the seed and keeps the first valid one by masks, where the draft's loop stops at the first valid window, so its time depends only on the seed's length.
- RFC 6979 signing gives up after `MAX_CANDIDATES` (64) candidates, the Lean specification's `Rfc6979.maxCandidates`. A candidate misses `[1, n - 1]` with probability below `2^-32` on P-256 and `2^-127` on secp256k1, and gives `r = 0` or `s = 0` with probability about `2^-255`.
- The DER decoder takes at most two length octets, which covers every signature of a curve below `2^(8 * 32,000)` bits.
- P-384's public-key validation is partial validation by SP 800-56A Rev. 3 §5.6.2.3.4, which is full validation for a cofactor of 1. `PublicKey::check_order` computes §5.6.2.3.3 step 4, `nQ = O`, for a caller that wants it literally.
- On secp256k1, `recover_prehash` recovers from a high `s`, as the EVM's `ecrecover` and the `k256` crate do, so EIP-2's rule for transactions is the caller's. The EVM's `v` carries only the parity of the y-coordinate of `R`. The case `x_R ≥ n` happens with probability about `2^-127`.
- Key construction computes the public key twice. A wrong stored key alone leaks nothing, because each signature's check under it fails, but it would make every signature of the key fail.

### Curve25519

- The base field uses radix `2^25.5` in ten 32-bit limbs on every target that isn't 64-bit, because a 128-bit product there takes several multiplications and a call.
- The fixed-base comb uses radix 32 with one row per digit: 52 rows of 16 entries, 80 KB, which add 52 points and double none. It measured fewer instructions on aarch64 and on wasm32, with and without `simd128`, than radix 16 in 33 rows of 8 (66 additions, 4 doublings), and than radix 32 in 26 rows of 16 (52 additions, 5 doublings).
- `x25519_batch` shares one inversion among 32 points, three arrays of 32 elements and about 3 KiB of stack on wasm32.
- X25519 refuses no input: it ignores bit 255 of `u`, reduces a `u` in `[p, 2^255)`, and returns the all-zero output for a low-order `u`. A caller that needs a contributory exchange checks the output with `is_contributory`.
- Edwards25519's lenient decoding, which `verify_strict` uses, matches the decoding of `curve25519-dalek`: it reduces `y` modulo `p` and gives `x = 0` when the sign bit is set. The strict decoding refuses both. `verify_strict` checks the cofactorless equation on the octets of `R`, so a non-canonical `R` never verifies.

## Benchmarks

The unclamped X25519 and the scalar operations Nox and Nym call take these instructions and cycles per call against `curve25519-dalek` 4.1.3 with its precomputed tables, on an Apple M5 Max in December 2026. Each is the median of five runs of 2,001 calls through the `ops` binary in `bench/`, run as `ops <ours|dalek4> <operation> <calls>`. Peak memory is the same for both:

| Operation | `x25519` and `ecc-25519` | `curve25519-dalek` 4.1.3 |
| --- | ---: | ---: |
| `x25519_unclamped`, `MontgomeryPoint * Scalar` | 337,443 instructions, 60,006 cycles | 383,925 instructions, 77,511 cycles |
| `x25519_base_unclamped`, `X25519_BASEPOINT * Scalar` | 113,006 instructions, 19,081 cycles | 129,469 instructions, 30,139 cycles from the Edwards table; 383,966 and 77,490 by the ladder |
| `scalar::from_wide_bytes`, `from_bytes_mod_order_wide` | 466 instructions, 112 cycles | 897 instructions, 202 cycles |
| `scalar::from_bytes_reduced`, `from_bytes_mod_order` | 331 instructions, 75 cycles | 399 instructions, 88 cycles |
| `Scalar::mul` | 183 instructions, 61 cycles | 759 instructions, 223 cycles |

`x25519_integer` takes 341,591 instructions, three more ladder steps than `x25519_unclamped`. The clamped `x25519` takes 332,454, as before.

`bench/` counts the instructions retired, cycles, heap allocations and peak memory of each P-256, secp256k1 and P-384 operation, under `/usr/bin/time -l` on macOS. It compares them with the `p256`, `k256` and `p384` crates and fiat-crypto, and it is a workspace of its own, so those crates stay out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/ecc/bench/Cargo.toml
libs/ecc/bench/target/release/measure
```

On wasm32 it counts wasmtime fuel, one unit an executed wasm operator, under a host such as xwing-mlkem's `wasm-fuel`:

```sh
cargo build --release --manifest-path libs/ecc/bench/Cargo.toml --bin ops --target wasm32-wasip1
cargo build --release --manifest-path libs/xwing-mlkem/bench/wasm-fuel/Cargo.toml
libs/ecc/bench/target/release/measure --iters 128 \
  --wasm libs/ecc/bench/target/wasm32-wasip1/release/ops.wasm \
  --fuel-host libs/xwing-mlkem/bench/wasm-fuel/target/release/wasm-fuel
```

## License

MIT or Apache-2.0, at your option.
