# Open question for the owner: `unsafe` for SIMD

The crate takes its Keccak from keccak-kmac, a form of option 3 below with a first-party crate:
keccak-kmac's NEON (`FEAT_SHA3`, chosen at run time) and AVX2 permutations hold every
`unsafe` block of its library code, and its wasm `simd128` permutation needs none, because a
`#[target_feature]` function on wasm32 is safe to call. Its sponge wipe calls `ct-wipe`, whose volatile writes
hold that crate's `unsafe`. This crate forbids `unsafe` in its own code. The rest of
this page records the question as it stood before keccak-kmac.

The workspace forbids `unsafe` (`unsafe_code = "forbid"`), and nothing in this crate adds it.
This page records what that costs, so the owner can decide whether to allow a small, audited
exception.

## What forbids SIMD today

Every `core::arch` SIMD intrinsic (NEON, SHA-3, wasm `simd128`, AVX2) is a `#[target_feature]`
function. Rust 1.94.1 and 1.99.1 let safe code call such a function only from another
`#[target_feature]` function. A target feature that the build enables for the whole crate
(NEON on aarch64, `sha3` on aarch64-apple-darwin, `simd128` with `-C target-feature=+simd128`)
does not count: rustc rejects the call with E0133 and the note "the neon target feature being
enabled in the build configuration does not remove the requirement to list it in
`#[target_feature]`". The public API cannot be `#[target_feature]`, so every path from it into
SIMD code needs at least one `unsafe` block. Runtime dispatch (`is_aarch64_feature_detected!`)
needs one too, and so do SIMD loads and stores from pointers.

So the safe code gets SIMD only from auto-vectorization in LLVM. Auto-vectorization works for the NTT,
compression and sampling (they are written as fixed-size chunk loops for it), but not for
Keccak: LLVM leaves the rotations scalar, so a two-state Keccak written for the vectorizer is
52% slower than two scalar permutations (lever 7 in [Performance](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/xwing-mlkem/performance)).

## What `unsafe` would buy

Measured on an Apple silicon Mac, instructions retired:

| | safe (this crate) | with SIMD intrinsics |
|---|---:|---:|
| Keccak-f\[1600\], one state | 3,202 (lazy-rotation scalar) | 1,924 (RustCrypto `keccak` 0.2.2, SHA-3 instructions) |
| Keccak-f\[1600\], per state with two states in parallel | 3,202 | about 962 (same backend, two states per call) |
| ML-KEM-768 cached decapsulation | 113,132 | 94,703 (libcrux 0.0.12 NEON `unpacked`) |
| ML-KEM-768 decapsulation | 297,305 | 185,470 (libcrux NEON) |
| ML-KEM-768 key generation | 205,743 | 152,585 (libcrux NEON) |

Cached decapsulation runs 17 Keccak permutations: G (1), the PRF (7) and J(z ‖ c) (9). J
depends on nothing else, so its 9 permutations can pair with G and the PRF calls in a two-state
permutation: 9 two-state SHA-3 permutations (about 17k instructions) instead of 17 scalar ones
(54k). With the rest of the decapsulation unchanged, that is an estimated 76k instructions per
cached decapsulation, 33% below the safe code and below libcrux's 94.7k. This estimate is not
measured; it adds the RustCrypto per-permutation cost to the measured non-Keccak cost.

On wasm32 the safe code is already below libcrux (381k against 591k fuel for cached
decapsulation with simd128), but Keccak is also about half its cost there; an explicit
`i64x2` two-state Keccak would need `unsafe` in the same way.

## Options

1. Keep `forbid`. Cached decapsulation stays 19% above libcrux's NEON code on aarch64; every
   other target and operation is unaffected.
2. Allow `unsafe` in one module. Change the workspace lint to `deny`, and allow it only in a
   module of compile-time-gated shims, for example
   `#[cfg(all(target_arch = "aarch64", target_feature = "sha3"))]`, whose `unsafe` blocks only
   call `#[target_feature(enable = "neon,sha3")]` functions when the build already enables those
   features. That safety argument is a single `cfg` check, there is no runtime dispatch, and the
   lane data moves with safe `vcombine_u64`/`vgetq_lane_u64` instead of pointer loads. The
   first user would be a two-state SHA-3 Keccak for the fused G, PRF and J schedule above, then
   possibly NEON NTT code.
3. Depend on a crate that wraps the intrinsics (RustCrypto `keccak` with its SHA-3 backend, for
   example). That moves the `unsafe` into a dependency and gives up the first-party Keccak.

The recommendation is option 2, limited to aarch64 with `sha3` (every Apple silicon Mac; not
the aarch64-apple-ios or Android baseline, which lack `sha3`), and only if scanning time on
desktop is a bottleneck: on wasm and mobile the gain would need separate `simd128` and NEON
work.
