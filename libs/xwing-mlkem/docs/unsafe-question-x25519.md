# Owner question: `unsafe` for X25519 SIMD lanes

May the `x25519` crate of `libs/ecc` use `unsafe` in one module so the X25519 batch ladder can run four lanes with NEON intrinsics on aarch64 (and AVX2 on x86-64)? The crate forbids `unsafe_code`, so the code below isn't in the tree. Until you decide, aarch64 and x86-64 batches run scalar ladders.

## Why the lanes need `unsafe`

Every `core::arch` NEON and AVX2 intrinsic is a `#[target_feature]` function. Rust lets safe code call such a function only from another function that lists the same feature in its own `#[target_feature]` attribute. A feature that the target enables by default doesn't count: rustc 1.99.1 rejects `vaddq_u32` in plain code on `aarch64-apple-darwin` with error E0133, "the neon target feature being enabled in the build configuration does not remove the requirement to list it in `#[target_feature]`". Trait methods can't carry `#[target_feature]`, and the lane code is generic over the `Lanes` trait, so some call must be `unsafe`. Runtime feature detection for AVX2 needs the same `unsafe` call.

wasm32 is different: the `simd128` intrinsics compile without `unsafe`, so the wasm32 batch ladder already uses four `simd128` lanes.

Plain arrays don't replace the intrinsics. Four-lane and two-lane array types, written so that LLVM could vectorize them, compiled to scalar `mul` and `madd` with no `umlal`, and the batch cost rose from 317,241 to 576,897 and 640,423 instructions per event.

## Measured gap

The NEON backend was measured in a scratch copy of commit `77ba3ff` with `unsafe_code` allowed, on an Apple M4 Max, when the batch was the removed xwing-mlkem crate's own. All crate tests pass with it. Per event of `x25519_batch_in_place`:

| Batch | Scalar ladders (tree) | NEON lanes (scratch) | Change |
|---|---|---|---|
| `batch/4` | 298,571 instructions, 51,617 cycles | 208,026 instructions, 50,920 cycles | -30.3%, -1.4% |
| `batch/32` | 293,425 instructions, 49,998 cycles | 202,858 instructions, 49,257 cycles | -30.9%, -1.5% |

AWS-LC's X25519 (s2n-bignum assembly) takes 244,976 instructions and 48,987 cycles per operation on the same machine, so NEON lanes would put the scanner 17% under it in instructions and within 1% in cycles. On the M4 the wide scalar core hides most of the difference in cycles. Mobile cores with fewer multiply units might gain more cycles, but nothing here measured them.

AVX2 lanes compile with `-C target-cpu=x86-64-v3` but weren't measured: this machine's Rosetta 2 reports no AVX2.

## The code

The backends sit in the shared notes folder for this group of sessions, under `x25519-unsafe-backends/`:

- `neon.rs`: the `Lanes` and `LaneIo` implementation. Each method body wraps its intrinsic calls in one `unsafe` block (17 blocks). No intrinsic takes a pointer: lanes enter through `vcreate_u32` and leave through `vgetq_lane_u32`, so the only safety condition is that the CPU has NEON, which every aarch64 target the crate builds for requires.
- `neon-wiring.diff`: the `cfg` changes that route aarch64 batches through it.
- `avx2-untested.rs`: the AVX2 backend, written for compile-time `target_feature = "avx2"` only.

## Options

1. Allow `unsafe` in `lanes/neon.rs` only. The workspace lint moves from `forbid` to `deny`, and the module opts back in with `#[expect(unsafe_code, reason = "...")]` plus a `// SAFETY:` comment per block. The same pattern would cover AVX2 later.
2. Take a dependency that wraps the intrinsics in a safe API, which moves the `unsafe` into that crate. No candidate was evaluated, and the first-party policy might rule it out.
3. Keep the scalar batch on aarch64 and x86-64, which is the tree as it stands.
