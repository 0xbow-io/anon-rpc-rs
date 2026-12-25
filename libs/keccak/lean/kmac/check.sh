#!/usr/bin/env bash
# keccak-kmac's Lean development: the Charon and Aeneas extraction of the crate's public API and
# its aarch64 backends, of its x86_64 and WebAssembly backends, every proof and the axiom list,
# through the workspace's check (lean/harness/check.sh names the pinned stack). The extraction
# includes the aarch64 code, so the check runs on an aarch64 host.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=KeccakKmac
CRATE=$(cd "$LEAN_PACKAGE/../../crates/keccak-kmac" && pwd)
# The whole public API: the permutations, the sponge, every FIPS 202 and SP 800-185 function, the
# Keccak-256 node path, and the two- and four-state permutations and sponges with the aarch64
# backends they call, and the XAR-only round that `--cfg keccak_neon_round="xar"` picks.
readonly START_FROM=(
  crate::permutation
  crate::sponge
  crate::fips202
  crate::sp800_185
  crate::node
  crate::scalar
  crate::x2
  crate::x4
  crate::simd::neon::keccak_f1600_x2_hybrid
  crate::simd::neon::sha3::lanes_0_to_3
  crate::simd::neon::xar
)
# `wipe` and `wipe_digest` are ct-wipe's volatile writes through raw pointers, which Aeneas can't
# take; FunsExternal.lean defines them as the zeroing they do, and the crate's Kani harnesses prove
# that. `wipe_frames`, `wipe_node_frames` and `wipe_x4_frames` zero stack below the caller, which
# no value of the model holds, so FunsExternal.lean defines them as doing nothing. `xar::xar` is one
# XAR instruction in inline assembly, which Aeneas can't take either; FunsExternal.lean defines it
# by the instruction's model.
# `simd::neon::sha3_available` is the CPU's answer on iOS, Android and Linux, where `sha3` is not
# a compile-time feature, so the extraction keeps it opaque and FunsExternal.lean reads the
# unknown `cpuHasSha3`: the dispatch theorems hold for either answer.
readonly CHARON_ARGS=(--opaque crate::wipe::wipe --opaque crate::wipe::wipe_digest
  --opaque crate::wipe::wipe_frames --opaque crate::wipe::wipe_node_frames
  --opaque crate::wipe::wipe_x4_frames --opaque crate::simd::neon::xar::xar
  --opaque crate::simd::neon::sha3_available)
# The NEON intrinsics, defined in KeccakKmac/FunsExternal.lean through the Arm instruction models
# (lean/arm-a64), and their vector types, in KeccakKmac/TypesExternal.lean.
readonly EXTERNAL_TYPES=(core.core_arch.arm_shared.neon.uint64x1_t
  core.core_arch.arm_shared.neon.uint64x2_t)
readonly EXTERNAL_FUNS=(core.core_arch.aarch64.neon.generated.vbcaxq_u64
  core.core_arch.aarch64.neon.generated.veor3q_u64
  core.core_arch.aarch64.neon.generated.vrax1q_u64
  core.core_arch.aarch64.neon.generated.vsriq_n_u64
  core.core_arch.aarch64.neon.generated.vxarq_u64
  core.core_arch.aarch64.neon.generated.vzip1q_u64
  core.core_arch.aarch64.neon.generated.vzip2q_u64
  core.core_arch.arm_shared.neon.generated.vbicq_u64
  core.core_arch.arm_shared.neon.generated.vcombine_u64
  core.core_arch.arm_shared.neon.generated.vcreate_u64
  core.core_arch.arm_shared.neon.generated.vdupq_n_u64
  core.core_arch.arm_shared.neon.generated.veorq_u64
  core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
  core.core_arch.arm_shared.neon.generated.vsetq_lane_u64
  core.core_arch.arm_shared.neon.generated.vshlq_n_u64
  core.core_arch.arm_shared.neon.uint64x2_t.Insts.CoreCloneClone.clone
  simd.neon.sha3_available
  simd.neon.xar.xar
  wipe.wipe
  wipe.wipe_digest
  wipe.wipe_frames
  wipe.wipe_node_frames
  wipe.wipe_x4_frames)
readonly RELATIVE_SOURCES=true

# The extractions for the other targets: x86_64, wasm32 with `simd128` (the browser worker's
# build), and Android's armv7 and i686. Each takes the whole public API again, so that the sponges
# and every FIPS 202 and SP 800-185 function are that target's code, over its own permutations:
# the AVX2 and simd128 backends for two and four states, and the portable permutation and scalar
# node rounds elsewhere, which have no `#[cfg]` and so stay the host extraction's. The proofs show
# each target's permutations equal to the host's (`Proofs/Targets.lean`), and sha2-hmac's `carry`
# then proves every other function equal to the host's.
# The x86_64 extraction builds for the baseline, without AVX2, as x86_64 builds ship; the
# extraction keeps `simd::avx2::available` opaque and X86/FunsExternal.lean reads the unknown
# `cpuHasAvx2`, so the dispatch theorems hold for either answer. X86/FunsExternal.lean defines
# the AVX2 intrinsics from Intel's definitions, and Wasm32/FunsExternal.lean the simd128 ones by
# their models in lean/wasm-simd128. Charon's toolchain has no rust-std for armv7 or i686, so
# cargo builds core and alloc from its rust-src.
readonly EXTRACTIONS=(X86 Wasm32 Armv7 I686)
readonly TARGET_START_FROM=(crate::permutation crate::sponge crate::fips202 crate::sp800_185
  crate::node crate::x2 crate::x4)
readonly TARGET_CHARON_ARGS=(--opaque crate::permutation::keccak_p1600 --opaque crate::scalar
  --opaque crate::wipe)
readonly HOST_FUNS=(permutation.keccak_p1600 scalar.keccak_f1600_lanes_0_to_3)
# The sponges' types have no `#[cfg]`, so every target shares the host's.
readonly SPONGE_TYPES=(sponge.SpongeCore sponge.Absorbing fips202.Sha3_224 sponge.Domain
  sponge.Squeezing fips202.Sha3_256 fips202.Sha3_384 fips202.Sha3_512 fips202.Keccak256
  fips202.Shake128 fips202.Shake256 sp800_185.Encoded sp800_185.CShake128 sp800_185.CShake256
  sp800_185.Kmac128 sp800_185.Kmac256 x2.SpongeX2 x4.SpongeX4)
readonly WIPES=(wipe.wipe wipe.wipe_digest wipe.wipe_frames wipe.wipe_node_frames wipe.wipe_x4_frames)
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_START_FROM=("${TARGET_START_FROM[@]}")
readonly X86_HOST_TYPES=("${SPONGE_TYPES[@]}")
readonly X86_CHARON_ARGS=("${TARGET_CHARON_ARGS[@]}" --opaque crate::simd::avx2::available)
readonly X86_EXTERNAL_TYPES=(core.core_arch.x86.__m256i)
readonly X86_EXTERNAL_FUNS=(core.core_arch.x86.__m256i.Insts.CoreCloneClone.clone
  core.core_arch.x86.avx._mm256_set1_epi64x
  core.core_arch.x86.avx._mm256_set_epi64x
  core.core_arch.x86.avx2._mm256_andnot_si256
  core.core_arch.x86.avx2._mm256_or_si256
  core.core_arch.x86.avx2._mm256_slli_epi64
  core.core_arch.x86.avx2._mm256_srli_epi64
  core.core_arch.x86.avx2._mm256_xor_si256
  core.core_arch.x86_64.avx._mm256_extract_epi64
  "${HOST_FUNS[@]}"
  simd.avx2.available
  "${WIPES[@]}")
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_START_FROM=("${TARGET_START_FROM[@]}")
readonly Wasm32_HOST_TYPES=("${SPONGE_TYPES[@]}")
readonly Wasm32_CHARON_ARGS=("${TARGET_CHARON_ARGS[@]}")
readonly Wasm32_EXTERNAL_TYPES=(core.core_arch.wasm32.simd128.v128)
readonly Wasm32_EXTERNAL_FUNS=(core.core_arch.wasm32.simd128.i64x2_shl
  core.core_arch.wasm32.simd128.u64x2
  core.core_arch.wasm32.simd128.u64x2_extract_lane
  core.core_arch.wasm32.simd128.u64x2_shr
  core.core_arch.wasm32.simd128.u64x2_splat
  core.core_arch.wasm32.simd128.v128.Insts.CoreCloneClone.clone
  core.core_arch.wasm32.simd128.v128_andnot
  core.core_arch.wasm32.simd128.v128_or
  core.core_arch.wasm32.simd128.v128_xor
  "${HOST_FUNS[@]}"
  "${WIPES[@]}")
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_START_FROM=("${TARGET_START_FROM[@]}")
readonly Armv7_HOST_TYPES=("${SPONGE_TYPES[@]}")
readonly Armv7_CHARON_ARGS=("${TARGET_CHARON_ARGS[@]}")
readonly Armv7_EXTERNAL_FUNS=("${HOST_FUNS[@]}" "${WIPES[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_START_FROM=("${TARGET_START_FROM[@]}")
readonly I686_HOST_TYPES=("${SPONGE_TYPES[@]}")
readonly I686_CHARON_ARGS=("${TARGET_CHARON_ARGS[@]}")
readonly I686_EXTERNAL_FUNS=("${HOST_FUNS[@]}" "${WIPES[@]}")

lean_check "$@"
