#!/usr/bin/env bash
# sha2-hmac's Lean development: the Charon and Aeneas extraction of the crate (compressions,
# padding and finalization, HMAC and MGF1) for the host and for each target with code of its own,
# every proof against the specification in libs/sha2/lean, and the axiom list, through the
# workspace's check (lean/harness/check.sh names the pinned stack). The HKDF crate beside this one
# extracts and proves itself over this package.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Sha2Hmac
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::sha256 crate::sha512 crate::hash crate::hmac crate::mgf1)
# The aarch64 SHA-2 instruction backend (src/hw/aarch64.rs) is extracted with its intrinsics
# external: Sha2Hmac/FunsExternal.lean defines each as the instruction Arm's pseudocode gives
# (lean/arm-a64), and the proofs show its compressions equal the specification's. Its feature
# checks and its three vector loads stay opaque: whether the CPU has the instructions is unknown
# to the model, and a load reads through a pointer, so FunsExternal.lean models it as LD1 of the
# array it borrows. The wipes (src/wipe.rs) call ct-wipe, whose stores stay out of the extraction
# too, and so does the tag compare (`crate::hmac::bytes_equal`), which calls ct-choice.
readonly SHARED_OPAQUE=(--opaque crate::wipe --opaque crate::hmac::bytes_equal)
readonly CHARON_ARGS=("${SHARED_OPAQUE[@]}"
  --opaque crate::hw::aarch64::sha256_available --opaque crate::hw::aarch64::sha512_available
  --opaque crate::hw::aarch64::load_u8x16 --opaque crate::hw::aarch64::load_u32x4
  --opaque crate::hw::aarch64::u64x2)
readonly EXTERNAL_TYPES=(core.core_arch.arm_shared.neon.uint32x4_t
  core.core_arch.arm_shared.neon.uint64x2_t core.core_arch.arm_shared.neon.uint8x16_t)
# Sha2Hmac/FunsExternal.lean defines each, as the Rust or Arm documents it.
readonly EXTERNAL_FUNS=(core.core_arch.aarch64.neon.generated.vsha512h2q_u64
  core.core_arch.aarch64.neon.generated.vsha512hq_u64
  core.core_arch.aarch64.neon.generated.vsha512su0q_u64
  core.core_arch.aarch64.neon.generated.vsha512su1q_u64
  core.core_arch.arm_shared.neon.generated.vaddq_u32
  core.core_arch.arm_shared.neon.generated.vaddq_u64
  core.core_arch.arm_shared.neon.generated.veorq_u32
  core.core_arch.arm_shared.neon.generated.vextq_u64
  core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
  core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8
  core.core_arch.arm_shared.neon.generated.vrev32q_u8
  core.core_arch.arm_shared.neon.generated.vrev64q_u8
  core.core_arch.arm_shared.neon.generated.vsetq_lane_u32
  core.core_arch.arm_shared.neon.generated.vsha256h2q_u32
  core.core_arch.arm_shared.neon.generated.vsha256hq_u32
  core.core_arch.arm_shared.neon.generated.vsha256su0q_u32
  core.core_arch.arm_shared.neon.generated.vsha256su1q_u32
  core.hint.black_box core.slice.Slice.as_chunks core.slice.SliceArray.as_flattened
  hmac.bytes_equal
  hw.aarch64.load_u32x4 hw.aarch64.load_u8x16 hw.aarch64.sha256_available
  hw.aarch64.sha512_available hw.aarch64.u64x2 wipe.wipe_bytes wipe.wipe_frames
  wipe.wipe_mac_frames wipe.wipe_portable_frames wipe.wipe_words32 wipe.wipe_words64)
readonly RELATIVE_SOURCES=true

# The same crate as each other target compiles it: x86_64 with the SHA extensions behind a feature
# check, wasm32 with and without `simd128`, whose plain build is the portable code alone, and
# Android's 32-bit ARM, the portable code with the host's ARM forms of `ch` and the round
# constants, and Android's i686, the portable code with the other form of `ch`, as wasm32 has it.
# Their namespaces are `sha2_hmac.x86`, `sha2_hmac.wasm32`, `sha2_hmac.simd128`,
# `sha2_hmac.armv7` and `sha2_hmac.i686`. No type has a `#[cfg]`, so each uses the host's, and
# Sha2Hmac/Carry.lean proves every function whose code is the host's equal to it. Charon's
# toolchain has no rust-std for armv7 or i686, so cargo builds core and alloc from its rust-src.
readonly EXTRACTIONS=(X86 Wasm32 Simd128 Armv7 I686)
readonly SHARED_TYPES=(hash.sealed.Sealed hash.HashFunction sha256.Vars sha256.Engine sha256.Sha224
  sha256.Sha256 sha512.Vars sha512.Engine sha512.Sha384 sha512.Sha512 sha512.Sha512_224
  sha512.Sha512_256 hmac.KeyedState hmac.Hmac hmac.MacError mgf1.MaskTooLong)
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${SHARED_OPAQUE[@]}" --opaque crate::hw::x86::sha256_available)
readonly X86_HOST_TYPES=("${SHARED_TYPES[@]}")
# Sha2Hmac/X86/FunsExternal.lean gives the intrinsics lean/x86-64's models.
readonly X86_EXTERNAL_TYPES=(core.core_arch.x86.__m128i)
readonly X86_EXTERNAL_FUNS=(core.core_arch.x86.sha._mm_sha256msg1_epu32
  core.core_arch.x86.sha._mm_sha256msg2_epu32 core.core_arch.x86.sha._mm_sha256rnds2_epu32
  core.core_arch.x86.sse2._mm_add_epi32 core.core_arch.x86.sse2._mm_set_epi32
  core.core_arch.x86.sse2._mm_set_epi64x core.core_arch.x86.sse2._mm_shuffle_epi32
  core.core_arch.x86.sse41._mm_blend_epi16 core.core_arch.x86.sse41._mm_extract_epi32
  core.core_arch.x86.ssse3._mm_alignr_epi8 core.core_arch.x86.ssse3._mm_shuffle_epi8
  core.slice.Slice.as_chunks core.slice.SliceArray.as_flattened hmac.bytes_equal
  hw.x86.sha256_available wipe.wipe_bytes wipe.wipe_frames wipe.wipe_mac_frames wipe.wipe_portable_frames
  wipe.wipe_words32 wipe.wipe_words64)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly Wasm32_HOST_TYPES=("${SHARED_TYPES[@]}")
readonly Wasm32_EXTERNAL_FUNS=(core.slice.SliceArray.as_flattened hmac.bytes_equal
  wipe.wipe_bytes wipe.wipe_frames wipe.wipe_mac_frames wipe.wipe_portable_frames wipe.wipe_words32 wipe.wipe_words64)
readonly Simd128_TARGET=wasm32-unknown-unknown
readonly Simd128_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Simd128_START_FROM=("${START_FROM[@]}")
readonly Simd128_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly Simd128_HOST_TYPES=("${SHARED_TYPES[@]}")
# Sha2Hmac/Simd128/FunsExternal.lean gives the intrinsics lean/wasm-simd128's models.
readonly Simd128_EXTERNAL_TYPES=(core.core_arch.wasm32.simd128.v128)
readonly Simd128_EXTERNAL_FUNS=(core.core_arch.wasm32.simd128.i32x4_add
  core.core_arch.wasm32.simd128.i32x4_shl core.core_arch.wasm32.simd128.i32x4_shuffle
  core.core_arch.wasm32.simd128.i64x2_add core.core_arch.wasm32.simd128.i64x2_shl
  core.core_arch.wasm32.simd128.i64x2_shuffle core.core_arch.wasm32.simd128.i8x16_shuffle
  core.core_arch.wasm32.simd128.u32x4 core.core_arch.wasm32.simd128.u32x4_extract_lane
  core.core_arch.wasm32.simd128.u32x4_shr core.core_arch.wasm32.simd128.u64x2
  core.core_arch.wasm32.simd128.u64x2_extract_lane core.core_arch.wasm32.simd128.u64x2_shr
  core.core_arch.wasm32.simd128.v128_xor core.hint.black_box core.slice.Slice.as_chunks
  core.slice.SliceArray.as_flattened hmac.bytes_equal wipe.wipe_bytes
  wipe.wipe_frames wipe.wipe_mac_frames wipe.wipe_portable_frames wipe.wipe_words32 wipe.wipe_words64)
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly Armv7_HOST_TYPES=("${SHARED_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=(core.hint.black_box core.slice.SliceArray.as_flattened hmac.bytes_equal
  wipe.wipe_bytes wipe.wipe_frames wipe.wipe_mac_frames wipe.wipe_portable_frames wipe.wipe_words32
  wipe.wipe_words64)
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly I686_HOST_TYPES=("${SHARED_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")

lean_check "$@"
