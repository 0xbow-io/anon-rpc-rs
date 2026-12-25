#!/usr/bin/env bash
# Extracts SHA-1 with Charon and Aeneas, the portable code and the FEAT_SHA1 kernel, for the host
# and for each other release target, checks the proofs that every build computes FIPS 180-4's
# SHA-1, audits their axioms, and runs the specification on the vectors under vectors/ and on
# NIST's CAVP response files in the crate's tests/data.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Sha1
CRATE=$(dirname "$LEAN_PACKAGE")/crates/sha1
readonly START_FROM=(crate::sha1 crate::Sha1 crate::compress crate::portable
  '{impl core::clone::Clone for crate::Sha1}')
# The kernel (src/aarch64.rs) is extracted with its intrinsics external: Sha1/FunsExternal.lean
# defines each as the instruction Arm's pseudocode gives (lean/arm-a64). Its feature check stays
# opaque: whether the CPU has FEAT_SHA1 and FEAT_AES is unknown to the model.
readonly CHARON_ARGS=(--opaque crate::aarch64::available)
readonly EXTERNAL_TYPES=(core.core_arch.arm_shared.neon.uint32x4_t
  core.core_arch.arm_shared.neon.uint8x16_t)
readonly EXTERNAL_FUNS=(aarch64.available core.core_arch.arm_shared.neon.generated.vaddq_u32
  core.core_arch.arm_shared.neon.generated.vdupq_n_u32
  core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_p128
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_p128
  core.core_arch.arm_shared.neon.generated.vrev32q_u8
  core.core_arch.arm_shared.neon.generated.vsha1cq_u32
  core.core_arch.arm_shared.neon.generated.vsha1h_u32
  core.core_arch.arm_shared.neon.generated.vsha1mq_u32
  core.core_arch.arm_shared.neon.generated.vsha1pq_u32
  core.core_arch.arm_shared.neon.generated.vsha1su0q_u32
  core.core_arch.arm_shared.neon.generated.vsha1su1q_u32 core.slice.Slice.as_chunks
  core.slice.raw.from_ref)
readonly RELATIVE_SOURCES=true

# The same crate as each other release target compiles it: x86_64, Android's i686 and 32-bit
# ARM, and wasm32, each the portable code alone. Their namespaces are `sha1.x86`, `sha1.i686`,
# `sha1.armv7` and `sha1.wasm32`; `Sha1` has no `#[cfg]` that these builds meet, so each uses the
# host's, and Sha1/Proofs/Targets.lean proves every function equal to the host's. Charon's
# toolchain has no rust-std for i686 or armv7, so cargo builds core and alloc from its rust-src.
readonly EXTRACTIONS=(X86 I686 Armv7 Wasm32)
readonly TARGET_EXTERNAL_FUNS=(core.slice.Slice.as_chunks core.slice.raw.from_ref)
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=sha1.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_HOST_TYPES=(Sha1)
readonly X86_EXTERNAL_FUNS=("${TARGET_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=sha1.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_HOST_TYPES=(Sha1)
readonly I686_EXTERNAL_FUNS=("${TARGET_EXTERNAL_FUNS[@]}")
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=sha1.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_HOST_TYPES=(Sha1)
readonly Armv7_EXTERNAL_FUNS=("${TARGET_EXTERNAL_FUNS[@]}")
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_NAMESPACE=sha1.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_HOST_TYPES=(Sha1)
readonly Wasm32_EXTERNAL_FUNS=("${TARGET_EXTERNAL_FUNS[@]}")

readonly VECTORS=Sha1Vectors
readonly VECTOR_RUNS=('vectors ../crates/sha1/tests/data')
lean_check "$@"
