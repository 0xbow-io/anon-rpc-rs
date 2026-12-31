#!/usr/bin/env bash
# x25519's Lean development: the Charon and Aeneas extraction of the crate (the ladder, the batch
# and, on wasm32 with simd128, the four-lane ladders), the proofs against the specification's
# X25519 (libs/ecc/lean, Ecc.Spec.X25519 and Ecc.Spec.Montgomery) over ecc-25519's proved field and
# Edwards25519, and the axiom list, through the workspace's check (lean/harness/check.sh names the
# pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=X25519
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate)
# ecc-25519 is proved in its own package, so its items stay external and resolve to its
# extraction's definitions under the same names. `FIELD_BYTES` is declared again here, as a value
# the code reads directly.
readonly CHARON_ARGS=(--opaque ecc_25519 --include ecc_25519::field::FIELD_BYTES
  --opaque ecc_field::dit)
readonly EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_25519.edwards.EdwardsPoint
  ecc_25519.field.FieldElement ecc_25519.field.Sum ecc_25519.scalar.Order
  ecc_field.dit.dit_state.Guard ecc_field.element.Fe ecc_field.modulus.Modulus)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe core.hint.black_box ct_choice.barrier.hide
  ct_choice.choice.Choice.complement ct_choice.choice.Choice.from_eq
  ct_wipe.wipe.Wipe.Blanket.wipe ecc_25519.edwards.EdwardsPoint.mul_base
  ecc_25519.edwards.EdwardsPoint.to_montgomery
  ecc_25519.field.FieldElement.Insts.CoreCloneClone.clone
  ecc_25519.field.FieldElement.Insts.CoreDefaultDefault.default
  ecc_25519.field.FieldElement.add_for_mul ecc_25519.field.FieldElement.invert
  ecc_25519.field.FieldElement.is_zero ecc_25519.field.FieldElement.sub_for_mul
  ecc_25519.field.Sum.mul_a24 ecc_25519.field.Sum.mul_sum ecc_25519.field.Sum.square
  ecc_25519.field.radix51.FieldElement.ONE ecc_25519.field.radix51.FieldElement.ZERO
  ecc_25519.field.radix51.FieldElement.from_bytes ecc_25519.field.radix51.FieldElement.mul
  ecc_25519.field.radix51.FieldElement.select ecc_25519.field.radix51.FieldElement.swap
  ecc_25519.field.radix51.FieldElement.to_bytes
  ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
  ecc_25519.scalar.from_bytes_reduced ecc_25519.scalar.from_canonical_bytes
  ecc_25519.scalar.to_bytes ecc_25519.wipe.EdwardsPoint.wipe ecc_25519.wipe.FieldElement.wipe
  ecc_field.dit.dit_state.Guard.set ecc_field.element.Fe.mul ecc_field.wipe.Fe.wipe)
readonly RELATIVE_SOURCES=true

# The WebAssembly extraction: the same code over ecc-25519's 32-bit field. X25519/Wasm32's
# externals bind each ecc-25519 item to that crate's WebAssembly extraction.
# The 32-bit ARM extraction (Android's armv7): the same code as wasm32 compiles, over ecc-25519's
# 32-bit ARM extraction, which X25519/Armv7's externals bind. Charon's toolchain has no rust-std
# for the target, so cargo builds core and alloc from its rust-src.
# The i686 extraction (Android's 32-bit x86): the same code as armv7 compiles, over ecc-25519's
# i686 extraction, built the same way.
# The x86_64 extraction: the host's code, over ecc-25519's x86_64 extraction, with ecc-field's DIT
# guard as a target without DIT compiles it.
readonly EXTRACTIONS=(Wasm32 Simd128 Armv7 I686 X86)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_NAMESPACE=x25519.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
# The traits and the batch's error type have no #[cfg], so wasm32 shares the host's declarations,
# which X25519/Wasm32/FunsExternal.lean's wrappers take.
readonly Wasm32_HOST_TYPES=(ct_wipe.wipe.Wipe ct_wipe.wipe.Plain batch.LengthMismatch
  ecc_field.element.FieldParams)
readonly Wasm32_EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_25519.edwards.EdwardsPoint
  ecc_25519.field.FieldElement ecc_25519.field.Sum ecc_25519.scalar.Order
  ecc_field.dit.no_dit.Guard ecc_field.element.Fe ecc_field.modulus.Modulus)
readonly Wasm32_EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe core.hint.black_box ct_choice.barrier.hide
  ct_choice.choice.Choice.complement ct_choice.choice.Choice.from_eq
  ct_wipe.wipe.Wipe.Blanket.wipe ecc_25519.edwards.EdwardsPoint.mul_base
  ecc_25519.edwards.EdwardsPoint.to_montgomery
  ecc_25519.field.FieldElement.Insts.CoreCloneClone.clone
  ecc_25519.field.FieldElement.Insts.CoreDefaultDefault.default
  ecc_25519.field.FieldElement.add_for_mul ecc_25519.field.FieldElement.invert
  ecc_25519.field.FieldElement.is_zero ecc_25519.field.FieldElement.sub_for_mul
  ecc_25519.field.Sum.mul_a24 ecc_25519.field.Sum.mul_sum ecc_25519.field.Sum.square
  ecc_25519.field.radix25.FieldElement.ONE ecc_25519.field.radix25.FieldElement.ZERO
  ecc_25519.field.radix25.FieldElement.from_bytes ecc_25519.field.radix25.FieldElement.mul
  ecc_25519.field.radix25.FieldElement.select ecc_25519.field.radix25.FieldElement.swap
  ecc_25519.field.radix25.FieldElement.to_bytes
  ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
  ecc_25519.scalar.from_bytes_reduced ecc_25519.scalar.from_canonical_bytes
  ecc_25519.scalar.to_bytes ecc_25519.wipe.EdwardsPoint.wipe ecc_25519.wipe.FieldElement.wipe
  ecc_field.dit.no_dit.Guard.set ecc_field.element.Fe.mul ecc_field.wipe.Fe.wipe)
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=x25519.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=x25519.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=x25519.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]/dit_state/no_dit}")
readonly X86_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")

# The simd128 extraction: the batch and the four-lane ladders it runs, the crate's only code under
# a `#[cfg]` on `simd128`. Everything else they call is the WebAssembly extraction's, so it stays
# opaque and its name resolves to `x25519.wasm32`'s, around this extraction's namespace.
# ecc-25519's `FieldElement` is declared again because the lanes read its limbs.
readonly Simd128_TARGET=wasm32-unknown-unknown
readonly Simd128_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Simd128_NAMESPACE=x25519.wasm32.simd128
readonly Simd128_START_FROM=(crate::lanes crate::batch)
readonly Simd128_CHARON_ARGS=(--opaque ecc_25519 --include ecc_25519::field::FieldElement
  --opaque ecc_field --opaque ct_wipe --opaque crate::ladder --opaque crate::clamp
  --opaque crate::swap_at --opaque crate::swap_words --opaque crate::batch::invert_batch)
readonly Simd128_HOST_TYPES=(ct_wipe.wipe.Wipe ct_wipe.wipe.Plain batch.LengthMismatch)
readonly Simd128_EXTERNAL_TYPES=(core.core_arch.wasm32.simd128.v128 ecc_field.dit.no_dit.Guard)
readonly Simd128_EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe batch.invert_batch clamp
  core.core_arch.wasm32.simd128.i32x4_add core.core_arch.wasm32.simd128.i32x4_mul
  core.core_arch.wasm32.simd128.i32x4_shuffle core.core_arch.wasm32.simd128.i32x4_sub
  core.core_arch.wasm32.simd128.i64x2_add core.core_arch.wasm32.simd128.i64x2_extmul_high_u32x4
  core.core_arch.wasm32.simd128.i64x2_extmul_low_u32x4 core.core_arch.wasm32.simd128.i64x2_shl
  core.core_arch.wasm32.simd128.u32x4 core.core_arch.wasm32.simd128.u32x4_extract_lane
  core.core_arch.wasm32.simd128.u32x4_splat core.core_arch.wasm32.simd128.u64x2_shr
  core.core_arch.wasm32.simd128.v128.Insts.CoreCloneClone.clone
  core.core_arch.wasm32.simd128.v128_and core.core_arch.wasm32.simd128.v128_xor
  ct_wipe.barrier.barrier ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_25519.field.FieldElement.Insts.CoreCloneClone.clone
  ecc_25519.field.FieldElement.Insts.CoreDefaultDefault.default
  ecc_25519.field.radix25.FieldElement.ZERO ecc_25519.field.radix25.FieldElement.from_bytes
  ecc_25519.field.radix25.FieldElement.mul ecc_25519.field.radix25.FieldElement.to_bytes
  ecc_field.dit.no_dit.Guard.set ladder swap_at swap_words)

lean_check "$@"
