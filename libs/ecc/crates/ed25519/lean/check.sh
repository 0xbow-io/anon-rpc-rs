#!/usr/bin/env bash
# ed25519's Lean development: the Charon and Aeneas extraction of the crate (key generation,
# signing and the three verifications), the proofs against the specification's Ed25519
# (libs/ecc/lean, Ecc.Spec.Ed25519) over ecc-25519's proved Edwards25519 and scalars and
# sha2-hmac's proved SHA-512, and the axiom list, through the workspace's check
# (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Ed25519
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate)
# ecc-25519 and sha2-hmac are proved in their own packages, so their items stay external and
# resolve to their extractions' definitions under the same names. ecc-25519's two lengths are
# declared again here, as values the code reads directly.
readonly CHARON_ARGS=(--opaque ecc_25519 --include ecc_25519::field::FIELD_BYTES
  --include ecc_25519::scalar::SCALAR_BYTES --opaque sha2_hmac --opaque ecc_field::dit)
readonly EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_25519.edwards.EdwardsPoint
  ecc_25519.scalar.Order ecc_field.dit.dit_state.Guard ecc_field.element.Fe
  ecc_field.modulus.Modulus sha2_hmac.sha512.Sha512)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  Array.Insts.Ct_wipeWipeWipe.wipe U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  ct_choice.choice.Choice.and ct_choice.choice.Choice.complement ct_choice.choice.Choice.from_eq
  ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_25519.edwards.EdwardsPoint.Insts.CoreCloneClone.clone ecc_25519.edwards.EdwardsPoint.add
  ecc_25519.edwards.EdwardsPoint.compress ecc_25519.edwards.EdwardsPoint.ct_eq
  ecc_25519.edwards.EdwardsPoint.decompress ecc_25519.edwards.EdwardsPoint.is_small_order
  ecc_25519.edwards.EdwardsPoint.mul ecc_25519.edwards.EdwardsPoint.mul_base
  ecc_25519.edwards.EdwardsPoint.mul_base_double_vartime ecc_25519.edwards.EdwardsPoint.neg
  ecc_25519.edwards.EdwardsPoint.sub
  ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
  ecc_25519.scalar.from_bytes_reduced ecc_25519.scalar.from_canonical_bytes
  ecc_25519.scalar.from_wide_bytes ecc_25519.scalar.reduce_wide_bytes ecc_25519.scalar.to_bytes
  ecc_25519.wipe.EdwardsPoint.wipe ecc_field.dit.dit_state.Guard.set
  ecc_field.element.Fe.Insts.CoreCloneClone.clone ecc_field.element.Fe.ZERO
  ecc_field.element.Fe.add ecc_field.element.Fe.ct_eq ecc_field.element.Fe.mul
  ecc_field.wipe.Fe.wipe sha2_hmac.sha512.Sha512.finalize sha2_hmac.sha512.Sha512.new
  sha2_hmac.sha512.Sha512.update)
readonly RELATIVE_SOURCES=true

# The WebAssembly extractions: the same code over ecc-25519's 32-bit field, with sha2-hmac's
# SHA-512 as wasm32 compiles it without and with `simd128`. Ed25519/Wasm32's and
# Ed25519/Simd128's externals bind each item to those crates' extractions for the target.
# The 32-bit ARM extraction (Android's armv7): the same code over ecc-25519's 32-bit ARM extraction
# and sha2-hmac's, with wasm32's declarations shared with the host. Charon's toolchain has no
# rust-std for the target, so cargo builds core and alloc from its rust-src.
# The x86_64 extraction: the host's code over ecc-25519's and ecc-field's x86_64 extractions, with
# ecc-field's DIT guard as a target without DIT compiles it, and sha2-hmac's x86_64 SHA-512.
# Ed25519/X86/Proofs/Carried.lean replays the host's proofs on it with `carry_over_x86`
# (Ed25519/X86/Transport.lean).
# The i686 extraction (Android's 32-bit x86): the same code as armv7 compiles, over ecc-25519's
# i686 extraction and sha2-hmac's i686 build, built the same way.
readonly EXTRACTIONS=(Wasm32 Simd128 Armv7 I686 X86)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_NAMESPACE=ed25519.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
# The error enum and the traits have no #[cfg], so wasm32 shares the host's declarations: the enum
# because its instance's name clashes otherwise, the traits because
# Ed25519/Wasm32/FunsExternal.lean's wrappers take them. The signing key holds a point, so wasm32
# declares its own.
readonly Wasm32_HOST_TYPES=(Error ct_choice.traits.CtEq ct_wipe.wipe.Wipe ct_wipe.wipe.Plain
  ecc_field.element.FieldParams)
readonly Wasm32_EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_25519.edwards.EdwardsPoint
  ecc_25519.scalar.Order ecc_field.dit.no_dit.Guard ecc_field.element.Fe ecc_field.modulus.Modulus
  sha2_hmac.sha512.Sha512)
readonly Wasm32_EXTERNAL_FUNS=(Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  Array.Insts.Ct_wipeWipeWipe.wipe U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  ct_choice.choice.Choice.and ct_choice.choice.Choice.complement ct_choice.choice.Choice.from_eq
  ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_25519.edwards.EdwardsPoint.Insts.CoreCloneClone.clone ecc_25519.edwards.EdwardsPoint.add
  ecc_25519.edwards.EdwardsPoint.compress ecc_25519.edwards.EdwardsPoint.ct_eq
  ecc_25519.edwards.EdwardsPoint.decompress ecc_25519.edwards.EdwardsPoint.is_small_order
  ecc_25519.edwards.EdwardsPoint.mul ecc_25519.edwards.EdwardsPoint.mul_base
  ecc_25519.edwards.EdwardsPoint.mul_base_double_vartime ecc_25519.edwards.EdwardsPoint.neg
  ecc_25519.edwards.EdwardsPoint.sub
  ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
  ecc_25519.scalar.from_bytes_reduced ecc_25519.scalar.from_canonical_bytes
  ecc_25519.scalar.from_wide_bytes ecc_25519.scalar.reduce_wide_bytes ecc_25519.scalar.to_bytes
  ecc_25519.wipe.EdwardsPoint.wipe ecc_field.dit.no_dit.Guard.set
  ecc_field.element.Fe.Insts.CoreCloneClone.clone ecc_field.element.Fe.ZERO
  ecc_field.element.Fe.add ecc_field.element.Fe.ct_eq ecc_field.element.Fe.mul
  ecc_field.wipe.Fe.wipe sha2_hmac.sha512.Sha512.finalize sha2_hmac.sha512.Sha512.new
  sha2_hmac.sha512.Sha512.update)
readonly Simd128_TARGET=wasm32-unknown-unknown
readonly Simd128_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Simd128_NAMESPACE=ed25519.wasm32.simd128
readonly Simd128_START_FROM=("${START_FROM[@]}")
readonly Simd128_CHARON_ARGS=(--opaque ecc_25519 --include ecc_25519::field::FIELD_BYTES
  --include ecc_25519::scalar::SCALAR_BYTES --opaque sha2_hmac --opaque ecc_field --opaque ct_wipe)
readonly Simd128_HOST_TYPES=(Error SigningKey ct_choice.traits.CtEq ct_wipe.wipe.Wipe
  ct_wipe.wipe.Plain ecc_field.element.FieldParams)
readonly Simd128_EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_25519.edwards.EdwardsPoint
  ecc_25519.scalar.Order ecc_field.dit.no_dit.Guard ecc_field.element.Fe ecc_field.modulus.Modulus
  sha2_hmac.sha512.Sha512)
readonly Simd128_EXTERNAL_FUNS=(Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  Array.Insts.Ct_wipeWipeWipe.wipe U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  ct_choice.choice.Choice.and ct_choice.choice.Choice.complement ct_choice.choice.Choice.from_eq
  ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_25519.edwards.EdwardsPoint.Insts.CoreCloneClone.clone ecc_25519.edwards.EdwardsPoint.add
  ecc_25519.edwards.EdwardsPoint.compress ecc_25519.edwards.EdwardsPoint.ct_eq
  ecc_25519.edwards.EdwardsPoint.decompress ecc_25519.edwards.EdwardsPoint.is_small_order
  ecc_25519.edwards.EdwardsPoint.mul ecc_25519.edwards.EdwardsPoint.mul_base
  ecc_25519.edwards.EdwardsPoint.mul_base_double_vartime ecc_25519.edwards.EdwardsPoint.neg
  ecc_25519.edwards.EdwardsPoint.sub
  ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
  ecc_25519.scalar.from_bytes_reduced ecc_25519.scalar.from_canonical_bytes
  ecc_25519.scalar.from_wide_bytes ecc_25519.scalar.reduce_wide_bytes ecc_25519.scalar.to_bytes
  ecc_25519.wipe.EdwardsPoint.wipe ecc_field.dit.no_dit.Guard.set
  ecc_field.element.Fe.Insts.CoreCloneClone.clone ecc_field.element.Fe.ZERO
  ecc_field.element.Fe.add ecc_field.element.Fe.ct_eq ecc_field.element.Fe.mul
  ecc_field.wipe.Fe.wipe sha2_hmac.sha512.Sha512.finalize sha2_hmac.sha512.Sha512.new
  sha2_hmac.sha512.Sha512.update)
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=ed25519.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=ed25519.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=ed25519.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")

lean_check "$@"
