#!/usr/bin/env bash
# ecc-p256's Lean development: the Charon and Aeneas extraction of the crate, kernel-checked facts
# about P-256's domain parameters and the fixed-base comb table, and the proofs against the
# specification's curve (libs/ecc/lean, Ecc.Spec.P256) and the axiom list, through the
# workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=EccP256
CRATE=$(dirname "$LEAN_PACKAGE")
# The extraction roots and opaque items, as libs/ecc/scripts/extract.sh extracts them.
readonly START_FROM=(crate::point crate::mul crate::sec1 crate::keys crate::ecdsa crate::hybrid
  crate::field crate::vartime)
readonly CHARON_ARGS=(--opaque crate::base_table::data --opaque ecc_ecdsa --opaque ecc_field::dit)
# EccP256/TypesExternal.lean and EccP256/FunsExternal.lean define each: most are ecc-field's, as
# its own extraction defines them, the DER decoder and the RFC 6979 generator are ecc-ecdsa's, and
# the rest are the comb table's data and the DIT guard.
readonly EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_ecdsa.der.DerError ecc_ecdsa.rfc6979.Nonces
  ecc_field.dit.dit_state.Guard ecc_field.element.Fe ecc_field.modulus.Modulus)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe base_table.data.BASE_POINTS
  ct_choice.choice.Choice.FALSE ct_choice.choice.Choice.and ct_choice.choice.Choice.complement
  ct_choice.choice.Choice.from_bit ct_choice.choice.Choice.from_eq ct_choice.choice.Choice.mask
  ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_ecdsa.der.decode_signature ecc_ecdsa.rfc6979.MAX_CANDIDATES ecc_ecdsa.rfc6979.Nonces.candidate
  ecc_ecdsa.rfc6979.Nonces.new ecc_ecdsa.rfc6979.Nonces.reject
  ecc_field.be_bytes.limbs_from_be_bytes ecc_field.dit.dit_state.Guard.set
  ecc_field.element.Fe.Insts.CoreCloneClone.clone ecc_field.element.Fe.Insts.CoreFmtDebug.fmt
  ecc_field.element.Fe.ONE ecc_field.element.Fe.ZERO ecc_field.element.Fe.add
  ecc_field.element.Fe.ct_eq ecc_field.element.Fe.double ecc_field.element.Fe.eq_vartime
  ecc_field.element.Fe.from_be_bytes ecc_field.element.Fe.from_canonical
  ecc_field.element.Fe.from_canonical_const ecc_field.element.Fe.invert ecc_field.element.Fe.is_odd
  ecc_field.element.Fe.is_zero ecc_field.element.Fe.mul ecc_field.element.Fe.neg
  ecc_field.element.Fe.pow_vartime ecc_field.element.Fe.select ecc_field.element.Fe.square
  ecc_field.element.Fe.sub ecc_field.element.Fe.to_canonical ecc_field.element.Fe.write_be_bytes
  ecc_field.modulus.Modulus.new ecc_field.wipe.Fe.wipe)
# The WebAssembly extraction: the crate as wasm32 compiles it, over ecc-field's WebAssembly
# extraction. Its namespace is `ecc_p256.wasm32`. The types have no #[cfg], so it shares the host's.
readonly EXTRACTIONS=(Wasm32 Armv7 I686 X86)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Wasm32_HOST_TYPES=(ct_wipe.wipe.Wipe ct_wipe.wipe.Plain
  ecc_field.element.FieldParams field.BaseField field.ScalarField
  ecdsa.Signature Error ecdsa.Signature.from_bytes.closure_1 ecdsa.Signature.from_bytes.closure
  ecdsa.Signature.from_der.closure point.ProjectivePoint mul.SignedDigit sec1.AffinePoint
  keys.PublicKey keys.SecretKey sec1.Point sec1.Point.from_sec1.closure_2
  sec1.Point.from_sec1.closure_1 sec1.Point.from_sec1.closure
  hybrid.element_to_shared_secret.closure keys.SharedSecret vartime.point.Affine
  vartime.point.Jacobian)
readonly Wasm32_EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_ecdsa.der.DerError
  ecc_ecdsa.rfc6979.Nonces ecc_field.dit.no_dit.Guard ecc_field.element.Fe ecc_field.modulus.Modulus)
readonly Wasm32_EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe base_table.data.BASE_POINTS
  ct_choice.choice.Choice.FALSE ct_choice.choice.Choice.and ct_choice.choice.Choice.complement
  ct_choice.choice.Choice.from_bit ct_choice.choice.Choice.from_eq ct_choice.choice.Choice.mask
  ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_ecdsa.der.decode_signature ecc_ecdsa.rfc6979.MAX_CANDIDATES ecc_ecdsa.rfc6979.Nonces.candidate
  ecc_ecdsa.rfc6979.Nonces.new ecc_ecdsa.rfc6979.Nonces.reject
  ecc_field.be_bytes.limbs_from_be_bytes ecc_field.dit.no_dit.Guard.set
  ecc_field.element.Fe.Insts.CoreCloneClone.clone ecc_field.element.Fe.Insts.CoreFmtDebug.fmt
  ecc_field.element.Fe.ONE ecc_field.element.Fe.ZERO ecc_field.element.Fe.add
  ecc_field.element.Fe.ct_eq ecc_field.element.Fe.double ecc_field.element.Fe.eq_vartime
  ecc_field.element.Fe.from_be_bytes ecc_field.element.Fe.from_canonical
  ecc_field.element.Fe.from_canonical_const ecc_field.element.Fe.invert ecc_field.element.Fe.is_odd
  ecc_field.element.Fe.is_zero ecc_field.element.Fe.mul ecc_field.element.Fe.neg
  ecc_field.element.Fe.pow_vartime ecc_field.element.Fe.select ecc_field.element.Fe.square
  ecc_field.element.Fe.sub ecc_field.element.Fe.to_canonical ecc_field.element.Fe.write_be_bytes
  ecc_field.modulus.Modulus.new ecc_field.wipe.Fe.wipe)
# The 32-bit ARM and i686 extractions: the crate as those targets compile it, the host's code but
# for ecc-field's and ecc-ecdsa's, over those crates' extractions for the same target. They share
# the WebAssembly extraction's settings. Charon's toolchain has no rust-std for them, so cargo builds
# core and alloc from its rust-src.
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_START_FROM=("${Wasm32_START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_START_FROM=("${Wasm32_START_FROM[@]}")
readonly I686_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
# The x86_64 extraction: the host's code but for ecc-field's DIT guard, which x86_64 compiles as
# `no_dit`, over ecc-field's and ecc-ecdsa's x86_64 extractions.
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_START_FROM=("${Wasm32_START_FROM[@]}")
readonly X86_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly RELATIVE_SOURCES=true

# The table the proofs check must be the one the crate compiles: EccP256/BaseTable.lean is
# generated from src/base_table/data.rs.
if [[ "${1:-}" == --regen ]]; then
  python3 "$CRATE/../../scripts/gen_base_table_lean.py" ecc-p256
else
  python3 "$CRATE/../../scripts/gen_base_table_lean.py" --check ecc-p256
fi

lean_check "$@"
