#!/usr/bin/env bash
# ecc-25519's Lean development: the Charon and Aeneas extraction of the crate (the field, the
# scalars and Edwards25519), the fixed-base tables as data, and the proofs against the
# specification's Edwards25519 and its maps to Curve25519 (libs/ecc/lean, Ecc.Spec.Edwards and
# Ecc.Spec.Montgomery) and the axiom list, through the workspace's check (lean/harness/check.sh
# names the pinned stack). The x25519 and ed25519 crates' packages prove the algorithms over it.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Ecc25519
CRATE=$(dirname "$LEAN_PACKAGE")
# The extraction roots and opaque items, as libs/ecc/scripts/extract.sh extracts them, with the
# tables' data left to Ecc25519/BaseTable.lean.
readonly START_FROM=(crate::field crate::scalar crate::edwards crate::wipe)
readonly CHARON_ARGS=(--opaque crate::base_table::data --opaque ecc_field::dit)
# Ecc25519/TypesExternal.lean and Ecc25519/FunsExternal.lean define each: most are ecc-field's,
# as its own extraction defines them, and the rest are the tables' data, the DIT guard, the
# register barrier and the wipes.
readonly EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_field.dit.dit_state.Guard ecc_field.element.Fe
  ecc_field.modulus.Modulus)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  Array.Insts.Ct_wipeWipeWipe.wipe U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  base_table.data.BASE_POINTS base_table.data.ODD_POINTS core.num.I8.unsigned_abs
  core.num.U64.wrapping_neg ct_choice.barrier.hide ct_choice.choice.Choice.and
  ct_choice.choice.Choice.from_bit ct_choice.choice.Choice.from_eq ct_choice.choice.Choice.mask
  ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_field.dit.dit_state.Guard.set ecc_field.element.Fe.from_canonical
  ecc_field.element.Fe.from_montgomery_form ecc_field.element.Fe.to_canonical
  ecc_field.modulus.Modulus.new ecc_field.modulus.Modulus4.invert)
readonly RELATIVE_SOURCES=true
# The WebAssembly extraction: the crate as wasm32 compiles it, with the 32-bit field
# (`field::radix25`) under every operation above it, and the scalar arithmetic's wasm32 `mac` and
# reduction. Its namespace is `ecc_25519.wasm32`; Ecc25519/Wasm32/FunsExternal.lean defines its
# external items as the host's, with ecc-field's DIT guard, which wasm32 leaves empty, and
# `u32::wrapping_neg` added.
# The 32-bit ARM extraction (Android's armv7): the 32-bit field under every operation, as on wasm32,
# with the host's scalar arithmetic. Charon's toolchain has no rust-std for the target, so cargo
# builds core and alloc from its rust-src. Its namespace is `ecc_25519.armv7`, with wasm32's types
# and external items; Ecc25519/Armv7/FunsExternal.lean binds ecc-field to its 32-bit ARM extraction.
# The i686 extraction (Android's 32-bit x86): the same cfgs as armv7, a 32-bit target that isn't
# WebAssembly, so the same code under the namespace `ecc_25519.i686`, built the same way, over
# ecc-field's i686 extraction.
# The x86_64 extraction: the host's code, the 64-bit field and the host's scalar arithmetic, but for
# ecc-field's DIT guard, which a target without DIT compiles as `no_dit`. Its namespace is
# `ecc_25519.x86`, with wasm32's types, and Ecc25519/X86/FunsExternal.lean binds ecc-field to its
# x86_64 extraction.
readonly EXTRACTIONS=(Wasm32 Armv7 I686 X86)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
# The traits have no #[cfg], so wasm32 shares the host's declarations, which FunsExternal.lean's
# wrappers take.
readonly Wasm32_HOST_TYPES=(ct_choice.traits.CtEq ct_wipe.wipe.Wipe ct_wipe.wipe.Plain
  ecc_field.element.FieldParams scalar.Order)
readonly Wasm32_EXTERNAL_TYPES=(ct_choice.choice.Choice ecc_field.dit.no_dit.Guard
  ecc_field.element.Fe ecc_field.modulus.Modulus)
readonly Wasm32_EXTERNAL_FUNS=(Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  Array.Insts.Ct_wipeWipeWipe.wipe U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  base_table.data.BASE_POINTS base_table.data.ODD_POINTS core.num.I8.unsigned_abs
  core.num.U32.wrapping_neg core.num.U64.wrapping_neg ct_choice.barrier.hide
  ct_choice.choice.Choice.and ct_choice.choice.Choice.from_bit ct_choice.choice.Choice.from_eq
  ct_choice.choice.Choice.mask ct_choice.choice.Choice.or ct_choice.choice.Choice.to_bool
  ct_wipe.wipe.Wipe.Blanket.wipe ecc_field.dit.no_dit.Guard.set ecc_field.element.Fe.from_canonical
  ecc_field.element.Fe.from_montgomery_form ecc_field.element.Fe.to_canonical
  ecc_field.modulus.Modulus.new ecc_field.modulus.Modulus4.invert)
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")

# The tables the proofs check must be the ones the crate compiles: Ecc25519/BaseTable.lean is
# generated from src/base_table/data.rs. Ecc25519/OrderChain.lean holds the chains that the
# group-order proof checks step by step.
if [[ "${1:-}" == --regen ]]; then
  python3 "$CRATE/../../scripts/gen_edwards_table_lean.py"
  python3 "$CRATE/../../scripts/gen_ed25519_order_lean.py"
else
  python3 "$CRATE/../../scripts/gen_edwards_table_lean.py" --check
  python3 "$CRATE/../../scripts/gen_ed25519_order_lean.py" --check
fi

lean_check "$@"
