#!/usr/bin/env bash
# ecc-field's Lean development: the Charon and Aeneas extraction of the Montgomery field, every
# proof against the specification's prime field (libs/ecc/lean, Ecc.Spec.Fp) and the axiom list,
# through the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=EccField
CRATE=$(dirname "$LEAN_PACKAGE")
# The extraction roots: every module of the crate, as libs/ecc/scripts/extract.sh extracts them.
readonly START_FROM=(crate::be_bytes crate::element crate::le_bytes crate::limbs crate::modulus crate::mont
  crate::public crate::wide)
# ct-choice is opaque here: its own development (libs/ct/lean), which this one imports, extracts
# and proves it.
readonly CHARON_ARGS=(--opaque ct_choice)
readonly EXTERNAL_TYPES=(ct_choice.choice.Choice)
# The standard library's, which EccField/FunsExternal.lean defines as Rust documents it, and
# ct-choice's, from that crate's extraction.
readonly EXTERNAL_FUNS=(core.num.U64.wrapping_neg ct_choice.barrier.hide ct_choice.choice.Choice.from_bit
  ct_choice.choice.Choice.from_mask ct_choice.choice.Choice.mask)
readonly RELATIVE_SOURCES=true

# The WebAssembly extraction: the crate as wasm32 compiles it, with `limbs::mac` and
# `safegcd::product` as products of 32-bit halves and the loops of `mont` at every limb count. Its
# namespace is `ecc_field.wasm32`. The types have no #[cfg], so it shares the host's.
# The 32-bit ARM extraction (Android's armv7): the host's `limbs::mac` and `safegcd::product`,
# with `mont`'s products as loops at every limb count and its squares and subtractions straight-line
# at six limbs only. Charon's toolchain has no rust-std for the target, so cargo builds core and
# alloc from its rust-src. Its namespace is `ecc_field.armv7`, and it shares the host's types.
# The i686 extraction (Android's 32-bit x86): the same cfgs as armv7, a 32-bit target that isn't
# WebAssembly, so the same code under the namespace `ecc_field.i686`, built the same way.
# The x86_64 extraction: a 64-bit target that isn't WebAssembly, so the host's code under the
# namespace `ecc_field.x86`.
readonly EXTRACTIONS=(Wasm32 Armv7 I686 X86)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Wasm32_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Wasm32_HOST_TYPES=(core.marker.PhantomData element.Fe element.FieldParams
  modulus.Modulus safegcd.SignedModulus safegcd.Transition)
readonly Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

# The four- and six-limb proofs follow mont4.rs and mont6.rs binding by binding, so they are
# generated from the extraction and compared with it like Types.lean and Funs.lean.
extraction_extra() {
  python3 "$CRATE/../../scripts/gen_mont6_proofs.py" "$1/extract/Funs.lean" "$1/extract"
  local name
  for name in Mont4Mul Mont4Square Mont4Sub Mont6Mul Mont6Square Mont6Sub; do
    GENERATED+=("$LIB/Proofs/$name.lean:$name.lean")
  done
}

readonly X86_TARGET=x86_64-apple-darwin
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")
lean_check "$@"
