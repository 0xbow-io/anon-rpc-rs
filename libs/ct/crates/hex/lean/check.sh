#!/usr/bin/env bash
# ct-hex's Lean development: the Charon and Aeneas extraction of every public function and the
# kernel (src/kernel.rs), every proof and the axiom list, through the workspace's check
# (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=CtHex
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(
  crate::kernel::digit_value crate::kernel::ct_digit_value
  crate::kernel::digit_of crate::kernel::ct_digit_of
  crate::kernel::decode_pairs crate::kernel::ct_decode_pairs
  crate::kernel::encode_pairs crate::kernel::ct_encode_pairs
  crate::kernel::scan crate::kernel::mask_bytes
  crate::kernel::first_outside crate::kernel::load_word
  crate::check_pairs crate::check_digits crate::first_invalid
  crate::nibble crate::nibble_in crate::digit crate::is_hex
  crate::decode_to_slice crate::decode_padded_to_slice crate::decode_array crate::decode
  crate::encode_to_str crate::encode
  crate::ct_decode_to_slice crate::ct_encode_to_slice crate::ct_encode_to_str
)
# ct-choice is opaque here: its own development (libs/ct/lean), which this one imports, extracts
# and proves it.
readonly CHARON_ARGS=(--opaque ct_choice)
readonly EXTERNAL_TYPES=(alloc.string.FromUtf8Error ct_choice.choice.Choice)
# The functions the extraction may leave external: ct-choice's two, which CtHex/FunsExternal.lean
# takes from that crate's extraction, and the standard library's, defined there by hand as Rust
# documents them.
readonly EXTERNAL_FUNS=(
  alloc.string.String.Insts.CoreDefaultDefault.default alloc.string.String.from_utf8
  core.num.U32.wrapping_neg core.result.Result.unwrap_or_default
  core.str.converts.from_utf8_unchecked
  ct_choice.barrier.hide ct_choice.choice.Choice.from_zero
)
readonly RELATIVE_SOURCES=true

# The HTTP crate's package imports this extraction with others that declare an `Error`.
extraction_extra() {
  drop_discriminant "$1" Error
}

lean_check "$@"
