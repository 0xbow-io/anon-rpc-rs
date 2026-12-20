#!/usr/bin/env bash
# ct-base64's Lean development: the Charon and Aeneas extraction of every public function, the
# kernel (src/kernel.rs) and the variable-time decoder (src/vartime.rs), every proof and the axiom
# list, through the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=CtBase64
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(
  crate::kernel::at_least crate::kernel::symbol_of crate::kernel::in_range crate::kernel::value_of
  crate::kernel::encode_chunk crate::kernel::encode_whole crate::kernel::encode_last
  crate::kernel::decode_chunk crate::kernel::decode_whole crate::kernel::decode_last
  crate::Alphabet crate::text_len crate::encode_to_slice crate::encode crate::unpadded
  crate::decode crate::decode_padding_optional crate::Encoding
  crate::vartime::STANDARD crate::vartime::URL crate::vartime::decode_blocks
  crate::vartime::decode_rest crate::vartime_decode_in_place
)
# The register barrier is opaque: on aarch64 it passes its word through ct-choice's `hide`, which
# ct-choice's own development models as the identity, and elsewhere it is the identity.
readonly CHARON_ARGS=(--opaque crate::kernel::in_register)
readonly EXTERNAL_TYPES=(alloc.string.FromUtf8Error)
# The functions the extraction may leave external, defined by hand in CtBase64/FunsExternal.lean:
# the standard library's as Rust documents them, and the register barrier as the identity.
readonly EXTERNAL_FUNS=(
  alloc.string.String.Insts.CoreDefaultDefault.default alloc.string.String.from_utf8
  alloc.vec.Vec.truncate core.result.Result.unwrap_or_default core.str.Str.as_bytes
  kernel.in_register
)
readonly RELATIVE_SOURCES=true

lean_check "$@"
