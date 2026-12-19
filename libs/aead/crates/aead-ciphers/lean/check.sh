#!/usr/bin/env bash
# aead-ciphers' Lean development: the Charon and Aeneas extraction of the core that aes-gcm and
# chacha20-poly1305 share (the error, the tag compare, the wipes and the vector forms' buffers),
# the shared models of the Arm loads and stores both AEADs' aarch64 backends run, their proofs,
# and the axiom list, through the workspace's check (lean/harness/check.sh names the pinned
# stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=AeadCiphers
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::ct crate::vector)
# ct-choice's traits and Choice are extracted with the crate, its barrier stays external, and
# ct-wipe's wipes stay external.
readonly CHARON_ARGS=(--include 'ct_choice::traits' --include 'ct_choice::choice'
  --opaque 'ct_choice::barrier')
readonly EXTERNAL_TYPES=()
# AeadCiphers/FunsExternal.lean defines each, as the Rust documents it.
readonly EXTERNAL_FUNS=(
  Slice.Insts.Ct_wipeWipeWipe.wipe
  core.num.U64.wrapping_neg
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch
  ct_choice.barrier.hide
  ct_choice.barrier.hide_in_register
  ct_wipe.wipe.Wipe.Blanket.wipe)
readonly RELATIVE_SOURCES=true

# tls-client-floor's package imports this extraction with others that declare an `Error`.
extraction_extra() {
  drop_discriminant "$1" error.Error
}

lean_check "$@"
