#!/usr/bin/env bash
# The PBKDF2 crate's Lean development: the Charon and Aeneas extraction of `pbkdf2`, the proofs
# that it computes RFC 8018's PBKDF2 (libs/sha2/lean) over any hash that meets sha2-hmac's HMAC
# laws, and the axiom list, through the workspace's check (lean/harness/check.sh names the pinned
# stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=Pbkdf2
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate)
# PBKDF2 calls sha2-hmac's HMAC and hashes through their own extraction, so its proofs apply here.
# The wipe (src/wipe.rs) calls ct-wipe, whose stores stay out of the extraction.
readonly CHARON_ARGS=(--opaque sha2_hmac --opaque crate::wipe)
readonly EXTERNAL_TYPES=(sha2_hmac.hmac.Hmac)
# Pbkdf2/TypesExternal.lean and FunsExternal.lean take each sha2-hmac item from its extraction and
# define the wipe.
readonly EXTERNAL_FUNS=(sha2_hmac.hmac.Hmac.Insts.CoreCloneClone.clone sha2_hmac.hmac.Hmac.chain
  sha2_hmac.hmac.Hmac.finalize_unwiped sha2_hmac.hmac.Hmac.new_unwiped
  sha2_hmac.hmac.Hmac.update_unwiped wipe.wipe_bytes wipe.wipe_frames)
readonly RELATIVE_SOURCES=true

# sha2-hmac's extraction declares the hash trait and HMAC, so the HMAC laws apply
# to the values PBKDF2 holds.
extraction_extra() {
  share_types "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Types.lean" \
    keys_in_pairs first_block_pair
}

lean_check "$@"
