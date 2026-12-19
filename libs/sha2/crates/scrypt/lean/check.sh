#!/usr/bin/env bash
# The scrypt crate's Lean development: the Charon and Aeneas extraction of `scrypt`, the proofs
# that it computes RFC 7914's scrypt (libs/sha2/lean) over sha2-hmac's SHA-256 and the PBKDF2
# crate's blocks, and the axiom list, through the workspace's check (lean/harness/check.sh names
# the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=Scrypt
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate)
# scrypt calls sha2-hmac and the PBKDF2 crate through their own extractions, so their proofs apply
# here. The wipes (src/wipe.rs) call ct-wipe, whose stores stay out of the extraction, and the
# aarch64 BlockMix passes words through ct-choice's barrier.
readonly CHARON_ARGS=(--opaque sha2_hmac --opaque pbkdf2 --opaque ct_choice --opaque crate::wipe)
readonly EXTERNAL_TYPES=(sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256)
# Scrypt/TypesExternal.lean and FunsExternal.lean take each sha2-hmac and PBKDF2 item from its
# crate's extraction and define the wipes and the barrier.
readonly EXTERNAL_FUNS=(ct_choice.barrier.hide pbkdf2.block pbkdf2.derive pbkdf2.length_accepted
  sha2_hmac.hmac.Hmac.Insts.CoreCloneClone.clone sha2_hmac.hmac.Hmac.new
  sha2_hmac.hmac.Hmac.update sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
  wipe.wipe_blocks wipe.wipe_bytes wipe.wipe_frames)
readonly RELATIVE_SOURCES=true

# sha2-hmac's extraction declares SHA-256, HMAC and their instances, so the HMAC laws and the PBKDF2
# proofs apply to the values scrypt holds.
extraction_extra() {
  share_types "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Types.lean" \
    keys_in_pairs first_block_pair
  share_instances "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Funs.lean"
}

lean_check "$@"
