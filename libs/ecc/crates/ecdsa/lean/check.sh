#!/usr/bin/env bash
# ecc-ecdsa's Lean development: the Charon and Aeneas extraction of the crate, the proofs against
# the specification's DER encoding and RFC 6979 nonces (libs/ecc/lean, Ecc.Spec.Der and
# Ecc.Spec.Rfc6979) and the axiom list, through the workspace's check (lean/harness/check.sh
# names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=EccEcdsa
CRATE=$(dirname "$LEAN_PACKAGE")
# The extraction roots and opaque items, as libs/ecc/scripts/extract.sh extracts them.
readonly START_FROM=(crate::rfc6979 crate::der)
readonly CHARON_ARGS=(--opaque sha2_hmac --opaque crate::wipe)
# EccEcdsa/TypesExternal.lean and EccEcdsa/FunsExternal.lean define each: sha2-hmac's, as its own
# extraction defines them, ct-wipe's wipes and the stack wipe (src/wipe.rs).
readonly EXTERNAL_TYPES=(sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe ct_wipe.wipe.Wipe.Blanket.wipe
  sha2_hmac.hmac.Hmac.finalize_unwiped
  sha2_hmac.hmac.Hmac.new_unwiped sha2_hmac.hmac.Hmac.update_unwiped
  sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone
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
  wipe.wipe_frames)
readonly RELATIVE_SOURCES=true

lean_check "$@"
