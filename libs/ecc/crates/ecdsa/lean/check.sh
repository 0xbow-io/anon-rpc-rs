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
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
  wipe.wipe_frames)
readonly RELATIVE_SOURCES=true
# Four more extractions: wasm32 with `simd128`, as the browser worker builds it, 32-bit ARM, i686
# and x86_64. The crate has no `#[cfg]`, so they share every type with the host; their externals bind
# sha2-hmac's functions to that crate's build for the target. EccEcdsa/Proofs/<Target>.lean carries
# the host's proofs to each with `EccField.Transport`, over sha2-hmac's proofs for the target.
readonly EXTRACTIONS=(Wasm32 Armv7 I686 X86)
readonly TARGET_TYPES=(ct_wipe.wipe.Wipe ct_wipe.wipe.Plain sha2_hmac.hash.sealed.Sealed
  sha2_hmac.hash.HashFunction der.DerError rfc6979.Nonces)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_NAMESPACE=ecc_ecdsa.wasm32
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=ecc_ecdsa.armv7
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=ecc_ecdsa.i686
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Wasm32_HOST_TYPES=("${TARGET_TYPES[@]}")
readonly Wasm32_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${TARGET_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${TARGET_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=ecc_ecdsa.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${TARGET_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

lean_check "$@"
