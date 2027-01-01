#!/usr/bin/env bash
# aes-gcm-siv's Lean development: the Charon and Aeneas extraction of AEAD_AES_256_GCM_SIV, the
# proofs that seal and open compute RFC 8452's AEAD as libs/aead/lean specifies it, and the axiom
# list, through the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=AesGcmSiv
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate)
# The block cipher and POLYVAL are aes-gcm's and come from its extraction, aead-ciphers' error, tag
# compare and vector buffers from its own, and ct-wipe's wipes stay external.
readonly CHARON_ARGS=(--opaque aes_gcm --opaque aead_ciphers --include aead_ciphers::error
  --opaque ct_wipe)
# AesGcmSiv/TypesExternal.lean takes both from aes-gcm's extraction.
readonly EXTERNAL_TYPES=(aes_gcm.block.Aes256Enc aes_gcm.polyval.Uhf)
# AesGcmSiv/FunsExternal.lean takes each from its library's extraction, or defines it as the Rust
# documents it.
readonly EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  Slice.Insts.Ct_wipeWipeWipe.wipe
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  aes_gcm.block.AES256_KEY_LEN
  aes_gcm.block.Aes256Enc.encrypt
  aes_gcm.block.Aes256Enc.is_accelerated
  aes_gcm.block.Aes256Enc.new
  aes_gcm.block.Aes256Enc.siv_ctr
  aes_gcm.block.BLOCK_LEN
  aes_gcm.polyval.Uhf.hash_segments
  aes_gcm.polyval.Uhf.new
  ct_wipe.wipe.Wipe.Blanket.wipe)
readonly RELATIVE_SOURCES=true

# This crate has no `#[cfg]` of its own, but the aes-gcm it calls has one backend set per target, so
# each of aes-gcm's further extractions has its own: X86, Wasm32 (with simd128, as the SDK's web
# build compiles it), Armv7 and I686 for the Android 32-bit builds, and Android for aarch64. Each
# extracts this crate again, for its target, and its TypesExternal.lean and FunsExternal.lean name
# that extraction of aes-gcm's `Aes256Enc` and `Uhf`. Android has no POLYVAL of its own: its `Uhf`
# is the host's.
readonly EXTRACTIONS=(X86 Wasm32 Armv7 I686 Android)
readonly X86_TARGET=x86_64-apple-darwin
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly Android_TARGET=aarch64-linux-android
readonly Android_BUILD_STD=core,alloc,std
for target in "${EXTRACTIONS[@]}"; do
  eval "readonly ${target}_NAMESPACE=aes_gcm_siv.$(tr '[:upper:]' '[:lower:]' <<<"$target")"
  eval "readonly ${target}_START_FROM=(\"\${START_FROM[@]}\")"
  eval "readonly ${target}_CHARON_ARGS=(\"\${CHARON_ARGS[@]}\")"
  eval "readonly ${target}_EXTERNAL_TYPES=(\"\${EXTERNAL_TYPES[@]}\")"
  eval "readonly ${target}_EXTERNAL_FUNS=(\"\${EXTERNAL_FUNS[@]}\")"
done

# aead-ciphers' error is declared once, by its own extraction, which the proofs share.
extraction_extra() {
  local dir
  for dir in "$1" "$1/X86" "$1/Wasm32" "$1/Armv7" "$1/I686" "$1/Android"; do
    perl -pi -e 's/^\@\[discriminant isize, (rust_type "aead_ciphers::error::Error")\]$/\@[$1]/' \
      "$dir/extract/Types.lean"
    share_types "$dir" aead_ciphers "$REPO/libs/aead/crates/aead-ciphers/lean/AeadCiphers/Types.lean"
  done
}

lean_check "$@"
