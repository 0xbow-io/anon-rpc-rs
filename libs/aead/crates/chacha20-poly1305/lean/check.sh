#!/usr/bin/env bash
# chacha20-poly1305's Lean development: the Charon and Aeneas extraction of ChaCha20 (portable and
# NEON), Poly1305 and both ChaCha20-Poly1305 AEADs, the x86_64, wasm32, armv7 and i686 extractions
# below, every proof against the specification in libs/aead/lean, and the axiom list, through the
# workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=Chacha20Poly1305
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::chacha20 crate::poly1305 crate::chacha20poly1305)
# The aarch64 keystream (src/chacha20/neon.rs) is extracted with its intrinsics external:
# Chacha20Poly1305/FunsExternal.lean defines each as the instruction Arm's pseudocode gives
# (lean/arm-a64). Its loads and stores go through a pointer, so they stay opaque and
# FunsExternal.lean models each as LD1 or ST1 of the octets it asserts in bounds. The extraction
# cfg compiles in the NEON keystream on every host, and the lints it trips stay quiet. aead-ciphers'
# error, tag compare and vector buffers come from its own extraction.
readonly CHARON_ARGS=(--opaque aead_ciphers --include aead_ciphers::error
  --opaque 'crate::chacha20::neon::load_words' --opaque 'crate::chacha20::neon::load_octets'
  --opaque 'crate::chacha20::neon::store_octets'
  --rustc-arg=--cfg=chacha20_poly1305_extraction --rustc-arg=-Adead-code
  --rustc-arg=-Aunused-imports)
readonly EXTERNAL_TYPES=(
  core.core_arch.arm_shared.neon.uint16x8_t
  core.core_arch.arm_shared.neon.uint32x4_t
  core.core_arch.arm_shared.neon.uint8x16_t
  ct_wipe.secret.Secret)
# Chacha20Poly1305/FunsExternal.lean defines each, as the Rust or Arm documents it.
readonly EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  chacha20.neon.load_octets
  chacha20.neon.load_words
  chacha20.neon.store_octets
  core.core_arch.aarch64.neon.generated.vqtbl1q_u8
  core.core_arch.aarch64.neon.generated.vsriq_n_u32
  core.core_arch.arm_shared.neon.generated.vaddq_u32
  core.core_arch.arm_shared.neon.generated.veorq_u32
  core.core_arch.arm_shared.neon.generated.veorq_u8
  core.core_arch.arm_shared.neon.generated.vextq_u32
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u32
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u16
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32
  core.core_arch.arm_shared.neon.generated.vrev32q_u16
  core.core_arch.arm_shared.neon.generated.vshlq_n_u32
  core.core_arch.arm_shared.neon.uint32x4_t.Insts.CoreCloneClone.clone
  ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref
  ct_wipe.secret.Secret.new
  ct_wipe.wipe.Wipe.Blanket.wipe)
readonly RELATIVE_SOURCES=true

# The crate's own code that no `#[cfg]` or type tells apart from the host extraction's on either
# target below. It stays opaque there: its names resolve to the host extraction's definitions, which
# the host's proofs cover.
readonly SHARED_OPAQUE=(--opaque aead_ciphers --include aead_ciphers::error
  --opaque crate::chacha20::xor_keystream_portable
  --opaque crate::chacha20::first_half_block_portable --opaque crate::chacha20::fits
  --opaque crate::chacha20::nonce_words --opaque crate::chacha20::_::new
  --opaque crate::chacha20poly1305::xchacha_nonce
  --opaque crate::chacha20poly1305::xchacha_subkey)

# The x86_64 extraction: ChaCha20's `apply_keystream` and both ChaCha20-Poly1305 types, whose
# keystream is the portable code on x86_64. Poly1305 and the AEAD's `tag` stay opaque: 64-bit
# targets share `Limbs64`.
readonly EXTRACTIONS=(X86 Wasm32 Armv7 I686)
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=chacha20_poly1305.x86
readonly X86_START_FROM=(crate::chacha20::apply_keystream crate::chacha20poly1305)
readonly X86_CHARON_ARGS=("${SHARED_OPAQUE[@]}"
  --opaque crate::chacha20poly1305::tag --opaque crate::poly1305)
readonly X86_EXTERNAL_TYPES=(
  ct_wipe.secret.Secret)
readonly X86_EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  chacha20.KeyWords.new
  chacha20.first_half_block_portable
  chacha20.fits
  chacha20.nonce_words
  chacha20.xor_keystream_portable
  chacha20poly1305.tag
  chacha20poly1305.xchacha_nonce
  chacha20poly1305.xchacha_subkey
  ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref
  ct_wipe.secret.Secret.new
  ct_wipe.wipe.Wipe.Blanket.wipe)

# The wasm32 extraction with simd128, as the SDK's web build compiles it: ChaCha20 on the SIMD
# keystream, and Poly1305's MAC and the AEADs' tag on the `Limbs26` accumulator. The simd128
# intrinsics are lean/wasm-simd128's models (Chacha20Poly1305/Wasm32/FunsExternal.lean).
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_NAMESPACE=chacha20_poly1305.wasm32
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_START_FROM=(crate::chacha20::apply_keystream crate::poly1305::mac
  crate::chacha20poly1305)
readonly Wasm32_CHARON_ARGS=("${SHARED_OPAQUE[@]}"
  --opaque crate::poly1305::limbs26 --opaque crate::poly1305::pad_block)
readonly Wasm32_EXTERNAL_TYPES=(
  core.core_arch.wasm32.simd128.v128
  ct_wipe.secret.Secret
  poly1305.limbs26.Limbs26)
readonly Wasm32_EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  chacha20.KeyWords.new
  chacha20.first_half_block_portable
  chacha20.fits
  chacha20.nonce_words
  chacha20.xor_keystream_portable
  chacha20poly1305.xchacha_nonce
  chacha20poly1305.xchacha_subkey
  core.core_arch.wasm32.simd128.i32x4_add
  core.core_arch.wasm32.simd128.i32x4_shl
  core.core_arch.wasm32.simd128.i32x4_shuffle
  core.core_arch.wasm32.simd128.i8x16_shuffle
  core.core_arch.wasm32.simd128.u32x4
  core.core_arch.wasm32.simd128.u32x4_shr
  core.core_arch.wasm32.simd128.u64x2
  core.core_arch.wasm32.simd128.u64x2_extract_lane
  core.core_arch.wasm32.simd128.v128.Insts.CoreCloneClone.clone
  core.core_arch.wasm32.simd128.v128_or
  core.core_arch.wasm32.simd128.v128_xor
  core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref
  ct_wipe.secret.Secret.new
  ct_wipe.wipe.Wipe.Blanket.wipe
  poly1305.limbs26.Limbs26.block
  poly1305.limbs26.Limbs26.new
  poly1305.limbs26.Limbs26.tag
  poly1305.pad_block)

# The Android armv7 and i686 builds: no SIMD there, so ChaCha20 runs the portable keystream, and
# Poly1305's MAC and the AEADs' tag the `Limbs26` accumulator, as on wasm32.
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=chacha20_poly1305.armv7
readonly Armv7_START_FROM=("${Wasm32_START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly Armv7_EXTERNAL_TYPES=(
  ct_wipe.secret.Secret
  poly1305.limbs26.Limbs26)
readonly Armv7_EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  chacha20.KeyWords.new
  chacha20.first_half_block_portable
  chacha20.fits
  chacha20.nonce_words
  chacha20.xor_keystream_portable
  chacha20poly1305.xchacha_nonce
  chacha20poly1305.xchacha_subkey
  ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref
  ct_wipe.secret.Secret.new
  ct_wipe.wipe.Wipe.Blanket.wipe
  poly1305.limbs26.Limbs26.block
  poly1305.limbs26.Limbs26.new
  poly1305.limbs26.Limbs26.tag
  poly1305.pad_block)
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=chacha20_poly1305.i686
readonly I686_START_FROM=("${Wasm32_START_FROM[@]}")
readonly I686_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly I686_EXTERNAL_TYPES=("${Armv7_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Armv7_EXTERNAL_FUNS[@]}")

# aead-ciphers' extraction declares the `Error` both AEADs return, without the discriminant
# attribute no function reads; each extraction here drops that attribute and then its copy, so the
# name resolves to that declaration.
extraction_extra() {
  local dir
  for dir in "$1" "$1/X86" "$1/Wasm32" "$1/Armv7" "$1/I686"; do
    perl -pi -e 's/^\@\[discriminant isize, (rust_type "aead_ciphers::error::Error")\]$/\@[$1]/' \
      "$dir/extract/Types.lean"
    share_types "$dir" aead_ciphers "$REPO/libs/aead/crates/aead-ciphers/lean/AeadCiphers/Types.lean"
  done
}

lean_check "$@"
