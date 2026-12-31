#!/usr/bin/env bash
# aes-gcm's Lean development: the Charon and Aeneas extraction of AES (bitsliced and the aarch64
# instructions), GHASH and POLYVAL (portable and PMULL) and AES-GCM, the x86_64, wasm32, armv7
# and i686 extractions below and the Android aarch64 one of counter mode and the block cipher,
# every proof against the specification in libs/aead/lean, and the axiom list, through the
# workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=AesGcm
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::gcm crate::ctr crate::block crate::polyval)
# The aarch64 backends (src/aes/armv8.rs, src/ghash/pmull.rs, src/polyval/pmull.rs) are
# extracted with their intrinsics external: AesGcm/FunsExternal.lean defines each as the
# instruction Arm's pseudocode gives (lean/arm-a64). Their feature checks and their loads and
# stores stay opaque: whether the CPU has the instructions is unknown to the model, and a load or
# store goes through a pointer, so FunsExternal.lean models each as LD1 or ST1 of the octets it
# asserts in bounds. aead-ciphers' error, tag compare and vector buffers come from its own
# extraction, and ct-wipe's wipes and Secret stay external.
readonly CHARON_ARGS=(--opaque aead_ciphers --include aead_ciphers::error
  --opaque 'crate::aes::armv8::load' --opaque 'crate::aes::armv8::store'
  --opaque 'crate::aes::armv8::load_words' --opaque 'crate::aes::armv8::load_at'
  --opaque 'crate::aes::armv8::store_at' --opaque 'crate::ghash::pmull::load_block'
  --opaque 'crate::aes::armv8::available' --opaque 'crate::ghash::pmull::available'
  --opaque 'crate::polyval::pmull::load' --opaque 'crate::polyval::pmull::store'
  --opaque 'crate::polyval::pmull::available')
readonly EXTERNAL_TYPES=(
  core.core_arch.arm_shared.neon.poly64x2_t
  core.core_arch.arm_shared.neon.uint32x4_t
  core.core_arch.arm_shared.neon.uint64x2_t
  core.core_arch.arm_shared.neon.uint8x16_t)
# AesGcm/FunsExternal.lean defines each, as the Rust or Arm documents it.
readonly EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  Shared0Slice.Insts.CoreDefaultDefault.default
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  aes.armv8.available
  aes.armv8.load
  aes.armv8.load_at
  aes.armv8.load_words
  aes.armv8.store
  aes.armv8.store_at
  core.array.from_ref
  core.core_arch.aarch64.neon.generated.vcopyq_laneq_u64
  core.core_arch.aarch64.neon.generated.vmull_high_p64
  core.core_arch.aarch64.neon.generated.vmull_p64
  core.core_arch.aarch64.neon.generated.vqtbl1q_u8
  core.core_arch.aarch64.neon.generated.vreinterpretq_p64_u64
  core.core_arch.aarch64.neon.generated.vsriq_n_u32
  core.core_arch.arm_shared.neon.generated.vaddq_u8
  core.core_arch.arm_shared.neon.generated.vaesdq_u8
  core.core_arch.arm_shared.neon.generated.vaeseq_u8
  core.core_arch.arm_shared.neon.generated.vaesimcq_u8
  core.core_arch.arm_shared.neon.generated.vaesmcq_u8
  core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32
  core.core_arch.arm_shared.neon.generated.vdupq_n_u32
  core.core_arch.arm_shared.neon.generated.vdupq_n_u64
  core.core_arch.arm_shared.neon.generated.vdupq_n_u8
  core.core_arch.arm_shared.neon.generated.veorq_u32
  core.core_arch.arm_shared.neon.generated.veorq_u64
  core.core_arch.arm_shared.neon.generated.veorq_u8
  core.core_arch.arm_shared.neon.generated.vextq_u32
  core.core_arch.arm_shared.neon.generated.vextq_u64
  core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_p128
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32
  core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u64
  core.core_arch.arm_shared.neon.generated.vsetq_lane_u32
  core.core_arch.arm_shared.neon.generated.vsetq_lane_u64
  core.core_arch.arm_shared.neon.generated.vshlq_n_u32
  core.core_arch.arm_shared.neon.uint64x2_t.Insts.CoreCloneClone.clone
  core.core_arch.arm_shared.neon.uint8x16_t.Insts.CoreCloneClone.clone
  core.hint.black_box
  core.num.U128.from_ne_bytes
  core.num.U128.to_ne_bytes
  core.num.U32.swap_bytes
  core.num.U64.from_ne_bytes
  core.num.U64.reverse_bits
  core.num.U64.to_ne_bytes
  core.num.Usize.saturating_mul
  core.ops.range.RangeInclusive.contains
  core.option.Option.unwrap_or_default
  core.panicking.panic_bounds_check
  core.result.Result.unwrap_or_default
  core.slice.Slice.as_chunks
  core.slice.Slice.as_chunks_mut
  core.slice.Slice.last_chunk
  core.slice.SliceArray.as_flattened
  ct_wipe.wipe.Wipe.Blanket.wipe
  ghash.pmull.available
  ghash.pmull.load_block
  polyval.pmull.available
  polyval.pmull.load
  polyval.pmull.store)
readonly RELATIVE_SOURCES=true

# The crate's own code that no `#[cfg]` or type tells apart from the host extraction's on either
# target below. It stays opaque there: its names resolve to the host extraction's definitions, which
# the host's proofs cover.
readonly SHARED_OPAQUE=(--opaque aead_ciphers --include aead_ciphers::error
  --opaque crate::aes::bitsliced --opaque crate::aes::key_expansion
  --opaque crate::aes::round_keys --opaque crate::aes::parameters
  --opaque crate::aes::sliced_schedule --opaque crate::ghash::soft --opaque crate::ghash::reduce
  --opaque crate::gcm::counter_block --opaque crate::gcm::xor_into --opaque crate::ctr::xor)

# The x86_64 extraction: AES-GCM with AES-NI and PCLMULQDQ. `Aes`, `ghash::Key` and what holds
# them are this extraction's own types, so what uses them is extracted again. The intrinsics are
# lean/x86-64's models of Intel's pseudocode, and the feature checks stay opaque as on aarch64
# (AesGcm/X86/FunsExternal.lean).
readonly EXTRACTIONS=(X86 Wasm32 Armv7 I686 Android)
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=aes_gcm.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${SHARED_OPAQUE[@]}"
  --opaque crate::aes::x86::available --opaque crate::ghash::clmul::available)
readonly X86_EXTERNAL_TYPES=(
  core.core_arch.x86.__m128i
  ghash.soft.Key)
readonly X86_EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  Shared0Slice.Insts.CoreDefaultDefault.default
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  aes.bitsliced.add_round_key
  aes.bitsliced.encrypt
  aes.bitsliced.mix_columns
  aes.bitsliced.pack
  aes.bitsliced.shift_rows
  aes.bitsliced.sub_bytes
  aes.bitsliced.unpack
  aes.key_expansion
  aes.parameters
  aes.round_keys
  aes.sliced_schedule
  aes.x86.available
  core.array.from_ref
  core.core_arch.x86.__m128i.Insts.CoreCloneClone.clone
  core.core_arch.x86.aes._mm_aesdec_si128
  core.core_arch.x86.aes._mm_aesdeclast_si128
  core.core_arch.x86.aes._mm_aesenc_si128
  core.core_arch.x86.aes._mm_aesenclast_si128
  core.core_arch.x86.aes._mm_aesimc_si128
  core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128
  core.core_arch.x86.sse2._mm_set_epi64x
  core.core_arch.x86.sse2._mm_setzero_si128
  core.core_arch.x86.sse2._mm_unpackhi_epi64
  core.core_arch.x86.sse2._mm_xor_si128
  core.core_arch.x86_64.sse2._mm_cvtsi128_si64
  core.hint.black_box
  core.num.U128.from_ne_bytes
  core.num.U128.to_ne_bytes
  core.num.U64.from_ne_bytes
  core.num.U64.to_ne_bytes
  core.option.Option.unwrap_or_default
  core.result.Result.unwrap_or_default
  core.slice.Slice.as_chunks
  core.slice.Slice.as_chunks_mut
  core.slice.SliceArray.as_flattened
  ct_wipe.wipe.Wipe.Blanket.wipe
  ctr.xor
  gcm.counter_block
  gcm.xor_into
  ghash.clmul.available
  ghash.reduce
  ghash.soft.Key.new
  ghash.soft.clmul
  ghash.soft.halves)

# The wasm32 extraction with simd128, as the SDK's web build compiles it: AES-GCM on the portable
# AES and GHASH, the only backends there.
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_NAMESPACE=aes_gcm.wasm32
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly Wasm32_EXTERNAL_TYPES=(
  ghash.soft.Key)
readonly Wasm32_EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  Shared0Slice.Insts.CoreDefaultDefault.default
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  aead_ciphers.TAG_BYTES
  aead_ciphers.ct.clear
  aead_ciphers.ct.tags_equal
  aead_ciphers.vector.open_buffer
  aead_ciphers.vector.seal_buffer
  aead_ciphers.vector.sealed_vec
  aes.bitsliced.add_round_key
  aes.bitsliced.encrypt
  aes.bitsliced.mix_columns
  aes.bitsliced.pack
  aes.bitsliced.shift_rows
  aes.bitsliced.sub_bytes
  aes.bitsliced.unpack
  aes.key_expansion
  aes.parameters
  aes.round_keys
  aes.sliced_schedule
  core.array.from_ref
  core.hint.black_box
  core.num.U128.from_ne_bytes
  core.num.U128.to_ne_bytes
  core.num.U64.from_ne_bytes
  core.num.U64.to_ne_bytes
  core.option.Option.unwrap_or_default
  core.result.Result.unwrap_or_default
  core.slice.Slice.as_chunks
  core.slice.Slice.as_chunks_mut
  core.slice.SliceArray.as_flattened
  ct_wipe.wipe.Wipe.Blanket.wipe
  ctr.xor
  gcm.counter_block
  gcm.xor_into
  ghash.reduce
  ghash.soft.Key.new
  ghash.soft.clmul)

# The Android armv7 and i686 builds: no AES or GHASH instructions there, so both run the portable
# AES and GHASH, the same code as wasm32's.
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=aes_gcm.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=aes_gcm.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${SHARED_OPAQUE[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")

# The Android aarch64 build (aarch64-linux-android, whose only target feature is `neon`): without
# `aes` at compile time, `ctr::Engine::detect` and `block::Inverse::detect` ask
# `aes::Backend::detect` at run time and build the Armv8 engine or inverse schedule where the CPU
# has the instructions, and the bitsliced Portable one otherwise. Only counter mode and the block
# cipher are extracted. `Ctr`, `Engine`, `Batch` and `Inverse` are this extraction's own types, so
# what uses them is extracted again, and so is `aes::inverse`, which the host build leaves out.
# The rest is the host's code and stays opaque, so its names resolve to the host extraction's
# proved definitions: SHARED_OPAQUE, the whole `aes::armv8` module (its feature check stays the
# host's opaque `cpuHasAes`), `ctr`'s aarch64 functions and `block::first_keys`, which name none
# of this extraction's types, and `Aes` with the `new` and `encrypt1` that `Aes128Enc` calls.
# `Aes` is left external, the host's, and `Backend`, which `Aes::new` takes, is the host's
# declaration. The crate's default `std` feature needs `std` there (`extern crate std` for
# `is_aarch64_feature_detected!`), so cargo builds it from rust-src too.
readonly Android_TARGET=aarch64-linux-android
readonly Android_NAMESPACE=aes_gcm.android
readonly Android_BUILD_STD=core,alloc,std
readonly Android_START_FROM=(crate::ctr crate::block)
readonly Android_CHARON_ARGS=("${SHARED_OPAQUE[@]}" --opaque crate::aes::armv8
  --opaque crate::aes::Aes --opaque crate::aes::_::new --opaque crate::aes::_::encrypt1
  --opaque crate::block::first_keys
  --opaque crate::ctr::apply_armv8 --opaque crate::ctr::xor_buffered
  --opaque crate::ctr::armv8_one --opaque crate::ctr::armv8_whole
  --opaque crate::ctr::armv8_four --opaque crate::ctr::armv8_tail)
readonly Android_HOST_TYPES=(aes.Backend)
readonly Android_EXTERNAL_TYPES=(
  aes.Aes)
readonly Android_EXTERNAL_FUNS=(
  Array.Insts.Ct_wipeWipeWipe.wipe
  MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  Shared0Slice.Insts.CoreDefaultDefault.default
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  aes.Aes.encrypt1
  aes.Aes.new
  aes.armv8.available
  aes.armv8.decrypt_one
  aes.armv8.encrypt4
  aes.armv8.encrypt_one
  aes.armv8.expand
  aes.armv8.invert
  aes.armv8.siv_ctr
  aes.bitsliced.add_round_key
  aes.bitsliced.encrypt
  aes.bitsliced.mix_columns
  aes.bitsliced.pack
  aes.bitsliced.shift_rows
  aes.bitsliced.sub_bytes
  aes.bitsliced.unpack
  aes.key_expansion
  aes.round_keys
  aes.sliced_schedule
  block.first_keys
  core.num.U64.from_ne_bytes
  core.num.U64.to_ne_bytes
  core.option.Option.unwrap_or_default
  core.result.Result.unwrap_or_default
  core.slice.Slice.as_chunks_mut
  core.slice.SliceArray.as_flattened
  ct_wipe.wipe.Wipe.Blanket.wipe
  ctr.apply_armv8
  ctr.armv8_four
  ctr.armv8_one
  ctr.armv8_tail
  ctr.armv8_whole
  ctr.xor
  ctr.xor_buffered)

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
