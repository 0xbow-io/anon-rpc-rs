#!/usr/bin/env bash
# Extracts the decoder, compiles the specification and the proofs about the extraction, audits
# their axioms and runs the specification on the crate's known-answer vectors.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Inflate
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::decompress crate::inflate::Inflate::new crate::inflate::Inflate::inflate
  crate::inflate::Inflate::produced_bytes)
# The aarch64 kernels are extracted, their intrinsics modelled through lean/arm-a64. Two helpers
# stay opaque: whether the CPU has FEAT_CRC32 is unknown to the model, and `load_bytes` is the one
# load (`vld1q_u8`), which Inflate/FunsExternal.lean defines on the array's bytes.
readonly CHARON_ARGS=(--opaque crate::arch::aarch64::crc_available
  --opaque crate::arch::aarch64::load_bytes)
readonly CARGO_ARGS=(--lib)
# Huffman::EMPTY's arrays elaborate past Lean's default recursion depth.
readonly AENEAS_ARGS=(-backend lean -split-files -all-computable -no-progress-bar -max-recdepth 65536)
readonly EXTERNAL_TYPES=(core.core_arch.arm_shared.neon.uint16x4_t
  core.core_arch.arm_shared.neon.uint16x8_t core.core_arch.arm_shared.neon.uint32x4_t
  core.core_arch.arm_shared.neon.uint8x16_t core.core_arch.arm_shared.neon.uint8x8_t)
readonly EXTERNAL_FUNS=(I32.Insts.CoreConvertFromU16.from Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from alloc.vec.Vec.as_mut_slice
  alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate arch.aarch64.crc_available
  arch.aarch64.load_bytes core.bool.Bool.then_some
  core.core_arch.aarch64.neon.generated.__crc32d core.core_arch.aarch64.neon.generated.vaddvq_u32
  core.core_arch.aarch64.neon.generated.vmlal_high_u16
  core.core_arch.aarch64.neon.generated.vmovl_high_u8
  core.core_arch.arm_shared.neon.generated.__crc32b
  core.core_arch.arm_shared.neon.generated.vaddq_u32
  core.core_arch.arm_shared.neon.generated.vaddw_high_u8
  core.core_arch.arm_shared.neon.generated.vaddw_u8
  core.core_arch.arm_shared.neon.generated.vdupq_n_u16
  core.core_arch.arm_shared.neon.generated.vdupq_n_u32
  core.core_arch.arm_shared.neon.generated.vget_low_u16
  core.core_arch.arm_shared.neon.generated.vget_low_u8
  core.core_arch.arm_shared.neon.generated.vmlal_u16
  core.core_arch.arm_shared.neon.generated.vmovl_u8
  core.core_arch.arm_shared.neon.generated.vpadalq_u16
  core.core_arch.arm_shared.neon.generated.vpadalq_u8
  core.core_arch.arm_shared.neon.generated.vpaddlq_u8
  core.core_arch.arm_shared.neon.generated.vshlq_n_u32 core.num.U32.reverse_bits
  core.num.U32.swap_bytes
  core.num.Usize.next_multiple_of core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
  core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.map_or
  core.option.Option.unwrap_or_default core.option.OptionShared0T.copied
  core.panicking.panic_bounds_check core.slice.Slice.as_chunks core.slice.Slice.copy_within
  core.slice.Slice.first_chunk core.slice.Slice.first_chunk_mut core.slice.Slice.split_first)
readonly RELATIVE_SOURCES=true

# The crate on the other release targets: x86_64, Android's i686 and 32-bit ARM, each the
# portable code alone, in the namespaces `inflate_decoder.x86`, `inflate_decoder.i686` and
# `inflate_decoder.armv7`, and wasm32 with `simd128`, whose Adler-32 is the simd128 kernel of
# src/arch/wasm32.rs and whose CRC-32 is the portable code, in `inflate_decoder.wasm32`. No type
# has a `#[cfg]`, so each uses the host's, and Inflate/Proofs/Targets.lean proves its functions
# equal to the host's. Charon's toolchain has no rust-std for i686 or armv7, so cargo builds core
# and alloc from its rust-src.
readonly EXTRACTIONS=(X86 I686 Armv7 Wasm32)
readonly TARGET_HOST_TYPES=(core.ops.range.Bound core.ops.range.RangeBounds huffman.Alphabet
  huffman.Huffman huffman.Decoded Error huffman.Pairs inflate.Mode inflate.Step inflate.Table
  inflate.Counts Wrapper inflate.Inflate output.Output Status inflate.Run inflate.Tail
  inflate.Inflate.fast.closure inflate.Inflate.gzip_header.closure inflate.Inflate.gzip_header.closure_1)
readonly PORTABLE_EXTERNAL_FUNS=(I32.Insts.CoreConvertFromU16.from
  Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from alloc.vec.Vec.as_mut_slice
  alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate core.bool.Bool.then_some
  core.num.U32.reverse_bits core.num.U32.swap_bytes core.num.Usize.next_multiple_of
  core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
  core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.map_or
  core.option.Option.unwrap_or_default core.option.OptionShared0T.copied
  core.panicking.panic_bounds_check core.slice.Slice.as_chunks core.slice.Slice.copy_within
  core.slice.Slice.first_chunk core.slice.Slice.first_chunk_mut core.slice.Slice.split_first)
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=inflate_decoder.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_HOST_TYPES=("${TARGET_HOST_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${PORTABLE_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=inflate_decoder.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_HOST_TYPES=("${TARGET_HOST_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${PORTABLE_EXTERNAL_FUNS[@]}")
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=inflate_decoder.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_HOST_TYPES=("${TARGET_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${PORTABLE_EXTERNAL_FUNS[@]}")
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_HOST_TYPES=("${TARGET_HOST_TYPES[@]}")
# Inflate/Wasm32/FunsExternal.lean gives the simd128 intrinsics lean/wasm-simd128's models, and
# `usize::trailing_zeros` (`BLOCK_SHIFT`) and `Result::unwrap_or_default` (the kernel's 8-byte loads)
# from Rust's documentation; the other names are the host's externals.
readonly Wasm32_EXTERNAL_TYPES=(core.core_arch.wasm32.simd128.v128)
readonly Wasm32_EXTERNAL_FUNS=(I32.Insts.CoreConvertFromU16.from Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from alloc.vec.Vec.as_mut_slice
  alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate core.bool.Bool.then_some
  core.core_arch.wasm32.simd128.i16x8_add core.core_arch.wasm32.simd128.i16x8_extadd_pairwise_u8x16
  core.core_arch.wasm32.simd128.i16x8_extend_high_u8x16
  core.core_arch.wasm32.simd128.i16x8_extend_low_u8x16 core.core_arch.wasm32.simd128.i32x4_add
  core.core_arch.wasm32.simd128.i32x4_extadd_pairwise_u16x8
  core.core_arch.wasm32.simd128.i32x4_extmul_high_u16x8
  core.core_arch.wasm32.simd128.i32x4_extmul_low_u16x8 core.core_arch.wasm32.simd128.i32x4_shl
  core.core_arch.wasm32.simd128.u16x8 core.core_arch.wasm32.simd128.u16x8_splat
  core.core_arch.wasm32.simd128.u32x4_extract_lane core.core_arch.wasm32.simd128.u32x4_splat
  core.core_arch.wasm32.simd128.u64x2
  core.num.U32.reverse_bits core.num.U32.swap_bytes
  core.num.Usize.next_multiple_of core.num.Usize.trailing_zeros
  core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
  core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.map_or
  core.option.Option.unwrap_or_default core.option.OptionShared0T.copied
  core.panicking.panic_bounds_check core.result.Result.unwrap_or_default core.slice.Slice.as_chunks
  core.slice.Slice.copy_within core.slice.Slice.first_chunk core.slice.Slice.first_chunk_mut
  core.slice.Slice.split_first)
readonly VECTORS=InflateVectors
readonly VECTOR_RUNS=('../vectors/inflate.txt')
lean_check "$@"
