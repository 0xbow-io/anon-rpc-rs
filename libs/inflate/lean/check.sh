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
readonly VECTORS=InflateVectors
readonly VECTOR_RUNS=('../vectors/inflate.txt')
lean_check "$@"
