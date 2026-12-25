#!/usr/bin/env bash
# Extracts the decoder, compiles the specification and the proofs about the extraction, audits
# their axioms and runs the specification on the crate's known-answer vectors.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Inflate
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::decompress crate::inflate::Inflate::new crate::inflate::Inflate::inflate
  crate::inflate::Inflate::produced_bytes)
# The NEON kernels stay opaque: Inflate/Proofs/Kernels.lean names the premise that each agrees
# with the portable code.
readonly CHARON_ARGS=(--opaque crate::arch::aarch64)
readonly CARGO_ARGS=(--lib)
# Huffman::EMPTY's arrays elaborate past Lean's default recursion depth.
readonly AENEAS_ARGS=(-backend lean -split-files -all-computable -no-progress-bar -max-recdepth 65536)
readonly EXTERNAL_FUNS=(I32.Insts.CoreConvertFromU16.from Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from alloc.vec.Vec.as_mut_slice
  alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate arch.aarch64.adler32
  arch.aarch64.crc32 core.bool.Bool.then_some core.num.U32.reverse_bits core.num.U32.swap_bytes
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
