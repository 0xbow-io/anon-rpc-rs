#!/usr/bin/env bash
# Extracts the frame header parser, the FSE table spread and builder, the Huffman table reader,
# the single-, four-stream and paired Huffman literal decoders, the sequence tables and a block's
# sequences (with `wild` and `output` as hand models), compiles the proofs about them and audits
# their axioms.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=ZstdDecoder
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::Header::read crate::spread crate::Huffman::read crate::Huffman::decode
  crate::Huffman::decode_four crate::Huffman::pair crate::Huffman::decode_paired crate::table crate::Blocks::sequences)
readonly CHARON_ARGS=(--opaque crate::wild --opaque crate::output)
readonly CARGO_ARGS=(--lib)
readonly EXTERNAL_TYPES=(core.mem.maybe_uninit.MaybeUninit output.Out wild.Loads wild.Wild)
readonly EXTERNAL_FUNS=(I16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Isize.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  Shared0Slice.Insts.CoreCmpPartialEqArray.ne
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.hint.select_unpredictable
  core.mem.maybe_uninit.MaybeUninit.new core.mem.maybe_uninit.SliceMaybeUninit.write_copy_of_slice
  core.num.I16.unsigned_abs core.num.Isize.unsigned_abs core.num.U16.ilog2 core.num.U32.checked_ilog2 core.num.U32.ilog2
  core.num.U64.trailing_zeros core.num.Usize.wrapping_neg
  core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.map_or core.option.Option.or
  core.option.OptionShared0T.copied core.panicking.panic_bounds_check
  core.panicking.panic_const.panic_const_shl_overflow core.result.Result.unwrap_or_default
  core.slice.Slice.as_chunks core.slice.Slice.as_chunks_mut core.slice.Slice.first_chunk
  core.slice.Slice.first_chunk_mut core.slice.Slice.last core.slice.Slice.split_at_checked core.slice.Slice.split_first
  output.Out.room wild.Loads.advance wild.Loads.new wild.Loads.next wild.Loads.readers
  wild.Wild.new wild.Wild.rest wild.Wild.room wild.Wild.sequence)
readonly RELATIVE_SOURCES=true
lean_check "$@"
