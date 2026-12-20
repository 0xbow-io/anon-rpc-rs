#!/usr/bin/env bash
# Extracts the frame header parser and the FSE table spread, compiles the proofs about them and
# audits their axioms.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=ZstdDecoder
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::Header::read crate::spread)
readonly CARGO_ARGS=(--lib)
readonly EXTERNAL_FUNS=(Shared0Slice.Insts.CoreCmpPartialEqArray.ne
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.I16.unsigned_abs
  core.option.Option.or core.slice.Slice.as_chunks core.slice.Slice.split_at_checked
  core.slice.Slice.split_first)
readonly RELATIVE_SOURCES=true
lean_check "$@"
