#!/usr/bin/env bash
# http1's Lean development: the Charon and Aeneas extraction of the chunked body decoder, every
# proof and the axiom list, through the workspace's check (lean/harness/check.sh names the pinned
# stack). `./check.sh --regen` rewrites the extraction.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Http1
CRATE=$(dirname "$LEAN_PACKAGE")
readonly CARGO_ARGS=(--lib)
readonly START_FROM=(crate::chunked::ChunkedDecoder::new crate::chunked::ChunkedDecoder::is_done
  crate::chunked::ChunkedDecoder::decode)
readonly EXTERNAL_TYPES=()
readonly EXTERNAL_FUNS=(U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.slice.Slice.first ct_hex.nibble)
readonly RELATIVE_SOURCES=true

lean_check "$@"
