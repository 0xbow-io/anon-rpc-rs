#!/usr/bin/env bash
# anon-rpc-tor's Lean development: the Charon and Aeneas extraction of the pure modules (the wire
# reader, cell framing), specifications written from torspec, the proofs that the extracted
# functions meet them, and the axiom list, through the workspace's check (lean/harness/check.sh
# names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=AnonRpcTor
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::wire crate::cell)
# No extracted function calls the derived `Debug` impls.
readonly CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}')
readonly CARGO_ARGS=(--lib)
readonly EXTERNAL_TYPES=()
# AnonRpcTor/FunsExternal.lean defines each as the Rust documents it.
readonly EXTERNAL_FUNS=(Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.mem.take
  core.slice.Slice.split_at_checked core.slice.Slice.split_first_chunk)
readonly RELATIVE_SOURCES=true

lean_check "$@"
