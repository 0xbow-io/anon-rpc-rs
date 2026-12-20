#!/usr/bin/env bash
# anon-rpc-tor's Lean development: the Charon and Aeneas extraction of the pure modules (the wire
# reader, cell framing, the relay header and relay messages), specifications written from torspec,
# the proofs that the extracted functions meet them, and the axiom list, through the workspace's
# check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=AnonRpcTor
CRATE=$(dirname "$LEAN_PACKAGE")
# relay.rs at function granularity: a module root would pull in the derived `PartialEq` of
# `Answer`, whose slice comparison Aeneas can't translate, and the compile-time size assertion.
readonly START_FROM=(crate::wire crate::cell crate::relay::RelayCommand::from_u8
  crate::relay::RelayCell::decode crate::relay::RelayCell::command crate::relay::encode
  crate::relay::Connected::parse crate::relay::end_reason crate::relay::sendme_v1
  crate::relay::parse_sendme crate::relay::parse_extended2 crate::relay::parse_resolved
  crate::relay::extend2)
# No extracted function calls the derived `Debug` impls. The generator in `rng` is opaque: its
# state is AES and SHAKE256 from other crates, and `relay::encode` only asks it for padding.
readonly CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}' --opaque crate::rng)
readonly CARGO_ARGS=(--lib)
# AnonRpcTor/TypesExternal.lean declares the generator's state without its fields.
readonly EXTERNAL_TYPES=(rng.Drbg)
# AnonRpcTor/FunsExternal.lean defines each as the Rust documents it.
readonly EXTERNAL_FUNS=(Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.mem.take
  core.option.OptionShared0T.copied core.slice.Slice.first core.slice.Slice.split_at_checked
  core.slice.Slice.split_first_chunk rng.Drbg.fill_padding)
readonly RELATIVE_SOURCES=true

lean_check "$@"
