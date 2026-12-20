#!/usr/bin/env bash
# anon-rpc-tor's Lean development: the Charon and Aeneas extraction of the pure modules (the wire
# reader, cell framing, the relay header and relay messages) and of the loop-free or bounded-loop
# functions of path selection (bandwidth weights, the Fenwick draw, the timeout arithmetic),
# specifications written from torspec, the proofs that the extracted functions meet them, and the
# axiom list, through the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=AnonRpcTor
CRATE=$(dirname "$LEAN_PACKAGE")
# relay.rs and path selection at function granularity: a module root would pull in the derived
# `PartialEq` of `Answer`, whose slice comparison Aeneas can't translate, iterator chains, and
# early returns inside loops, which Aeneas leaves out.
readonly START_FROM=(crate::wire crate::cell crate::relay::RelayCommand::from_u8
  crate::relay::RelayCell::decode crate::relay::RelayCell::command crate::relay::encode
  crate::relay::Connected::parse crate::relay::end_reason crate::relay::sendme_v1
  crate::relay::parse_sendme crate::relay::parse_extended2 crate::relay::parse_resolved
  crate::relay::extend2
  crate::path::weights::KindWeights::scaled crate::path::weights::KindWeights::max
  crate::path::weights::KindWeights::for_role crate::path::weights::apply
  crate::path::weights::Weights::weight crate::path::weights::bits_upper
  crate::path::select::lowest_bit crate::path::select::Fenwick::find
  crate::path::select::Fenwick::remove crate::path::select::Fenwick::total
  crate::path::cbt::bucket_center crate::path::cbt::q32 crate::path::cbt::saturate_ms
  crate::path::cbt::build_scale crate::path::cbt::Action::timeout_scale
  crate::path::cbt::scaled_ms crate::path::cbt::quantile crate::path::cbt::quantile_ln_ratio
  crate::path::fixed::mul crate::path::fixed::log2 crate::path::fixed::exp_fraction
  crate::path::fixed::exp2_scaled crate::path::fixed::ln_ratio)
# No extracted function calls the derived `Debug` impls. The generator in `rng` is opaque: its
# state is AES and SHAKE256 from other crates, and `relay::encode` only asks it for padding.
readonly CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}' --opaque crate::rng)
readonly CARGO_ARGS=(--lib)
# AnonRpcTor/TypesExternal.lean declares the generator's state without its fields.
readonly EXTERNAL_TYPES=(rng.Drbg)
# AnonRpcTor/FunsExternal.lean defines each as the Rust documents it.
readonly EXTERNAL_FUNS=(Shared0Slice.Insts.CoreDefaultDefault.default
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.mem.take
  core.num.U128.saturating_mul core.num.U64.ilog2 core.num.Usize.ilog2 core.num.Usize.wrapping_neg
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.map_or
  core.option.OptionShared0T.copied core.slice.Slice.first core.slice.Slice.split_at_checked
  core.slice.Slice.split_first_chunk rng.Drbg.fill_padding)
readonly RELATIVE_SOURCES=true
# Parity.lean models the weight table and the timeout estimate around the extracted functions;
# tests/lean_parity.rs runs the crate on the same vectors.
readonly PARITY_TEST=(-p anon-rpc-tor --test lean_parity)

lean_check "$@"
