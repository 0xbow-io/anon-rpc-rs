#!/usr/bin/env bash
# http1's Lean development: the Charon and Aeneas extraction of the head parser, the framing, the
# typed reader, the request writers and the chunked body decoder, every proof and the axiom list,
# through the workspace's check (lean/harness/check.sh names the pinned stack).
# `./check.sh --regen` rewrites the extraction.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Http1
CRATE=$(dirname "$LEAN_PACKAGE")
readonly CARGO_ARGS=(--lib)
readonly START_FROM=(crate::chunked::ChunkedDecoder::new crate::chunked::ChunkedDecoder::is_done
  crate::chunked::ChunkedDecoder::decode crate::head::parse_head crate::framing::framing
  crate::response::AwaitingHead::read crate::response::BodyReader::read
  crate::request::write_request_head crate::request::write_chunk)
readonly EXTERNAL_TYPES=()
# Http1/FunsExternal.lean defines each from the Rust standard library's documentation;
# ct_hex::nibble is ct-hex's own extraction.
readonly EXTERNAL_FUNS=(Shared0Slice.Insts.CoreDefaultDefault.default
  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.U8.is_ascii_alphanumeric
  core.num.U8.is_ascii_graphic core.num.U8.to_ascii_lowercase
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.unwrap_or_default
  core.option.OptionShared0T.copied core.slice.Slice.first
  core.slice.ascii.SliceU8.make_ascii_lowercase core.str.Str.as_bytes core.str.Str.is_empty
  ct_hex.nibble)
readonly RELATIVE_SOURCES=true
# The crate has no target cfg, but Charon fixes `write_chunk`'s size-line buffer, `HEX_PLACES + 2`
# octets, at the host's `usize::BITS`. The 32-bit targets (wasm32, armv7, i686) take this
# extraction of it, whose buffer is 10 octets; the rest of the crate is the same on every target.
# Its two std externals resolve to the host's definitions in Http1/FunsExternal.lean.
readonly EXTRACTIONS=(Wasm32)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_START_FROM=(crate::request::write_chunk)
readonly Wasm32_EXTERNAL_TYPES=()
readonly Wasm32_EXTERNAL_FUNS=(Shared0Slice.Insts.CoreDefaultDefault.default
  core.option.Option.unwrap_or_default)

lean_check "$@"
