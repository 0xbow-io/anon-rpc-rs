#!/usr/bin/env bash
# anon-rpc-nox's Lean development, through the workspace's check (lean/harness/check.sh names the
# pinned stack). `./check.sh --regen` rewrites the extraction.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=AnonRpcNox
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::tunnel::receive::place
  crate::bincode::Reader::versioned crate::bincode::Reader::bytes crate::bincode::Reader::string
  crate::bincode::Reader::bool crate::bincode::Reader::option crate::bincode::Reader::u16
  crate::bincode::Reader::u32 crate::bincode::Reader::u64 crate::bincode::Reader::variant
  crate::bincode::Reader::finish crate::bincode::Reader::finish_zero_padded
    crate::payload::encode_request crate::payload::decode_tunnel_request
  crate::payload::encode_reply crate::payload::decode_tunnel_reply
  crate::payload::encode_forward_fragment crate::payload::decode_padded_relayer
  crate::payload::encode_service_response crate::payload::decode_service_response
  crate::claim::read_batch crate::claim::Batch::next_item
  crate::surb::unpadded_len crate::sphinx::relay_routing crate::sphinx::final_routing
  crate::sphinx::filler
  crate::abi::decode_profile crate::abi::encode_profile crate::abi::decode_u8
  crate::abi::decode_u64 crate::abi::decode_bytes32
  crate::route::choose_exit crate::route::choose_gateway)
readonly CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}' --opaque crate::rng
  --opaque crate::primitives::sha256_two --opaque crate::primitives::chacha20_xor
  --opaque crate::sphinx::derive_keys --opaque crate::tunnel::receive::append
  --opaque crate::topology::https_host --opaque crate::surb::node::_::decode
  --opaque blake3 --opaque chacha20_poly1305 --opaque ct_choice --opaque ct_wipe
  --opaque curve25519 --opaque ecc_field --opaque keccak_kmac --opaque sha2_hmac --opaque x25519)
readonly CARGO_ARGS=(--lib --features node)
readonly EXTERNAL_TYPES=(alloc.collections.vec_deque.VecDeque core.str.error.Utf8Error ecc_field.element.Fe ecc_field.modulus.Modulus rng.Drbg)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe Shared0Slice.Insts.CoreDefaultDefault.default Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand Slice.Insts.CoreSliceSlicePattern.as_slice U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from U8.Insts.CoreOpsBitBitXorAssignShared0U8.bitxor_assign Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from alloc.collections.vec_deque.VecDeque.len alloc.string.String.Insts.CoreConvertFromShared0Str.from alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.as_bytes alloc.vec.Vec.Insts.CoreDefaultDefault.default alloc.vec.Vec.swap_remove core.bool.Bool.then_some core.num.Usize.wrapping_neg core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.and_then core.option.Option.unwrap_or_default core.result.Result.ok core.slice.Slice.first core.slice.Slice.split_first core.slice.Slice.strip_prefix core.str.Str.as_bytes core.str.Str.len core.str.converts.from_utf8 ct_wipe.wipe.Wipe.Blanket.wipe ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS ecc_field.wipe.Fe.wipe primitives.chacha20_xor rng.Drbg.below sphinx.derive_keys surb.node.Surb.decode topology.https_host tunnel.receive.append)
readonly RELATIVE_SOURCES=true

lean_check "$@"
