#!/usr/bin/env bash
# anon-rpc-nym's Lean development: the Charon and Aeneas extraction of the LtHash16 lanes, the
# ICS-23 existence proof fold, fragment ids, the fragment split and reassembly, Sphinx payload
# framing and header assembly, lateness stamps and the address codecs; specifications written from
# the upstream formats, the proofs that the extracted functions meet them, and the axiom list,
# through the workspace's check (lean/harness/check.sh names the pinned stack).
# `./check.sh --regen` rewrites the extraction.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=AnonRpcNym
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::dir::lthash::LtHash16::from_bytes crate::dir::lthash::LtHash16::to_bytes
  crate::dir::lthash::LtHash16::add_expanded crate::dir::ics23::existence_root
  crate::dir::ics23::verify_existence crate::fragment::FragmentId::bytes
  crate::fragment::FragmentId::from_bytes crate::fragment::pieces crate::fragment::padding_left
  crate::fragment::split crate::fragment::Reassembly::insert crate::sphinx::frame_payload
  crate::sphinx::unpad crate::sphinx::header crate::lateness::stamp crate::lateness::since
  crate::address::Recipient::from_bytes crate::address::Recipient::matches
  crate::address::node_address crate::address::trimmed)
# No extracted function calls the derived `Debug` impls. The generator in `rng` is opaque: its
# state is ChaCha20 output from another crate. The keystream, SHA-256, HKDF and HMAC behind
# `crypt::stream`, `dir::hash::sha256`, `sphinx::expand` and `sphinx::hmac_sha256` are opaque,
# and so are the other crates, whose own extractions prove them.
readonly CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}' --opaque crate::rng
  --opaque crate::crypt::stream --opaque crate::lioness --opaque crate::dir::hash::sha256
  --opaque crate::sphinx::hmac_sha256 --opaque crate::sphinx::expand --opaque sha2_hmac
  --opaque hkdf --opaque x25519 --opaque ct_wipe --opaque blake3 --opaque curve25519)
readonly CARGO_ARGS=(--lib)
# AnonRpcNym/TypesExternal.lean declares each.
readonly EXTERNAL_TYPES=(alloc.collections.vec_deque.VecDeque core.net.ip_addr.Ipv4Addr core.net.ip_addr.Ipv6Addr core.net.socket_addr.SocketAddrV4 core.net.socket_addr.SocketAddrV6 rng.Drbg x25519.unclamped.ClampedChain )
# AnonRpcNym/FunsExternal.lean defines each.
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from Mut0Slice.Insts.CoreDefaultDefault.default U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from alloc.collections.vec_deque.VecDeque.contains alloc.collections.vec_deque.VecDeque.len alloc.collections.vec_deque.VecDeque.pop_front alloc.collections.vec_deque.VecDeque.push_back alloc.vec.Vec.swap_remove core.bool.Bool.then_some core.mem.take core.net.ip_addr.Ipv4Addr.octets core.net.ip_addr.Ipv6Addr.octets core.net.socket_addr.SocketAddrV4.ip core.net.socket_addr.SocketAddrV4.port core.net.socket_addr.SocketAddrV6.ip core.net.socket_addr.SocketAddrV6.port core.num.U32.count_ones core.num.Usize.next_multiple_of core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.as_ref core.result.Result.ok core.slice.Slice.copy_within core.slice.Slice.first core.slice.Slice.split_first_chunk core.slice.Slice.split_first_mut crypt.stream ct_wipe.wipe.Wipe.Blanket.wipe dir.hash.sha256 rng.Drbg.array rng.Drbg.fill sphinx.expand sphinx.hmac_sha256 x25519.unclamped.ClampedChain.blind x25519.unclamped.ClampedChain.new x25519.unclamped.ClampedChain.x25519 x25519.x25519_base )
readonly RELATIVE_SOURCES=true

lean_check "$@"
