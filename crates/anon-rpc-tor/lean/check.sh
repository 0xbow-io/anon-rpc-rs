#!/usr/bin/env bash
# anon-rpc-tor's Lean development: the Charon and Aeneas extraction of the pure modules (the wire
# reader, cell framing, the relay header and relay messages, the tor1 relay cell crypto's per-hop
# functions), of the loop-free or bounded-loop functions of path selection (bandwidth weights, the
# Fenwick draw, the timeout arithmetic), and of the directory client's and the document lexer's
# functions that Aeneas can translate; specifications written from torspec and the RFCs it cites,
# the proofs that the extracted functions meet them, the axiom list, and the vector check of the
# models in Parity.lean against the crate, through the workspace's check (lean/harness/check.sh
# names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=AnonRpcTor
CRATE=$(dirname "$LEAN_PACKAGE")
# link.rs, relay.rs, crypt.rs, path selection, dirclient and dir::lex at function granularity: a
# module root would pull in the derived `PartialEq` of `Answer`, whose slice comparison Aeneas can't
# translate, iterator chains, early returns inside loops, which Aeneas leaves out, matches on slice
# patterns, and str patterns (find, strip_prefix, split_once), whose signatures Aeneas can't
# translate.
readonly START_FROM=(crate::wire crate::cell crate::relay::RelayCommand::from_u8
  crate::relay::RelayCell::decode crate::relay::RelayCell::command crate::relay::encode
  crate::relay::Connected::parse crate::relay::end_reason crate::relay::sendme_v1
  crate::relay::parse_sendme crate::relay::parse_extended2 crate::relay::parse_resolved
  crate::relay::extend2 crate::relay::begin crate::crypt::Direction::new
  crate::crypt::Direction::set_digest crate::crypt::Direction::recognize
  crate::crypt::Tor1Layer::new crate::crypt::ClientCrypt::new crate::crypt::ClientCrypt::hops
  crate::crypt::ClientCrypt::push crate::crypt::ClientCrypt::next_hop
  crate::crypt::ClientCrypt::push_virtual crate::path::weights::KindWeights::scaled
  crate::path::weights::KindWeights::max crate::path::weights::KindWeights::for_role
  crate::path::weights::apply crate::path::weights::Weights::weight
  crate::path::weights::bits_upper crate::path::select::lowest_bit
  crate::path::select::Fenwick::find crate::path::select::Fenwick::remove
  crate::path::select::Fenwick::total crate::path::cbt::bucket_center crate::path::cbt::q32
  crate::path::cbt::saturate_ms crate::path::cbt::build_scale
  crate::path::cbt::Action::timeout_scale crate::path::cbt::scaled_ms crate::path::cbt::quantile
  crate::path::cbt::quantile_ln_ratio crate::path::fixed::mul crate::path::fixed::log2
  crate::path::fixed::exp_fraction crate::path::fixed::exp2_scaled crate::path::fixed::ln_ratio
  crate::dirclient::request crate::dirclient::Cursor::newline crate::dirclient::token
  crate::dirclient::is_token crate::dirclient::is_text crate::dirclient::skip_empty_lines
  crate::dir::lex::keyword crate::link::AuthChallenge::parse crate::link::Netinfo::client_body
  crate::link::versions_body crate::link::read_address crate::link::read_cert
  crate::crypt::ClientCrypt::encrypt crate::crypt::ClientCrypt::decrypt
  crate::crypt::ClientCrypt::push_cgo crate::crypt::ClientCrypt::format crate::cgo::CgoLayer::new
  crate::cgo::CgoLayer::originate crate::cgo::CgoLayer::encrypt_outbound
  crate::cgo::CgoLayer::decrypt_inbound crate::cgo::CgoRelayLayer::new
  crate::cgo::CgoRelayLayer::decrypt_outbound crate::cgo::CgoRelayLayer::originate
  crate::cgo::CgoRelayLayer::encrypt_inbound crate::onion::crypt::HsLayer::new
  crate::onion::crypt::HsLayer::originate crate::onion::crypt::HsLayer::decrypt
  crate::link::negotiate crate::link::Certs::parse crate::link::Certs::get crate::link::Certs::only
  crate::link::Certs::iter crate::link::Netinfo::parse crate::link::write_address
  crate::handshake::NtorClient::start crate::handshake::NtorClient::finish
  crate::handshake::FastClient::start crate::handshake::FastClient::finish
  crate::handshake::kdf_tor crate::handshake::hkdf_expand_sha256
  crate::handshake::NtorClient::secret_mac crate::handshake::NtorClient::auth_mac
  crate::handshake::sha3_tweaked crate::handshake::Ntor3Client::secret_hash
  crate::handshake::Ntor3Client::auth_hash crate::handshake::encap_len
  crate::handshake::Ntor3Client::start crate::handshake::Ntor3Client::finish
  crate::handshake::message_kdf crate::handshake::final_keys crate::onion::ntor::hs_mac
  crate::onion::ntor::padded_len crate::onion::ntor::HsNtorClient::start
  crate::onion::ntor::HsNtorClient::public_key crate::onion::ntor::HsNtorClient::intro_keys
  crate::onion::ntor::HsNtorClient::encrypt crate::onion::ntor::HsNtorSent::finish
  crate::onion::ntor::keyed crate::onion::ntor::HsNtorClient::secret_mac
  crate::onion::ntor::HsNtorClient::auth_mac crate::cert::EdCert::parse
  crate::cert::EdCert::of_type crate::cert::EdCert::signer crate::cert::EdCert::verify
  crate::cert::EdCert::expires_s crate::cert::read_extensions crate::cert::read_extension
  crate::cert::RsaCrossCert::parse crate::cert::RsaCrossCert::digest
  crate::cert::RsaCrossCert::expires_s crate::channel::verify crate::channel::timely
  crate::channel::rsa_identity_key crate::channel::rsa_subject_key crate::channel::rsa_numbers
  crate::channel::Skew::from_handshake crate::channel::Skew::magnitude_ms crate::channel::expect
  crate::channel::AwaitVersions::on_versions crate::channel::AwaitCerts::on_certs
  crate::channel::AwaitChallenge::on_challenge crate::channel::AwaitNetinfo::on_netinfo
  crate::onion::keys::TimePeriod::at crate::onion::keys::TimePeriod::length_s
  crate::onion::keys::TimePeriod::start_s crate::onion::keys::TimePeriod::end_s
  crate::onion::keys::blinding_factor crate::onion::keys::blind crate::onion::keys::subcredential
  crate::link::next_of_type crate::dir::lex::Lexer::new crate::dir::lex::Lexer::next_item
  crate::dir::lex::Lexer::object crate::dir::lex::Lexer::take_line crate::dir::lex::Lexer::rest
  crate::dir::lex::Lexer::position crate::dir::lex::Lexer::text_since
  crate::dir::lex::Lexer::peek_keyword crate::dir::lex::Item::keyword
  crate::dir::lex::Item::has_object crate::dir::lex::Item::args
  crate::dir::lex::Item::keyword_and_separator crate::dir::lex::delimiter
  crate::dir::lex::has_prefix crate::dir::lex::has_suffix crate::dir::lex::take_document
  crate::dir::lex::parse_single crate::dir::lex::section crate::dir::lex::repeated
  crate::dir::args::next crate::dir::args::parse crate::dir::args::no_extra
  crate::dir::args::no_object crate::dir::args::object crate::dir::args::object_bytes
  crate::dir::args::fingerprint crate::dir::args::is_hex_bytes crate::dir::args::b64_fixed
  crate::dir::args::b64_unpadded_fixed crate::dir::args::param_values crate::dir::args::Params::get
  crate::dir::args::Params::parse crate::dir::time::parse crate::dir::protover::Protocols::parse
  crate::dir::protover::Protocols::supports crate::dir::protover::Protocols::known_mask
  crate::dir::der crate::dir::authcert crate::dir::microdesc::Microdesc::parse
  crate::dir::microdesc::microdescs crate::dir::microdesc::microdesc_digest
  crate::dir::consensus::Consensus::parse crate::dir::consensus::Consensus::verify
  crate::dir::consensus::Consensus::verify_signatures_by
  crate::dir::consensus::Consensus::check_lifetime crate::dir::consensus::Lifetime::parse
  crate::onion::address::OnionAddress::parse crate::onion::address::OnionAddress::from_host
  crate::onion::address::OnionAddress::checksum crate::onion::address::OnionAddress::to_name
  crate::onion::desc::fetch_path crate::onion::desc::desc_len_max crate::onion::desc::decode
  crate::onion::desc::decode_within crate::onion::desc::Outer::parse
  crate::onion::desc::Outer::verify crate::onion::desc::VerifiedOuter::decrypt
  crate::onion::desc::Middle::parse crate::onion::desc::Middle::decrypt
  crate::onion::inner::Inner::parse crate::onion::inner::Inner::certs_verify
  crate::path::random::weighted_index crate::path::select::Fenwick::new crate::dirclient::controls
  crate::dirclient::parse_head crate::dirclient::read_head crate::circuit::parse_created2
  crate::circuit::extensions_well_formed crate::circuit::Ntor3Request::of
  crate::circuit::Ntor3Request::message crate::circuit::hop_format
  crate::circuit::relay_supports_cgo crate::congestion::bucket crate::congestion::fixed
  crate::congestion::flow::bytes_per_s crate::congestion::flow::encode_kilobytes
  crate::congestion::flow::encode_xoff crate::congestion::flow::xon_kilobytes
  crate::congestion::flow::parse_xoff crate::congestion::flow::Mitigation::new
  crate::congestion::flow::Mitigation::xon_received
  crate::congestion::flow::Mitigation::xoff_received crate::congestion::flow::StreamFlow::new
  crate::congestion::flow::StreamFlow::uses_xon_xoff
  crate::congestion::flow::StreamFlow::send_window_cells
  crate::congestion::flow::StreamFlow::drain_rate_wanted crate::congestion::flow::StreamFlow::admit
  crate::congestion::flow::StreamFlow::can_send_data crate::congestion::flow::StreamFlow::data_sent
  crate::congestion::flow::StreamFlow::data_received
  crate::congestion::flow::StreamFlow::sendme_received
  crate::congestion::flow::StreamFlow::xon_received
  crate::congestion::flow::StreamFlow::xoff_received
  crate::congestion::flow::StreamFlow::maybe_xoff
  crate::congestion::flow::StreamFlow::drain_kilobytes crate::congestion::negotiate
  crate::congestion::rtt crate::congestion::sendme crate::congestion::vegas
  crate::congestion::window crate::congestion::CongestionControl::new
  crate::congestion::CongestionControl::uses_stream_sendme
  crate::congestion::CongestionControl::can_send crate::congestion::CongestionControl::data_sent
  crate::congestion::CongestionControl::data_received
  crate::congestion::CongestionControl::sendme_received
  crate::congestion::CongestionControl::expected crate::congestion::CongestionControl::fixed
  crate::congestion::CongestionControl::vegas crate::congestion::params::CircuitParams::new
  crate::congestion::params::CircuitParams::use_fixed_window
  crate::congestion::params::CircuitParams::congestion_control
  crate::congestion::params::CircuitParams::set_sendme_inc
  crate::congestion::params::NetParams::DEFAULTS crate::circuit::extended2_allowed
  crate::circuit::Circuit::finish crate::circuit::Circuit::send_on
  crate::circuit::Circuit::on_relay)
# No extracted function calls the derived `Debug` impls. The generator in `rng` is opaque: its
# state is AES and SHAKE256 from other crates, and `relay::encode` only asks it for padding. The
# other crates are opaque here and come from their own extractions, which prove them. The wire
# module's buffer helpers only hand back a drained buffer's capacity, which the Lean model of `Vec`
# and `VecDeque` doesn't have, so they stay out. The crate's own opaque functions are the ones
# Aeneas can't translate (str patterns, iterator chains, slices of slices); each has a hand
# definition in its group's AnonRpcTor/External module. `dir::args::insert_at` is opaque because the
# pinned Aeneas library's `Vec.insert` fails at an index equal to the length, where Rust appends.
readonly CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}' --exclude crate::wire::release
  --exclude crate::wire::release_deque --exclude crate::wire::BUFFER_KEPT_LEN_MAX
  --opaque crate::rng --opaque sha1 --opaque aes_gcm --opaque ct_choice --opaque ed25519
  --opaque rsa_verify --opaque sha2_hmac --opaque x25519 --opaque keccak_kmac --opaque ct_wipe
  --opaque ct_base64 --opaque x509_verify --opaque tls_client --opaque curve25519
  --opaque ecc_field --opaque inflate_decoder --opaque zstd_decoder
  --opaque crate::onion::crypt::xor_into --opaque crate::dir::lex::newline_from
  --opaque crate::dir::consensus::has_whitespace
  --opaque crate::dir::consensus::trim_whitespace_start
  --opaque crate::dir::consensus::router_lines --opaque crate::dir::authority::v3idents
  --opaque crate::dir::args::base64_standard --opaque crate::dir::args::base64_unpadded
  --opaque crate::target::is_hostname --opaque crate::onion::rules::object_base64
  --opaque crate::onion::inner::names_distinct --opaque crate::onion::desc::base64_unpadded
  --opaque crate::onion::address::base32_values --opaque crate::onion::address::last_dot
  --include crate::rng::RetriesExhausted --opaque crate::dirclient::text_len
  --include x509_verify::reader::Element --opaque 'core::array::{impl core::fmt::Debug for _}'
  --opaque 'core::fmt::num::{impl core::fmt::Debug for _}' --opaque crate::onion::ntor::hs_mac
  --opaque crate::handshake::macs_equal --opaque crate::dir::args::insert_at)
readonly CARGO_ARGS=(--lib)
# AnonRpcTor/TypesExternal.lean and the AnonRpcTor/External/*Types.lean modules it imports declare
# each.
readonly EXTERNAL_TYPES=(aes_gcm.block.Aes128Dec aes_gcm.block.Aes128Enc aes_gcm.ctr.Ctr
  aes_gcm.polyval.Uhf alloc.collections.btree.set.BTreeSet alloc.collections.vec_deque.VecDeque
  core.net.ip_addr.Ipv4Addr core.net.ip_addr.Ipv6Addr core.net.parser.AddrParseError
  core.net.socket_addr.SocketAddrV4 core.net.socket_addr.SocketAddrV6 core.num.error.ParseIntError
  core.str.error.Utf8Error ct_base64.Error ct_choice.choice.Choice ecc_25519.edwards.EdwardsPoint
  ecc_field.dit.dit_state.Guard ecc_field.element.Fe ed25519.Error keccak_kmac.fips202.Sha3_256
  keccak_kmac.fips202.Shake256 keccak_kmac.sponge.Domain keccak_kmac.sponge.Squeezing rng.Drbg
  rsa_verify.public_key.KeyError rsa_verify.public_key.PublicKey rsa_verify.verify.Refusal
  sha1.Sha1 sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256 x509_verify.der.BitString
  x509_verify.der.DerError x509_verify.der.Tag x509_verify.error.Error x509_verify.reader.Reader)
# AnonRpcTor/FunsExternal.lean and the AnonRpcTor/External modules it imports, one per group of
# functions, define each as the Rust documents it; ct-choice's come from its
# own extraction (libs/ct/lean), and sha1's and aes_gcm's follow the abstract hash and keystream
# of AnonRpcTor/TypesExternal.lean.
readonly EXTERNAL_FUNS=(Array.Insts.CoreCmpPartialOrdArray.ge
  Array.Insts.CoreConvertTryFromVecVec.try_from Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  Array.Insts.Ct_wipeWipeWipe.wipe Bool.Insts.CoreCmpPartialEqBool.ne
  Char.Insts.CoreConvertFromU8.from I32.Insts.CoreStrTraitsFromStrParseIntError.from_str
  I64.Insts.CoreConvertFromU32.from I64.Insts.CoreConvertFromU8.from
  I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from Pair.Insts.CoreCmpPartialEqPair.eq
  Pair.Insts.CoreCmpPartialEqPair.ne Shared0A.Insts.CoreCmpOrd.cmp
  Shared0Slice.Insts.CoreCmpPartialEqArray.ne Shared0Slice.Insts.CoreDefaultDefault.default
  Shared0Str.Insts.CoreDefaultDefault.default Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand
  Slice.Insts.CoreCmpPartialEqArray.eq Slice.Insts.CoreCmpPartialEqArray.ne
  Slice.Insts.Ct_choiceTraitsCtEq.ct_difference Str.Insts.CoreCmpOrd.cmp
  Str.Insts.CoreCmpPartialEqStr.eq Str.Insts.CoreCmpPartialOrdStr.partial_cmp
  U16.Insts.CoreConvertTryFromI32TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U16.Insts.CoreStrTraitsFromStrParseIntError.from_str
  U32.Insts.CoreConvertTryFromI32TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U32.Insts.CoreStrTraitsFromStrParseIntError.from_str
  U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U64.Insts.CoreStrTraitsFromStrParseIntError.from_str
  U8.Insts.CoreConvertTryFromI32TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreStrTraitsFromStrParseIntError.from_str U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from aes_gcm.block.Aes128Dec.decrypt
  aes_gcm.block.Aes128Dec.new aes_gcm.block.Aes128Enc.encrypt aes_gcm.block.Aes128Enc.new
  aes_gcm.ctr.Ctr.apply aes_gcm.ctr.Ctr.restart aes_gcm.ctr.Ctr11.new aes_gcm.ctr.Ctr15.new
  aes_gcm.polyval.Uhf.hash_one aes_gcm.polyval.Uhf.hash_padded aes_gcm.polyval.Uhf.new
  alloc.collections.btree.set.BTreeSet.insert alloc.collections.btree.set.BTreeSet.len
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
  alloc.collections.btree.set.BTreeSetTGlobal.new
  alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone
  alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
  alloc.collections.vec_deque.VecDeque.front alloc.collections.vec_deque.VecDeque.is_empty
  alloc.collections.vec_deque.VecDeque.len alloc.collections.vec_deque.VecDeque.pop_front
  alloc.collections.vec_deque.VecDeque.push_back
  alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.into_bytes
  alloc.string.String.new alloc.string.String.push alloc.string.String.push_str
  alloc.string.String.with_capacity alloc.vec.Vec.Insts.CoreDefaultDefault.default
  alloc.vec.Vec.remove alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate core.bool.Bool.then_some
  core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
  core.iter.traits.iterator.Iterator.position.default
  core.iter.traits.iterator.Iterator.rposition.default core.mem.take
  core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
  core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
  core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
  core.net.socket_addr.SocketAddrV4.Insts.CoreCloneClone.clone
  core.net.socket_addr.SocketAddrV4.Insts.CoreCmpPartialEqSocketAddrV4.eq
  core.net.socket_addr.SocketAddrV4.Insts.CoreStrTraitsFromStrAddrParseError.from_str
  core.num.I64.div_euclid core.num.I64.rem_euclid core.num.U128.saturating_mul
  core.num.U32.count_ones core.num.U32.saturating_div core.num.U32.saturating_mul
  core.num.U64.from_ne_bytes core.num.U64.ilog2 core.num.U64.saturating_mul
  core.num.U64.wrapping_neg core.num.U8.abs_diff core.num.U8.is_ascii_alphanumeric
  core.num.U8.is_ascii_digit core.num.Usize.ilog2 core.num.Usize.wrapping_neg
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.ops.range.RangeInclusive.contains
  core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get
  core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_mut
  core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked
  core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut
  core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index
  core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index_mut
  core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  core.option.Option.Insts.CoreCloneClone.clone
  core.option.Option.Insts.CoreCmpEq.assert_fields_are_eq core.option.Option.Insts.CoreCmpOrd.cmp
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
  core.option.Option.Insts.CoreDefaultDefault.default
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.and_then
  core.option.Option.as_mut core.option.Option.filter core.option.Option.is_none_or
  core.option.Option.map_or core.option.Option.or core.option.Option.replace
  core.option.Option.unwrap_or_default core.option.OptionOption.flatten
  core.option.OptionShared0T.copied core.result.Result.err core.result.Result.is_err
  core.result.Result.is_ok_and core.result.Result.map_or core.result.Result.ok
  core.slice.Slice.as_chunks core.slice.Slice.ends_with core.slice.Slice.first
  core.slice.Slice.first_chunk core.slice.Slice.first_chunk_mut core.slice.Slice.first_mut
  core.slice.Slice.last core.slice.Slice.last_mut core.slice.Slice.split_at_checked
  core.slice.Slice.split_first core.slice.Slice.split_first_chunk
  core.slice.Slice.split_first_chunk_mut core.slice.Slice.split_first_mut
  core.slice.Slice.split_last_chunk core.slice.ascii.SliceU8.eq_ignore_ascii_case
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition core.str.Str.as_bytes
  core.str.Str.get core.str.Str.is_empty core.str.Str.len core.str.Str.parse
  core.str.converts.from_utf8 ct_base64.decode_padding_optional ct_choice.choice.Choice.and
  ct_choice.choice.Choice.to_bool ct_choice.traits.CtEq.ct_eq.default
  ct_wipe.wipe.Wipe.Blanket.wipe dir.args.base64_standard dir.args.base64_unpadded
  dir.args.insert_at dir.authority.v3idents dir.consensus.has_whitespace dir.consensus.router_lines
  dir.consensus.trim_whitespace_start dir.lex.newline_from dirclient.text_len
  ecc_25519.edwards.EdwardsPoint.compress ecc_25519.edwards.EdwardsPoint.decompress
  ecc_25519.edwards.EdwardsPoint.mul ecc_25519.field.FieldElement.invert
  ecc_25519.field.FieldElement.is_zero ecc_25519.field.radix51.FieldElement.ONE
  ecc_25519.field.radix51.FieldElement.add ecc_25519.field.radix51.FieldElement.from_bytes
  ecc_25519.field.radix51.FieldElement.mul ecc_25519.field.radix51.FieldElement.sub
  ecc_25519.field.radix51.FieldElement.to_bytes ecc_25519.scalar.from_bytes_reduced
  ecc_25519.scalar.to_bytes ecc_field.dit.dit_state.Guard.set ed25519.verify_strict
  handshake.macs_equal keccak_kmac.fips202.SHA3_256_RATE keccak_kmac.fips202.Sha3_256.finalize
  keccak_kmac.fips202.Sha3_256.new keccak_kmac.fips202.Sha3_256.update
  keccak_kmac.fips202.Shake256.finalize keccak_kmac.fips202.Shake256.new
  keccak_kmac.fips202.Shake256.update keccak_kmac.permutation.keccak_f1600
  keccak_kmac.sponge.Domain.SHA3 keccak_kmac.sponge.Domain.byte
  keccak_kmac.sponge.Squeezing.squeeze onion.address.base32_values onion.address.last_dot
  onion.crypt.xor_into onion.desc.base64_unpadded onion.inner.names_distinct onion.ntor.hs_mac
  onion.rules.object_base64 rng.Drbg.array rng.Drbg.fill_padding
  rsa_verify.public_key.PublicKey.new rsa_verify.verify.verify_pkcs1v15_unprefixed
  sha1.Sha1.Insts.CoreCloneClone.clone sha1.Sha1.finalize sha1.Sha1.update sha1.sha1
  sha2_hmac.hmac.Hmac.finalize sha2_hmac.hmac.Hmac.new sha2_hmac.hmac.Hmac.update
  sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
  sha2_hmac.sha256.Sha256.finalize sha2_hmac.sha256.Sha256.new sha2_hmac.sha256.Sha256.update
  sha2_hmac.sha256.sha256 target.is_hostname x25519.is_contributory x25519.x25519
  x25519.x25519_base x509_verify.der.BIT_STRING x509_verify.der.BitString.octets
  x509_verify.der.INTEGER x509_verify.der.OID x509_verify.der.SEQUENCE
  x509_verify.der.decode_bit_string x509_verify.reader.Reader.any x509_verify.reader.Reader.element
  x509_verify.reader.Reader.finish x509_verify.reader.Reader.new)
readonly RELATIVE_SOURCES=true

# The Android aarch64 extraction (aarch64-linux-android, whose only target feature is `neon`): the
# crate has no `#[cfg]`, and the Android build differs from the host's only in aes-gcm, whose block
# ciphers and counter mode choose their engine at run time there. So its code is the host's under
# the namespace `anon_rpc_tor.android`, and every type is the host's but the 13 that hold aes-gcm's
# `Ctr`, `Aes128Enc` or `Aes128Dec` (cgo's `Encrypt`, `Decrypt`, `Prf`, `Uiv`, `CgoState`,
# `CgoLayer` and `CgoRelayLayer`, both `Direction`s, `HsLayer`, `Tor1Layer`, `ClientCrypt` and
# `Circuit`). AnonRpcTor/Android's externals bind aes-gcm's eight block cipher and counter mode
# functions to that crate's Android extraction; every other name resolves to the host's.
# AnonRpcTor/Android/Proofs/Carried.lean carries the host's proofs (TlsTarget.carryOver). sha1's
# default `std` feature needs `std`, so cargo builds it from rust-src too.
readonly EXTRACTIONS=(Android X86 Armv7 I686 Wasm32)
readonly Android_TARGET=aarch64-linux-android
readonly Android_BUILD_STD=core,alloc,std
readonly Android_START_FROM=("${START_FROM[@]}")
readonly Android_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Android_HOST_TYPES=(cell.CellError cell.Command cell.RawCell cert.CertError cert.CertType
  cert.CrossCertError cert.EdCert cert.EdCert.verify.closure cert.RsaCrossCert
  cert.read_extension.closure cgo.Et cgo.EtDirection channel.AwaitCerts channel.AwaitChallenge
  channel.AwaitNetinfo channel.AwaitVersions channel.ChannelError channel.Clock channel.Opened
  channel.RelayIds channel.Skew channel.Target channel.rsa_numbers.closure
  channel.rsa_numbers.closure_1 channel.rsa_numbers.closure_2 channel.rsa_numbers.closure_3
  channel.rsa_numbers.closure_4 channel.verify.closure channel.verify.closure_1
  channel.verify.closure_2 channel.verify.closure_3 circuit.CircuitError circuit.HopKey
  circuit.Inbound circuit.Ntor3Request circuit.Pending circuit.length_prefixed.closure
  circuit.length_prefixed.closure_1 congestion.CcError congestion.CongestionControl
  congestion.CongestionControl.sendme_received.closure congestion.Window congestion.bucket.Admission
  congestion.bucket.NeverEnoughTokens congestion.bucket.TokenBucket congestion.fixed.FixedWindow
  congestion.fixed.RecvWindow congestion.fixed.SendWindow congestion.fixed.WindowError
  congestion.flow.FlowError congestion.flow.LastSignal congestion.flow.Mitigation
  congestion.flow.Mode congestion.flow.StreamFlow congestion.flow.StreamFlow.sendme_received.closure
  congestion.flow.StreamFlow.sendme_received.closure_1 congestion.flow.XonXoff
  congestion.flow.parse_xoff.closure congestion.flow.xon_kilobytes.closure
  congestion.flow.xon_kilobytes.closure_1 congestion.negotiate.NegotiationError
  congestion.negotiate.accept_reply.closure congestion.negotiate.cc_response.closure
  congestion.negotiate.cc_response.closure_1 congestion.negotiate.cc_response.closure_2
  congestion.negotiate.cc_response.closure_3 congestion.params.Algorithm
  congestion.params.CircuitParams congestion.params.CwndParams congestion.params.FlowParams
  congestion.params.NetParams congestion.params.PathKind congestion.params.Range
  congestion.params.RttParams congestion.params.VegasParams congestion.rtt.ClockStall
  congestion.rtt.Rtt congestion.rtt.Rtt.is_clock_stalled.closure congestion.sendme.ExpectedSendmes
  congestion.sendme.SendmeError congestion.vegas.Signals congestion.vegas.Vegas
  congestion.vegas.Vegas.update_bdp.closure congestion.vegas.Vegas.update_bdp.closure_1
  congestion.window.Cwnd core.alloc.AllocatorClone core.marker.PhantomData core.net.ip_addr.IpAddr
  core.net.socket_addr.SocketAddr core.ops.range.RangeToInclusive core.str.traits.FromStr
  crypt.CryptError crypt.SendmeTag ct_choice.traits.CtEq ct_wipe.wipe.Plain ct_wipe.wipe.Wipe
  dir.ParseError dir.VerifyError dir.args.Arguments dir.args.Class dir.args.Entry dir.args.Equal
  dir.args.PairParser dir.args.Pairs dir.args.Params dir.args.Pieces dir.args.Probe dir.args.Visit
  dir.authcert.AuthCert dir.authcert.Certification dir.authcert.Fields dir.authcert.VerifiedAuthCert
  dir.consensus.AlgorithmProbe dir.consensus.Authority dir.consensus.AuthorityItems
  dir.consensus.AuthoritySection dir.consensus.Body dir.consensus.CertProbe dir.consensus.Consensus
  dir.consensus.Counter dir.consensus.DigestAlgorithm dir.consensus.Digests dir.consensus.DirSource
  dir.consensus.Flags dir.consensus.FooterItems dir.consensus.Header dir.consensus.Lifetime
  dir.consensus.RouterItems dir.consensus.RouterScan dir.consensus.RouterStatus
  dir.consensus.Routers dir.consensus.SharedRandom dir.consensus.Signature dir.consensus.Signatures
  dir.consensus.VersionParser dir.consensus.Weight dir.der.RsaPublicKey dir.lex.Args
  dir.lex.Document dir.lex.Documents dir.lex.Item dir.lex.Lexer dir.lex.Netdoc dir.lex.Object
  dir.lex.Repeated dir.lex.Section dir.lex.Skip dir.lex.keyword.closure dir.microdesc.FamilyId
  dir.microdesc.FamilyIds dir.microdesc.Fields dir.microdesc.Microdesc dir.microdesc.PortPolicy
  dir.microdesc.Ranges dir.protover.Entries dir.protover.ProtoKind dir.protover.Protocols
  dir.protover.ProtocolsError dir.protover.Ranges dir.protover.Strictness dir.time.InvalidTime
  dirclient.Cursor dirclient.Cursor.skip_blanks.closure dirclient.Cursor.take_digits.closure
  dirclient.Cursor.take_token.closure dirclient.Cursor.take_version.closure dirclient.Head
  dirclient.HeadError dirclient.Line dirclient.Step dirclient.parse_head.closure
  dirclient.status_line.closure dirclient.trimmed_len.closure ecc_25519.field.FieldElement
  ecc_25519.scalar.Order handshake.FastClient handshake.FastClient.finish.closure
  handshake.FastClient.finish.closure_1 handshake.HandshakeError handshake.Ntor3Client
  handshake.Ntor3Client.finish.closure handshake.Ntor3Client.finish.closure_1 handshake.Ntor3Key
  handshake.NtorClient handshake.NtorClient.finish.closure handshake.NtorClient.finish.closure_1
  handshake.NtorKey link.AuthChallenge link.CertEntry link.CertIter link.Certs link.LinkError
  link.NetAddress link.Netinfo link.negotiate.closure link.read_address.closure
  link.read_address.closure_1 onion.address.AddressError onion.address.OnionAddress
  onion.crypt.RunningSha3 onion.desc.DescError onion.desc.Descriptor onion.desc.Layer
  onion.desc.Middle onion.desc.Outer onion.desc.Outer.verify.closure onion.desc.VerifiedOuter
  onion.desc.desc_len_max.closure onion.inner.Certified onion.inner.Collected
  onion.inner.Collected.signer.closure onion.inner.Header onion.inner.Inner onion.inner.Intro
  onion.inner.IntroPoint onion.inner.Ntor onion.inner.Parser onion.inner.Pow
  onion.inner.flow_control.closure onion.inner.flow_control.closure_1
  onion.inner.link_specifiers.closure onion.inner.point.closure onion.keys.BlindError
  onion.keys.Blinded onion.keys.PeriodError onion.keys.TimePeriod onion.keys.TimePeriod.at.closure
  onion.keys.TimePeriod.at.closure_1 onion.ntor.HsNtorClient onion.ntor.HsNtorSent
  onion.ntor.HsNtorSent.finish.closure onion.ntor.HsNtorSent.finish.closure_1 onion.ntor.NtorError
  onion.ntor.ServiceKeys onion.rules.Item onion.rules.Items onion.rules.NetdocError
  onion.rules.Object onion.rules.ObjectRule onion.rules.Rule onion.rules.Section onion.rules.Span
  onion.rules.Words path.cbt.Action path.cbt.quantile.closure path.random.WeightError
  path.relay.Bandwidth path.relay.Flags path.relay.Microdesc path.relay.PolicySpan path.relay.Relay
  path.relay.Span path.select.Fenwick path.weights.BandwidthFn path.weights.KindWeights
  path.weights.WeightRole path.weights.Weights relay.Address relay.Answer relay.Connected
  relay.LinkSpecifier relay.LinkSpecifier.write.closure relay.RelayCell relay.RelayCommand
  relay.RelayError relay.RelayFormat relay.StreamIdRule relay.encode_v1.closure
  relay.extend2.closure relay.extend2.closure_1 relay.parse_resolved.closure
  relay.parse_resolved.closure_1 rng.RetriesExhausted sha2_hmac.hash.HashFunction
  sha2_hmac.hash.sealed.Sealed wire.Reader wire.Truncated x509_verify.reader.Element)
readonly Android_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Android_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

# The x86_64 extraction (x86_64-apple-darwin): the host's code, but for ecc-field's DIT guard, the one
# for a target without DIT (`no_dit`). Every library is its own x86_64 extraction
# (AnonRpcTor/X86/TypesExternal.lean and FunsExternal.lean), so the 14 types that hold aes-gcm's
# block ciphers, counter mode or POLYVAL are this extraction's own; every other type is the host's.
# AnonRpcTor/X86/Proofs/Carried.lean carries the host's proofs (TlsTarget.carryOver).
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
X86_HOST_TYPES=()
for type in "${Android_HOST_TYPES[@]}"; do
  [[ "$type" == cgo.Et ]] || X86_HOST_TYPES+=("$type")
done
readonly X86_HOST_TYPES
readonly X86_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]/dit_state/no_dit}")
readonly X86_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")

# The Armv7 extraction (armv7-linux-androideabi): the host's code, but for ecc-field's DIT
# guard, the one for a target without DIT (`no_dit`), and ecc-25519's 32-bit field (`radix25`).
# Every library is its own Armv7 extraction (AnonRpcTor/Armv7/TypesExternal.lean and
# FunsExternal.lean).
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc,std
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
Armv7_HOST_TYPES=()
for type in "${Android_HOST_TYPES[@]}"; do
  [[ "$type" == cgo.Et || "$type" == ecc_25519.field.FieldElement ]] || Armv7_HOST_TYPES+=("$type")
done
readonly Armv7_HOST_TYPES
readonly Armv7_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]/dit_state/no_dit}")
Armv7_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")
readonly Armv7_EXTERNAL_FUNS=("${Armv7_EXTERNAL_FUNS[@]/radix51/radix25}")

# The I686 extraction (i686-linux-android): the host's code, but for ecc-field's DIT
# guard, the one for a target without DIT (`no_dit`), and ecc-25519's 32-bit field (`radix25`).
# Every library is its own I686 extraction (AnonRpcTor/I686/TypesExternal.lean and
# FunsExternal.lean).
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc,std
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
I686_HOST_TYPES=()
for type in "${Android_HOST_TYPES[@]}"; do
  [[ "$type" == cgo.Et || "$type" == ecc_25519.field.FieldElement ]] || I686_HOST_TYPES+=("$type")
done
readonly I686_HOST_TYPES
readonly I686_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]/dit_state/no_dit}")
I686_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")
readonly I686_EXTERNAL_FUNS=("${I686_EXTERNAL_FUNS[@]/radix51/radix25}")

# The Wasm32 extraction (wasm32-unknown-unknown): the host's code, but for ecc-field's DIT
# guard, the one for a target without DIT (`no_dit`), and ecc-25519's 32-bit field (`radix25`).
# Every library is its own Wasm32 extraction (AnonRpcTor/Wasm32/TypesExternal.lean and
# FunsExternal.lean).
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
Wasm32_HOST_TYPES=()
for type in "${Android_HOST_TYPES[@]}"; do
  [[ "$type" == cgo.Et || "$type" == ecc_25519.field.FieldElement ]] || Wasm32_HOST_TYPES+=("$type")
done
readonly Wasm32_HOST_TYPES
readonly Wasm32_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]/dit_state/no_dit}")
Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")
readonly Wasm32_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]/radix51/radix25}")

# Parity.lean runs the Lean models of the code Aeneas can't extract on parity/vectors.txt;
# tests/lean_parity runs the crate on the same vectors. parity/dir.py, parity/link.py,
# parity/path.py, parity/state.py and parity/tor1.py write the vectors of each kind.
readonly PARITY_TEST=(-p anon-rpc-tor --test lean_parity)

lean_check "$@"
