/-
The host's theorems carried over to the wasm32 extraction (`AnonRpcTor.Wasm32.Transport`), over each
primitive's own theorems for wasm32. Every theorem of the host's Audit is listed but the seven that
state what the host's code does without the AES instructions (`*_no_aes`,
`Ntor3.aes256_ctr_panics`): it panics. wasm32's code has no such case, as it falls back to the
bitsliced engine, so those have no wasm32 counterpart.
-/
import AnonRpcTor.Wasm32.Proofs.Lib
import AnonRpcTor.Proofs.AuthPrims
import AnonRpcTor.Proofs.Cbt
import AnonRpcTor.Proofs.Cell
import AnonRpcTor.Proofs.Cert
import AnonRpcTor.Proofs.CgoBytes
import AnonRpcTor.Proofs.CgoClient
import AnonRpcTor.Proofs.CgoEt
import AnonRpcTor.Proofs.CgoHost
import AnonRpcTor.Proofs.CgoLayer
import AnonRpcTor.Proofs.CgoPrf
import AnonRpcTor.Proofs.CgoPrims
import AnonRpcTor.Proofs.CgoSetup
import AnonRpcTor.Proofs.CgoSplit
import AnonRpcTor.Proofs.CgoUiv
import AnonRpcTor.Proofs.Channel
import AnonRpcTor.Proofs.ChannelSpec
import AnonRpcTor.Proofs.Circuit
import AnonRpcTor.Proofs.Crypt
import AnonRpcTor.Proofs.DirArgs
import AnonRpcTor.Proofs.DirCertDigest
import AnonRpcTor.Proofs.DirClient
import AnonRpcTor.Proofs.DirExamples
import AnonRpcTor.Proofs.DirKas
import AnonRpcTor.Proofs.DirLexFrame
import AnonRpcTor.Proofs.DirLexItem
import AnonRpcTor.Proofs.DirMicrodesc
import AnonRpcTor.Proofs.DirMicrodescParse
import AnonRpcTor.Proofs.DirParse
import AnonRpcTor.Proofs.DirRelay
import AnonRpcTor.Proofs.DirSigned
import AnonRpcTor.Proofs.DirVerify
import AnonRpcTor.Proofs.DirAddr
import AnonRpcTor.Proofs.DirPolicy
import AnonRpcTor.Proofs.FlowXon
import AnonRpcTor.Proofs.FlowBucket
import AnonRpcTor.Proofs.Fast
import AnonRpcTor.Proofs.FastFinish
import AnonRpcTor.Proofs.Fenwick
import AnonRpcTor.Proofs.FlowCc
import AnonRpcTor.Proofs.FlowFenwickNew
import AnonRpcTor.Proofs.FlowHead
import AnonRpcTor.Proofs.FlowTextLen
import AnonRpcTor.Proofs.FlowVegas
import AnonRpcTor.Proofs.FlowWeighted
import AnonRpcTor.Proofs.FlowWindow
import AnonRpcTor.Proofs.HsLayer
import AnonRpcTor.Proofs.HsLayerSha3
import AnonRpcTor.Proofs.HsLayerSponge
import AnonRpcTor.Proofs.HsNtor
import AnonRpcTor.Proofs.HsNtorFinish
import AnonRpcTor.Proofs.Lex
import AnonRpcTor.Proofs.LexerOps
import AnonRpcTor.Proofs.Link
import AnonRpcTor.Proofs.Ntor
import AnonRpcTor.Proofs.Ntor3
import AnonRpcTor.Proofs.Ntor3Finish
import AnonRpcTor.Proofs.Ntor3Start
import AnonRpcTor.Proofs.NtorKdf
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Proofs.OnionAddress
import AnonRpcTor.Proofs.OnionAddressRoundTrip
import AnonRpcTor.Proofs.OnionCertified
import AnonRpcTor.Proofs.OnionChecksum
import AnonRpcTor.Proofs.OnionDesc
import AnonRpcTor.Proofs.OnionDescSpec
import AnonRpcTor.Proofs.OnionNetdocItems
import AnonRpcTor.Proofs.OnionNetdocLeaf
import AnonRpcTor.Proofs.OnionOuter
import AnonRpcTor.Proofs.OnionSpan
import AnonRpcTor.Proofs.OnionWords
import AnonRpcTor.Proofs.OnionFields
import AnonRpcTor.Proofs.OnionSection
import AnonRpcTor.Proofs.OnionParse
import AnonRpcTor.Proofs.Relay
import AnonRpcTor.Proofs.Tor1Client
import AnonRpcTor.Proofs.Tor1Examples
import AnonRpcTor.Proofs.Tor1Loops
import AnonRpcTor.Proofs.Tor1Mixed
import AnonRpcTor.Proofs.Tor1Stack
import AnonRpcTor.Proofs.Tor1Virtual
import AnonRpcTor.Proofs.Weights
import AnonRpcTor.Proofs.Wire
import AnonRpcTor.Spec.Cbt
import AnonRpcTor.Spec.Cell
import AnonRpcTor.Spec.Cert
import AnonRpcTor.Spec.Cgo
import AnonRpcTor.Spec.Crypt
import AnonRpcTor.Spec.DirArgs
import AnonRpcTor.Spec.DirClient
import AnonRpcTor.Spec.DirParse
import AnonRpcTor.Spec.DirRelay
import AnonRpcTor.Spec.DirVerify
import AnonRpcTor.Spec.Fast
import AnonRpcTor.Spec.Fenwick
import AnonRpcTor.Spec.FlowVegas
import AnonRpcTor.Spec.FlowWindow
import AnonRpcTor.Spec.Hex
import AnonRpcTor.Spec.HsLayer
import AnonRpcTor.Spec.HsNtor
import AnonRpcTor.Spec.Lex
import AnonRpcTor.Spec.LexerOps
import AnonRpcTor.Spec.Link
import AnonRpcTor.Spec.Ntor
import AnonRpcTor.Spec.Ntor3
import AnonRpcTor.Spec.Octets
import AnonRpcTor.Spec.OnionAddress
import AnonRpcTor.Spec.OnionDesc
import AnonRpcTor.Spec.OnionNetdoc
import AnonRpcTor.Spec.Params
import AnonRpcTor.Spec.Relay
import AnonRpcTor.Spec.State
import AnonRpcTor.Spec.Tor1Mixed
import AnonRpcTor.Spec.Tor1Stack
import AnonRpcTor.Spec.Tor1Virtual
import AnonRpcTor.Spec.Weights
import AnonRpcTor.Proofs.OnionSigned
import AnonRpcTor.Proofs.DirSignedPrefix
import AnonRpcTor.Proofs.DirSignedContig
import AnonRpcTor.Proofs.CcNegotiate
import AnonRpcTor.Proofs.RttUpdate
import AnonRpcTor.Proofs.FlowRejection
import AnonRpcTor.Proofs.HsXorInto
import AnonRpcTor.Proofs.HsNtorIntro
import AnonRpcTor.Proofs.LinkParse
import AnonRpcTor.Proofs.ChannelOpen
import AnonRpcTor.Proofs.Created2
import AnonRpcTor.Proofs.OnionKeys
import AnonRpcTor.Proofs.OnionHost
import AnonRpcTor.Proofs.OnionLayers
import AnonRpcTor.Proofs.OnionInner
import AnonRpcTor.Wasm32.Proofs.OnionInner
import AnonRpcTor.Proofs.OnionInnerParse
import AnonRpcTor.Proofs.OnionDecode
import AnonRpcTor.Proofs.FlowStream
import AnonRpcTor.Proofs.OnionMiddle
import AnonRpcTor.Proofs.DirLifetime
import AnonRpcTor.Proofs.FastStart
import AnonRpcTor.Proofs.DirDocuments
import AnonRpcTor.Proofs.DirMicrodescKeys
import AnonRpcTor.Proofs.DirRouter
import AnonRpcTor.Proofs.OnionInnerTotal
import AnonRpcTor.Proofs.OnionDecodeTotal
import AnonRpcTor.Proofs.KeyWipe
import AnonRpcTor.Proofs.CcParams
import AnonRpcTor.Proofs.GapSpecs
import AnonRpcTor.Proofs.ClientPure
import AnonRpcTor.Proofs.Ntor3Request
import AnonRpcTor.Proofs.FetchPath

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.u8_spec
  AnonRpcTor.Proofs.u16_spec
  AnonRpcTor.Proofs.u32_spec
  AnonRpcTor.Proofs.u64_spec
  AnonRpcTor.Proofs.take_spec
  AnonRpcTor.Proofs.array_spec
  AnonRpcTor.Proofs.rest_spec
  AnonRpcTor.Proofs.decode_total_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.decode_spec
  AnonRpcTor.Proofs.encode_fixed_spec
  AnonRpcTor.Proofs.encode_var_spec
  AnonRpcTor.Proofs.decode_encode_fixed
  AnonRpcTor.Proofs.decode_encode_var
  AnonRpcTor.Spec.frame_prefix_pending
  AnonRpcTor.Spec.frame_append
  AnonRpcTor.Spec.frame_used_le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Spec.accept_allowed
  AnonRpcTor.Proofs.relay_from_u8_eq
  AnonRpcTor.Proofs.relayCmdOf_none_iff
  AnonRpcTor.Proofs.relay_decode_spec
  AnonRpcTor.Proofs.relay_encode_spec
  AnonRpcTor.Proofs.relay_encode_too_long
  AnonRpcTor.Proofs.relay_decode_encode
  AnonRpcTor.Proofs.connected_parse_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.end_reason_spec
  AnonRpcTor.Proofs.sendme_v1_spec
  AnonRpcTor.Proofs.parse_sendme_spec
  AnonRpcTor.Proofs.sendme_round_trip
  AnonRpcTor.Proofs.begin_spec
  AnonRpcTor.Proofs.parse_extended2_spec
  AnonRpcTor.Proofs.parse_resolved_spec
  AnonRpcTor.Proofs.link_write_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.extend2_spec
  AnonRpcTor.Spec.parseRelay_encodeRelay
  AnonRpcTor.Spec.parseConnected_encode
  AnonRpcTor.Spec.parseSendme_encode
  AnonRpcTor.Spec.parseExtended2_encode
  AnonRpcTor.Proofs.weight_spec
  AnonRpcTor.Proofs.weight_plain
  AnonRpcTor.Proofs.weight_dir

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.scaled_spec
  AnonRpcTor.Proofs.scaled_wraps
  AnonRpcTor.Proofs.bits_upper_spec
  AnonRpcTor.Spec.shift_keeps_total
  AnonRpcTor.Spec.drawProbability_smul
  AnonRpcTor.Proofs.find_spec
  AnonRpcTor.Proofs.remove_spec
  AnonRpcTor.Spec.draw_iff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Spec.draw_count
  AnonRpcTor.Spec.query_eq_prefix
  AnonRpcTor.Proofs.bucket_center_spec
  AnonRpcTor.Proofs.timeout_scale_spec
  AnonRpcTor.Proofs.scaled_ms_spec
  AnonRpcTor.Proofs.scaled_ms_build
  AnonRpcTor.Proofs.mul_spec
  AnonRpcTor.Proofs.exp_fraction_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.exp2_scaled_spec
  AnonRpcTor.Proofs.quantile_spec
  AnonRpcTor.Spec.quantile_log2_form
  AnonRpcTor.Spec.invAlpha_log2_form
  AnonRpcTor.Proofs.set_digest_spec
  AnonRpcTor.Proofs.recognize_spec
  AnonRpcTor.Proofs.recognize_set_digest
  AnonRpcTor.Proofs.tor1_layer_new_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.push_spec
  AnonRpcTor.Proofs.has_virtual_spec
  AnonRpcTor.Proofs.push_virtual_spec
  AnonRpcTor.Spec.Tor1.recognize_sealBody
  AnonRpcTor.Spec.Tor1.sealBody_keeps
  AnonRpcTor.Spec.Tor1.peel_wrap
  AnonRpcTor.Proofs.token_spec
  AnonRpcTor.Proofs.is_token_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.is_text_spec
  AnonRpcTor.Proofs.newline_spec
  AnonRpcTor.Proofs.skip_empty_lines_spec
  AnonRpcTor.Proofs.request_spec
  AnonRpcTor.Spec.Http.acceptEncoding_plain
  AnonRpcTor.Spec.Http.codings_anonymized
  AnonRpcTor.Spec.Http.encoding_advertised
  AnonRpcTor.Proofs.keyword_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Spec.Netdoc.keywordOf_keywordLine
  AnonRpcTor.Proofs.read_cert_spec
  AnonRpcTor.Proofs.auth_challenge_parse_spec
  AnonRpcTor.Proofs.read_address_spec
  AnonRpcTor.Proofs.write_address_spec
  AnonRpcTor.Proofs.client_body_spec
  AnonRpcTor.Proofs.read_write_address
  AnonRpcTor.Proofs.versions_body_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Spec.Link.readCert_writeCert
  AnonRpcTor.Spec.Params.fromPairs_inRange
  AnonRpcTor.Proofs.u8CtEq_distinguishes
  AnonRpcTor.Proofs.macs_equal_spec
  AnonRpcTor.Proofs.x25519_spec
  AnonRpcTor.Proofs.x25519_base_spec
  AnonRpcTor.Proofs.is_contributory_spec
  AnonRpcTor.Proofs.sha3_new_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.sha3_update_spec
  AnonRpcTor.Proofs.sha3_finalize_spec
  AnonRpcTor.Proofs.Ntor.secret_mac_spec
  AnonRpcTor.Proofs.Ntor.auth_mac_spec
  AnonRpcTor.Proofs.Ntor.finish_core
  AnonRpcTor.Proofs.Ntor.start_spec
  AnonRpcTor.Proofs.NtorKdf.hkdf_expand_spec
  AnonRpcTor.Proofs.NtorKdf.finish_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.HsNtor.secret_mac_spec
  AnonRpcTor.Proofs.HsNtor.auth_mac_spec
  AnonRpcTor.Proofs.HsNtor.keyed_spec
  AnonRpcTor.Proofs.HsNtorFinish.finish_spec
  AnonRpcTor.Proofs.HsNtorFinish.keyed_mac_spec
  AnonRpcTor.Proofs.Ntor3.secret_hash_spec
  AnonRpcTor.Proofs.Ntor3.auth_hash_spec
  AnonRpcTor.Proofs.Fast.kdf_tor_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Cert.ed_parse_spec
  AnonRpcTor.Proofs.Cert.cross_parse_spec
  AnonRpcTor.Proofs.Cert.ed_parse_vector
  AnonRpcTor.Proofs.Cert.cross_parse_vector
  AnonRpcTor.Proofs.Channel.verify_ok
  AnonRpcTor.Proofs.Dir.sha1_of_spec
  AnonRpcTor.Proofs.Dir.sha256_of_ok
  AnonRpcTor.Proofs.Dir.digests_new_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.rsa_verify_true
  AnonRpcTor.Proofs.Dir.object_bytes_len
  AnonRpcTor.Proofs.Dir.signature_valid_correct
  AnonRpcTor.Proofs.Dir.verify_correct
  AnonRpcTor.Proofs.Dir.identity_ok
  AnonRpcTor.Proofs.Dir.object_verifies_true
  AnonRpcTor.Proofs.Dir.authcert_verify_correct
  AnonRpcTor.Proofs.Dir.check_lifetime_spec
  AnonRpcTor.Proofs.Dir.verify_sound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.authcert_verify_sound
  AnonRpcTor.Spec.Dir.majority_iff
  AnonRpcTor.Proofs.Dir.b64_fixed_some
  AnonRpcTor.Proofs.Dir.router_status_r
  AnonRpcTor.Proofs.Dir.valid_nickname_spec
  AnonRpcTor.Proofs.Dir.microdesc_digest_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.b64_fixed_ok
  AnonRpcTor.Proofs.OnionChecksum.parse_spec
  AnonRpcTor.Proofs.OnionChecksum.checksum_spec
  AnonRpcTor.Proofs.OnionAddressRoundTrip.parse_address
  AnonRpcTor.Proofs.OnionAddressRoundTrip.parse_address_zero
  AnonRpcTor.Proofs.OnionDesc.decrypt_aes_spec
  AnonRpcTor.Proofs.OnionDescSpec.decrypt_encrypt
  AnonRpcTor.Proofs.OnionOuter.verify_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionCertified.certified_ok
  AnonRpcTor.Proofs.Tor1Client.encrypt_spec
  AnonRpcTor.Proofs.Tor1Client.decrypt_spec
  AnonRpcTor.Proofs.Tor1Stack.encrypt_spec
  AnonRpcTor.Proofs.Tor1Stack.decrypt_spec
  AnonRpcTor.Proofs.HsSha3.new_spec
  AnonRpcTor.Proofs.HsSha3.originate_spec
  AnonRpcTor.Proofs.HsSha3.decrypt_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Tor1Virtual.encrypt_spec
  AnonRpcTor.Proofs.Tor1Virtual.decrypt_spec
  AnonRpcTor.Cgo.Host.externals
  AnonRpcTor.Cgo.client_encrypt_cgo
  AnonRpcTor.Cgo.client_decrypt_cgo
  AnonRpcTor.Cgo.client_encrypt_mixed
  AnonRpcTor.Cgo.client_decrypt_mixed
  AnonRpcTor.Cgo.push_cgo_hop_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Cgo.cgo_hop_setup_spec
  AnonRpcTor.Proofs.FlowWeighted.weighted_index_spec
  AnonRpcTor.Proofs.FlowWeighted.weights_total_spec
  AnonRpcTor.Proofs.FlowWeighted.draw_position_spec
  AnonRpcTor.Proofs.FlowWeighted.u64_rejection_inclusive_spec
  AnonRpcTor.Proofs.FenwickNew.new_spec
  AnonRpcTor.Proofs.TextLen.controls_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.TextLen.text_len_spec
  AnonRpcTor.Circuit.send_on_eq
  AnonRpcTor.Circuit.send_on_mixed
  AnonRpcTor.Circuit.on_relay_relay
  AnonRpcTor.Circuit.on_relay_mixed
  AnonRpcTor.Circuit.finish_cgo
  AnonRpcTor.Circuit.finish_ntor3_tor1
  AnonRpcTor.Circuit.finish_ntor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Circuit.finish_fast
  AnonRpcTor.Proofs.Fast.finish_spec
  AnonRpcTor.Proofs.Dir.parse_document_frame
  AnonRpcTor.Proofs.Dir.router_status_frame
  AnonRpcTor.Proofs.Dir.take_line_frame
  AnonRpcTor.Proofs.Dir.object_frame
  AnonRpcTor.Proofs.Ntor3.message_kdf_spec
  AnonRpcTor.Proofs.Ntor3.final_keys_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Ntor3.finish_spec
  AnonRpcTor.Proofs.Channel.verify_spec
  AnonRpcTor.Proofs.Channel.cross_digest_spec
  AnonRpcTor.Proofs.Lexer.new_spec
  AnonRpcTor.Proofs.Lexer.seek_spec
  AnonRpcTor.Proofs.Lexer.position_eq
  AnonRpcTor.Proofs.Lexer.rest_spec
  AnonRpcTor.Proofs.Lexer.peek_line_text_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Lexer.next_line_start_spec
  AnonRpcTor.Proofs.Lexer.take_line_spec
  AnonRpcTor.Proofs.Lexer.newline_from_spec
  AnonRpcTor.Proofs.Lexer.delimiter_spec
  AnonRpcTor.Proofs.Lexer.object_spec
  AnonRpcTor.Proofs.Lexer.strRange_infix
  AnonRpcTor.Proofs.Dir.verify_parsed_correct
  AnonRpcTor.Proofs.Dir.parsed_signed_small

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.consensus_parse_in
  AnonRpcTor.Proofs.Ntor3.start_spec
  AnonRpcTor.Proofs.Ntor3.finish_after_start
  AnonRpcTor.Proofs.Head.read_head_spec
  AnonRpcTor.Proofs.Head.parse_head_spec
  AnonRpcTor.Proofs.Head.status_line_spec
  AnonRpcTor.Proofs.Head.header_spec
  AnonRpcTor.Proofs.Head.line_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Head.fields_loop_spec
  AnonRpcTor.Proofs.Head.fields_spec
  AnonRpcTor.Proofs.Head.trimmed_len_spec
  AnonRpcTor.Proofs.Head.version_any
  AnonRpcTor.Proofs.Head.version_prefix_any
  AnonRpcTor.Spec.FlowWindow.circuit_put_bound
  AnonRpcTor.Proofs.FlowWindow.take_spec
  AnonRpcTor.Proofs.FlowWindow.put_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowWindow.should_record_tag_spec
  AnonRpcTor.Proofs.FlowWindow.recv_data_received_spec
  AnonRpcTor.Proofs.FlowWindow.recv_cells_spec
  AnonRpcTor.Proofs.FlowWindow.send_circuit_spec
  AnonRpcTor.Proofs.FlowWindow.send_stream_spec
  AnonRpcTor.Proofs.FlowWindow.recv_circuit_spec
  AnonRpcTor.Proofs.FlowWindow.recv_stream_spec
  AnonRpcTor.Proofs.FlowWindow.data_sent_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowWindow.sendme_received_spec
  AnonRpcTor.Proofs.FlowWindow.data_received_spec
  AnonRpcTor.Proofs.FlowWindow.validate_spec
  AnonRpcTor.Proofs.FlowWindow.record_spec
  AnonRpcTor.Proofs.FlowVegas.increase_spec
  AnonRpcTor.Proofs.FlowVegas.decrease_spec
  AnonRpcTor.Proofs.FlowVegas.update_rate_spec
  AnonRpcTor.Proofs.FlowVegas.sendme_per_cwnd_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowVegas.ss_inc_spec
  AnonRpcTor.Proofs.FlowVegas.eval_fullness_spec
  AnonRpcTor.Proofs.FlowVegas.can_send_spec
  AnonRpcTor.Proofs.FlowVegas.is_next_cell_sendme_spec
  AnonRpcTor.Proofs.FlowVegas.data_sent_spec
  AnonRpcTor.Proofs.FlowVegas.data_received_spec
  AnonRpcTor.Proofs.FlowVegas.release_acked_spec
  AnonRpcTor.Proofs.FlowVegas.steady_step_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowVegas.slow_start_pair_spec
  AnonRpcTor.Proofs.FlowVegas.slow_start_step_spec
  AnonRpcTor.Proofs.FlowVegas.reset_counters_spec
  AnonRpcTor.Proofs.FlowVegas.note_channel_spec
  AnonRpcTor.Proofs.FlowVegas.update_bdp_spec
  AnonRpcTor.Proofs.FlowVegas.update_block_spec
  AnonRpcTor.Proofs.FlowVegas.sendme_received_spec
  AnonRpcTor.Proofs.Dir.next_item_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.peek_keyword_spec
  AnonRpcTor.Proofs.Dir.text_since_spec
  AnonRpcTor.Proofs.Dir.authcert_parse_signed
  AnonRpcTor.Proofs.Dir.authcert_parse_verify_correct
  AnonRpcTor.Proofs.Dir.parse_document_signed
  AnonRpcTor.Proofs.Dir.next_arg_spec
  AnonRpcTor.Proofs.Dir.args_next_ok
  AnonRpcTor.Proofs.Dir.cnext_item_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.router_status_r_text
  AnonRpcTor.Proofs.Dir.consensus_parse_kas
  AnonRpcTor.Proofs.Lexer.asciiBounded_of_valid
  AnonRpcTor.Proofs.Lexer.asciiBounded_of_from_utf8
  AnonRpcTor.Proofs.OnionNetdoc.separators_end_spec
  AnonRpcTor.Proofs.OnionNetdoc.separator_from_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionNetdoc.keyword_ok_spec
  AnonRpcTor.Proofs.OnionNetdoc.tag_ok_spec
  AnonRpcTor.Proofs.OnionNetdoc.starts_with_spec
  AnonRpcTor.Proofs.OnionNetdoc.object_data_ok_spec
  AnonRpcTor.Proofs.OnionNetdoc.items_new_spec
  AnonRpcTor.Proofs.OnionNetdoc.items_object_spec
  AnonRpcTor.Proofs.OnionNetdoc.items_item_spec
  AnonRpcTor.Proofs.OnionNetdoc.next_item_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowCc.rtt_update_ok
  AnonRpcTor.Proofs.FlowCc.new_inv
  AnonRpcTor.Proofs.FlowCc.data_sent_inv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowCc.sendme_received_inv
  AnonRpcTor.Proofs.FlowCc.data_received_inv
  AnonRpcTor.Proofs.FlowVegas.update_bdp_running
  AnonRpcTor.Spec.FlowVegas.updateBdp_running
  AnonRpcTor.Proofs.Dir.flag_bit_spec
  AnonRpcTor.Proofs.Dir.flags_argument_ok
  AnonRpcTor.Proofs.Dir.each_arg_spec
  AnonRpcTor.Proofs.Dir.flag_bits_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.words_unique
  AnonRpcTor.Proofs.Dir.asciiBounded_of_ascii

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.split_spec
  AnonRpcTor.Proofs.Dir.param_values_ok
  AnonRpcTor.Proofs.Dir.weight_ok
  AnonRpcTor.Proofs.Dir.router_status_weight
  AnonRpcTor.Proofs.Dir.u32_from_str_ok
  AnonRpcTor.Proofs.Dir.u32_from_str_err

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.router_status_section
  AnonRpcTor.Proofs.Dir.router_status_flags
  AnonRpcTor.Proofs.Dir.router_status_version
  AnonRpcTor.Proofs.Dir.remaining_spec
  AnonRpcTor.Proofs.Dir.ranges_piece_spec
  AnonRpcTor.Proofs.Dir.version_mask_ok
  AnonRpcTor.Proofs.Dir.entries_piece_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.protocols_parse_tc
  AnonRpcTor.Proofs.Dir.consensus_protocols_ok
  AnonRpcTor.Proofs.Dir.check_ok
  AnonRpcTor.Proofs.Dir.router_status_protocols
  AnonRpcTor.Proofs.Dir.parse_socket
  AnonRpcTor.Proofs.Dir.readSocket_iff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.readGroups_ok
  AnonRpcTor.Proofs.Dir.readGroups_of
  AnonRpcTor.Proofs.Dir.readIpv4_ok
  AnonRpcTor.Proofs.Dir.readIpv4_of
  AnonRpcTor.Proofs.Dir.readIpv6_ok
  AnonRpcTor.Proofs.Dir.readIpv6_of
  AnonRpcTor.Proofs.Dir.router_status_addresses

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.port_range_ok
  AnonRpcTor.Proofs.Dir.ranges_piece_ok
  AnonRpcTor.Proofs.Dir.inverted_ok
  AnonRpcTor.Proofs.Dir.port_policy_ok
  AnonRpcTor.Proofs.Dir.family_argument_ok
  AnonRpcTor.Proofs.Dir.family_ids_ok
  AnonRpcTor.Proofs.Dir.fields_item_md
  AnonRpcTor.Proofs.Dir.parse_document_fields

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowXon.xon_kilobytes_spec
  AnonRpcTor.Proofs.FlowXon.parse_xoff_spec
  AnonRpcTor.Proofs.FlowXon.bytes_per_s_spec
  AnonRpcTor.Proofs.FlowXon.encode_kilobytes_spec
  AnonRpcTor.Proofs.FlowXon.encode_xoff_spec
  AnonRpcTor.Proofs.FlowXon.mitigation_new_spec
  AnonRpcTor.Proofs.FlowXon.mitigation_xon_spec
  AnonRpcTor.Proofs.FlowXon.mitigation_xoff_spec
  AnonRpcTor.Proofs.FlowXon.stream_xon_spec
  AnonRpcTor.Proofs.FlowXon.stream_xoff_spec
  AnonRpcTor.Proofs.FlowXon.maybe_xoff_spec
  AnonRpcTor.Proofs.FlowXon.drain_kilobytes_spec
  AnonRpcTor.Proofs.FlowXon.stream_new_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowBucket.us_to_tokens_ok
  AnonRpcTor.Proofs.FlowBucket.tokens_to_us_ok
  AnonRpcTor.Proofs.FlowBucket.refill_ok
  AnonRpcTor.Proofs.FlowBucket.adjust_ok
  AnonRpcTor.Proofs.FlowBucket.tokens_available_ok
  AnonRpcTor.Proofs.FlowBucket.admit_ok
  AnonRpcTor.Proofs.FlowBucket.stream_admit_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionNetdoc.item_keyword_spec
  AnonRpcTor.Proofs.OnionNetdoc.next_word_spec
  AnonRpcTor.Proofs.OnionNetdoc.nth_word_spec
  AnonRpcTor.Proofs.OnionNetdoc.item_arg_spec
  AnonRpcTor.Proofs.OnionNetdoc.parse_unsigned_spec
  AnonRpcTor.Proofs.OnionNetdoc.required_ok
  AnonRpcTor.Proofs.OnionNetdoc.required_arg_ok
  AnonRpcTor.Proofs.OnionNetdoc.b64_array_ok
  AnonRpcTor.Proofs.OnionNetdoc.object_bytes_ok
  AnonRpcTor.Proofs.OnionNetdoc.fields_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionNetdoc.outer_index_spec
  AnonRpcTor.Proofs.OnionNetdoc.rule_check_spec
  AnonRpcTor.Proofs.OnionNetdoc.section_add_spec
  AnonRpcTor.Proofs.OnionNetdoc.all_present_true
  AnonRpcTor.Proofs.OnionNetdoc.section_finish_spec
  AnonRpcTor.Proofs.OnionNetdoc.read_outer_body_spec
  AnonRpcTor.Proofs.OnionNetdoc.read_outer_loop_spec
  AnonRpcTor.Proofs.OnionNetdoc.section_new_rel
  AnonRpcTor.Proofs.OnionNetdoc.read_outer_spec
  AnonRpcTor.Proofs.OnionNetdoc.parse_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionNetdoc.parse_signed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.get_range_zero_prefix
  AnonRpcTor.Proofs.Dir.text_since_prefix
  AnonRpcTor.Proofs.Dir.parse_document_prefix
  AnonRpcTor.Proofs.Dir.netdoc_prefix
  AnonRpcTor.Proofs.Dir.new_pos
  AnonRpcTor.Proofs.Dir.consensus_signed_prefix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.section_step_item
  AnonRpcTor.Proofs.Dir.section_step_false
  AnonRpcTor.Proofs.Dir.section_ends
  AnonRpcTor.Proofs.Dir.next_item_line_kw
  AnonRpcTor.Proofs.Dir.peek_keyword_line
  AnonRpcTor.Proofs.Dir.sig_stops_at
  AnonRpcTor.Proofs.Dir.sig_ne_intro
  AnonRpcTor.Proofs.Dir.sig_item_keep
  AnonRpcTor.Proofs.Dir.sig_item_first
  AnonRpcTor.Proofs.Dir.sig_step
  AnonRpcTor.Proofs.Dir.signatures_first
  AnonRpcTor.Proofs.Dir.contig_of_line
  AnonRpcTor.Proofs.Dir.before_stops_at
  AnonRpcTor.Proofs.Dir.atSignatures_of_stops
  AnonRpcTor.Proofs.Dir.parse_document_contig
  AnonRpcTor.Proofs.Dir.consensus_signed_contiguous
  AnonRpcTor.Proofs.Dir.consensus_first_signature

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.netdoc_contig

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.CcNegotiate.congestion_control_eq
  AnonRpcTor.Proofs.CcNegotiate.request_message_spec
  AnonRpcTor.Proofs.CcNegotiate.sendme_inc_acceptable_eq
  AnonRpcTor.Proofs.CcNegotiate.cc_response_spec
  AnonRpcTor.Proofs.CcNegotiate.accept_loop_spec
  AnonRpcTor.Proofs.CcNegotiate.accept_reply_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.RttUpdate.clock_check_spec
  AnonRpcTor.Proofs.RttUpdate.ewma_n_eq
  AnonRpcTor.Proofs.RttUpdate.update_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowRejection.next_u64_word
  AnonRpcTor.Proofs.FlowRejection.rejection_loop_words
  AnonRpcTor.Proofs.FlowRejection.u64_rejection_inclusive_words
  AnonRpcTor.Proofs.FlowRejection.weighted_index_words

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.HsXor.xor_into_wp
  AnonRpcTor.Proofs.HsXor.xor_into_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.HsSha3.xor_into

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.TextLen.text_len_loop_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.HsNtorIntro.start_spec
  AnonRpcTor.Proofs.HsNtorIntro.public_key_spec
  AnonRpcTor.Proofs.HsNtorIntro.intro_keys_spec
  AnonRpcTor.Proofs.HsNtorIntro.encrypt_spec
  AnonRpcTor.Proofs.HsNtorIntro.padded_len_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Cgo.originate_spec
  AnonRpcTor.Cgo.encrypt_spec
  AnonRpcTor.Cgo.decrypt_spec
  AnonRpcTor.Cgo.relay_layer_new_spec
  AnonRpcTor.Cgo.relay_decrypt_spec
  AnonRpcTor.Cgo.relay_encrypt_spec
  AnonRpcTor.Cgo.relay_originate_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Cgo.client_new_vrel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.client_new_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.LinkParse.certs_parse_spec
  AnonRpcTor.Proofs.LinkParse.certs_parse_accepts
  AnonRpcTor.Proofs.LinkParse.netinfo_parse_spec
  AnonRpcTor.Proofs.LinkParse.negotiate_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.ChannelOpen.timely_ok
  AnonRpcTor.Proofs.ChannelOpen.verify_target
  AnonRpcTor.Proofs.ChannelOpen.verify_accepted
  AnonRpcTor.Proofs.ChannelOpen.on_versions_ok
  AnonRpcTor.Proofs.ChannelOpen.on_certs_ok
  AnonRpcTor.Proofs.ChannelOpen.on_challenge_ok
  AnonRpcTor.Proofs.ChannelOpen.on_netinfo_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Created2.length_prefixed_spec
  AnonRpcTor.Proofs.Created2.parse_created2_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionKeys.at_spec
  AnonRpcTor.Proofs.OnionKeys.blinding_factor_spec
  AnonRpcTor.Proofs.OnionKeys.subcredential_spec
  AnonRpcTor.Proofs.OnionKeys.blind_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionHost.from_host_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionLayers.zero_padding_start_spec
  AnonRpcTor.Proofs.OnionLayers.verified_decrypt_spec
  AnonRpcTor.Proofs.OnionLayers.middle_decrypt_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionInner.cert_verifies_spec
  AnonRpcTor.Proofs.OnionInner.certs_verify_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionInnerParse.intro_point_good
  AnonRpcTor.Proofs.OnionInnerParse.close_good
  AnonRpcTor.Proofs.OnionInnerParse.item_good
  AnonRpcTor.Proofs.OnionInnerParse.finish_ok
  AnonRpcTor.Proofs.OnionInnerParse.parse_loop_ok
  AnonRpcTor.Proofs.OnionInnerParse.parse_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionDecode.decrypt_inner_ok
  AnonRpcTor.Proofs.OnionDecode.decode_within_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FlowStream.uses_xon_xoff_spec
  AnonRpcTor.Proofs.FlowStream.send_window_cells_spec
  AnonRpcTor.Proofs.FlowStream.drain_rate_wanted_spec
  AnonRpcTor.Proofs.FlowStream.can_send_data_spec
  AnonRpcTor.Proofs.FlowStream.data_sent_spec
  AnonRpcTor.Proofs.FlowStream.data_received_spec
  AnonRpcTor.Proofs.FlowStream.tag_lens_contains
  AnonRpcTor.Proofs.FlowStream.sendme_received_spec
  AnonRpcTor.Proofs.FlowStream.new_inv
  AnonRpcTor.Proofs.FlowStream.admit_inv
  AnonRpcTor.Proofs.FlowStream.data_sent_inv
  AnonRpcTor.Proofs.FlowStream.data_received_inv
  AnonRpcTor.Proofs.FlowStream.sendme_received_inv
  AnonRpcTor.Proofs.FlowStream.xon_received_inv
  AnonRpcTor.Proofs.FlowStream.xoff_received_inv
  AnonRpcTor.Proofs.FlowStream.maybe_xoff_inv
  AnonRpcTor.Proofs.FlowStream.drain_kilobytes_inv
  AnonRpcTor.Proofs.FlowStream.data_received_reach

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionNetdoc.middle_index_spec
  AnonRpcTor.Proofs.OnionNetdoc.middle_rule_check_spec
  AnonRpcTor.Proofs.OnionNetdoc.middle_section_add_spec
  AnonRpcTor.Proofs.OnionNetdoc.middle_section_finish_spec
  AnonRpcTor.Proofs.OnionNetdoc.middle_section_new_rel
  AnonRpcTor.Proofs.OnionNetdoc.auth_client_check_spec
  AnonRpcTor.Proofs.OnionNetdoc.read_middle_body_spec
  AnonRpcTor.Proofs.OnionNetdoc.read_middle_loop_spec
  AnonRpcTor.Proofs.OnionNetdoc.read_middle_spec
  AnonRpcTor.Proofs.OnionNetdoc.middle_parse_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.DirLifetime.required_ok_iff
  AnonRpcTor.Proofs.DirLifetime.finish_times
  AnonRpcTor.Proofs.DirLifetime.parse_document_header
  AnonRpcTor.Proofs.DirLifetime.consensus_lifetime
  AnonRpcTor.Proofs.DirLifetime.parse_single_ok
  AnonRpcTor.Proofs.DirLifetime.take_document_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Fast.start_spec
  AnonRpcTor.Proofs.Fast.start_finish

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.section_step_mono
  AnonRpcTor.Proofs.Dir.section_stop_mono
  AnonRpcTor.Proofs.Dir.parse_document_signed_from
  AnonRpcTor.Proofs.Dir.authcert_parse_document_frame
  AnonRpcTor.Proofs.Dir.microdesc_parse_document_frame
  AnonRpcTor.Proofs.Dir.authcert_parse_document_inv
  AnonRpcTor.Proofs.Dir.advance_spec
  AnonRpcTor.Proofs.Dir.skip_step_spec
  AnonRpcTor.Proofs.Dir.skip_to_intro_spec
  AnonRpcTor.Proofs.Dir.take_document_spec
  AnonRpcTor.Proofs.Dir.microdesc_parse_document_inv
  AnonRpcTor.Proofs.Dir.authcert_keeps
  AnonRpcTor.Proofs.Dir.microdesc_keeps
  AnonRpcTor.Proofs.Dir.authcerts_spec
  AnonRpcTor.Proofs.Dir.microdescs_spec
  AnonRpcTor.Proofs.Dir.authcert_document_signed
  AnonRpcTor.Proofs.Dir.microdesc_parse_document
  AnonRpcTor.Proofs.Dir.verified_cert_spec
  AnonRpcTor.Proofs.Dir.verified_keys

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.md_lit_intro
  AnonRpcTor.Proofs.Dir.md_lit_label
  AnonRpcTor.Proofs.Dir.str_ne_ok
  AnonRpcTor.Proofs.Dir.fields_item_mdkeys
  AnonRpcTor.Proofs.Dir.md_section_keys
  AnonRpcTor.Proofs.Dir.parse_document_keys

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.DirLifetime.microdesc_parse_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.microdesc_document_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Dir.router_item_md_other
  AnonRpcTor.Proofs.Dir.router_item_md_line
  AnonRpcTor.Proofs.Dir.router_status_m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionInnerTotal.link_specifiers_tot
  AnonRpcTor.Proofs.OnionInnerTotal.protocols_check_tot
  AnonRpcTor.Proofs.OnionInnerTotal.flow_control_tot
  AnonRpcTor.Proofs.OnionInnerTotal.header_check_tot
  AnonRpcTor.Proofs.OnionInnerTotal.signer_spec
  AnonRpcTor.Proofs.OnionInnerTotal.intro_point_spec
  AnonRpcTor.Proofs.OnionInnerTotal.close_spec
  AnonRpcTor.Proofs.OnionInnerTotal.item_spec
  AnonRpcTor.Proofs.OnionInnerTotal.finish_tot
  AnonRpcTor.Proofs.OnionInnerTotal.parse_loop_tot
  AnonRpcTor.Proofs.OnionInnerTotal.parse_tot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionDecodeTotal.object_len
  AnonRpcTor.Proofs.OnionDecodeTotal.desc_len_max_default_ok
  AnonRpcTor.Proofs.OnionDecodeTotal.decode_inner_parse_tot
  AnonRpcTor.Proofs.OnionDecodeTotal.decode_default_inner_parse_tot
  AnonRpcTor.Proofs.OnionDecodeTotal.decode_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.OnionDecodeTotal.desc_len_max_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.KeyWipe.ntor_drop_spec
  AnonRpcTor.Proofs.KeyWipe.hs_ntor_drop_spec
  AnonRpcTor.Proofs.KeyWipe.fast_drop_spec
  AnonRpcTor.Proofs.KeyWipe.ntor3_drop_spec
  AnonRpcTor.Proofs.KeyWipe.wipe_u8_spec
  AnonRpcTor.Proofs.KeyWipe.cgo_state_drop_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.CcParams.range_ok
  AnonRpcTor.Proofs.CcParams.cc_alg_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_full_gap_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_full_minpct_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_full_per_cwnd_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_init_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_inc_pct_ss_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_inc_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_inc_rate_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_min_eq
  AnonRpcTor.Proofs.CcParams.cc_cwnd_max_eq
  AnonRpcTor.Proofs.CcParams.cc_ewma_cwnd_pct_eq
  AnonRpcTor.Proofs.CcParams.cc_ewma_max_eq
  AnonRpcTor.Proofs.CcParams.cc_ewma_ss_eq
  AnonRpcTor.Proofs.CcParams.cc_rtt_reset_pct_eq
  AnonRpcTor.Proofs.CcParams.cc_sendme_inc_eq
  AnonRpcTor.Proofs.CcParams.cc_ss_max_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_alpha_exit_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_beta_exit_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_delta_exit_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_gamma_exit_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_alpha_onion_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_beta_onion_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_delta_onion_eq
  AnonRpcTor.Proofs.CcParams.cc_vegas_gamma_onion_eq
  AnonRpcTor.Proofs.CcParams.cc_sscap_exit_eq
  AnonRpcTor.Proofs.CcParams.cc_sscap_onion_eq
  AnonRpcTor.Proofs.CcParams.cc_xoff_client_eq
  AnonRpcTor.Proofs.CcParams.cc_xoff_exit_eq
  AnonRpcTor.Proofs.CcParams.cc_xon_rate_eq
  AnonRpcTor.Proofs.CcParams.cc_xon_change_pct_eq
  AnonRpcTor.Proofs.CcParams.cc_xon_ewma_cnt_eq
  AnonRpcTor.Proofs.CcParams.circwindow_eq
  AnonRpcTor.Proofs.CcParams.sendme_accept_min_version_eq
  AnonRpcTor.Proofs.CcParams.sendme_emit_min_version_eq
  AnonRpcTor.Proofs.CcParams.defaults_in
  AnonRpcTor.Proofs.CcParams.cells_eq
  AnonRpcTor.Proofs.CcParams.circuit_params_new_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.GapSpecs.seconds_per_minute_val
  AnonRpcTor.Proofs.GapSpecs.length_s_spec
  AnonRpcTor.Proofs.GapSpecs.start_s_spec
  AnonRpcTor.Proofs.GapSpecs.end_s_spec
  AnonRpcTor.Proofs.GapSpecs.mantissa_bits_val
  AnonRpcTor.Proofs.GapSpecs.fraction_bits_val
  AnonRpcTor.Proofs.GapSpecs.log2_body_tot
  AnonRpcTor.Proofs.GapSpecs.log2_tail_tot
  AnonRpcTor.Proofs.GapSpecs.log2_tot
  AnonRpcTor.Proofs.GapSpecs.ln_ratio_tot
  AnonRpcTor.Proofs.GapSpecs.percent_val
  AnonRpcTor.Proofs.GapSpecs.quantile_ln_ratio_tot
  AnonRpcTor.Proofs.GapSpecs.q32_spec
  AnonRpcTor.Proofs.GapSpecs.saturate_ms_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.ClientPure.fixed_can_send_spec
  AnonRpcTor.Proofs.ClientPure.can_send_spec
  AnonRpcTor.Proofs.ClientPure.can_send_full
  AnonRpcTor.Proofs.ClientPure.use_fixed_window_spec
  AnonRpcTor.Proofs.ClientPure.total_spec
  AnonRpcTor.Proofs.ClientPure.kind_max_spec
  AnonRpcTor.Proofs.ClientPure.known_mask_spec
  AnonRpcTor.Proofs.ClientPure.relay_supports_cgo_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.Ntor3Request.message_spec
  AnonRpcTor.Proofs.Ntor3Request.extension_spec
  AnonRpcTor.Proofs.Ntor3Request.requests_cgo_eq
  AnonRpcTor.Proofs.Ntor3Request.of_loop_spec
  AnonRpcTor.Proofs.Ntor3Request.of_spec
  AnonRpcTor.Proofs.Ntor3Request.of_message
  AnonRpcTor.Proofs.Ntor3Request.hop_format_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_wasm32
  AnonRpcTor.Proofs.FetchPath.fetch_path_len
  AnonRpcTor.Proofs.FetchPath.fetch_path_spec
