/-
The axiom audit. `#audit_axioms` walks every declaration of every `AnonRpcTor` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import AnonRpcTor.Android.Proofs.Carried
import AnonRpcTor.X86.Proofs.Carried
import AnonRpcTor.Wasm32.Proofs.Carried
import AnonRpcTor.I686.Proofs.Carried
import AnonRpcTor.Armv7.Proofs.Carried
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
import AnonRpcTor.Proofs.DirAddr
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
import AnonRpcTor.Proofs.DirProto
import AnonRpcTor.Proofs.DirRelay
import AnonRpcTor.Proofs.DirRouter
import AnonRpcTor.Proofs.DirSigned
import AnonRpcTor.Proofs.DirSock
import AnonRpcTor.Proofs.DirSplit
import AnonRpcTor.Proofs.DirVerify
import AnonRpcTor.Proofs.DirWeight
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
import AnonRpcTor.Spec.DirAddr
import AnonRpcTor.Spec.DirArgs
import AnonRpcTor.Spec.DirClient
import AnonRpcTor.Spec.DirParse
import AnonRpcTor.Spec.DirProto
import AnonRpcTor.Spec.DirRelay
import AnonRpcTor.Spec.DirSplit
import AnonRpcTor.Spec.DirVerify
import AnonRpcTor.Spec.DirWeight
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

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`AnonRpcTor).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no AnonRpcTor declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms


#print axioms AnonRpcTor.Proofs.u8_spec
#print axioms AnonRpcTor.Proofs.u16_spec
#print axioms AnonRpcTor.Proofs.u32_spec
#print axioms AnonRpcTor.Proofs.u64_spec
#print axioms AnonRpcTor.Proofs.take_spec
#print axioms AnonRpcTor.Proofs.array_spec
#print axioms AnonRpcTor.Proofs.rest_spec
#print axioms AnonRpcTor.Proofs.decode_total_spec
#print axioms AnonRpcTor.Proofs.decode_spec
#print axioms AnonRpcTor.Proofs.encode_fixed_spec
#print axioms AnonRpcTor.Proofs.encode_var_spec
#print axioms AnonRpcTor.Proofs.decode_encode_fixed
#print axioms AnonRpcTor.Proofs.decode_encode_var
#print axioms AnonRpcTor.Spec.frame_prefix_pending
#print axioms AnonRpcTor.Spec.frame_append
#print axioms AnonRpcTor.Spec.frame_used_le
#print axioms AnonRpcTor.Spec.accept_allowed
#print axioms AnonRpcTor.Proofs.relay_from_u8_eq
#print axioms AnonRpcTor.Proofs.relayCmdOf_none_iff
#print axioms AnonRpcTor.Proofs.relay_decode_spec
#print axioms AnonRpcTor.Proofs.relay_encode_spec
#print axioms AnonRpcTor.Proofs.relay_encode_too_long
#print axioms AnonRpcTor.Proofs.relay_decode_encode
#print axioms AnonRpcTor.Proofs.connected_parse_spec
#print axioms AnonRpcTor.Proofs.end_reason_spec
#print axioms AnonRpcTor.Proofs.sendme_v1_spec
#print axioms AnonRpcTor.Proofs.parse_sendme_spec
#print axioms AnonRpcTor.Proofs.sendme_round_trip
#print axioms AnonRpcTor.Proofs.begin_spec
#print axioms AnonRpcTor.Proofs.parse_extended2_spec
#print axioms AnonRpcTor.Proofs.parse_resolved_spec
#print axioms AnonRpcTor.Proofs.link_write_spec
#print axioms AnonRpcTor.Proofs.extend2_spec
#print axioms AnonRpcTor.Spec.parseRelay_encodeRelay
#print axioms AnonRpcTor.Spec.parseConnected_encode
#print axioms AnonRpcTor.Spec.parseSendme_encode
#print axioms AnonRpcTor.Spec.parseExtended2_encode
#print axioms AnonRpcTor.Proofs.weight_spec
#print axioms AnonRpcTor.Proofs.weight_plain
#print axioms AnonRpcTor.Proofs.weight_dir
#print axioms AnonRpcTor.Proofs.scaled_spec
#print axioms AnonRpcTor.Proofs.scaled_wraps
#print axioms AnonRpcTor.Proofs.bits_upper_spec
#print axioms AnonRpcTor.Spec.shift_keeps_total
#print axioms AnonRpcTor.Spec.drawProbability_smul
#print axioms AnonRpcTor.Proofs.find_spec
#print axioms AnonRpcTor.Proofs.remove_spec
#print axioms AnonRpcTor.Spec.draw_iff
#print axioms AnonRpcTor.Spec.draw_count
#print axioms AnonRpcTor.Spec.query_eq_prefix
#print axioms AnonRpcTor.Proofs.bucket_center_spec
#print axioms AnonRpcTor.Proofs.timeout_scale_spec
#print axioms AnonRpcTor.Proofs.scaled_ms_spec
#print axioms AnonRpcTor.Proofs.scaled_ms_build
#print axioms AnonRpcTor.Proofs.mul_spec
#print axioms AnonRpcTor.Proofs.exp_fraction_spec
#print axioms AnonRpcTor.Proofs.exp2_scaled_spec
#print axioms AnonRpcTor.Proofs.quantile_spec
#print axioms AnonRpcTor.Spec.quantile_log2_form
#print axioms AnonRpcTor.Spec.invAlpha_log2_form
#print axioms AnonRpcTor.Proofs.set_digest_spec
#print axioms AnonRpcTor.Proofs.recognize_spec
#print axioms AnonRpcTor.Proofs.recognize_set_digest
#print axioms AnonRpcTor.Proofs.tor1_layer_new_spec
#print axioms AnonRpcTor.Proofs.push_spec
#print axioms AnonRpcTor.Proofs.has_virtual_spec
#print axioms AnonRpcTor.Proofs.push_virtual_spec
#print axioms AnonRpcTor.Spec.Tor1.recognize_sealBody
#print axioms AnonRpcTor.Spec.Tor1.sealBody_keeps
#print axioms AnonRpcTor.Spec.Tor1.peel_wrap
#print axioms AnonRpcTor.Proofs.token_spec
#print axioms AnonRpcTor.Proofs.is_token_spec
#print axioms AnonRpcTor.Proofs.is_text_spec
#print axioms AnonRpcTor.Proofs.newline_spec
#print axioms AnonRpcTor.Proofs.skip_empty_lines_spec
#print axioms AnonRpcTor.Proofs.request_spec
#print axioms AnonRpcTor.Spec.Http.acceptEncoding_plain
#print axioms AnonRpcTor.Spec.Http.codings_anonymized
#print axioms AnonRpcTor.Spec.Http.encoding_advertised
#print axioms AnonRpcTor.Proofs.keyword_spec
#print axioms AnonRpcTor.Spec.Netdoc.keywordOf_keywordLine
#print axioms AnonRpcTor.Proofs.read_cert_spec
#print axioms AnonRpcTor.Proofs.auth_challenge_parse_spec
#print axioms AnonRpcTor.Proofs.read_address_spec
#print axioms AnonRpcTor.Proofs.write_address_spec
#print axioms AnonRpcTor.Proofs.client_body_spec
#print axioms AnonRpcTor.Proofs.read_write_address
#print axioms AnonRpcTor.Proofs.versions_body_spec
#print axioms AnonRpcTor.Spec.Link.readCert_writeCert
#print axioms AnonRpcTor.Spec.Params.fromPairs_inRange
#print axioms AnonRpcTor.Proofs.u8CtEq_distinguishes
#print axioms AnonRpcTor.Proofs.macs_equal_spec
#print axioms AnonRpcTor.Proofs.x25519_spec
#print axioms AnonRpcTor.Proofs.x25519_base_spec
#print axioms AnonRpcTor.Proofs.is_contributory_spec
#print axioms AnonRpcTor.Proofs.sha3_new_spec
#print axioms AnonRpcTor.Proofs.sha3_update_spec
#print axioms AnonRpcTor.Proofs.sha3_finalize_spec
#print axioms AnonRpcTor.Proofs.Ntor.secret_mac_spec
#print axioms AnonRpcTor.Proofs.Ntor.auth_mac_spec
#print axioms AnonRpcTor.Proofs.Ntor.finish_core
#print axioms AnonRpcTor.Proofs.Ntor.start_spec
#print axioms AnonRpcTor.Proofs.NtorKdf.hkdf_expand_spec
#print axioms AnonRpcTor.Proofs.NtorKdf.finish_spec
#print axioms AnonRpcTor.Proofs.HsNtor.secret_mac_spec
#print axioms AnonRpcTor.Proofs.HsNtor.auth_mac_spec
#print axioms AnonRpcTor.Proofs.HsNtor.keyed_spec
#print axioms AnonRpcTor.Proofs.HsNtorFinish.finish_spec
#print axioms AnonRpcTor.Proofs.HsNtorFinish.keyed_mac_spec
#print axioms AnonRpcTor.Proofs.Ntor3.secret_hash_spec
#print axioms AnonRpcTor.Proofs.Ntor3.auth_hash_spec
#print axioms AnonRpcTor.Proofs.Fast.kdf_tor_spec
#print axioms AnonRpcTor.Proofs.Cert.ed_parse_spec
#print axioms AnonRpcTor.Proofs.Cert.cross_parse_spec
#print axioms AnonRpcTor.Proofs.Cert.ed_parse_vector
#print axioms AnonRpcTor.Proofs.Cert.cross_parse_vector
#print axioms AnonRpcTor.Proofs.Channel.verify_ok
#print axioms AnonRpcTor.Proofs.Dir.sha1_of_spec
#print axioms AnonRpcTor.Proofs.Dir.sha256_of_ok
#print axioms AnonRpcTor.Proofs.Dir.digests_new_ok
#print axioms AnonRpcTor.Proofs.Dir.rsa_verify_true
#print axioms AnonRpcTor.Proofs.Dir.signature_valid_correct
#print axioms AnonRpcTor.Proofs.Dir.verify_correct
#print axioms AnonRpcTor.Proofs.Dir.identity_ok
#print axioms AnonRpcTor.Proofs.Dir.object_verifies_true
#print axioms AnonRpcTor.Proofs.Dir.authcert_verify_correct
#print axioms AnonRpcTor.Proofs.Dir.check_lifetime_spec
#print axioms AnonRpcTor.Proofs.Dir.verify_sound
#print axioms AnonRpcTor.Proofs.Dir.authcert_verify_sound
#print axioms AnonRpcTor.Spec.Dir.majority_iff
#print axioms AnonRpcTor.Proofs.Dir.b64_fixed_some
#print axioms AnonRpcTor.Proofs.Dir.router_status_r
#print axioms AnonRpcTor.Proofs.Dir.router_status_m
#print axioms AnonRpcTor.Proofs.Dir.valid_nickname_spec
#print axioms AnonRpcTor.Proofs.Dir.parse_document_keys
#print axioms AnonRpcTor.Proofs.Dir.microdesc_digest_spec
#print axioms AnonRpcTor.Proofs.Dir.b64_fixed_ok
#print axioms AnonRpcTor.Proofs.OnionChecksum.parse_spec
#print axioms AnonRpcTor.Proofs.OnionChecksum.checksum_spec
#print axioms AnonRpcTor.Proofs.OnionAddressRoundTrip.parse_address
#print axioms AnonRpcTor.Proofs.OnionAddressRoundTrip.parse_address_zero
#print axioms AnonRpcTor.Proofs.OnionDesc.decrypt_aes_spec
#print axioms AnonRpcTor.Proofs.OnionDescSpec.decrypt_encrypt
#print axioms AnonRpcTor.Proofs.OnionOuter.verify_spec
#print axioms AnonRpcTor.Proofs.OnionCertified.certified_ok
#print axioms AnonRpcTor.Proofs.Tor1Client.encrypt_spec
#print axioms AnonRpcTor.Proofs.Tor1Client.decrypt_spec
#print axioms AnonRpcTor.Proofs.Tor1Stack.encrypt_spec
#print axioms AnonRpcTor.Proofs.Tor1Stack.decrypt_spec
#print axioms AnonRpcTor.Proofs.HsSha3.new_spec
#print axioms AnonRpcTor.Proofs.HsSha3.originate_spec
#print axioms AnonRpcTor.Proofs.HsSha3.decrypt_spec
#print axioms AnonRpcTor.Proofs.Tor1Virtual.encrypt_spec
#print axioms AnonRpcTor.Proofs.Tor1Virtual.decrypt_spec
#print axioms AnonRpcTor.Cgo.Host.externals
#print axioms AnonRpcTor.Cgo.client_encrypt_cgo
#print axioms AnonRpcTor.Cgo.client_decrypt_cgo
#print axioms AnonRpcTor.Cgo.client_encrypt_mixed
#print axioms AnonRpcTor.Cgo.client_decrypt_mixed
#print axioms AnonRpcTor.Cgo.push_cgo_hop_spec
#print axioms AnonRpcTor.Cgo.cgo_hop_setup_spec
#print axioms AnonRpcTor.Proofs.FlowWeighted.weighted_index_spec
#print axioms AnonRpcTor.Proofs.FlowWeighted.weights_total_spec
#print axioms AnonRpcTor.Proofs.FlowWeighted.draw_position_spec
#print axioms AnonRpcTor.Proofs.FlowWeighted.u64_rejection_inclusive_spec
#print axioms AnonRpcTor.Proofs.FenwickNew.new_spec
#print axioms AnonRpcTor.Proofs.TextLen.controls_spec
#print axioms AnonRpcTor.Proofs.TextLen.text_len_rust
#print axioms AnonRpcTor.Proofs.TextLen.text_len_spec
#print axioms AnonRpcTor.Circuit.send_on_eq
#print axioms AnonRpcTor.Circuit.send_on_mixed
#print axioms AnonRpcTor.Circuit.on_relay_relay
#print axioms AnonRpcTor.Circuit.on_relay_mixed
#print axioms AnonRpcTor.Circuit.finish_cgo
#print axioms AnonRpcTor.Circuit.finish_ntor3_tor1
#print axioms AnonRpcTor.Circuit.finish_ntor
#print axioms AnonRpcTor.Circuit.finish_fast
#print axioms AnonRpcTor.Proofs.Fast.finish_spec
#print axioms AnonRpcTor.Proofs.Dir.parse_document_frame
#print axioms AnonRpcTor.Proofs.Dir.router_status_frame
#print axioms AnonRpcTor.Proofs.Dir.take_line_frame
#print axioms AnonRpcTor.Proofs.Dir.object_frame
#print axioms AnonRpcTor.Proofs.Ntor3.message_kdf_spec
#print axioms AnonRpcTor.Proofs.Ntor3.final_keys_spec
#print axioms AnonRpcTor.Proofs.Ntor3.finish_spec
#print axioms AnonRpcTor.Proofs.Channel.verify_spec
#print axioms AnonRpcTor.Proofs.Channel.cross_digest_spec
#print axioms AnonRpcTor.Proofs.Lexer.new_spec
#print axioms AnonRpcTor.Proofs.Lexer.seek_spec
#print axioms AnonRpcTor.Proofs.Lexer.position_eq
#print axioms AnonRpcTor.Proofs.Lexer.rest_spec
#print axioms AnonRpcTor.Proofs.Lexer.peek_line_text_spec
#print axioms AnonRpcTor.Proofs.Lexer.next_line_start_spec
#print axioms AnonRpcTor.Proofs.Lexer.take_line_spec
#print axioms AnonRpcTor.Proofs.Lexer.newline_from_spec
#print axioms AnonRpcTor.Proofs.Lexer.delimiter_spec
#print axioms AnonRpcTor.Proofs.Lexer.object_spec
#print axioms AnonRpcTor.Proofs.Lexer.strRange_infix
#print axioms AnonRpcTor.Proofs.Dir.verify_parsed_correct
#print axioms AnonRpcTor.Proofs.Dir.parsed_signed_small
#print axioms AnonRpcTor.Proofs.Dir.consensus_parse_in
#print axioms AnonRpcTor.Proofs.Ntor3.start_spec
#print axioms AnonRpcTor.Proofs.Ntor3.finish_after_start
#print axioms AnonRpcTor.Proofs.Head.read_head_spec
#print axioms AnonRpcTor.Proofs.Head.parse_head_spec
#print axioms AnonRpcTor.Proofs.Head.status_line_spec
#print axioms AnonRpcTor.Proofs.Head.header_spec
#print axioms AnonRpcTor.Proofs.Head.line_spec
#print axioms AnonRpcTor.Proofs.Head.fields_loop_spec
#print axioms AnonRpcTor.Proofs.Head.fields_spec
#print axioms AnonRpcTor.Proofs.Head.trimmed_len_spec
#print axioms AnonRpcTor.Proofs.Head.version_any
#print axioms AnonRpcTor.Proofs.Head.version_prefix_any
#print axioms AnonRpcTor.Spec.FlowWindow.circuit_put_bound
#print axioms AnonRpcTor.Proofs.FlowWindow.take_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.put_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.should_record_tag_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.recv_data_received_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.recv_cells_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.send_circuit_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.send_stream_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.recv_circuit_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.recv_stream_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.data_sent_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.sendme_received_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.data_received_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.validate_spec
#print axioms AnonRpcTor.Proofs.FlowWindow.record_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.increase_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.decrease_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.update_rate_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.sendme_per_cwnd_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.ss_inc_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.eval_fullness_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.can_send_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.is_next_cell_sendme_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.data_sent_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.data_received_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.release_acked_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.steady_step_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.slow_start_pair_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.slow_start_step_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.reset_counters_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.note_channel_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.update_bdp_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.update_block_spec
#print axioms AnonRpcTor.Proofs.FlowVegas.sendme_received_spec
#print axioms AnonRpcTor.Proofs.Dir.next_item_spec
#print axioms AnonRpcTor.Proofs.Dir.peek_keyword_spec
#print axioms AnonRpcTor.Proofs.Dir.text_since_spec
#print axioms AnonRpcTor.Proofs.Dir.authcert_parse_signed
#print axioms AnonRpcTor.Proofs.Dir.authcert_parse_verify_correct
#print axioms AnonRpcTor.Proofs.Dir.parse_document_signed
#print axioms AnonRpcTor.Proofs.Dir.next_arg_spec
#print axioms AnonRpcTor.Proofs.Dir.args_next_ok
#print axioms AnonRpcTor.Proofs.Dir.cnext_item_ok
#print axioms AnonRpcTor.Proofs.Dir.router_status_r_text
#print axioms AnonRpcTor.Proofs.Dir.consensus_parse_kas
#print axioms AnonRpcTor.Proofs.Lexer.asciiBounded_of_valid
#print axioms AnonRpcTor.Proofs.Lexer.asciiBounded_of_from_utf8
#print axioms AnonRpcTor.Proofs.OnionDesc.ctr15_new_no_aes
#print axioms AnonRpcTor.Proofs.HsSha3.ctr15_new_no_aes
#print axioms AnonRpcTor.Proofs.OnionNetdoc.separators_end_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.separator_from_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.keyword_ok_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.tag_ok_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.starts_with_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.object_data_ok_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.items_new_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.items_object_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.items_item_spec
#print axioms AnonRpcTor.Proofs.OnionNetdoc.next_item_spec
#print axioms AnonRpcTor.Proofs.Ntor3.aes256_ctr_panics
#print axioms AnonRpcTor.Proofs.ctr11_new_no_aes
#print axioms AnonRpcTor.Proofs.direction_new_no_aes
#print axioms AnonRpcTor.Proofs.tor1_layer_new_no_aes
#print axioms AnonRpcTor.Proofs.HsSha3.hs_layer_new_no_aes
#print axioms AnonRpcTor.Android.Proofs.set_digest_spec
#print axioms AnonRpcTor.Android.Proofs.recognize_spec
#print axioms AnonRpcTor.Android.Proofs.recognize_set_digest
#print axioms AnonRpcTor.Android.Proofs.tor1_layer_new_spec
#print axioms AnonRpcTor.Android.Proofs.push_spec
#print axioms AnonRpcTor.Android.Proofs.has_virtual_spec
#print axioms AnonRpcTor.Android.Proofs.push_virtual_spec
#print axioms AnonRpcTor.Android.Proofs.Tor1Client.encrypt_spec
#print axioms AnonRpcTor.Android.Proofs.Tor1Client.decrypt_spec
#print axioms AnonRpcTor.Android.Proofs.Tor1Stack.encrypt_spec
#print axioms AnonRpcTor.Android.Proofs.Tor1Stack.decrypt_spec
#print axioms AnonRpcTor.Android.Proofs.Tor1Virtual.encrypt_spec
#print axioms AnonRpcTor.Android.Proofs.Tor1Virtual.decrypt_spec
#print axioms AnonRpcTor.Android.Cgo.Host.externals
#print axioms AnonRpcTor.Android.Cgo.client_encrypt_cgo
#print axioms AnonRpcTor.Android.Cgo.client_decrypt_cgo
#print axioms AnonRpcTor.Android.Cgo.client_encrypt_mixed
#print axioms AnonRpcTor.Android.Cgo.client_decrypt_mixed
#print axioms AnonRpcTor.Android.Cgo.push_cgo_hop_spec
#print axioms AnonRpcTor.Android.Cgo.cgo_hop_setup_spec
#print axioms AnonRpcTor.Android.Proofs.HsSha3.new_spec
#print axioms AnonRpcTor.Android.Proofs.HsSha3.originate_spec
#print axioms AnonRpcTor.Android.Proofs.HsSha3.decrypt_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor.secret_mac_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor.auth_mac_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor.finish_core
#print axioms AnonRpcTor.Android.Proofs.Ntor.start_spec
#print axioms AnonRpcTor.Android.Proofs.NtorKdf.hkdf_expand_spec
#print axioms AnonRpcTor.Android.Proofs.NtorKdf.finish_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.secret_hash_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.auth_hash_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.message_kdf_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.final_keys_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.finish_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.start_spec
#print axioms AnonRpcTor.Android.Proofs.Ntor3.finish_after_start
#print axioms AnonRpcTor.Android.Proofs.Fast.kdf_tor_spec
#print axioms AnonRpcTor.Android.Proofs.Fast.finish_spec
#print axioms AnonRpcTor.Android.Proofs.HsNtor.secret_mac_spec
#print axioms AnonRpcTor.Android.Proofs.HsNtor.auth_mac_spec
#print axioms AnonRpcTor.Android.Proofs.HsNtor.keyed_spec
#print axioms AnonRpcTor.Android.Proofs.HsNtorFinish.finish_spec
#print axioms AnonRpcTor.Android.Proofs.HsNtorFinish.keyed_mac_spec
#print axioms AnonRpcTor.Android.Proofs.Cert.ed_parse_spec
#print axioms AnonRpcTor.Android.Proofs.Cert.cross_parse_spec
#print axioms AnonRpcTor.Android.Proofs.Cert.ed_parse_vector
#print axioms AnonRpcTor.Android.Proofs.Cert.cross_parse_vector
#print axioms AnonRpcTor.Android.Proofs.Channel.verify_ok
#print axioms AnonRpcTor.Android.Proofs.Channel.verify_spec
#print axioms AnonRpcTor.Android.Proofs.Channel.cross_digest_spec
#print axioms AnonRpcTor.Proofs.FlowCc.rtt_update_ok
#print axioms AnonRpcTor.Proofs.FlowCc.new_inv
#print axioms AnonRpcTor.Proofs.FlowCc.data_sent_inv
#print axioms AnonRpcTor.Proofs.FlowCc.sendme_received_inv
#print axioms AnonRpcTor.Proofs.FlowCc.data_received_inv
#print axioms AnonRpcTor.Proofs.FlowVegas.update_bdp_running
#print axioms AnonRpcTor.Spec.FlowVegas.updateBdp_running
#print axioms AnonRpcTor.Proofs.Dir.flag_bit_spec
#print axioms AnonRpcTor.Proofs.Dir.flags_argument_ok
#print axioms AnonRpcTor.Proofs.Dir.each_arg_spec
#print axioms AnonRpcTor.Proofs.Dir.flag_bits_spec
#print axioms AnonRpcTor.Proofs.Dir.words_unique
#print axioms AnonRpcTor.Proofs.Dir.asciiBounded_of_ascii
#print axioms AnonRpcTor.X86.Proofs.u8_spec
#print axioms AnonRpcTor.X86.Proofs.u16_spec
#print axioms AnonRpcTor.X86.Proofs.u32_spec
#print axioms AnonRpcTor.X86.Proofs.u64_spec
#print axioms AnonRpcTor.X86.Proofs.take_spec
#print axioms AnonRpcTor.X86.Proofs.array_spec
#print axioms AnonRpcTor.X86.Proofs.rest_spec
#print axioms AnonRpcTor.X86.Proofs.decode_total_spec
#print axioms AnonRpcTor.X86.Proofs.decode_spec
#print axioms AnonRpcTor.X86.Proofs.encode_fixed_spec
#print axioms AnonRpcTor.X86.Proofs.encode_var_spec
#print axioms AnonRpcTor.X86.Proofs.decode_encode_fixed
#print axioms AnonRpcTor.X86.Proofs.decode_encode_var
#print axioms AnonRpcTor.X86.Proofs.relay_from_u8_eq
#print axioms AnonRpcTor.X86.Proofs.relay_decode_spec
#print axioms AnonRpcTor.X86.Proofs.relay_encode_spec
#print axioms AnonRpcTor.X86.Proofs.relay_encode_too_long
#print axioms AnonRpcTor.X86.Proofs.relay_decode_encode
#print axioms AnonRpcTor.X86.Proofs.connected_parse_spec
#print axioms AnonRpcTor.X86.Proofs.end_reason_spec
#print axioms AnonRpcTor.X86.Proofs.sendme_v1_spec
#print axioms AnonRpcTor.X86.Proofs.parse_sendme_spec
#print axioms AnonRpcTor.X86.Proofs.sendme_round_trip
#print axioms AnonRpcTor.X86.Proofs.begin_spec
#print axioms AnonRpcTor.X86.Proofs.parse_extended2_spec
#print axioms AnonRpcTor.X86.Proofs.parse_resolved_spec
#print axioms AnonRpcTor.X86.Proofs.link_write_spec
#print axioms AnonRpcTor.X86.Proofs.extend2_spec
#print axioms AnonRpcTor.X86.Proofs.weight_spec
#print axioms AnonRpcTor.X86.Proofs.weight_plain
#print axioms AnonRpcTor.X86.Proofs.weight_dir
#print axioms AnonRpcTor.X86.Proofs.scaled_spec
#print axioms AnonRpcTor.X86.Proofs.scaled_wraps
#print axioms AnonRpcTor.X86.Proofs.bits_upper_spec
#print axioms AnonRpcTor.X86.Proofs.find_spec
#print axioms AnonRpcTor.X86.Proofs.remove_spec
#print axioms AnonRpcTor.X86.Proofs.bucket_center_spec
#print axioms AnonRpcTor.X86.Proofs.timeout_scale_spec
#print axioms AnonRpcTor.X86.Proofs.scaled_ms_spec
#print axioms AnonRpcTor.X86.Proofs.scaled_ms_build
#print axioms AnonRpcTor.X86.Proofs.mul_spec
#print axioms AnonRpcTor.X86.Proofs.exp_fraction_spec
#print axioms AnonRpcTor.X86.Proofs.exp2_scaled_spec
#print axioms AnonRpcTor.X86.Proofs.quantile_spec
#print axioms AnonRpcTor.X86.Proofs.set_digest_spec
#print axioms AnonRpcTor.X86.Proofs.recognize_spec
#print axioms AnonRpcTor.X86.Proofs.recognize_set_digest
#print axioms AnonRpcTor.X86.Proofs.tor1_layer_new_spec
#print axioms AnonRpcTor.X86.Proofs.push_spec
#print axioms AnonRpcTor.X86.Proofs.has_virtual_spec
#print axioms AnonRpcTor.X86.Proofs.push_virtual_spec
#print axioms AnonRpcTor.X86.Proofs.token_spec
#print axioms AnonRpcTor.X86.Proofs.is_token_spec
#print axioms AnonRpcTor.X86.Proofs.is_text_spec
#print axioms AnonRpcTor.X86.Proofs.newline_spec
#print axioms AnonRpcTor.X86.Proofs.skip_empty_lines_spec
#print axioms AnonRpcTor.X86.Proofs.request_spec
#print axioms AnonRpcTor.X86.Proofs.keyword_spec
#print axioms AnonRpcTor.X86.Proofs.read_cert_spec
#print axioms AnonRpcTor.X86.Proofs.auth_challenge_parse_spec
#print axioms AnonRpcTor.X86.Proofs.read_address_spec
#print axioms AnonRpcTor.X86.Proofs.write_address_spec
#print axioms AnonRpcTor.X86.Proofs.client_body_spec
#print axioms AnonRpcTor.X86.Proofs.versions_body_spec
#print axioms AnonRpcTor.X86.Proofs.x25519_spec
#print axioms AnonRpcTor.X86.Proofs.x25519_base_spec
#print axioms AnonRpcTor.X86.Proofs.is_contributory_spec
#print axioms AnonRpcTor.X86.Proofs.sha3_new_spec
#print axioms AnonRpcTor.X86.Proofs.sha3_update_spec
#print axioms AnonRpcTor.X86.Proofs.sha3_finalize_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor.secret_mac_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor.auth_mac_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor.finish_core
#print axioms AnonRpcTor.X86.Proofs.Ntor.start_spec
#print axioms AnonRpcTor.X86.Proofs.NtorKdf.hkdf_expand_spec
#print axioms AnonRpcTor.X86.Proofs.NtorKdf.finish_spec
#print axioms AnonRpcTor.X86.Proofs.HsNtor.secret_mac_spec
#print axioms AnonRpcTor.X86.Proofs.HsNtor.auth_mac_spec
#print axioms AnonRpcTor.X86.Proofs.HsNtor.keyed_spec
#print axioms AnonRpcTor.X86.Proofs.HsNtorFinish.finish_spec
#print axioms AnonRpcTor.X86.Proofs.HsNtorFinish.keyed_mac_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor3.secret_hash_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor3.auth_hash_spec
#print axioms AnonRpcTor.X86.Proofs.Fast.kdf_tor_spec
#print axioms AnonRpcTor.X86.Proofs.Cert.ed_parse_spec
#print axioms AnonRpcTor.X86.Proofs.Cert.cross_parse_spec
#print axioms AnonRpcTor.X86.Proofs.Cert.ed_parse_vector
#print axioms AnonRpcTor.X86.Proofs.Cert.cross_parse_vector
#print axioms AnonRpcTor.X86.Proofs.Channel.verify_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.sha1_of_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.sha256_of_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.digests_new_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.rsa_verify_true
#print axioms AnonRpcTor.X86.Proofs.Dir.signature_valid_correct
#print axioms AnonRpcTor.X86.Proofs.Dir.verify_correct
#print axioms AnonRpcTor.X86.Proofs.Dir.identity_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.object_verifies_true
#print axioms AnonRpcTor.X86.Proofs.Dir.authcert_verify_correct
#print axioms AnonRpcTor.X86.Proofs.Dir.check_lifetime_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.verify_sound
#print axioms AnonRpcTor.X86.Proofs.Dir.authcert_verify_sound
#print axioms AnonRpcTor.X86.Proofs.Dir.b64_fixed_some
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_r
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_m
#print axioms AnonRpcTor.X86.Proofs.Dir.valid_nickname_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.parse_document_keys
#print axioms AnonRpcTor.X86.Proofs.Dir.microdesc_digest_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.b64_fixed_ok
#print axioms AnonRpcTor.X86.Proofs.OnionChecksum.parse_spec
#print axioms AnonRpcTor.X86.Proofs.OnionChecksum.checksum_spec
#print axioms AnonRpcTor.X86.Proofs.OnionDesc.decrypt_aes_spec
#print axioms AnonRpcTor.X86.Proofs.OnionOuter.verify_spec
#print axioms AnonRpcTor.X86.Proofs.OnionCertified.certified_ok
#print axioms AnonRpcTor.X86.Proofs.Tor1Client.encrypt_spec
#print axioms AnonRpcTor.X86.Proofs.Tor1Client.decrypt_spec
#print axioms AnonRpcTor.X86.Proofs.Tor1Stack.encrypt_spec
#print axioms AnonRpcTor.X86.Proofs.Tor1Stack.decrypt_spec
#print axioms AnonRpcTor.X86.Proofs.HsSha3.new_spec
#print axioms AnonRpcTor.X86.Proofs.HsSha3.originate_spec
#print axioms AnonRpcTor.X86.Proofs.HsSha3.decrypt_spec
#print axioms AnonRpcTor.X86.Proofs.Tor1Virtual.encrypt_spec
#print axioms AnonRpcTor.X86.Proofs.Tor1Virtual.decrypt_spec
#print axioms AnonRpcTor.X86.Cgo.Host.externals
#print axioms AnonRpcTor.X86.Cgo.client_encrypt_cgo
#print axioms AnonRpcTor.X86.Cgo.client_decrypt_cgo
#print axioms AnonRpcTor.X86.Cgo.client_encrypt_mixed
#print axioms AnonRpcTor.X86.Cgo.client_decrypt_mixed
#print axioms AnonRpcTor.X86.Cgo.push_cgo_hop_spec
#print axioms AnonRpcTor.X86.Cgo.cgo_hop_setup_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWeighted.weighted_index_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWeighted.weights_total_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWeighted.draw_position_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWeighted.u64_rejection_inclusive_spec
#print axioms AnonRpcTor.X86.Proofs.FenwickNew.new_spec
#print axioms AnonRpcTor.X86.Proofs.TextLen.controls_spec
#print axioms AnonRpcTor.X86.Proofs.TextLen.text_len_rust
#print axioms AnonRpcTor.X86.Proofs.TextLen.text_len_spec
#print axioms AnonRpcTor.X86.Circuit.send_on_eq
#print axioms AnonRpcTor.X86.Circuit.send_on_mixed
#print axioms AnonRpcTor.X86.Circuit.on_relay_relay
#print axioms AnonRpcTor.X86.Circuit.on_relay_mixed
#print axioms AnonRpcTor.X86.Circuit.finish_cgo
#print axioms AnonRpcTor.X86.Circuit.finish_ntor3_tor1
#print axioms AnonRpcTor.X86.Circuit.finish_ntor
#print axioms AnonRpcTor.X86.Circuit.finish_fast
#print axioms AnonRpcTor.X86.Proofs.Fast.finish_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.parse_document_frame
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_frame
#print axioms AnonRpcTor.X86.Proofs.Dir.take_line_frame
#print axioms AnonRpcTor.X86.Proofs.Dir.object_frame
#print axioms AnonRpcTor.X86.Proofs.Ntor3.message_kdf_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor3.final_keys_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor3.finish_spec
#print axioms AnonRpcTor.X86.Proofs.Channel.verify_spec
#print axioms AnonRpcTor.X86.Proofs.Channel.cross_digest_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.new_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.seek_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.position_eq
#print axioms AnonRpcTor.X86.Proofs.Lexer.rest_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.peek_line_text_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.next_line_start_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.take_line_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.delimiter_spec
#print axioms AnonRpcTor.X86.Proofs.Lexer.object_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.verify_parsed_correct
#print axioms AnonRpcTor.X86.Proofs.Dir.parsed_signed_small
#print axioms AnonRpcTor.X86.Proofs.Dir.consensus_parse_in
#print axioms AnonRpcTor.X86.Proofs.Ntor3.start_spec
#print axioms AnonRpcTor.X86.Proofs.Ntor3.finish_after_start
#print axioms AnonRpcTor.X86.Proofs.Head.read_head_spec
#print axioms AnonRpcTor.X86.Proofs.Head.parse_head_spec
#print axioms AnonRpcTor.X86.Proofs.Head.status_line_spec
#print axioms AnonRpcTor.X86.Proofs.Head.header_spec
#print axioms AnonRpcTor.X86.Proofs.Head.line_spec
#print axioms AnonRpcTor.X86.Proofs.Head.fields_loop_spec
#print axioms AnonRpcTor.X86.Proofs.Head.fields_spec
#print axioms AnonRpcTor.X86.Proofs.Head.trimmed_len_spec
#print axioms AnonRpcTor.X86.Proofs.Head.version_prefix_any
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.take_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.put_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.should_record_tag_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.recv_data_received_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.recv_cells_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.send_circuit_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.send_stream_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.recv_circuit_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.recv_stream_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.data_sent_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.sendme_received_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.data_received_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.validate_spec
#print axioms AnonRpcTor.X86.Proofs.FlowWindow.record_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.increase_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.decrease_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.update_rate_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.sendme_per_cwnd_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.ss_inc_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.eval_fullness_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.can_send_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.is_next_cell_sendme_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.data_sent_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.data_received_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.release_acked_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.steady_step_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.slow_start_pair_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.slow_start_step_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.reset_counters_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.note_channel_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.update_bdp_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.update_block_spec
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.sendme_received_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.next_item_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.peek_keyword_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.text_since_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.authcert_parse_signed
#print axioms AnonRpcTor.X86.Proofs.Dir.authcert_parse_verify_correct
#print axioms AnonRpcTor.X86.Proofs.Dir.parse_document_signed
#print axioms AnonRpcTor.X86.Proofs.Dir.next_arg_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.args_next_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.cnext_item_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_r_text
#print axioms AnonRpcTor.X86.Proofs.Dir.consensus_parse_kas
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.separators_end_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.separator_from_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.keyword_ok_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.tag_ok_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.starts_with_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.object_data_ok_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.items_new_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.items_object_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.items_item_spec
#print axioms AnonRpcTor.X86.Proofs.OnionNetdoc.next_item_spec
#print axioms AnonRpcTor.X86.Proofs.FlowCc.rtt_update_ok
#print axioms AnonRpcTor.X86.Proofs.FlowCc.new_inv
#print axioms AnonRpcTor.X86.Proofs.FlowCc.data_sent_inv
#print axioms AnonRpcTor.X86.Proofs.FlowCc.sendme_received_inv
#print axioms AnonRpcTor.X86.Proofs.FlowCc.data_received_inv
#print axioms AnonRpcTor.X86.Proofs.FlowVegas.update_bdp_running
#print axioms AnonRpcTor.X86.Proofs.Dir.flag_bit_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.flags_argument_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.each_arg_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.flag_bits_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.split_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.param_values_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.weight_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_weight
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_section
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_flags
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_version
#print axioms AnonRpcTor.X86.Proofs.Dir.remaining_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.ranges_piece_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.version_mask_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.entries_piece_spec
#print axioms AnonRpcTor.X86.Proofs.Dir.protocols_parse_tc
#print axioms AnonRpcTor.X86.Proofs.Dir.consensus_protocols_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.check_ok
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_protocols
#print axioms AnonRpcTor.X86.Proofs.Dir.parse_socket
#print axioms AnonRpcTor.X86.Proofs.Dir.router_status_addresses
#print axioms AnonRpcTor.Armv7.Proofs.u8_spec
#print axioms AnonRpcTor.Armv7.Proofs.u16_spec
#print axioms AnonRpcTor.Armv7.Proofs.u32_spec
#print axioms AnonRpcTor.Armv7.Proofs.u64_spec
#print axioms AnonRpcTor.Armv7.Proofs.take_spec
#print axioms AnonRpcTor.Armv7.Proofs.array_spec
#print axioms AnonRpcTor.Armv7.Proofs.rest_spec
#print axioms AnonRpcTor.Armv7.Proofs.decode_total_spec
#print axioms AnonRpcTor.Armv7.Proofs.decode_spec
#print axioms AnonRpcTor.Armv7.Proofs.encode_fixed_spec
#print axioms AnonRpcTor.Armv7.Proofs.encode_var_spec
#print axioms AnonRpcTor.Armv7.Proofs.decode_encode_fixed
#print axioms AnonRpcTor.Armv7.Proofs.decode_encode_var
#print axioms AnonRpcTor.Armv7.Proofs.relay_from_u8_eq
#print axioms AnonRpcTor.Armv7.Proofs.relay_decode_spec
#print axioms AnonRpcTor.Armv7.Proofs.relay_encode_spec
#print axioms AnonRpcTor.Armv7.Proofs.relay_encode_too_long
#print axioms AnonRpcTor.Armv7.Proofs.relay_decode_encode
#print axioms AnonRpcTor.Armv7.Proofs.connected_parse_spec
#print axioms AnonRpcTor.Armv7.Proofs.end_reason_spec
#print axioms AnonRpcTor.Armv7.Proofs.sendme_v1_spec
#print axioms AnonRpcTor.Armv7.Proofs.parse_sendme_spec
#print axioms AnonRpcTor.Armv7.Proofs.sendme_round_trip
#print axioms AnonRpcTor.Armv7.Proofs.begin_spec
#print axioms AnonRpcTor.Armv7.Proofs.parse_extended2_spec
#print axioms AnonRpcTor.Armv7.Proofs.parse_resolved_spec
#print axioms AnonRpcTor.Armv7.Proofs.link_write_spec
#print axioms AnonRpcTor.Armv7.Proofs.extend2_spec
#print axioms AnonRpcTor.Armv7.Proofs.weight_spec
#print axioms AnonRpcTor.Armv7.Proofs.weight_plain
#print axioms AnonRpcTor.Armv7.Proofs.weight_dir
#print axioms AnonRpcTor.Armv7.Proofs.scaled_spec
#print axioms AnonRpcTor.Armv7.Proofs.scaled_wraps
#print axioms AnonRpcTor.Armv7.Proofs.bits_upper_spec
#print axioms AnonRpcTor.Armv7.Proofs.find_spec
#print axioms AnonRpcTor.Armv7.Proofs.remove_spec
#print axioms AnonRpcTor.Armv7.Proofs.bucket_center_spec
#print axioms AnonRpcTor.Armv7.Proofs.timeout_scale_spec
#print axioms AnonRpcTor.Armv7.Proofs.scaled_ms_spec
#print axioms AnonRpcTor.Armv7.Proofs.scaled_ms_build
#print axioms AnonRpcTor.Armv7.Proofs.mul_spec
#print axioms AnonRpcTor.Armv7.Proofs.exp_fraction_spec
#print axioms AnonRpcTor.Armv7.Proofs.exp2_scaled_spec
#print axioms AnonRpcTor.Armv7.Proofs.quantile_spec
#print axioms AnonRpcTor.Armv7.Proofs.set_digest_spec
#print axioms AnonRpcTor.Armv7.Proofs.recognize_spec
#print axioms AnonRpcTor.Armv7.Proofs.recognize_set_digest
#print axioms AnonRpcTor.Armv7.Proofs.tor1_layer_new_spec
#print axioms AnonRpcTor.Armv7.Proofs.push_spec
#print axioms AnonRpcTor.Armv7.Proofs.has_virtual_spec
#print axioms AnonRpcTor.Armv7.Proofs.push_virtual_spec
#print axioms AnonRpcTor.Armv7.Proofs.token_spec
#print axioms AnonRpcTor.Armv7.Proofs.is_token_spec
#print axioms AnonRpcTor.Armv7.Proofs.is_text_spec
#print axioms AnonRpcTor.Armv7.Proofs.newline_spec
#print axioms AnonRpcTor.Armv7.Proofs.skip_empty_lines_spec
#print axioms AnonRpcTor.Armv7.Proofs.request_spec
#print axioms AnonRpcTor.Armv7.Proofs.keyword_spec
#print axioms AnonRpcTor.Armv7.Proofs.read_cert_spec
#print axioms AnonRpcTor.Armv7.Proofs.auth_challenge_parse_spec
#print axioms AnonRpcTor.Armv7.Proofs.read_address_spec
#print axioms AnonRpcTor.Armv7.Proofs.write_address_spec
#print axioms AnonRpcTor.Armv7.Proofs.client_body_spec
#print axioms AnonRpcTor.Armv7.Proofs.versions_body_spec
#print axioms AnonRpcTor.Armv7.Proofs.x25519_spec
#print axioms AnonRpcTor.Armv7.Proofs.x25519_base_spec
#print axioms AnonRpcTor.Armv7.Proofs.is_contributory_spec
#print axioms AnonRpcTor.Armv7.Proofs.sha3_new_spec
#print axioms AnonRpcTor.Armv7.Proofs.sha3_update_spec
#print axioms AnonRpcTor.Armv7.Proofs.sha3_finalize_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor.secret_mac_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor.auth_mac_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor.finish_core
#print axioms AnonRpcTor.Armv7.Proofs.Ntor.start_spec
#print axioms AnonRpcTor.Armv7.Proofs.NtorKdf.hkdf_expand_spec
#print axioms AnonRpcTor.Armv7.Proofs.NtorKdf.finish_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsNtor.secret_mac_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsNtor.auth_mac_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsNtor.keyed_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsNtorFinish.finish_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsNtorFinish.keyed_mac_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.secret_hash_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.auth_hash_spec
#print axioms AnonRpcTor.Armv7.Proofs.Fast.kdf_tor_spec
#print axioms AnonRpcTor.Armv7.Proofs.Cert.ed_parse_spec
#print axioms AnonRpcTor.Armv7.Proofs.Cert.cross_parse_spec
#print axioms AnonRpcTor.Armv7.Proofs.Cert.ed_parse_vector
#print axioms AnonRpcTor.Armv7.Proofs.Cert.cross_parse_vector
#print axioms AnonRpcTor.Armv7.Proofs.Channel.verify_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.sha1_of_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.sha256_of_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.digests_new_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.rsa_verify_true
#print axioms AnonRpcTor.Armv7.Proofs.Dir.signature_valid_correct
#print axioms AnonRpcTor.Armv7.Proofs.Dir.verify_correct
#print axioms AnonRpcTor.Armv7.Proofs.Dir.identity_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.object_verifies_true
#print axioms AnonRpcTor.Armv7.Proofs.Dir.authcert_verify_correct
#print axioms AnonRpcTor.Armv7.Proofs.Dir.check_lifetime_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.verify_sound
#print axioms AnonRpcTor.Armv7.Proofs.Dir.authcert_verify_sound
#print axioms AnonRpcTor.Armv7.Proofs.Dir.b64_fixed_some
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_r
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_m
#print axioms AnonRpcTor.Armv7.Proofs.Dir.valid_nickname_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.parse_document_keys
#print axioms AnonRpcTor.Armv7.Proofs.Dir.microdesc_digest_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.b64_fixed_ok
#print axioms AnonRpcTor.Armv7.Proofs.OnionChecksum.parse_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionChecksum.checksum_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionDesc.decrypt_aes_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionOuter.verify_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionCertified.certified_ok
#print axioms AnonRpcTor.Armv7.Proofs.Tor1Client.encrypt_spec
#print axioms AnonRpcTor.Armv7.Proofs.Tor1Client.decrypt_spec
#print axioms AnonRpcTor.Armv7.Proofs.Tor1Stack.encrypt_spec
#print axioms AnonRpcTor.Armv7.Proofs.Tor1Stack.decrypt_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsSha3.new_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsSha3.originate_spec
#print axioms AnonRpcTor.Armv7.Proofs.HsSha3.decrypt_spec
#print axioms AnonRpcTor.Armv7.Proofs.Tor1Virtual.encrypt_spec
#print axioms AnonRpcTor.Armv7.Proofs.Tor1Virtual.decrypt_spec
#print axioms AnonRpcTor.Armv7.Cgo.Host.externals
#print axioms AnonRpcTor.Armv7.Cgo.client_encrypt_cgo
#print axioms AnonRpcTor.Armv7.Cgo.client_decrypt_cgo
#print axioms AnonRpcTor.Armv7.Cgo.client_encrypt_mixed
#print axioms AnonRpcTor.Armv7.Cgo.client_decrypt_mixed
#print axioms AnonRpcTor.Armv7.Cgo.push_cgo_hop_spec
#print axioms AnonRpcTor.Armv7.Cgo.cgo_hop_setup_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWeighted.weighted_index_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWeighted.weights_total_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWeighted.draw_position_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWeighted.u64_rejection_inclusive_spec
#print axioms AnonRpcTor.Armv7.Proofs.FenwickNew.new_spec
#print axioms AnonRpcTor.Armv7.Proofs.TextLen.controls_spec
#print axioms AnonRpcTor.Armv7.Proofs.TextLen.text_len_rust
#print axioms AnonRpcTor.Armv7.Proofs.TextLen.text_len_spec
#print axioms AnonRpcTor.Armv7.Circuit.send_on_eq
#print axioms AnonRpcTor.Armv7.Circuit.send_on_mixed
#print axioms AnonRpcTor.Armv7.Circuit.on_relay_relay
#print axioms AnonRpcTor.Armv7.Circuit.on_relay_mixed
#print axioms AnonRpcTor.Armv7.Circuit.finish_cgo
#print axioms AnonRpcTor.Armv7.Circuit.finish_ntor3_tor1
#print axioms AnonRpcTor.Armv7.Circuit.finish_ntor
#print axioms AnonRpcTor.Armv7.Circuit.finish_fast
#print axioms AnonRpcTor.Armv7.Proofs.Fast.finish_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.parse_document_frame
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_frame
#print axioms AnonRpcTor.Armv7.Proofs.Dir.take_line_frame
#print axioms AnonRpcTor.Armv7.Proofs.Dir.object_frame
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.message_kdf_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.final_keys_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.finish_spec
#print axioms AnonRpcTor.Armv7.Proofs.Channel.verify_spec
#print axioms AnonRpcTor.Armv7.Proofs.Channel.cross_digest_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.new_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.seek_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.position_eq
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.rest_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.peek_line_text_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.next_line_start_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.take_line_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.delimiter_spec
#print axioms AnonRpcTor.Armv7.Proofs.Lexer.object_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.verify_parsed_correct
#print axioms AnonRpcTor.Armv7.Proofs.Dir.parsed_signed_small
#print axioms AnonRpcTor.Armv7.Proofs.Dir.consensus_parse_in
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.start_spec
#print axioms AnonRpcTor.Armv7.Proofs.Ntor3.finish_after_start
#print axioms AnonRpcTor.Armv7.Proofs.Head.read_head_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.parse_head_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.status_line_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.header_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.line_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.fields_loop_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.fields_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.trimmed_len_spec
#print axioms AnonRpcTor.Armv7.Proofs.Head.version_prefix_any
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.take_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.put_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.should_record_tag_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.recv_data_received_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.recv_cells_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.send_circuit_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.send_stream_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.recv_circuit_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.recv_stream_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.data_sent_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.sendme_received_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.data_received_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.validate_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowWindow.record_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.increase_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.decrease_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.update_rate_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.sendme_per_cwnd_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.ss_inc_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.eval_fullness_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.can_send_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.is_next_cell_sendme_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.data_sent_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.data_received_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.release_acked_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.steady_step_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.slow_start_pair_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.slow_start_step_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.reset_counters_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.note_channel_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.update_bdp_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.update_block_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.sendme_received_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.next_item_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.peek_keyword_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.text_since_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.authcert_parse_signed
#print axioms AnonRpcTor.Armv7.Proofs.Dir.authcert_parse_verify_correct
#print axioms AnonRpcTor.Armv7.Proofs.Dir.parse_document_signed
#print axioms AnonRpcTor.Armv7.Proofs.Dir.next_arg_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.args_next_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.cnext_item_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_r_text
#print axioms AnonRpcTor.Armv7.Proofs.Dir.consensus_parse_kas
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.separators_end_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.separator_from_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.keyword_ok_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.tag_ok_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.starts_with_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.object_data_ok_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.items_new_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.items_object_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.items_item_spec
#print axioms AnonRpcTor.Armv7.Proofs.OnionNetdoc.next_item_spec
#print axioms AnonRpcTor.Armv7.Proofs.FlowCc.rtt_update_ok
#print axioms AnonRpcTor.Armv7.Proofs.FlowCc.new_inv
#print axioms AnonRpcTor.Armv7.Proofs.FlowCc.data_sent_inv
#print axioms AnonRpcTor.Armv7.Proofs.FlowCc.sendme_received_inv
#print axioms AnonRpcTor.Armv7.Proofs.FlowCc.data_received_inv
#print axioms AnonRpcTor.Armv7.Proofs.FlowVegas.update_bdp_running
#print axioms AnonRpcTor.Armv7.Proofs.Dir.flag_bit_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.flags_argument_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.each_arg_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.flag_bits_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.split_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.param_values_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.weight_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_weight
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_section
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_flags
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_version
#print axioms AnonRpcTor.Armv7.Proofs.Dir.remaining_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.ranges_piece_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.version_mask_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.entries_piece_spec
#print axioms AnonRpcTor.Armv7.Proofs.Dir.protocols_parse_tc
#print axioms AnonRpcTor.Armv7.Proofs.Dir.consensus_protocols_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.check_ok
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_protocols
#print axioms AnonRpcTor.Armv7.Proofs.Dir.parse_socket
#print axioms AnonRpcTor.Armv7.Proofs.Dir.router_status_addresses
#print axioms AnonRpcTor.I686.Proofs.u8_spec
#print axioms AnonRpcTor.I686.Proofs.u16_spec
#print axioms AnonRpcTor.I686.Proofs.u32_spec
#print axioms AnonRpcTor.I686.Proofs.u64_spec
#print axioms AnonRpcTor.I686.Proofs.take_spec
#print axioms AnonRpcTor.I686.Proofs.array_spec
#print axioms AnonRpcTor.I686.Proofs.rest_spec
#print axioms AnonRpcTor.I686.Proofs.decode_total_spec
#print axioms AnonRpcTor.I686.Proofs.decode_spec
#print axioms AnonRpcTor.I686.Proofs.encode_fixed_spec
#print axioms AnonRpcTor.I686.Proofs.encode_var_spec
#print axioms AnonRpcTor.I686.Proofs.decode_encode_fixed
#print axioms AnonRpcTor.I686.Proofs.decode_encode_var
#print axioms AnonRpcTor.I686.Proofs.relay_from_u8_eq
#print axioms AnonRpcTor.I686.Proofs.relay_decode_spec
#print axioms AnonRpcTor.I686.Proofs.relay_encode_spec
#print axioms AnonRpcTor.I686.Proofs.relay_encode_too_long
#print axioms AnonRpcTor.I686.Proofs.relay_decode_encode
#print axioms AnonRpcTor.I686.Proofs.connected_parse_spec
#print axioms AnonRpcTor.I686.Proofs.end_reason_spec
#print axioms AnonRpcTor.I686.Proofs.sendme_v1_spec
#print axioms AnonRpcTor.I686.Proofs.parse_sendme_spec
#print axioms AnonRpcTor.I686.Proofs.sendme_round_trip
#print axioms AnonRpcTor.I686.Proofs.begin_spec
#print axioms AnonRpcTor.I686.Proofs.parse_extended2_spec
#print axioms AnonRpcTor.I686.Proofs.parse_resolved_spec
#print axioms AnonRpcTor.I686.Proofs.link_write_spec
#print axioms AnonRpcTor.I686.Proofs.extend2_spec
#print axioms AnonRpcTor.I686.Proofs.weight_spec
#print axioms AnonRpcTor.I686.Proofs.weight_plain
#print axioms AnonRpcTor.I686.Proofs.weight_dir
#print axioms AnonRpcTor.I686.Proofs.scaled_spec
#print axioms AnonRpcTor.I686.Proofs.scaled_wraps
#print axioms AnonRpcTor.I686.Proofs.bits_upper_spec
#print axioms AnonRpcTor.I686.Proofs.find_spec
#print axioms AnonRpcTor.I686.Proofs.remove_spec
#print axioms AnonRpcTor.I686.Proofs.bucket_center_spec
#print axioms AnonRpcTor.I686.Proofs.timeout_scale_spec
#print axioms AnonRpcTor.I686.Proofs.scaled_ms_spec
#print axioms AnonRpcTor.I686.Proofs.scaled_ms_build
#print axioms AnonRpcTor.I686.Proofs.mul_spec
#print axioms AnonRpcTor.I686.Proofs.exp_fraction_spec
#print axioms AnonRpcTor.I686.Proofs.exp2_scaled_spec
#print axioms AnonRpcTor.I686.Proofs.quantile_spec
#print axioms AnonRpcTor.I686.Proofs.set_digest_spec
#print axioms AnonRpcTor.I686.Proofs.recognize_spec
#print axioms AnonRpcTor.I686.Proofs.recognize_set_digest
#print axioms AnonRpcTor.I686.Proofs.tor1_layer_new_spec
#print axioms AnonRpcTor.I686.Proofs.push_spec
#print axioms AnonRpcTor.I686.Proofs.has_virtual_spec
#print axioms AnonRpcTor.I686.Proofs.push_virtual_spec
#print axioms AnonRpcTor.I686.Proofs.token_spec
#print axioms AnonRpcTor.I686.Proofs.is_token_spec
#print axioms AnonRpcTor.I686.Proofs.is_text_spec
#print axioms AnonRpcTor.I686.Proofs.newline_spec
#print axioms AnonRpcTor.I686.Proofs.skip_empty_lines_spec
#print axioms AnonRpcTor.I686.Proofs.request_spec
#print axioms AnonRpcTor.I686.Proofs.keyword_spec
#print axioms AnonRpcTor.I686.Proofs.read_cert_spec
#print axioms AnonRpcTor.I686.Proofs.auth_challenge_parse_spec
#print axioms AnonRpcTor.I686.Proofs.read_address_spec
#print axioms AnonRpcTor.I686.Proofs.write_address_spec
#print axioms AnonRpcTor.I686.Proofs.client_body_spec
#print axioms AnonRpcTor.I686.Proofs.versions_body_spec
#print axioms AnonRpcTor.I686.Proofs.x25519_spec
#print axioms AnonRpcTor.I686.Proofs.x25519_base_spec
#print axioms AnonRpcTor.I686.Proofs.is_contributory_spec
#print axioms AnonRpcTor.I686.Proofs.sha3_new_spec
#print axioms AnonRpcTor.I686.Proofs.sha3_update_spec
#print axioms AnonRpcTor.I686.Proofs.sha3_finalize_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor.secret_mac_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor.auth_mac_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor.finish_core
#print axioms AnonRpcTor.I686.Proofs.Ntor.start_spec
#print axioms AnonRpcTor.I686.Proofs.NtorKdf.hkdf_expand_spec
#print axioms AnonRpcTor.I686.Proofs.NtorKdf.finish_spec
#print axioms AnonRpcTor.I686.Proofs.HsNtor.secret_mac_spec
#print axioms AnonRpcTor.I686.Proofs.HsNtor.auth_mac_spec
#print axioms AnonRpcTor.I686.Proofs.HsNtor.keyed_spec
#print axioms AnonRpcTor.I686.Proofs.HsNtorFinish.finish_spec
#print axioms AnonRpcTor.I686.Proofs.HsNtorFinish.keyed_mac_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor3.secret_hash_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor3.auth_hash_spec
#print axioms AnonRpcTor.I686.Proofs.Fast.kdf_tor_spec
#print axioms AnonRpcTor.I686.Proofs.Cert.ed_parse_spec
#print axioms AnonRpcTor.I686.Proofs.Cert.cross_parse_spec
#print axioms AnonRpcTor.I686.Proofs.Cert.ed_parse_vector
#print axioms AnonRpcTor.I686.Proofs.Cert.cross_parse_vector
#print axioms AnonRpcTor.I686.Proofs.Channel.verify_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.sha1_of_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.sha256_of_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.digests_new_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.rsa_verify_true
#print axioms AnonRpcTor.I686.Proofs.Dir.signature_valid_correct
#print axioms AnonRpcTor.I686.Proofs.Dir.verify_correct
#print axioms AnonRpcTor.I686.Proofs.Dir.identity_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.object_verifies_true
#print axioms AnonRpcTor.I686.Proofs.Dir.authcert_verify_correct
#print axioms AnonRpcTor.I686.Proofs.Dir.check_lifetime_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.verify_sound
#print axioms AnonRpcTor.I686.Proofs.Dir.authcert_verify_sound
#print axioms AnonRpcTor.I686.Proofs.Dir.b64_fixed_some
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_r
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_m
#print axioms AnonRpcTor.I686.Proofs.Dir.valid_nickname_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.parse_document_keys
#print axioms AnonRpcTor.I686.Proofs.Dir.microdesc_digest_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.b64_fixed_ok
#print axioms AnonRpcTor.I686.Proofs.OnionChecksum.parse_spec
#print axioms AnonRpcTor.I686.Proofs.OnionChecksum.checksum_spec
#print axioms AnonRpcTor.I686.Proofs.OnionDesc.decrypt_aes_spec
#print axioms AnonRpcTor.I686.Proofs.OnionOuter.verify_spec
#print axioms AnonRpcTor.I686.Proofs.OnionCertified.certified_ok
#print axioms AnonRpcTor.I686.Proofs.Tor1Client.encrypt_spec
#print axioms AnonRpcTor.I686.Proofs.Tor1Client.decrypt_spec
#print axioms AnonRpcTor.I686.Proofs.Tor1Stack.encrypt_spec
#print axioms AnonRpcTor.I686.Proofs.Tor1Stack.decrypt_spec
#print axioms AnonRpcTor.I686.Proofs.HsSha3.new_spec
#print axioms AnonRpcTor.I686.Proofs.HsSha3.originate_spec
#print axioms AnonRpcTor.I686.Proofs.HsSha3.decrypt_spec
#print axioms AnonRpcTor.I686.Proofs.Tor1Virtual.encrypt_spec
#print axioms AnonRpcTor.I686.Proofs.Tor1Virtual.decrypt_spec
#print axioms AnonRpcTor.I686.Cgo.Host.externals
#print axioms AnonRpcTor.I686.Cgo.client_encrypt_cgo
#print axioms AnonRpcTor.I686.Cgo.client_decrypt_cgo
#print axioms AnonRpcTor.I686.Cgo.client_encrypt_mixed
#print axioms AnonRpcTor.I686.Cgo.client_decrypt_mixed
#print axioms AnonRpcTor.I686.Cgo.push_cgo_hop_spec
#print axioms AnonRpcTor.I686.Cgo.cgo_hop_setup_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWeighted.weighted_index_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWeighted.weights_total_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWeighted.draw_position_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWeighted.u64_rejection_inclusive_spec
#print axioms AnonRpcTor.I686.Proofs.FenwickNew.new_spec
#print axioms AnonRpcTor.I686.Proofs.TextLen.controls_spec
#print axioms AnonRpcTor.I686.Proofs.TextLen.text_len_rust
#print axioms AnonRpcTor.I686.Proofs.TextLen.text_len_spec
#print axioms AnonRpcTor.I686.Circuit.send_on_eq
#print axioms AnonRpcTor.I686.Circuit.send_on_mixed
#print axioms AnonRpcTor.I686.Circuit.on_relay_relay
#print axioms AnonRpcTor.I686.Circuit.on_relay_mixed
#print axioms AnonRpcTor.I686.Circuit.finish_cgo
#print axioms AnonRpcTor.I686.Circuit.finish_ntor3_tor1
#print axioms AnonRpcTor.I686.Circuit.finish_ntor
#print axioms AnonRpcTor.I686.Circuit.finish_fast
#print axioms AnonRpcTor.I686.Proofs.Fast.finish_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.parse_document_frame
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_frame
#print axioms AnonRpcTor.I686.Proofs.Dir.take_line_frame
#print axioms AnonRpcTor.I686.Proofs.Dir.object_frame
#print axioms AnonRpcTor.I686.Proofs.Ntor3.message_kdf_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor3.final_keys_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor3.finish_spec
#print axioms AnonRpcTor.I686.Proofs.Channel.verify_spec
#print axioms AnonRpcTor.I686.Proofs.Channel.cross_digest_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.new_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.seek_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.position_eq
#print axioms AnonRpcTor.I686.Proofs.Lexer.rest_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.peek_line_text_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.next_line_start_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.take_line_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.delimiter_spec
#print axioms AnonRpcTor.I686.Proofs.Lexer.object_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.verify_parsed_correct
#print axioms AnonRpcTor.I686.Proofs.Dir.parsed_signed_small
#print axioms AnonRpcTor.I686.Proofs.Dir.consensus_parse_in
#print axioms AnonRpcTor.I686.Proofs.Ntor3.start_spec
#print axioms AnonRpcTor.I686.Proofs.Ntor3.finish_after_start
#print axioms AnonRpcTor.I686.Proofs.Head.read_head_spec
#print axioms AnonRpcTor.I686.Proofs.Head.parse_head_spec
#print axioms AnonRpcTor.I686.Proofs.Head.status_line_spec
#print axioms AnonRpcTor.I686.Proofs.Head.header_spec
#print axioms AnonRpcTor.I686.Proofs.Head.line_spec
#print axioms AnonRpcTor.I686.Proofs.Head.fields_loop_spec
#print axioms AnonRpcTor.I686.Proofs.Head.fields_spec
#print axioms AnonRpcTor.I686.Proofs.Head.trimmed_len_spec
#print axioms AnonRpcTor.I686.Proofs.Head.version_prefix_any
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.take_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.put_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.should_record_tag_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.recv_data_received_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.recv_cells_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.send_circuit_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.send_stream_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.recv_circuit_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.recv_stream_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.data_sent_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.sendme_received_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.data_received_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.validate_spec
#print axioms AnonRpcTor.I686.Proofs.FlowWindow.record_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.increase_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.decrease_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.update_rate_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.sendme_per_cwnd_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.ss_inc_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.eval_fullness_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.can_send_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.is_next_cell_sendme_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.data_sent_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.data_received_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.release_acked_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.steady_step_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.slow_start_pair_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.slow_start_step_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.reset_counters_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.note_channel_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.update_bdp_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.update_block_spec
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.sendme_received_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.next_item_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.peek_keyword_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.text_since_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.authcert_parse_signed
#print axioms AnonRpcTor.I686.Proofs.Dir.authcert_parse_verify_correct
#print axioms AnonRpcTor.I686.Proofs.Dir.parse_document_signed
#print axioms AnonRpcTor.I686.Proofs.Dir.next_arg_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.args_next_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.cnext_item_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_r_text
#print axioms AnonRpcTor.I686.Proofs.Dir.consensus_parse_kas
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.separators_end_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.separator_from_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.keyword_ok_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.tag_ok_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.starts_with_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.object_data_ok_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.items_new_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.items_object_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.items_item_spec
#print axioms AnonRpcTor.I686.Proofs.OnionNetdoc.next_item_spec
#print axioms AnonRpcTor.I686.Proofs.FlowCc.rtt_update_ok
#print axioms AnonRpcTor.I686.Proofs.FlowCc.new_inv
#print axioms AnonRpcTor.I686.Proofs.FlowCc.data_sent_inv
#print axioms AnonRpcTor.I686.Proofs.FlowCc.sendme_received_inv
#print axioms AnonRpcTor.I686.Proofs.FlowCc.data_received_inv
#print axioms AnonRpcTor.I686.Proofs.FlowVegas.update_bdp_running
#print axioms AnonRpcTor.I686.Proofs.Dir.flag_bit_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.flags_argument_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.each_arg_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.flag_bits_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.split_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.param_values_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.weight_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_weight
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_section
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_flags
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_version
#print axioms AnonRpcTor.I686.Proofs.Dir.remaining_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.ranges_piece_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.version_mask_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.entries_piece_spec
#print axioms AnonRpcTor.I686.Proofs.Dir.protocols_parse_tc
#print axioms AnonRpcTor.I686.Proofs.Dir.consensus_protocols_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.check_ok
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_protocols
#print axioms AnonRpcTor.I686.Proofs.Dir.parse_socket
#print axioms AnonRpcTor.I686.Proofs.Dir.router_status_addresses
#print axioms AnonRpcTor.Wasm32.Proofs.u8_spec
#print axioms AnonRpcTor.Wasm32.Proofs.u16_spec
#print axioms AnonRpcTor.Wasm32.Proofs.u32_spec
#print axioms AnonRpcTor.Wasm32.Proofs.u64_spec
#print axioms AnonRpcTor.Wasm32.Proofs.take_spec
#print axioms AnonRpcTor.Wasm32.Proofs.array_spec
#print axioms AnonRpcTor.Wasm32.Proofs.rest_spec
#print axioms AnonRpcTor.Wasm32.Proofs.decode_total_spec
#print axioms AnonRpcTor.Wasm32.Proofs.decode_spec
#print axioms AnonRpcTor.Wasm32.Proofs.encode_fixed_spec
#print axioms AnonRpcTor.Wasm32.Proofs.encode_var_spec
#print axioms AnonRpcTor.Wasm32.Proofs.decode_encode_fixed
#print axioms AnonRpcTor.Wasm32.Proofs.decode_encode_var
#print axioms AnonRpcTor.Wasm32.Proofs.relay_from_u8_eq
#print axioms AnonRpcTor.Wasm32.Proofs.relay_decode_spec
#print axioms AnonRpcTor.Wasm32.Proofs.relay_encode_spec
#print axioms AnonRpcTor.Wasm32.Proofs.relay_encode_too_long
#print axioms AnonRpcTor.Wasm32.Proofs.relay_decode_encode
#print axioms AnonRpcTor.Wasm32.Proofs.connected_parse_spec
#print axioms AnonRpcTor.Wasm32.Proofs.end_reason_spec
#print axioms AnonRpcTor.Wasm32.Proofs.sendme_v1_spec
#print axioms AnonRpcTor.Wasm32.Proofs.parse_sendme_spec
#print axioms AnonRpcTor.Wasm32.Proofs.sendme_round_trip
#print axioms AnonRpcTor.Wasm32.Proofs.begin_spec
#print axioms AnonRpcTor.Wasm32.Proofs.parse_extended2_spec
#print axioms AnonRpcTor.Wasm32.Proofs.parse_resolved_spec
#print axioms AnonRpcTor.Wasm32.Proofs.link_write_spec
#print axioms AnonRpcTor.Wasm32.Proofs.extend2_spec
#print axioms AnonRpcTor.Wasm32.Proofs.weight_spec
#print axioms AnonRpcTor.Wasm32.Proofs.weight_plain
#print axioms AnonRpcTor.Wasm32.Proofs.weight_dir
#print axioms AnonRpcTor.Wasm32.Proofs.scaled_spec
#print axioms AnonRpcTor.Wasm32.Proofs.scaled_wraps
#print axioms AnonRpcTor.Wasm32.Proofs.bits_upper_spec
#print axioms AnonRpcTor.Wasm32.Proofs.find_spec
#print axioms AnonRpcTor.Wasm32.Proofs.remove_spec
#print axioms AnonRpcTor.Wasm32.Proofs.bucket_center_spec
#print axioms AnonRpcTor.Wasm32.Proofs.timeout_scale_spec
#print axioms AnonRpcTor.Wasm32.Proofs.scaled_ms_spec
#print axioms AnonRpcTor.Wasm32.Proofs.scaled_ms_build
#print axioms AnonRpcTor.Wasm32.Proofs.mul_spec
#print axioms AnonRpcTor.Wasm32.Proofs.exp_fraction_spec
#print axioms AnonRpcTor.Wasm32.Proofs.exp2_scaled_spec
#print axioms AnonRpcTor.Wasm32.Proofs.quantile_spec
#print axioms AnonRpcTor.Wasm32.Proofs.set_digest_spec
#print axioms AnonRpcTor.Wasm32.Proofs.recognize_spec
#print axioms AnonRpcTor.Wasm32.Proofs.recognize_set_digest
#print axioms AnonRpcTor.Wasm32.Proofs.tor1_layer_new_spec
#print axioms AnonRpcTor.Wasm32.Proofs.push_spec
#print axioms AnonRpcTor.Wasm32.Proofs.has_virtual_spec
#print axioms AnonRpcTor.Wasm32.Proofs.push_virtual_spec
#print axioms AnonRpcTor.Wasm32.Proofs.token_spec
#print axioms AnonRpcTor.Wasm32.Proofs.is_token_spec
#print axioms AnonRpcTor.Wasm32.Proofs.is_text_spec
#print axioms AnonRpcTor.Wasm32.Proofs.newline_spec
#print axioms AnonRpcTor.Wasm32.Proofs.skip_empty_lines_spec
#print axioms AnonRpcTor.Wasm32.Proofs.request_spec
#print axioms AnonRpcTor.Wasm32.Proofs.keyword_spec
#print axioms AnonRpcTor.Wasm32.Proofs.read_cert_spec
#print axioms AnonRpcTor.Wasm32.Proofs.auth_challenge_parse_spec
#print axioms AnonRpcTor.Wasm32.Proofs.read_address_spec
#print axioms AnonRpcTor.Wasm32.Proofs.write_address_spec
#print axioms AnonRpcTor.Wasm32.Proofs.client_body_spec
#print axioms AnonRpcTor.Wasm32.Proofs.versions_body_spec
#print axioms AnonRpcTor.Wasm32.Proofs.x25519_spec
#print axioms AnonRpcTor.Wasm32.Proofs.x25519_base_spec
#print axioms AnonRpcTor.Wasm32.Proofs.is_contributory_spec
#print axioms AnonRpcTor.Wasm32.Proofs.sha3_new_spec
#print axioms AnonRpcTor.Wasm32.Proofs.sha3_update_spec
#print axioms AnonRpcTor.Wasm32.Proofs.sha3_finalize_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor.secret_mac_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor.auth_mac_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor.finish_core
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor.start_spec
#print axioms AnonRpcTor.Wasm32.Proofs.NtorKdf.hkdf_expand_spec
#print axioms AnonRpcTor.Wasm32.Proofs.NtorKdf.finish_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsNtor.secret_mac_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsNtor.auth_mac_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsNtor.keyed_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsNtorFinish.finish_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsNtorFinish.keyed_mac_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.secret_hash_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.auth_hash_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Fast.kdf_tor_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Cert.ed_parse_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Cert.cross_parse_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Cert.ed_parse_vector
#print axioms AnonRpcTor.Wasm32.Proofs.Cert.cross_parse_vector
#print axioms AnonRpcTor.Wasm32.Proofs.Channel.verify_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.sha1_of_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.sha256_of_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.digests_new_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.rsa_verify_true
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.signature_valid_correct
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.verify_correct
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.identity_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.object_verifies_true
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.authcert_verify_correct
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.check_lifetime_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.verify_sound
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.authcert_verify_sound
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.b64_fixed_some
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_r
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_m
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.valid_nickname_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.parse_document_keys
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.microdesc_digest_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.b64_fixed_ok
#print axioms AnonRpcTor.Wasm32.Proofs.OnionChecksum.parse_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionChecksum.checksum_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionDesc.decrypt_aes_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionOuter.verify_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionCertified.certified_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Tor1Client.encrypt_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Tor1Client.decrypt_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Tor1Stack.encrypt_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Tor1Stack.decrypt_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsSha3.new_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsSha3.originate_spec
#print axioms AnonRpcTor.Wasm32.Proofs.HsSha3.decrypt_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Tor1Virtual.encrypt_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Tor1Virtual.decrypt_spec
#print axioms AnonRpcTor.Wasm32.Cgo.Host.externals
#print axioms AnonRpcTor.Wasm32.Cgo.client_encrypt_cgo
#print axioms AnonRpcTor.Wasm32.Cgo.client_decrypt_cgo
#print axioms AnonRpcTor.Wasm32.Cgo.client_encrypt_mixed
#print axioms AnonRpcTor.Wasm32.Cgo.client_decrypt_mixed
#print axioms AnonRpcTor.Wasm32.Cgo.push_cgo_hop_spec
#print axioms AnonRpcTor.Wasm32.Cgo.cgo_hop_setup_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWeighted.weighted_index_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWeighted.weights_total_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWeighted.draw_position_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWeighted.u64_rejection_inclusive_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FenwickNew.new_spec
#print axioms AnonRpcTor.Wasm32.Proofs.TextLen.controls_spec
#print axioms AnonRpcTor.Wasm32.Proofs.TextLen.text_len_rust
#print axioms AnonRpcTor.Wasm32.Proofs.TextLen.text_len_spec
#print axioms AnonRpcTor.Wasm32.Circuit.send_on_eq
#print axioms AnonRpcTor.Wasm32.Circuit.send_on_mixed
#print axioms AnonRpcTor.Wasm32.Circuit.on_relay_relay
#print axioms AnonRpcTor.Wasm32.Circuit.on_relay_mixed
#print axioms AnonRpcTor.Wasm32.Circuit.finish_cgo
#print axioms AnonRpcTor.Wasm32.Circuit.finish_ntor3_tor1
#print axioms AnonRpcTor.Wasm32.Circuit.finish_ntor
#print axioms AnonRpcTor.Wasm32.Circuit.finish_fast
#print axioms AnonRpcTor.Wasm32.Proofs.Fast.finish_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.parse_document_frame
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_frame
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.take_line_frame
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.object_frame
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.message_kdf_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.final_keys_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.finish_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Channel.verify_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Channel.cross_digest_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.new_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.seek_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.position_eq
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.rest_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.peek_line_text_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.next_line_start_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.take_line_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.delimiter_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Lexer.object_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.verify_parsed_correct
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.parsed_signed_small
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.consensus_parse_in
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.start_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Ntor3.finish_after_start
#print axioms AnonRpcTor.Wasm32.Proofs.Head.read_head_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.parse_head_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.status_line_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.header_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.line_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.fields_loop_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.fields_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.trimmed_len_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Head.version_prefix_any
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.take_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.put_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.should_record_tag_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.recv_data_received_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.recv_cells_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.send_circuit_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.send_stream_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.recv_circuit_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.recv_stream_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.data_sent_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.sendme_received_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.data_received_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.validate_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowWindow.record_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.increase_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.decrease_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.update_rate_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.sendme_per_cwnd_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.ss_inc_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.eval_fullness_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.can_send_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.is_next_cell_sendme_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.data_sent_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.data_received_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.release_acked_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.steady_step_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.slow_start_pair_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.slow_start_step_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.reset_counters_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.note_channel_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.update_bdp_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.update_block_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.sendme_received_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.next_item_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.peek_keyword_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.text_since_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.authcert_parse_signed
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.authcert_parse_verify_correct
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.parse_document_signed
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.next_arg_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.args_next_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.cnext_item_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_r_text
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.consensus_parse_kas
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.separators_end_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.separator_from_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.keyword_ok_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.tag_ok_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.starts_with_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.object_data_ok_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.items_new_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.items_object_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.items_item_spec
#print axioms AnonRpcTor.Wasm32.Proofs.OnionNetdoc.next_item_spec
#print axioms AnonRpcTor.Wasm32.Proofs.FlowCc.rtt_update_ok
#print axioms AnonRpcTor.Wasm32.Proofs.FlowCc.new_inv
#print axioms AnonRpcTor.Wasm32.Proofs.FlowCc.data_sent_inv
#print axioms AnonRpcTor.Wasm32.Proofs.FlowCc.sendme_received_inv
#print axioms AnonRpcTor.Wasm32.Proofs.FlowCc.data_received_inv
#print axioms AnonRpcTor.Wasm32.Proofs.FlowVegas.update_bdp_running
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.flag_bit_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.flags_argument_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.each_arg_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.flag_bits_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.split_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.param_values_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.weight_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_weight
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_section
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_flags
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_version
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.remaining_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.ranges_piece_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.version_mask_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.entries_piece_spec
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.protocols_parse_tc
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.consensus_protocols_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.check_ok
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_protocols
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.parse_socket
#print axioms AnonRpcTor.Wasm32.Proofs.Dir.router_status_addresses
#print axioms AnonRpcTor.Proofs.Dir.split_spec
#print axioms AnonRpcTor.Proofs.Dir.param_values_ok
#print axioms AnonRpcTor.Proofs.Dir.weight_ok
#print axioms AnonRpcTor.Proofs.Dir.router_status_weight
#print axioms AnonRpcTor.Proofs.Dir.u32_from_str_ok
#print axioms AnonRpcTor.Proofs.Dir.u32_from_str_err
#print axioms AnonRpcTor.Proofs.Dir.router_status_section
#print axioms AnonRpcTor.Proofs.Dir.router_status_flags
#print axioms AnonRpcTor.Proofs.Dir.router_status_version
#print axioms AnonRpcTor.Proofs.Dir.remaining_spec
#print axioms AnonRpcTor.Proofs.Dir.ranges_piece_spec
#print axioms AnonRpcTor.Proofs.Dir.version_mask_ok
#print axioms AnonRpcTor.Proofs.Dir.entries_piece_spec
#print axioms AnonRpcTor.Proofs.Dir.protocols_parse_tc
#print axioms AnonRpcTor.Proofs.Dir.consensus_protocols_ok
#print axioms AnonRpcTor.Proofs.Dir.check_ok
#print axioms AnonRpcTor.Proofs.Dir.router_status_protocols
#print axioms AnonRpcTor.Proofs.Dir.parse_socket
#print axioms AnonRpcTor.Proofs.Dir.readSocket_iff
#print axioms AnonRpcTor.Proofs.Dir.readGroups_ok
#print axioms AnonRpcTor.Proofs.Dir.readGroups_of
#print axioms AnonRpcTor.Proofs.Dir.readIpv4_ok
#print axioms AnonRpcTor.Proofs.Dir.readIpv4_of
#print axioms AnonRpcTor.Proofs.Dir.readIpv6_ok
#print axioms AnonRpcTor.Proofs.Dir.readIpv6_of
#print axioms AnonRpcTor.Proofs.Dir.router_status_addresses
