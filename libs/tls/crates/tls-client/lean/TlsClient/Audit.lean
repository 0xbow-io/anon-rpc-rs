/-
The axiom audit. `#audit_axioms` walks every declaration of every `TlsClient` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import TlsClient.Funs
import TlsClient.Proofs.Schedule
import TlsClient.Proofs.Record
import TlsClient.Proofs.Codec
import TlsClient.Proofs.Machine
import TlsClient.Proofs.Hello
import TlsClient.Proofs.Protect
import TlsClient.Proofs.Agree
import TlsClient.Proofs.Steps
import TlsClient.Proofs.Client
import TlsClient.Proofs.Authentication
import TlsClient.Proofs.Cache
import TlsClient.Proofs.Versions
import TlsClient.Proofs.Dual
import TlsClient.Proofs.DualHello
import TlsClient.Proofs.Prf
import TlsClient.Proofs.Hello12
import TlsClient.Proofs.Offer12
import TlsClient.Proofs.Flight12
import TlsClient.Proofs.Cert12
import TlsClient.Proofs.Ske12
import TlsClient.Proofs.Auth12
import TlsClient.Proofs.Request12
import TlsClient.Wasm32.Proofs.Carried
import TlsClient.X86.Proofs.Carried

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`TlsClient).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no TlsClient declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms TlsClient.LabelP.hkdf_label_spec
#print axioms TlsClient.HkdfP.expand_spec
#print axioms TlsClient.ScheduleP.extract_spec
#print axioms TlsClient.ScheduleP.expand_label_spec
#print axioms TlsClient.ScheduleP.expand_label_secret_spec
#print axioms TlsClient.ScheduleP.derive_secret_from_hash_spec
#print axioms TlsClient.ScheduleP.empty_hash_spec
#print axioms TlsClient.ScheduleP.derived_secret_spec
#print axioms TlsClient.ScheduleP.early_secret_spec
#print axioms TlsClient.ScheduleP.handshake_secret_spec
#print axioms TlsClient.ScheduleP.master_secret_spec
#print axioms TlsClient.ScheduleP.next_application_traffic_secret_spec
#print axioms TlsClient.ScheduleP.finished_key_spec
#print axioms TlsClient.ScheduleP.verify_data_from_hash_spec
#print axioms TlsClient.ScheduleP.traffic_keys_spec
#print axioms TlsClient.ScheduleP.exporter_spec
#print axioms TlsClient.ScheduleP.ct_equal_spec
#print axioms TlsClient.RecordP.from_code_spec
#print axioms TlsClient.RecordP.check_plaintext_record_spec
#print axioms TlsClient.RecordP.parse_inner_plaintext_spec
#print axioms TlsClient.RecordP.nonce_spec
#print axioms TlsClient.RecordP.header_bytes_spec
#print axioms TlsClient.RecordP.next_nonce_spec
#print axioms TlsClient.CodecP.take_spec
#print axioms TlsClient.CodecP.uint_spec
#print axioms TlsClient.CodecP.u8_spec
#print axioms TlsClient.CodecP.u16_spec
#print axioms TlsClient.CodecP.vector_spec
#print axioms TlsClient.CodecP.finish_spec
#print axioms TlsClient.CodecP.bytes_spec
#print axioms TlsClient.CodecP.w_u8_spec
#print axioms TlsClient.CodecP.w_u16_spec
#print axioms TlsClient.CodecP.w_uint_spec
#print axioms TlsClient.CodecP.w_vector_spec
#print axioms TlsClient.MachineP.next_spec
#print axioms TlsClient.MachineP.is_hrr_spec
#print axioms TlsClient.MachineP.received_spec
#print axioms TlsClient.CodecP.many_loop
#print axioms TlsClient.MessageP.allowed_in_spec
#print axioms TlsClient.MessageP.check_extension_data_spec
#print axioms TlsClient.MessageP.find_spec
#print axioms TlsClient.MessageP.decode_extension_spec
#print axioms TlsClient.MessageP.decode_extensions_spec
#print axioms TlsClient.MessageP.decode_server_hello_spec
#print axioms TlsClient.MessageP.decode_encrypted_extensions_spec
#print axioms TlsClient.MessageP.decode_certificate_request_spec
#print axioms TlsClient.MessageP.decode_certificate_spec
#print axioms TlsClient.MessageP.decode_certificate_verify_spec
#print axioms TlsClient.MessageP.decode_finished_spec
#print axioms TlsClient.MessageP.decode_key_update_spec
#print axioms TlsClient.ChecksP.check_server_hello_common_spec
#print axioms TlsClient.ChecksP.check_hello_retry_request_spec
#print axioms TlsClient.ChecksP.check_server_hello_spec
#print axioms TlsClient.ChecksP.check_encrypted_extensions_spec
#print axioms TlsClient.EncodeP.encode_client_hello_ok
#print axioms TlsClient.EncodeP.offered_spec
#print axioms TlsClient.EncodeP.room_spec
#print axioms TlsClient.EncodeP.room_enough
#print axioms TlsClient.ProtectP.open_spec
#print axioms TlsClient.ProtectP.seal_spec
#print axioms TlsClient.AgreeP.agree_spec
#print axioms TlsClient.SessionP.update_spec
#print axioms TlsClient.SessionP.current_spec
#print axioms TlsClient.SessionP.encrypted_extensions_spec
#print axioms TlsClient.SessionP.certificate_request_spec
#print axioms TlsClient.SessionP.certificate_spec
#print axioms TlsClient.SessionP.certificate_verify_spec
#print axioms TlsClient.SessionP.plaintext_record_spec
#print axioms TlsClient.SessionP.seal_io_spec
#print axioms TlsClient.SessionP.send_handshake_spec
#print axioms TlsClient.SessionP.protection_spec
#print axioms TlsClient.SessionP.application_secrets_spec
#print axioms TlsClient.SessionP.finished_spec
#print axioms TlsClient.SessionP.server_hello_plain_spec
#print axioms TlsClient.EncodeP.hello_fwd
#print axioms TlsClient.EncodeP.client_hello_back
#print axioms TlsClient.SessionP.generate_shares_spec
#print axioms TlsClient.SessionP.copy_publics_spec
#print axioms TlsClient.SessionP.encode_hello_spec
#print axioms TlsClient.SessionP.hello_retry_request_spec
#print axioms TlsClient.SessionP.step_refuses
#print axioms TlsClient.SessionP.step_state
#print axioms TlsClient.SessionP.handle_spec
#print axioms TlsClient.SessionP.state_start_spec
#print axioms TlsClient.SessionP.message_len_spec
#print axioms TlsClient.SessionP.send_alert_spec
#print axioms TlsClient.SessionP.post_handshake_spec
#print axioms TlsClient.SessionP.message_spec
#print axioms TlsClient.SessionP.messages_spec
#print axioms TlsClient.SessionP.record_spec
#print axioms TlsClient.SessionP.input_spec
#print axioms TlsClient.SessionP.release_buffers_spec
#print axioms TlsClient.SessionP.client_release_buffers_spec
#print axioms TlsClient.SessionP.write_spec
#print axioms TlsClient.SessionP.read_spec
#print axioms TlsClient.SessionP.close_spec
#print axioms TlsClient.SessionP.consume_output_spec
#print axioms TlsClient.SessionP.run_authentic
#print axioms TlsClient.SessionP.run_received
#print axioms TlsClient.SessionP.new_spec
#print axioms TlsClient.SessionP.client_input_spec
#print axioms TlsClient.SessionP.client_write_spec
#print axioms TlsClient.SessionP.client_read_spec
#print axioms TlsClient.SessionP.client_close_spec
#print axioms TlsClient.SessionP.client_consume_spec
#print axioms TlsClient.SessionP.failed_spec
#print axioms TlsClient.SessionP.unconnected_spec
#print axioms TlsClient.SessionP.export_spec
#print axioms TlsClient.SessionP.connected_iff
#print axioms TlsClient.SessionP.connected_spec
#print axioms TlsClient.TrustP.verifyServer_filter
#print axioms TlsClient.TrustP.roots_built
#print axioms TlsClient.TrustP.applied_constraints_spec
#print axioms TlsClient.TrustP.roots_law
#print axioms TlsClient.TrustP.roots_law_added
#print axioms TlsClient.TrustP.roots_prepared
#print axioms TlsClient.TrustP.web_pki_law
#print axioms TlsClient.TrustP.either_law
#print axioms TlsClient.TrustP.arc_law
#print axioms TlsClient.TrustP.auth_law
#print axioms TlsClient.CacheP.default_spec
#print axioms TlsClient.CacheP.get_spec
#print axioms TlsClient.CacheP.put_refused
#print axioms TlsClient.CacheP.put_spec
#print axioms TlsClient.VersionsP.new_eq
#print axioms TlsClient.VersionsP.output_eq
#print axioms TlsClient.VersionsP.status_eq
#print axioms TlsClient.VersionsP.is_connected_eq
#print axioms TlsClient.VersionsP.peer_closed_eq
#print axioms TlsClient.VersionsP.has_plaintext_eq
#print axioms TlsClient.VersionsP.error_eq
#print axioms TlsClient.VersionsP.negotiated_group_eq
#print axioms TlsClient.VersionsP.cipher_suite_eq
#print axioms TlsClient.VersionsP.alpn_protocol_eq
#print axioms TlsClient.VersionsP.export_eq
#print axioms TlsClient.VersionsP.version_eq
#print axioms TlsClient.VersionsP.suite_code_eq
#print axioms TlsClient.VersionsP.consume_output_eq
#print axioms TlsClient.VersionsP.input_eq
#print axioms TlsClient.VersionsP.read_eq
#print axioms TlsClient.VersionsP.write_eq
#print axioms TlsClient.VersionsP.release_buffers_eq
#print axioms TlsClient.VersionsP.close_eq
#print axioms TlsClient.EncodeP.dual_encode_spec
#print axioms TlsClient.DualP.new_core
#print axioms TlsClient.DualP.input_eq
#print axioms TlsClient.PrfP.prf_spec
#print axioms TlsClient.PrfP.default_law
#print axioms TlsClient.PrfP.extended_master_secret_spec
#print axioms TlsClient.PrfP.key_block_spec
#print axioms TlsClient.PrfP.verify_data_spec
#print axioms TlsClient.Hello12P.decode_server_hello_spec
#print axioms TlsClient.Hello12P.chosen_protocol_spec
#print axioms TlsClient.Hello12P.check_extensions_spec
#print axioms TlsClient.Hello12P.server_hello_spec
#print axioms TlsClient.Hello12P.sentinel_refused
#print axioms TlsClient.Hello12P.server_hello_sentinel
#print axioms TlsClient.Offer12P.suites_12_spec
#print axioms TlsClient.Offer12P.offer_new_spec
#print axioms TlsClient.Offer12P.server_hello_offer
#print axioms TlsClient.Offer12P.start_offer
#print axioms TlsClient.Flight12P.key_block_spec12
#print axioms TlsClient.Flight12P.finished_message_spec
#print axioms TlsClient.Flight12P.record_keys_spec
#print axioms TlsClient.Flight12P.server_hello_done_spec
#print axioms TlsClient.Flight12P.finished_spec12
#print axioms TlsClient.Cert12P.form13_decodes
#print axioms TlsClient.Cert12P.to_tls13_spec
#print axioms TlsClient.Cert12P.certificate_spec12
#print axioms TlsClient.Cert12P.decode_certificate_status_spec
#print axioms TlsClient.Cert12P.certificate_status_spec12
#print axioms TlsClient.Ske12P.decode_server_key_exchange_spec
#print axioms TlsClient.Ske12P.scheme12_fits
#print axioms TlsClient.Ske12P.signer_of_spec
#print axioms TlsClient.Ske12P.signer_spec
#print axioms TlsClient.Ske12P.schemes_contains
#print axioms TlsClient.Ske12P.groups_spec
#print axioms TlsClient.Ske12P.generate_ecdhe_spec
#print axioms TlsClient.Ske12P.agree_spec12
#print axioms TlsClient.Ske12P.check_eq
#print axioms TlsClient.Ske12P.signed_content_spec
#print axioms TlsClient.Ske12P.server_key_exchange_spec12
#print axioms TlsClient.TrustP.auth_law12
#print axioms TlsClient.Req12P.decode_fields_spec
#print axioms TlsClient.Req12P.strict_run
#print axioms TlsClient.Req12P.names_alert
#print axioms TlsClient.Req12P.decode_certificate_request12_spec
#print axioms TlsClient.Req12P.certificate_request_spec12
#print axioms TlsClient.Wasm32.LabelP.hkdf_label_spec
#print axioms TlsClient.Wasm32.HkdfP.expand_spec
#print axioms TlsClient.Wasm32.ScheduleP.extract_spec
#print axioms TlsClient.Wasm32.ScheduleP.expand_label_spec
#print axioms TlsClient.Wasm32.ScheduleP.expand_label_secret_spec
#print axioms TlsClient.Wasm32.ScheduleP.derive_secret_from_hash_spec
#print axioms TlsClient.Wasm32.ScheduleP.empty_hash_spec
#print axioms TlsClient.Wasm32.ScheduleP.derived_secret_spec
#print axioms TlsClient.Wasm32.ScheduleP.early_secret_spec
#print axioms TlsClient.Wasm32.ScheduleP.handshake_secret_spec
#print axioms TlsClient.Wasm32.ScheduleP.master_secret_spec
#print axioms TlsClient.Wasm32.ScheduleP.next_application_traffic_secret_spec
#print axioms TlsClient.Wasm32.ScheduleP.finished_key_spec
#print axioms TlsClient.Wasm32.ScheduleP.verify_data_from_hash_spec
#print axioms TlsClient.Wasm32.ScheduleP.traffic_keys_spec
#print axioms TlsClient.Wasm32.ScheduleP.exporter_spec
#print axioms TlsClient.Wasm32.RecordP.from_code_spec
#print axioms TlsClient.Wasm32.RecordP.check_plaintext_record_spec
#print axioms TlsClient.Wasm32.RecordP.parse_inner_plaintext_spec
#print axioms TlsClient.Wasm32.RecordP.nonce_spec
#print axioms TlsClient.Wasm32.RecordP.header_bytes_spec
#print axioms TlsClient.Wasm32.RecordP.next_nonce_spec
#print axioms TlsClient.Wasm32.CodecP.take_spec
#print axioms TlsClient.Wasm32.CodecP.uint_spec
#print axioms TlsClient.Wasm32.CodecP.u8_spec
#print axioms TlsClient.Wasm32.CodecP.u16_spec
#print axioms TlsClient.Wasm32.CodecP.vector_spec
#print axioms TlsClient.Wasm32.CodecP.finish_spec
#print axioms TlsClient.Wasm32.CodecP.bytes_spec
#print axioms TlsClient.Wasm32.CodecP.w_u8_spec
#print axioms TlsClient.Wasm32.CodecP.w_u16_spec
#print axioms TlsClient.Wasm32.CodecP.w_uint_spec
#print axioms TlsClient.Wasm32.CodecP.w_vector_spec
#print axioms TlsClient.Wasm32.MachineP.next_spec
#print axioms TlsClient.Wasm32.MachineP.is_hrr_spec
#print axioms TlsClient.Wasm32.MachineP.received_spec
#print axioms TlsClient.Wasm32.MessageP.allowed_in_spec
#print axioms TlsClient.Wasm32.MessageP.check_extension_data_spec
#print axioms TlsClient.Wasm32.MessageP.find_spec
#print axioms TlsClient.Wasm32.MessageP.decode_extension_spec
#print axioms TlsClient.Wasm32.MessageP.decode_extensions_spec
#print axioms TlsClient.Wasm32.MessageP.decode_server_hello_spec
#print axioms TlsClient.Wasm32.MessageP.decode_encrypted_extensions_spec
#print axioms TlsClient.Wasm32.MessageP.decode_certificate_request_spec
#print axioms TlsClient.Wasm32.MessageP.decode_certificate_spec
#print axioms TlsClient.Wasm32.MessageP.decode_certificate_verify_spec
#print axioms TlsClient.Wasm32.MessageP.decode_finished_spec
#print axioms TlsClient.Wasm32.MessageP.decode_key_update_spec
#print axioms TlsClient.Wasm32.ChecksP.check_server_hello_common_spec
#print axioms TlsClient.Wasm32.ChecksP.check_hello_retry_request_spec
#print axioms TlsClient.Wasm32.ChecksP.check_server_hello_spec
#print axioms TlsClient.Wasm32.ChecksP.check_encrypted_extensions_spec
#print axioms TlsClient.Wasm32.EncodeP.encode_client_hello_ok
#print axioms TlsClient.Wasm32.EncodeP.offered_spec
#print axioms TlsClient.Wasm32.EncodeP.room_spec
#print axioms TlsClient.Wasm32.EncodeP.room_enough
#print axioms TlsClient.Wasm32.ProtectP.open_spec
#print axioms TlsClient.Wasm32.ProtectP.seal_spec
#print axioms TlsClient.Wasm32.AgreeP.agree_spec
#print axioms TlsClient.Wasm32.SessionP.update_spec
#print axioms TlsClient.Wasm32.SessionP.current_spec
#print axioms TlsClient.Wasm32.SessionP.encrypted_extensions_spec
#print axioms TlsClient.Wasm32.SessionP.certificate_request_spec
#print axioms TlsClient.Wasm32.SessionP.certificate_spec
#print axioms TlsClient.Wasm32.SessionP.certificate_verify_spec
#print axioms TlsClient.Wasm32.SessionP.plaintext_record_spec
#print axioms TlsClient.Wasm32.SessionP.seal_io_spec
#print axioms TlsClient.Wasm32.SessionP.send_handshake_spec
#print axioms TlsClient.Wasm32.SessionP.protection_spec
#print axioms TlsClient.Wasm32.SessionP.application_secrets_spec
#print axioms TlsClient.Wasm32.SessionP.finished_spec
#print axioms TlsClient.Wasm32.SessionP.server_hello_plain_spec
#print axioms TlsClient.Wasm32.EncodeP.client_hello_back
#print axioms TlsClient.Wasm32.SessionP.generate_shares_spec
#print axioms TlsClient.Wasm32.SessionP.copy_publics_spec
#print axioms TlsClient.Wasm32.SessionP.encode_hello_spec
#print axioms TlsClient.Wasm32.SessionP.hello_retry_request_spec
#print axioms TlsClient.Wasm32.SessionP.handle_spec
#print axioms TlsClient.Wasm32.SessionP.state_start_spec
#print axioms TlsClient.Wasm32.SessionP.message_len_spec
#print axioms TlsClient.Wasm32.SessionP.send_alert_spec
#print axioms TlsClient.Wasm32.SessionP.post_handshake_spec
#print axioms TlsClient.Wasm32.SessionP.message_spec
#print axioms TlsClient.Wasm32.SessionP.messages_spec
#print axioms TlsClient.Wasm32.SessionP.record_spec
#print axioms TlsClient.Wasm32.SessionP.input_spec
#print axioms TlsClient.Wasm32.SessionP.release_buffers_spec
#print axioms TlsClient.Wasm32.SessionP.client_release_buffers_spec
#print axioms TlsClient.Wasm32.SessionP.write_spec
#print axioms TlsClient.Wasm32.SessionP.read_spec
#print axioms TlsClient.Wasm32.SessionP.close_spec
#print axioms TlsClient.Wasm32.SessionP.consume_output_spec
#print axioms TlsClient.Wasm32.SessionP.new_spec
#print axioms TlsClient.Wasm32.SessionP.client_input_spec
#print axioms TlsClient.Wasm32.SessionP.client_write_spec
#print axioms TlsClient.Wasm32.SessionP.client_read_spec
#print axioms TlsClient.Wasm32.SessionP.client_close_spec
#print axioms TlsClient.Wasm32.SessionP.client_consume_spec
#print axioms TlsClient.Wasm32.SessionP.failed_spec
#print axioms TlsClient.Wasm32.SessionP.unconnected_spec
#print axioms TlsClient.Wasm32.SessionP.export_spec
#print axioms TlsClient.Wasm32.SessionP.connected_iff
#print axioms TlsClient.Wasm32.SessionP.connected_spec
#print axioms TlsClient.Wasm32.TrustP.roots_built
#print axioms TlsClient.Wasm32.TrustP.applied_constraints_spec
#print axioms TlsClient.Wasm32.TrustP.roots_law
#print axioms TlsClient.Wasm32.TrustP.roots_law_added
#print axioms TlsClient.Wasm32.TrustP.roots_prepared
#print axioms TlsClient.Wasm32.TrustP.web_pki_law
#print axioms TlsClient.Wasm32.TrustP.either_law
#print axioms TlsClient.Wasm32.TrustP.arc_law
#print axioms TlsClient.Wasm32.TrustP.auth_law
#print axioms TlsClient.Wasm32.CacheP.default_spec
#print axioms TlsClient.Wasm32.CacheP.get_spec
#print axioms TlsClient.Wasm32.CacheP.put_refused
#print axioms TlsClient.Wasm32.CacheP.put_spec
#print axioms TlsClient.Wasm32.VersionsP.new_eq
#print axioms TlsClient.Wasm32.VersionsP.output_eq
#print axioms TlsClient.Wasm32.VersionsP.status_eq
#print axioms TlsClient.Wasm32.VersionsP.is_connected_eq
#print axioms TlsClient.Wasm32.VersionsP.peer_closed_eq
#print axioms TlsClient.Wasm32.VersionsP.has_plaintext_eq
#print axioms TlsClient.Wasm32.VersionsP.error_eq
#print axioms TlsClient.Wasm32.VersionsP.negotiated_group_eq
#print axioms TlsClient.Wasm32.VersionsP.cipher_suite_eq
#print axioms TlsClient.Wasm32.VersionsP.alpn_protocol_eq
#print axioms TlsClient.Wasm32.VersionsP.export_eq
#print axioms TlsClient.Wasm32.VersionsP.version_eq
#print axioms TlsClient.Wasm32.VersionsP.suite_code_eq
#print axioms TlsClient.Wasm32.VersionsP.consume_output_eq
#print axioms TlsClient.Wasm32.VersionsP.input_eq
#print axioms TlsClient.Wasm32.VersionsP.read_eq
#print axioms TlsClient.Wasm32.VersionsP.write_eq
#print axioms TlsClient.Wasm32.VersionsP.release_buffers_eq
#print axioms TlsClient.Wasm32.VersionsP.close_eq
#print axioms TlsClient.Wasm32.EncodeP.dual_encode_spec
#print axioms TlsClient.Wasm32.DualP.new_core
#print axioms TlsClient.Wasm32.DualP.input_eq
#print axioms TlsClient.Wasm32.PrfP.prf_spec
#print axioms TlsClient.Wasm32.PrfP.default_law
#print axioms TlsClient.Wasm32.PrfP.extended_master_secret_spec
#print axioms TlsClient.Wasm32.PrfP.key_block_spec
#print axioms TlsClient.Wasm32.PrfP.verify_data_spec
#print axioms TlsClient.Wasm32.Hello12P.decode_server_hello_spec
#print axioms TlsClient.Wasm32.Hello12P.chosen_protocol_spec
#print axioms TlsClient.Wasm32.Hello12P.check_extensions_spec
#print axioms TlsClient.Wasm32.Hello12P.server_hello_spec
#print axioms TlsClient.Wasm32.Hello12P.server_hello_sentinel
#print axioms TlsClient.Wasm32.Offer12P.suites_12_spec
#print axioms TlsClient.Wasm32.Offer12P.offer_new_spec
#print axioms TlsClient.Wasm32.Offer12P.server_hello_offer
#print axioms TlsClient.Wasm32.Offer12P.start_offer
#print axioms TlsClient.Wasm32.Flight12P.key_block_spec12
#print axioms TlsClient.Wasm32.Flight12P.finished_message_spec
#print axioms TlsClient.Wasm32.Flight12P.record_keys_spec
#print axioms TlsClient.Wasm32.Flight12P.server_hello_done_spec
#print axioms TlsClient.Wasm32.Flight12P.finished_spec12
#print axioms TlsClient.X86.LabelP.hkdf_label_spec
#print axioms TlsClient.X86.HkdfP.expand_spec
#print axioms TlsClient.X86.ScheduleP.extract_spec
#print axioms TlsClient.X86.ScheduleP.expand_label_spec
#print axioms TlsClient.X86.ScheduleP.expand_label_secret_spec
#print axioms TlsClient.X86.ScheduleP.derive_secret_from_hash_spec
#print axioms TlsClient.X86.ScheduleP.empty_hash_spec
#print axioms TlsClient.X86.ScheduleP.derived_secret_spec
#print axioms TlsClient.X86.ScheduleP.early_secret_spec
#print axioms TlsClient.X86.ScheduleP.handshake_secret_spec
#print axioms TlsClient.X86.ScheduleP.master_secret_spec
#print axioms TlsClient.X86.ScheduleP.next_application_traffic_secret_spec
#print axioms TlsClient.X86.ScheduleP.finished_key_spec
#print axioms TlsClient.X86.ScheduleP.verify_data_from_hash_spec
#print axioms TlsClient.X86.ScheduleP.traffic_keys_spec
#print axioms TlsClient.X86.ScheduleP.exporter_spec
#print axioms TlsClient.X86.RecordP.from_code_spec
#print axioms TlsClient.X86.RecordP.check_plaintext_record_spec
#print axioms TlsClient.X86.RecordP.parse_inner_plaintext_spec
#print axioms TlsClient.X86.RecordP.nonce_spec
#print axioms TlsClient.X86.RecordP.header_bytes_spec
#print axioms TlsClient.X86.RecordP.next_nonce_spec
#print axioms TlsClient.X86.CodecP.take_spec
#print axioms TlsClient.X86.CodecP.uint_spec
#print axioms TlsClient.X86.CodecP.u8_spec
#print axioms TlsClient.X86.CodecP.u16_spec
#print axioms TlsClient.X86.CodecP.vector_spec
#print axioms TlsClient.X86.CodecP.finish_spec
#print axioms TlsClient.X86.CodecP.bytes_spec
#print axioms TlsClient.X86.CodecP.w_u8_spec
#print axioms TlsClient.X86.CodecP.w_u16_spec
#print axioms TlsClient.X86.CodecP.w_uint_spec
#print axioms TlsClient.X86.CodecP.w_vector_spec
#print axioms TlsClient.X86.MachineP.next_spec
#print axioms TlsClient.X86.MachineP.is_hrr_spec
#print axioms TlsClient.X86.MachineP.received_spec
#print axioms TlsClient.X86.MessageP.allowed_in_spec
#print axioms TlsClient.X86.MessageP.check_extension_data_spec
#print axioms TlsClient.X86.MessageP.find_spec
#print axioms TlsClient.X86.MessageP.decode_extension_spec
#print axioms TlsClient.X86.MessageP.decode_extensions_spec
#print axioms TlsClient.X86.MessageP.decode_server_hello_spec
#print axioms TlsClient.X86.MessageP.decode_encrypted_extensions_spec
#print axioms TlsClient.X86.MessageP.decode_certificate_request_spec
#print axioms TlsClient.X86.MessageP.decode_certificate_spec
#print axioms TlsClient.X86.MessageP.decode_certificate_verify_spec
#print axioms TlsClient.X86.MessageP.decode_finished_spec
#print axioms TlsClient.X86.MessageP.decode_key_update_spec
#print axioms TlsClient.X86.ChecksP.check_server_hello_common_spec
#print axioms TlsClient.X86.ChecksP.check_hello_retry_request_spec
#print axioms TlsClient.X86.ChecksP.check_server_hello_spec
#print axioms TlsClient.X86.ChecksP.check_encrypted_extensions_spec
#print axioms TlsClient.X86.EncodeP.encode_client_hello_ok
#print axioms TlsClient.X86.EncodeP.offered_spec
#print axioms TlsClient.X86.EncodeP.room_spec
#print axioms TlsClient.X86.EncodeP.room_enough
#print axioms TlsClient.X86.ProtectP.open_spec
#print axioms TlsClient.X86.ProtectP.seal_spec
#print axioms TlsClient.X86.AgreeP.agree_spec
#print axioms TlsClient.X86.SessionP.update_spec
#print axioms TlsClient.X86.SessionP.current_spec
#print axioms TlsClient.X86.SessionP.encrypted_extensions_spec
#print axioms TlsClient.X86.SessionP.certificate_request_spec
#print axioms TlsClient.X86.SessionP.certificate_spec
#print axioms TlsClient.X86.SessionP.certificate_verify_spec
#print axioms TlsClient.X86.SessionP.plaintext_record_spec
#print axioms TlsClient.X86.SessionP.seal_io_spec
#print axioms TlsClient.X86.SessionP.send_handshake_spec
#print axioms TlsClient.X86.SessionP.protection_spec
#print axioms TlsClient.X86.SessionP.application_secrets_spec
#print axioms TlsClient.X86.SessionP.finished_spec
#print axioms TlsClient.X86.SessionP.server_hello_plain_spec
#print axioms TlsClient.X86.EncodeP.client_hello_back
#print axioms TlsClient.X86.SessionP.generate_shares_spec
#print axioms TlsClient.X86.SessionP.copy_publics_spec
#print axioms TlsClient.X86.SessionP.encode_hello_spec
#print axioms TlsClient.X86.SessionP.hello_retry_request_spec
#print axioms TlsClient.X86.SessionP.handle_spec
#print axioms TlsClient.X86.SessionP.state_start_spec
#print axioms TlsClient.X86.SessionP.message_len_spec
#print axioms TlsClient.X86.SessionP.send_alert_spec
#print axioms TlsClient.X86.SessionP.post_handshake_spec
#print axioms TlsClient.X86.SessionP.message_spec
#print axioms TlsClient.X86.SessionP.messages_spec
#print axioms TlsClient.X86.SessionP.record_spec
#print axioms TlsClient.X86.SessionP.input_spec
#print axioms TlsClient.X86.SessionP.release_buffers_spec
#print axioms TlsClient.X86.SessionP.client_release_buffers_spec
#print axioms TlsClient.X86.SessionP.write_spec
#print axioms TlsClient.X86.SessionP.read_spec
#print axioms TlsClient.X86.SessionP.close_spec
#print axioms TlsClient.X86.SessionP.consume_output_spec
#print axioms TlsClient.X86.SessionP.new_spec
#print axioms TlsClient.X86.SessionP.client_input_spec
#print axioms TlsClient.X86.SessionP.client_write_spec
#print axioms TlsClient.X86.SessionP.client_read_spec
#print axioms TlsClient.X86.SessionP.client_close_spec
#print axioms TlsClient.X86.SessionP.client_consume_spec
#print axioms TlsClient.X86.SessionP.failed_spec
#print axioms TlsClient.X86.SessionP.unconnected_spec
#print axioms TlsClient.X86.SessionP.export_spec
#print axioms TlsClient.X86.SessionP.connected_iff
#print axioms TlsClient.X86.SessionP.connected_spec
#print axioms TlsClient.X86.TrustP.roots_built
#print axioms TlsClient.X86.TrustP.applied_constraints_spec
#print axioms TlsClient.X86.TrustP.roots_law
#print axioms TlsClient.X86.TrustP.roots_law_added
#print axioms TlsClient.X86.TrustP.roots_prepared
#print axioms TlsClient.X86.TrustP.web_pki_law
#print axioms TlsClient.X86.TrustP.either_law
#print axioms TlsClient.X86.TrustP.arc_law
#print axioms TlsClient.X86.TrustP.auth_law
#print axioms TlsClient.X86.CacheP.default_spec
#print axioms TlsClient.X86.CacheP.get_spec
#print axioms TlsClient.X86.CacheP.put_refused
#print axioms TlsClient.X86.CacheP.put_spec
#print axioms TlsClient.X86.VersionsP.new_eq
#print axioms TlsClient.X86.VersionsP.output_eq
#print axioms TlsClient.X86.VersionsP.status_eq
#print axioms TlsClient.X86.VersionsP.is_connected_eq
#print axioms TlsClient.X86.VersionsP.peer_closed_eq
#print axioms TlsClient.X86.VersionsP.has_plaintext_eq
#print axioms TlsClient.X86.VersionsP.error_eq
#print axioms TlsClient.X86.VersionsP.negotiated_group_eq
#print axioms TlsClient.X86.VersionsP.cipher_suite_eq
#print axioms TlsClient.X86.VersionsP.alpn_protocol_eq
#print axioms TlsClient.X86.VersionsP.export_eq
#print axioms TlsClient.X86.VersionsP.version_eq
#print axioms TlsClient.X86.VersionsP.suite_code_eq
#print axioms TlsClient.X86.VersionsP.consume_output_eq
#print axioms TlsClient.X86.VersionsP.input_eq
#print axioms TlsClient.X86.VersionsP.read_eq
#print axioms TlsClient.X86.VersionsP.write_eq
#print axioms TlsClient.X86.VersionsP.release_buffers_eq
#print axioms TlsClient.X86.VersionsP.close_eq
#print axioms TlsClient.X86.EncodeP.dual_encode_spec
#print axioms TlsClient.X86.DualP.new_core
#print axioms TlsClient.X86.DualP.input_eq
#print axioms TlsClient.X86.PrfP.prf_spec
#print axioms TlsClient.X86.PrfP.default_law
#print axioms TlsClient.X86.PrfP.extended_master_secret_spec
#print axioms TlsClient.X86.PrfP.key_block_spec
#print axioms TlsClient.X86.PrfP.verify_data_spec
#print axioms TlsClient.X86.Hello12P.decode_server_hello_spec
#print axioms TlsClient.X86.Hello12P.chosen_protocol_spec
#print axioms TlsClient.X86.Hello12P.check_extensions_spec
#print axioms TlsClient.X86.Hello12P.server_hello_spec
#print axioms TlsClient.X86.Hello12P.server_hello_sentinel
#print axioms TlsClient.X86.Offer12P.suites_12_spec
#print axioms TlsClient.X86.Offer12P.offer_new_spec
#print axioms TlsClient.X86.Offer12P.server_hello_offer
#print axioms TlsClient.X86.Offer12P.start_offer
#print axioms TlsClient.X86.Flight12P.key_block_spec12
#print axioms TlsClient.X86.Flight12P.finished_message_spec
#print axioms TlsClient.X86.Flight12P.record_keys_spec
#print axioms TlsClient.X86.Flight12P.server_hello_done_spec
#print axioms TlsClient.X86.Flight12P.finished_spec12
