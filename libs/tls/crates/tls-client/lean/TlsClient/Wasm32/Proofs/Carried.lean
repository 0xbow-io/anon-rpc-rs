/-
The host's theorems of the TLS client, carried over to the wasm32 extraction
(`TlsClient.Wasm32.Transport`): every theorem the host's audit lists, with its proof replayed on the
wasm32 code and x509-verify's theorems cast to its wasm32 functions.
-/
import TlsClient.Wasm32.Transport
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
import TlsClient.Proofs.DualFacts
import TlsClient.Proofs.DualAccessors
import TlsClient.Proofs.Construct
import TlsClient.Proofs.LinkHeld
import TlsClient.Proofs.LinkLeaf
import TlsClient.Proofs.Sent
import TlsClient.Proofs.LinkConstruct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tls_wasm32
  TlsClient.LabelP.hkdf_label_spec TlsClient.HkdfP.expand_spec TlsClient.ScheduleP.extract_spec
  TlsClient.ScheduleP.expand_label_spec TlsClient.ScheduleP.expand_label_secret_spec
  TlsClient.ScheduleP.derive_secret_from_hash_spec TlsClient.ScheduleP.empty_hash_spec
  TlsClient.ScheduleP.derived_secret_spec TlsClient.ScheduleP.early_secret_spec
  TlsClient.ScheduleP.handshake_secret_spec TlsClient.ScheduleP.master_secret_spec
  TlsClient.ScheduleP.next_application_traffic_secret_spec TlsClient.ScheduleP.finished_key_spec
  TlsClient.ScheduleP.verify_data_from_hash_spec TlsClient.ScheduleP.traffic_keys_spec
  TlsClient.ScheduleP.exporter_spec TlsClient.ScheduleP.ct_equal_spec
  TlsClient.RecordP.from_code_spec TlsClient.RecordP.check_plaintext_record_spec
  TlsClient.RecordP.parse_inner_plaintext_spec TlsClient.RecordP.nonce_spec
  TlsClient.RecordP.header_bytes_spec TlsClient.RecordP.next_nonce_spec TlsClient.CodecP.take_spec
  TlsClient.CodecP.uint_spec TlsClient.CodecP.u8_spec TlsClient.CodecP.u16_spec
  TlsClient.CodecP.vector_spec TlsClient.CodecP.finish_spec TlsClient.CodecP.bytes_spec
  TlsClient.CodecP.w_u8_spec TlsClient.CodecP.w_u16_spec TlsClient.CodecP.w_uint_spec
  TlsClient.CodecP.w_vector_spec TlsClient.MachineP.next_spec TlsClient.MachineP.is_hrr_spec
  TlsClient.MachineP.received_spec TlsClient.CodecP.many_loop TlsClient.MessageP.allowed_in_spec
  TlsClient.MessageP.check_extension_data_spec TlsClient.MessageP.find_spec
  TlsClient.MessageP.decode_extension_spec TlsClient.MessageP.decode_extensions_spec
  TlsClient.MessageP.decode_server_hello_spec TlsClient.MessageP.decode_encrypted_extensions_spec
  TlsClient.MessageP.decode_certificate_request_spec TlsClient.MessageP.decode_certificate_spec
  TlsClient.MessageP.decode_certificate_verify_spec TlsClient.MessageP.decode_finished_spec
  TlsClient.MessageP.decode_key_update_spec TlsClient.ChecksP.check_server_hello_common_spec
  TlsClient.ChecksP.check_hello_retry_request_spec TlsClient.ChecksP.check_server_hello_spec
  TlsClient.ChecksP.check_encrypted_extensions_spec TlsClient.EncodeP.encode_client_hello_ok
  TlsClient.EncodeP.offered_spec TlsClient.EncodeP.room_spec TlsClient.EncodeP.room_enough
  TlsClient.ProtectP.open_spec TlsClient.ProtectP.seal_spec TlsClient.AgreeP.agree_spec
  TlsClient.SessionP.update_spec TlsClient.SessionP.current_spec
  TlsClient.SessionP.encrypted_extensions_spec TlsClient.SessionP.certificate_request_spec
  TlsClient.SessionP.certificate_spec TlsClient.SessionP.certificate_verify_spec
  TlsClient.SessionP.plaintext_record_spec TlsClient.SessionP.seal_io_spec
  TlsClient.SessionP.send_handshake_spec TlsClient.SessionP.protection_spec
  TlsClient.SessionP.application_secrets_spec TlsClient.SessionP.finished_spec
  TlsClient.SessionP.server_hello_plain_spec TlsClient.EncodeP.hello_fwd
  TlsClient.EncodeP.client_hello_back TlsClient.SessionP.generate_shares_spec
  TlsClient.SessionP.copy_publics_spec TlsClient.SessionP.encode_hello_spec
  TlsClient.SessionP.hello_retry_request_spec TlsClient.SessionP.step_refuses
  TlsClient.SessionP.step_state TlsClient.SessionP.handle_spec TlsClient.SessionP.state_start_spec
  TlsClient.SessionP.message_len_spec TlsClient.SessionP.send_alert_spec
  TlsClient.SessionP.post_handshake_spec TlsClient.SessionP.message_spec
  TlsClient.SessionP.messages_spec TlsClient.SessionP.record_spec TlsClient.SessionP.input_spec
  TlsClient.SessionP.release_buffers_spec TlsClient.SessionP.client_release_buffers_spec
  TlsClient.SessionP.write_spec TlsClient.SessionP.read_spec TlsClient.SessionP.close_spec
  TlsClient.SessionP.consume_output_spec TlsClient.SessionP.run_authentic
  TlsClient.SessionP.run_received TlsClient.SessionP.new_spec TlsClient.SessionP.client_input_spec
  TlsClient.SessionP.client_write_spec TlsClient.SessionP.client_read_spec
  TlsClient.SessionP.client_close_spec TlsClient.SessionP.client_consume_spec
  TlsClient.SessionP.failed_spec TlsClient.SessionP.unconnected_spec
  TlsClient.SessionP.export_spec TlsClient.SessionP.connected_iff
  TlsClient.SessionP.connected_spec TlsClient.TrustP.verifyServer_filter
  TlsClient.TrustP.roots_built TlsClient.TrustP.applied_constraints_spec
  TlsClient.TrustP.roots_law TlsClient.TrustP.roots_law_added TlsClient.TrustP.roots_prepared
  TlsClient.TrustP.web_pki_law TlsClient.TrustP.either_law TlsClient.TrustP.arc_law
  TlsClient.TrustP.auth_law TlsClient.CacheP.default_spec TlsClient.CacheP.get_spec
  TlsClient.CacheP.put_refused TlsClient.CacheP.put_spec TlsClient.VersionsP.new_eq
  TlsClient.VersionsP.output_eq TlsClient.VersionsP.status_eq TlsClient.VersionsP.is_connected_eq
  TlsClient.VersionsP.peer_closed_eq TlsClient.VersionsP.has_plaintext_eq
  TlsClient.VersionsP.error_eq TlsClient.VersionsP.negotiated_group_eq
  TlsClient.VersionsP.cipher_suite_eq TlsClient.VersionsP.alpn_protocol_eq
  TlsClient.VersionsP.export_eq TlsClient.VersionsP.version_eq TlsClient.VersionsP.suite_code_eq
  TlsClient.VersionsP.consume_output_eq TlsClient.VersionsP.input_eq TlsClient.VersionsP.read_eq
  TlsClient.VersionsP.write_eq TlsClient.VersionsP.release_buffers_eq TlsClient.VersionsP.close_eq
  TlsClient.EncodeP.dual_encode_spec TlsClient.DualP.new_core TlsClient.DualP.input_eq
  TlsClient.PrfP.prf_spec TlsClient.PrfP.default_law TlsClient.PrfP.extended_master_secret_spec
  TlsClient.PrfP.key_block_spec TlsClient.PrfP.verify_data_spec
  TlsClient.Hello12P.decode_server_hello_spec TlsClient.Hello12P.chosen_protocol_spec
  TlsClient.Hello12P.check_extensions_spec TlsClient.Hello12P.server_hello_spec
  TlsClient.Hello12P.sentinel_refused TlsClient.Hello12P.server_hello_sentinel
  TlsClient.Offer12P.suites_12_spec TlsClient.Offer12P.offer_new_spec
  TlsClient.Offer12P.server_hello_offer TlsClient.Offer12P.start_offer
  TlsClient.Flight12P.key_block_spec12 TlsClient.Flight12P.finished_message_spec
  TlsClient.Flight12P.record_keys_spec TlsClient.Flight12P.server_hello_done_spec
  TlsClient.Flight12P.finished_spec12
  TlsClient.Cert12P.form13_decodes TlsClient.Cert12P.to_tls13_spec
  TlsClient.Cert12P.certificate_spec12
  TlsClient.Cert12P.decode_certificate_status_spec TlsClient.Cert12P.certificate_status_spec12
  TlsClient.Ske12P.decode_server_key_exchange_spec TlsClient.Ske12P.scheme12_fits
  TlsClient.Ske12P.signer_of_spec TlsClient.Ske12P.signer_spec TlsClient.Ske12P.schemes_contains
  TlsClient.Ske12P.groups_spec TlsClient.Ske12P.generate_ecdhe_spec TlsClient.Ske12P.agree_spec12
  TlsClient.Ske12P.check_eq TlsClient.Ske12P.signed_content_spec
  TlsClient.Ske12P.server_key_exchange_spec12 TlsClient.TrustP.auth_law12
  TlsClient.Req12P.decode_fields_spec TlsClient.Req12P.strict_run TlsClient.Req12P.names_alert
  TlsClient.Req12P.decode_certificate_request12_spec TlsClient.Req12P.certificate_request_spec12
  TlsClient.DualP.dual_held TlsClient.DualP.dual_connected TlsClient.DualP.dual_facts
  TlsClient.SessionP.send_seq_spec TlsClient.SessionP.write_seq_spec TlsClient.Drv12P.write12_seq_spec
  TlsClient.DualP.view_accessors TlsClient.DualP.dual_accessors TlsClient.DualP.view_write
  TlsClient.DualP.dual_write TlsClient.DualP.with_tls12_err_spec TlsClient.DualP.new_err_spec
  TlsClient.SessionP.client_write_seq_spec TlsClient.DualP.with_tls12_ok TlsClient.DualP.new_ok
  TlsClient.LinkP.link_held TlsClient.LinkP.link_connected TlsClient.LinkP.leaf_key_spec
  TlsClient.DualP.dual_sent TlsClient.LinkP.link_sent
  TlsClient.LinkP.link_new_err_spec TlsClient.LinkP.link_new_ok
