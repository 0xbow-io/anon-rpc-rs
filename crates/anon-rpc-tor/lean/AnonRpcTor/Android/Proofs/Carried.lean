/-
The host's theorems carried over to the Android aarch64 extraction (`AnonRpcTor.Android.Transport`),
over aes-gcm's Android theorems.
-/
import AnonRpcTor.Android.Proofs.Lib
import AnonRpcTor.Proofs.Crypt
import AnonRpcTor.Proofs.Tor1Client
import AnonRpcTor.Proofs.Tor1Stack
import AnonRpcTor.Proofs.Tor1Virtual
import AnonRpcTor.Proofs.CgoClient
import AnonRpcTor.Proofs.CgoSetup
import AnonRpcTor.Proofs.CgoHost
import AnonRpcTor.Proofs.HsLayerSha3
import AnonRpcTor.Proofs.Ntor
import AnonRpcTor.Proofs.NtorKdf
import AnonRpcTor.Proofs.Ntor3
import AnonRpcTor.Proofs.Ntor3Finish
import AnonRpcTor.Proofs.Ntor3Start
import AnonRpcTor.Proofs.Fast
import AnonRpcTor.Proofs.FastFinish
import AnonRpcTor.Proofs.Cert
import AnonRpcTor.Proofs.Channel
import AnonRpcTor.Proofs.ChannelSpec
import AnonRpcTor.Proofs.HsNtor
import AnonRpcTor.Proofs.HsNtorFinish
import AnonRpcTor.Proofs.HsNtorIntro
import AnonRpcTor.Proofs.CgoLayer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Proofs.set_digest_spec AnonRpcTor.Proofs.recognize_spec
  AnonRpcTor.Proofs.recognize_set_digest AnonRpcTor.Proofs.tor1_layer_new_spec
  AnonRpcTor.Proofs.push_spec AnonRpcTor.Proofs.has_virtual_spec
  AnonRpcTor.Proofs.push_virtual_spec
  AnonRpcTor.Proofs.Tor1Client.encrypt_spec AnonRpcTor.Proofs.Tor1Client.decrypt_spec
  AnonRpcTor.Proofs.Tor1Stack.encrypt_spec AnonRpcTor.Proofs.Tor1Stack.decrypt_spec
  AnonRpcTor.Proofs.Tor1Virtual.encrypt_spec AnonRpcTor.Proofs.Tor1Virtual.decrypt_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Cgo.Host.externals AnonRpcTor.Cgo.Host.prims
  AnonRpcTor.Cgo.client_encrypt_cgo AnonRpcTor.Cgo.client_decrypt_cgo
  AnonRpcTor.Cgo.client_encrypt_mixed AnonRpcTor.Cgo.client_decrypt_mixed
  AnonRpcTor.Cgo.push_cgo_hop_spec AnonRpcTor.Cgo.cgo_hop_setup_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Proofs.HsSha3.new_spec AnonRpcTor.Proofs.HsSha3.originate_spec
  AnonRpcTor.Proofs.HsSha3.decrypt_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Proofs.Ntor.secret_mac_spec AnonRpcTor.Proofs.Ntor.auth_mac_spec
  AnonRpcTor.Proofs.Ntor.finish_core AnonRpcTor.Proofs.Ntor.start_spec
  AnonRpcTor.Proofs.NtorKdf.hkdf_expand_spec AnonRpcTor.Proofs.NtorKdf.finish_spec
  AnonRpcTor.Proofs.Ntor3.secret_hash_spec AnonRpcTor.Proofs.Ntor3.auth_hash_spec
  AnonRpcTor.Proofs.Ntor3.message_kdf_spec AnonRpcTor.Proofs.Ntor3.final_keys_spec
  AnonRpcTor.Proofs.Ntor3.finish_spec AnonRpcTor.Proofs.Ntor3.start_spec
  AnonRpcTor.Proofs.Ntor3.finish_after_start
  AnonRpcTor.Proofs.Fast.kdf_tor_spec AnonRpcTor.Proofs.Fast.finish_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Proofs.Cert.ed_parse_spec AnonRpcTor.Proofs.Cert.cross_parse_spec
  AnonRpcTor.Proofs.Cert.ed_parse_vector AnonRpcTor.Proofs.Cert.cross_parse_vector
  AnonRpcTor.Proofs.Channel.verify_ok AnonRpcTor.Proofs.Channel.verify_spec
  AnonRpcTor.Proofs.Channel.cross_digest_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Proofs.HsNtor.secret_mac_spec AnonRpcTor.Proofs.HsNtor.auth_mac_spec
  AnonRpcTor.Proofs.HsNtor.keyed_spec AnonRpcTor.Proofs.HsNtorFinish.finish_spec
  AnonRpcTor.Proofs.HsNtorFinish.keyed_mac_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Proofs.HsNtorIntro.start_spec
  AnonRpcTor.Proofs.HsNtorIntro.public_key_spec
  AnonRpcTor.Proofs.HsNtorIntro.intro_keys_spec
  AnonRpcTor.Proofs.HsNtorIntro.encrypt_spec
  AnonRpcTor.Proofs.HsNtorIntro.padded_len_spec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_tor_android
  AnonRpcTor.Cgo.originate_spec
  AnonRpcTor.Cgo.encrypt_spec
  AnonRpcTor.Cgo.decrypt_spec
  AnonRpcTor.Cgo.relay_layer_new_spec
  AnonRpcTor.Cgo.relay_decrypt_spec
  AnonRpcTor.Cgo.relay_encrypt_spec
  AnonRpcTor.Cgo.relay_originate_spec
  AnonRpcTor.Cgo.client_new_vrel
  AnonRpcTor.Proofs.client_new_spec
