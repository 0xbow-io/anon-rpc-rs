/-
x509-verify on wasm32 with `simd128`. The crate has no `#[cfg]`, and the extraction binds
rsa-verify's identifier functions and sha2-hmac's SHA-256 to those crates' wasm32 builds
(`X509Verify.Wasm32.FunsExternal`), which their packages prove equal to the host's. So sha2-hmac's
`carry` proves every function equal to the host's, and the host's theorems hold here.
-/
import X509Verify.Wasm32.Funs
import X509Verify.Proofs.Size
import X509Verify.Proofs.PathVerify
import X509Verify.Proofs.PathServer
import X509Verify.Proofs.Dns
import X509Verify.Proofs.Decoded
import X509Verify.Proofs.PublicKey
import X509Verify.Proofs.Header
import RsaVerify.Proofs.Wasm32Carry

open Aeneas Aeneas.Std Result

namespace x509_verify.wasm32

theorem rsa_verify.asn1.Integer.equals.host_eq :
    @rsa_verify.asn1.Integer.equals = @_root_.rsa_verify.asn1.Integer.equals :=
  _root_.rsa_verify.wasm32.asn1.Integer.equals.host_eq

theorem rsa_verify.x509.key_algorithm.host_eq :
    @rsa_verify.x509.key_algorithm = @_root_.rsa_verify.x509.key_algorithm :=
  _root_.rsa_verify.wasm32.x509.key_algorithm.host_eq

theorem rsa_verify.x509.pkcs1v15_hash_of.host_eq :
    @rsa_verify.x509.pkcs1v15_hash_of = @_root_.rsa_verify.x509.pkcs1v15_hash_of :=
  _root_.rsa_verify.wasm32.x509.pkcs1v15_hash_of.host_eq

theorem rsa_verify.x509.signature_algorithm.host_eq :
    @rsa_verify.x509.signature_algorithm = @_root_.rsa_verify.x509.signature_algorithm :=
  _root_.rsa_verify.wasm32.x509.signature_algorithm.host_eq

theorem rsa_verify.x509.signature_allowed.host_eq :
    @rsa_verify.x509.signature_allowed = @_root_.rsa_verify.x509.signature_allowed :=
  _root_.rsa_verify.wasm32.x509.signature_allowed.host_eq

theorem sha2_hmac.sha256.Sha256.new.host_eq :
    @sha2_hmac.sha256.Sha256.new = @_root_.sha2_hmac.sha256.Sha256.new :=
  _root_.sha2_hmac.simd128.sha256.Sha256.new.host_eq

theorem sha2_hmac.sha256.Sha256.update.host_eq :
    @sha2_hmac.sha256.Sha256.update = @_root_.sha2_hmac.sha256.Sha256.update :=
  _root_.sha2_hmac.simd128.sha256.Sha256.update.host_eq

theorem sha2_hmac.sha256.Sha256.finalize.host_eq :
    @sha2_hmac.sha256.Sha256.finalize = @_root_.sha2_hmac.sha256.Sha256.finalize :=
  _root_.sha2_hmac.simd128.sha256.Sha256.finalize.host_eq

carry from x509_verify except

open X509Verify
open X509.Spec X509.Spec.Der

theorem certificate_decode_spec (input : Slice Std.U8) :
    cert.Certificate.decode input ⦃ x =>
      Match (fun a b => b = certOf a ∧ CertOk a) x (Certificate.decode (bytes input.val)) ⦄ := by
  rw [cert.Certificate.decode.host_eq]
  exact X509Verify.certificate_decode_spec input

theorem verify_server_spec {V : Type} {inst : signature.Verifier V} {v : V} (hv : Sound inst v)
    (anchors : Slice path.TrustAnchor) {anchors' : List TrustAnchor}
    (ha : List.Forall₂ AnchorRel anchors.val anchors') (endEntity : Slice Std.U8)
    (intermediates : Slice (Slice Std.U8)) (time : der.DateTime) (reference : path.ReferenceId) :
    path.verify_server inst v anchors endEntity intermediates time reference ⦃ x =>
      Match (fun _ _ => True) x (verifyServer anchors' (bytes endEntity.val)
        (octetsOf intermediates) (dateTime time) (refOf reference)) ⦄ := by
  rw [path.verify_server.host_eq]
  exact X509Verify.verify_server_spec hv anchors ha endEntity intermediates time reference

theorem from_certificate_spec (c : cert.Certificate) (h : CertOk c) :
    path.TrustAnchor.from_certificate c ⦃ x =>
      Match AnchorRel x (TrustAnchor.ofCertificate (certOf c)) ⦄ := by
  rw [path.TrustAnchor.from_certificate.host_eq]
  exact X509Verify.from_certificate_spec c h

theorem reference_spec (s : Slice Std.U8) :
    names.reference_dns_name s ⦃ x => x.map (fun t => bytes t.val) = referenceDnsName? (bytes s.val) ⦄ := by
  rw [names.reference_dns_name.host_eq]
  exact X509Verify.reference_spec s

theorem extensions_decode_spec (t : cert.TbsCertificate) (h : ExtsOk t.extensions) :
    extensions.Decoded.decode t ⦃ x => Match ExtRel x (Extensions.decode (tbsOf t)) ⦄ := by
  rw [extensions.Decoded.decode.host_eq]
  exact X509Verify.extensions_decode_spec t h

theorem public_key_decode_spec (s : cert.Spki) (hs : SpkiOk s) :
    signature.PublicKey.decode s ⦃ x => Match KeyRel x (PublicKey.decode (spkiOf s)) ⦄ := by
  rw [signature.PublicKey.decode.host_eq]
  exact X509Verify.public_key_decode_spec s hs

theorem read_tlv_spec (input : Slice Std.U8) (pos : Std.Usize) :
    der.read_tlv input pos ⦃ r => Agrees (tlvRel input pos.val) r (readTlv (suffix input pos.val)) ⦄ := by
  rw [der.read_tlv.host_eq]
  exact X509Verify.read_tlv_spec input pos

end x509_verify.wasm32
