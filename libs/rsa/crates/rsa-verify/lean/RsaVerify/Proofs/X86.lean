/-
rsa-verify on x86_64. The crate has no `#[cfg]`, and on x86_64 ecc-field compiles the host's code,
so the x86_64 extraction differs from the host's only in sha2-hmac's hashers, which it binds to that
crate's x86_64 build (`RsaVerify.X86.FunsExternal`). sha2-hmac's package proves each of those equal
to the host's, so sha2-hmac's `carry` proves every function of this extraction equal to the host's,
and each of the host's theorems holds of the x86_64 code after one rewrite.
-/
import RsaVerify.X86.Funs
import RsaVerify.Proofs.Tls
import Sha2Hmac.Proofs.X86

open Aeneas Aeneas.Std Result

namespace rsa_verify.x86

theorem sha2_hmac.sha256.Sha224.new.host_eq :
    @sha2_hmac.sha256.Sha224.new = @_root_.sha2_hmac.sha256.Sha224.new :=
  _root_.sha2_hmac.x86.sha256.Sha224.new.host_eq

theorem sha2_hmac.sha256.Sha224.update.host_eq :
    @sha2_hmac.sha256.Sha224.update = @_root_.sha2_hmac.sha256.Sha224.update :=
  _root_.sha2_hmac.x86.sha256.Sha224.update.host_eq

theorem sha2_hmac.sha256.Sha224.finalize.host_eq :
    @sha2_hmac.sha256.Sha224.finalize = @_root_.sha2_hmac.sha256.Sha224.finalize :=
  _root_.sha2_hmac.x86.sha256.Sha224.finalize.host_eq

theorem sha2_hmac.sha256.Sha256.new.host_eq :
    @sha2_hmac.sha256.Sha256.new = @_root_.sha2_hmac.sha256.Sha256.new :=
  _root_.sha2_hmac.x86.sha256.Sha256.new.host_eq

theorem sha2_hmac.sha256.Sha256.update.host_eq :
    @sha2_hmac.sha256.Sha256.update = @_root_.sha2_hmac.sha256.Sha256.update :=
  _root_.sha2_hmac.x86.sha256.Sha256.update.host_eq

theorem sha2_hmac.sha256.Sha256.finalize.host_eq :
    @sha2_hmac.sha256.Sha256.finalize = @_root_.sha2_hmac.sha256.Sha256.finalize :=
  _root_.sha2_hmac.x86.sha256.Sha256.finalize.host_eq

theorem sha2_hmac.sha512.Sha384.new.host_eq :
    @sha2_hmac.sha512.Sha384.new = @_root_.sha2_hmac.sha512.Sha384.new :=
  _root_.sha2_hmac.x86.sha512.Sha384.new.host_eq

theorem sha2_hmac.sha512.Sha384.update.host_eq :
    @sha2_hmac.sha512.Sha384.update = @_root_.sha2_hmac.sha512.Sha384.update :=
  _root_.sha2_hmac.x86.sha512.Sha384.update.host_eq

theorem sha2_hmac.sha512.Sha384.finalize.host_eq :
    @sha2_hmac.sha512.Sha384.finalize = @_root_.sha2_hmac.sha512.Sha384.finalize :=
  _root_.sha2_hmac.x86.sha512.Sha384.finalize.host_eq

theorem sha2_hmac.sha512.Sha512.new.host_eq :
    @sha2_hmac.sha512.Sha512.new = @_root_.sha2_hmac.sha512.Sha512.new :=
  _root_.sha2_hmac.x86.sha512.Sha512.new.host_eq

theorem sha2_hmac.sha512.Sha512.update.host_eq :
    @sha2_hmac.sha512.Sha512.update = @_root_.sha2_hmac.sha512.Sha512.update :=
  _root_.sha2_hmac.x86.sha512.Sha512.update.host_eq

theorem sha2_hmac.sha512.Sha512.finalize.host_eq :
    @sha2_hmac.sha512.Sha512.finalize = @_root_.sha2_hmac.sha512.Sha512.finalize :=
  _root_.sha2_hmac.x86.sha512.Sha512.finalize.host_eq

theorem sha2_hmac.sha512.Sha512_224.new.host_eq :
    @sha2_hmac.sha512.Sha512_224.new = @_root_.sha2_hmac.sha512.Sha512_224.new :=
  _root_.sha2_hmac.x86.sha512.Sha512_224.new.host_eq

theorem sha2_hmac.sha512.Sha512_224.update.host_eq :
    @sha2_hmac.sha512.Sha512_224.update = @_root_.sha2_hmac.sha512.Sha512_224.update :=
  _root_.sha2_hmac.x86.sha512.Sha512_224.update.host_eq

theorem sha2_hmac.sha512.Sha512_224.finalize.host_eq :
    @sha2_hmac.sha512.Sha512_224.finalize = @_root_.sha2_hmac.sha512.Sha512_224.finalize :=
  _root_.sha2_hmac.x86.sha512.Sha512_224.finalize.host_eq

theorem sha2_hmac.sha512.Sha512_256.new.host_eq :
    @sha2_hmac.sha512.Sha512_256.new = @_root_.sha2_hmac.sha512.Sha512_256.new :=
  _root_.sha2_hmac.x86.sha512.Sha512_256.new.host_eq

theorem sha2_hmac.sha512.Sha512_256.update.host_eq :
    @sha2_hmac.sha512.Sha512_256.update = @_root_.sha2_hmac.sha512.Sha512_256.update :=
  _root_.sha2_hmac.x86.sha512.Sha512_256.update.host_eq

theorem sha2_hmac.sha512.Sha512_256.finalize.host_eq :
    @sha2_hmac.sha512.Sha512_256.finalize = @_root_.sha2_hmac.sha512.Sha512_256.finalize :=
  _root_.sha2_hmac.x86.sha512.Sha512_256.finalize.host_eq

carry from rsa_verify except

open RsaVerify

/-- `PublicKey::new` accepts exactly the keys RFC 8017 §3.1 allows. -/
theorem new_spec (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ r => match r with
      | .Ok key => ValidKey key ∧ keyOf key = ⟨osn n.val, osn e.val⟩
      | .Err x => Rsa.Spec.PublicKey.check ⟨osn n.val, osn e.val⟩ = .error (keyError x) ⦄ := by
  simp only [public_key.PublicKey.new.host_eq]
  exact RsaVerify.new_spec n e

/-- `verify_pkcs1v15_unprefixed` is RSASSA-PKCS1-v1_5 verification without the DigestInfo prefix. -/
theorem verify_pkcs1v15_unprefixed_correct (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ k => match k with
      | .Err x => ∀ D S, Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (octKey n e) D S =
          .error (.invalidKey (keyError x))
      | .Ok key => ∀ (data signature : Slice Std.U8), data.length + 11 ≤ Usize.max →
          verify.verify_pkcs1v15_unprefixed key data signature ⦃ r =>
            if signature.length = (octKey n e).k ∧ 8192 < (octKey n e).modBits then
              r = .Err .ModulusTooLarge
            else resultOf r = some (Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (octKey n e)
              (oct data.val) (oct signature.val)) ⦄ ⦄ := by
  simp only [public_key.PublicKey.new.host_eq, verify.verify_pkcs1v15_unprefixed.host_eq]
  exact RsaVerify.verify_pkcs1v15_unprefixed_correct n e

/-- `PssScheme::verify` is the TLS scheme's RSASSA-PSS verification. -/
theorem pss_scheme_verify_spec (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme)
    (h : SamePss s t) (key : public_key.PublicKey) (hv : ValidKey key)
    (message signature : Slice Std.U8) :
    tls.PssScheme.verify s key message signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then
        r = .Err .ModulusTooLarge
      else resultOf r = some (t.verify (keyOf key) (oct message.val) (oct signature.val)) ⦄ := by
  simp only [tls.PssScheme.verify.host_eq]
  exact RsaVerify.pss_scheme_verify_spec s t h key hv message signature

/-- `Pkcs1Scheme::verify` is the TLS scheme's RSASSA-PKCS1-v1_5 verification. -/
theorem pkcs1_scheme_verify_spec (s : tls.Pkcs1Scheme) (t : Rsa.Spec.Tls.Pkcs1Scheme)
    (h : SamePkcs1 s t) (key : public_key.PublicKey) (hv : ValidKey key)
    (message signature : Slice Std.U8) :
    tls.Pkcs1Scheme.verify s key message signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then
        r = .Err .ModulusTooLarge
      else resultOf r = some (t.verify (keyOf key) (oct message.val) (oct signature.val)) ⦄ := by
  simp only [tls.Pkcs1Scheme.verify.host_eq]
  exact RsaVerify.pkcs1_scheme_verify_spec s t h key hv message signature

/-- The X.509 identifiers and a certificate signature's verification meet the specification. -/
theorem certificate_verify_correct (n e : Slice Std.U8)
    (sigId keyId : asn1.AlgorithmIdentifier) :
    x509.signature_algorithm sigId ⦃ s => x509.key_algorithm keyId ⦃ a =>
      exceptOf sigAlgOf algErrorOf s = Rsa.Spec.X509.signatureAlgorithm (identifierOf sigId) ∧
      exceptOf keyAlgOf algErrorOf a = Rsa.Spec.X509.keyAlgorithm (identifierOf keyId) ∧
      (∀ alg ka, s = .Ok alg → a = .Ok ka → x509.signature_allowed ka alg ⦃ r =>
        exceptOf id useErrorOf r =
          Rsa.Spec.X509.signatureAllowed (keyAlgOf ka) (sigAlgOf alg) ⦄) ∧
      (∀ alg, s = .Ok alg → public_key.PublicKey.new n e ⦃ k => ∀ key, k = .Ok key →
        ∀ message signature : Slice Std.U8,
          x509.SignatureAlgorithm.verify hash_id.Sha2.Insts.Rsa_verifyHash_idHashes alg () key
            message signature ⦃ r =>
              match verifySpec Rsa.Spec.HashId.hash? (octKey n e) (oct message.val)
                (oct signature.val) (sigAlgOf alg) with
              | none => r = .Err .UnsupportedHash
              | some v =>
                if signature.length = (octKey n e).k ∧ 8192 < (octKey n e).modBits then
                  r = .Err .ModulusTooLarge
                else resultOf r = some v ⦄ ⦄) ⦄ ⦄ := by
  simp only [x509.signature_algorithm.host_eq, x509.key_algorithm.host_eq, x509.signature_allowed.host_eq, public_key.PublicKey.new.host_eq, x509.SignatureAlgorithm.verify.host_eq, hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.host_eq]
  exact RsaVerify.certificate_verify_correct n e sigId keyId

end rsa_verify.x86
