/-
The headline theorems of the host's proofs for the wasm32 `simd128` build, written out. `Wasm32Carried.lean` carries
each proof over, and this file states what it proved, so the statements below are read and checked
as any other: every code name in them is `rsa_verify.wasm32`'s, and every specification name is the
one the host's theorems use.
-/
import RsaVerify.Proofs.Wasm32Carried

open Aeneas Aeneas.Std Result
open RsaVerify

namespace rsa_verify.wasm32

/-- `PublicKey::new` accepts exactly the keys RFC 8017 §3.1 allows. -/
theorem new_spec (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ r => match r with
      | .Ok key => ValidKey key ∧ keyOf key = ⟨osn n.val, osn e.val⟩
      | .Err x => Rsa.Spec.PublicKey.check ⟨osn n.val, osn e.val⟩ = .error (keyError x) ⦄ :=
  RsaVerify.Wasm32.new_spec n e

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
              (oct data.val) (oct signature.val)) ⦄ ⦄ :=
  RsaVerify.Wasm32.verify_pkcs1v15_unprefixed_correct n e

/-- `PssScheme::verify` is the TLS scheme's RSASSA-PSS verification. -/
theorem pss_scheme_verify_spec (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme)
    (h : SamePss s t) (key : public_key.PublicKey) (hv : ValidKey key)
    (message signature : Slice Std.U8) :
    tls.PssScheme.verify s key message signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then
        r = .Err .ModulusTooLarge
      else resultOf r = some (t.verify (keyOf key) (oct message.val) (oct signature.val)) ⦄ :=
  RsaVerify.Wasm32.pss_scheme_verify_spec s t h key hv message signature

/-- `Pkcs1Scheme::verify` is the TLS scheme's RSASSA-PKCS1-v1_5 verification. -/
theorem pkcs1_scheme_verify_spec (s : tls.Pkcs1Scheme) (t : Rsa.Spec.Tls.Pkcs1Scheme)
    (h : SamePkcs1 s t) (key : public_key.PublicKey) (hv : ValidKey key)
    (message signature : Slice Std.U8) :
    tls.Pkcs1Scheme.verify s key message signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then
        r = .Err .ModulusTooLarge
      else resultOf r = some (t.verify (keyOf key) (oct message.val) (oct signature.val)) ⦄ :=
  RsaVerify.Wasm32.pkcs1_scheme_verify_spec s t h key hv message signature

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
                else resultOf r = some v ⦄ ⦄) ⦄ ⦄ :=
  RsaVerify.Wasm32.certificate_verify_correct n e sigId keyId

end rsa_verify.wasm32
