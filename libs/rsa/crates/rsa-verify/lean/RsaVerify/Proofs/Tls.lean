/-
`src/tls.rs` against RFC 8446 section 4.2.3: the crate's schemes are the specification's, and each
verifies and accepts keys as it does.
-/
import RsaVerify.Proofs.X509

open Aeneas Aeneas.Std Result
open rsa_verify

namespace RsaVerify

def keyOidOf : tls.KeyOid → Rsa.Spec.Tls.KeyOid
  | .RsaEncryption => .rsaEncryption
  | .RsassaPss => .rsassaPss

/-- The same scheme: the name's UTF-8 octets, the code point, the hash and the key identifier. -/
structure SamePss (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme) : Prop where
  label : s.«name».val.map (·.val) = t.«name».toUTF8.toList.map (·.toNat)
  codePoint : s.code_point.val = t.codePoint.toNat
  hash : (idS s.hash).hash? = some t.hash
  keyOid : keyOidOf s.key_oid = t.keyOid

structure SamePkcs1 (s : tls.Pkcs1Scheme) (t : Rsa.Spec.Tls.Pkcs1Scheme) : Prop where
  label : s.«name».val.map (·.val) = t.«name».toUTF8.toList.map (·.toNat)
  codePoint : s.code_point.val = t.codePoint.toNat
  hash : (idS s.hash).hash? = some t.hash

/-- The crate's six RSASSA-PSS schemes are the specification's. -/
theorem pss_schemes_spec :
    List.Forall₂ SamePss tls.PSS_SCHEMES.val Rsa.Spec.Tls.pssSchemes := by
  simp only [tls.PSS_SCHEMES, Array.make, Rsa.Spec.Tls.pssSchemes]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  · rw [tls.RSA_PSS_RSAE_SHA256]; exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · rw [tls.RSA_PSS_RSAE_SHA384]; exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · rw [tls.RSA_PSS_RSAE_SHA512]; exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · rw [tls.RSA_PSS_PSS_SHA256]; exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · rw [tls.RSA_PSS_PSS_SHA384]; exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · rw [tls.RSA_PSS_PSS_SHA512]; exact ⟨by decide +kernel, rfl, rfl, rfl⟩

/-- The crate's three RSASSA-PKCS1-v1_5 schemes are the specification's. -/
theorem pkcs1_schemes_spec :
    List.Forall₂ SamePkcs1 tls.PKCS1_SCHEMES.val Rsa.Spec.Tls.pkcs1Schemes := by
  simp only [tls.PKCS1_SCHEMES, Array.make, Rsa.Spec.Tls.pkcs1Schemes]
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · rw [tls.RSA_PKCS1_SHA256]; exact ⟨by decide +kernel, rfl, rfl⟩
  · rw [tls.RSA_PKCS1_SHA384]; exact ⟨by decide +kernel, rfl, rfl⟩
  · rw [tls.RSA_PKCS1_SHA512]; exact ⟨by decide +kernel, rfl, rfl⟩

theorem pss_params_spec (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme) (h : SamePss s t) :
    tls.PssScheme.params s ⦃ p => p.hash = s.hash ∧ p.mgf_hash = s.hash ∧
      paramsOf t.hash t.hash p = t.params ⦄ := by
  have law := sha2_lawful ()
  unfold tls.PssScheme.params
  step with output_len_spec s.hash as ⟨n, hn⟩
  simp [paramsOf, Rsa.Spec.Tls.PssScheme.params, Rsa.Spec.Hash.hLen, law.hLen _ _ h.hash, hn]

theorem pss_params_id_spec (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme) (h : SamePss s t) :
    tls.PssScheme.params_id s ⦃ p => SaltOk p ∧ pssIdOf p = t.paramsId ⦄ := by
  have law := sha2_lawful ()
  have hl := law.hLen _ _ h.hash
  have hi := law.id_eq _ _ h.hash
  unfold tls.PssScheme.params_id
  simp only [SaltOk, pssIdOf, Rsa.Spec.Tls.PssScheme.paramsId, Rsa.Spec.Hash.hLen, hl, hi]
  cases s.hash <;> simp [hash_id.HashId.output_len_octet, WP.spec_ok, Array.make,
    Array.val_to_slice, intOf, osn, outLen, idS]

/-- `PssScheme::verify` is RSASSA-PSS-VERIFY under the scheme's options. -/
theorem pss_scheme_verify_spec (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme) (h : SamePss s t)
    (key : public_key.PublicKey) (hv : ValidKey key) (message signature : Slice Std.U8) :
    tls.PssScheme.verify s key message signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then r = .Err .ModulusTooLarge
      else resultOf r = some (t.verify (keyOf key) (oct message.val) (oct signature.val)) ⦄ := by
  unfold tls.PssScheme.verify
  step with pss_params_spec s t h as ⟨p, h1, h2, h3⟩
  apply WP.spec_mono (verify_pss_spec (sha2_lawful ()) p key hv message signature)
  intro r hr
  rw [h1, h2] at hr
  simp only [h.hash, h3] at hr
  exact hr

/-- `Pkcs1Scheme::verify` is RSASSA-PKCS1-V1_5-VERIFY under the scheme's hash. -/
theorem pkcs1_scheme_verify_spec (s : tls.Pkcs1Scheme) (t : Rsa.Spec.Tls.Pkcs1Scheme)
    (h : SamePkcs1 s t) (key : public_key.PublicKey) (hv : ValidKey key)
    (message signature : Slice Std.U8) :
    tls.Pkcs1Scheme.verify s key message signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then r = .Err .ModulusTooLarge
      else resultOf r = some (t.verify (keyOf key) (oct message.val) (oct signature.val)) ⦄ := by
  unfold tls.Pkcs1Scheme.verify
  apply WP.spec_mono (verify_pkcs1v15_spec (sha2_lawful ()) s.hash key hv message signature)
  intro r hr
  simp only [h.hash] at hr
  exact hr

/-- `PssScheme::key_allowed` is the specification's, for a key `key_algorithm` gives. -/
theorem key_allowed_spec (s : tls.PssScheme) (t : Rsa.Spec.Tls.PssScheme) (h : SamePss s t)
    (key : x509.KeyAlgorithm) (hk : KeySaltOk key) :
    tls.PssScheme.key_allowed s key ⦃ r => r = t.keyAllowed (keyAlgOf key) ⦄ := by
  unfold tls.PssScheme.key_allowed Rsa.Spec.Tls.PssScheme.keyAllowed
  rw [← h.keyOid]
  cases s.key_oid with
  | RsaEncryption => cases key <;> simp [keyOidOf, keyAlgOf, WP.spec_ok]
  | RsassaPss =>
    cases key with
    | RsaEncryption => simp [keyOidOf, keyAlgOf, WP.spec_ok]
    | RsassaPss o =>
      simp only [keyOidOf]
      step with pss_params_id_spec s t h as ⟨p, hp, hq⟩
      step with signature_allowed_spec (.RsassaPss o) (.Pss p) hk hp as ⟨r, hr⟩
      rw [show sigAlgOf (.Pss p) = .pss t.paramsId by rw [← hq]; rfl] at hr
      simp only [keyAlgOf] at hr ⊢
      rw [← hr]
      cases r <;> simp [core.result.Result.is_ok, WP.spec_ok, exceptOf]

end RsaVerify
