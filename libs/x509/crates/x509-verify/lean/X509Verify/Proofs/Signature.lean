import X509Verify.Proofs.Algorithm

/-!
# Signature verification by algorithm identifier

`verify_signature` pairs a key with a signature algorithm and hands the octets to a `Verifier`.
`Sound` states what each primitive owes: on keys that `PublicKey::decode` accepted, the verifier
answers as the primitive's specification does. Given that, `verify_signature` is the
specification's `verifySignature`, refusal by refusal.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## What each scheme verifies -/

/-- SEC 1 ECDSA over a DER `Ecdsa-Sig-Value`. -/
def ecdsaValid (c : EcCurve) (hash : Bytes → Bytes) (key message sig : Bytes) : Bool :=
  match Ecc.Spec.Der.decodeSignature? sig with
  | none => false
  | some rs => Ecc.Spec.Ecdsa.verifyEncoded c.curve hash key message rs

/-- RFC 8017 verification under the key `k`. -/
def rsaVerifies (sa : Rsa.Spec.X509.SignatureAlgorithm) (k : Rsa.Spec.PublicKey)
    (message sig : Bytes) : Bool :=
  let r := match sa with
    | .pss p => match Rsa.Spec.X509.PssParamsId.toParams Rsa.Spec.HashId.hash? p with
      | some P => Rsa.Spec.rsassaPssVerify P k (toByteArray message) (toByteArray sig)
      | none => .error .messageTooLong
    | .pkcs1v15 h => match h.hash? with
      | some H => Rsa.Spec.rsassaPkcs1v15Verify H k (toByteArray message) (toByteArray sig)
      | none => .error .messageTooLong
  match r with | .ok () => true | .error _ => false

/-- RFC 8017 verification under an `RSAPublicKey`'s octets. -/
def rsaValid (sa : Rsa.Spec.X509.SignatureAlgorithm) (key message sig : Bytes) : Bool :=
  match rsaPublicKey key with
  | .ok k => rsaVerifies sa k message sig
  | .error _ => false

/-- RSASSA-PSS with MGF1 on the same hash and a salt of the hash's length. -/
def pssScheme (h : Rsa.Spec.HashId) : Rsa.Spec.X509.SignatureAlgorithm := .pss ⟨h, h, rsaHashLen h⟩

/-- The signature check the specification makes for a scheme. -/
def schemeValid : signature.Scheme → Bytes → Bytes → Bytes → Bool
  | .EcdsaP256Sha256 => ecdsaValid .p256 sha256
  | .EcdsaP256Sha384 => ecdsaValid .p256 sha384
  | .EcdsaP384Sha256 => ecdsaValid .p384 sha256
  | .EcdsaP384Sha384 => ecdsaValid .p384 sha384
  | .Ed25519 => Ecc.Spec.Ed25519.verify sha512
  | .RsaPkcs1Sha256 => rsaValid (.pkcs1v15 .sha256)
  | .RsaPkcs1Sha384 => rsaValid (.pkcs1v15 .sha384)
  | .RsaPkcs1Sha512 => rsaValid (.pkcs1v15 .sha512)
  | .RsaPssSha256 => rsaValid (pssScheme .sha256)
  | .RsaPssSha384 => rsaValid (pssScheme .sha384)
  | .RsaPssSha512 => rsaValid (pssScheme .sha512)
  | .MlDsa44 => mlDsaVerify .mlDsa44
  | .MlDsa65 => mlDsaVerify .mlDsa65
  | .MlDsa87 => mlDsaVerify .mlDsa87

/-- The keys `PublicKey::decode` hands to a scheme. -/
def KeyFor : signature.Scheme → Bytes → Prop
  | .EcdsaP256Sha256, k | .EcdsaP256Sha384, k => k.length = 65 ∧ k.head? = some 0x04
  | .EcdsaP384Sha256, k | .EcdsaP384Sha384, k => k.length = 97 ∧ k.head? = some 0x04
  | .Ed25519, k => k.length = 32
  | .MlDsa44, k => k.length = MlDsaSet.mlDsa44.params.pkLen
  | .MlDsa65, k => k.length = MlDsaSet.mlDsa65.params.pkLen
  | .MlDsa87, k => k.length = MlDsaSet.mlDsa87.params.pkLen
  | _, k => ∃ r, rsaPublicKey k = .ok r ∧ rsaKeyAllowed r = true

/-- What a `Verifier` owes: each primitive's verification is its specification's, on the keys that
decoded. A message and its signature come from one certificate, so their lengths together are a
slice's. -/
def Sound {V : Type} (inst : signature.Verifier V) (v : V) : Prop :=
  ∀ scheme (key message sig : Slice Std.U8), KeyFor scheme (bytes key.val) →
    message.length + sig.length ≤ Usize.max →
    inst.verify v scheme key message sig ⦃ b =>
      b = schemeValid scheme (bytes key.val) (bytes message.val) (bytes sig.val) ⦄

/-! ## The scheme of a key and an algorithm -/

theorem useErr_eq (e : rsa_verify.x509.UseError) : RsaVerify.useErrorOf e = useErr e := by
  cases e <;> rfl

/-- The specification's check of a decoded key, algorithm and signature octets. -/
def checkDecoded (key : PublicKey) (s : SignatureAlgorithm) (message sig : Bytes) :
    Except X509.Spec.Error Unit :=
  (match key, s with
    | .ec curve point, .ecdsa h =>
      .ok (ecdsaValid curve (if h = 256 then sha256 else sha384) point message sig)
    | .ed25519 pk, .ed25519 => .ok (Ecc.Spec.Ed25519.verify sha512 pk message sig)
    | .mlDsa ks pk, .mlDsa ss =>
      if ks ≠ ss then .error .algorithmMismatch else .ok (mlDsaVerify ss pk message sig)
    | .rsa use k, .rsa sa =>
      (Rsa.Spec.X509.signatureAllowed use sa).mapError Error.rsaUse >>= fun _ =>
        .ok (rsaVerifies sa k message sig)
    | _, _ => .error .algorithmMismatch) >>= fun ok =>
  if ok then .ok () else .error .badSignature

theorem verifySignature_eq (key : PublicKey) (alg : X509.Spec.AlgorithmIdentifier)
    (message : Bytes) (signature : BitString) :
    verifySignature key alg message signature =
      (SignatureAlgorithm.decode alg >>= fun s => match signature.octets? with
        | none => .error .badSignature
        | some sig => checkDecoded key s message sig) := by
  have fin : ∀ b : Bool, ((pure b : Except X509.Spec.Error Bool) >>= fun ok =>
      if (!ok) = true then throw Error.badSignature else pure ()) =
        if b = true then .ok () else .error .badSignature := by intro b; cases b <;> rfl
  unfold verifySignature
  cases SignatureAlgorithm.decode alg with
  | error e => rfl
  | ok s =>
    simp only [cert_bind_ok]
    cases signature.octets? with
    | none => rfl
    | some sig =>
      simp only
      unfold checkDecoded
      cases key <;> cases s
      case ec.ecdsa curve point h =>
        simp only [ecdsaValid]
        cases Ecc.Spec.Der.decodeSignature? sig with
        | none => rfl
        | some rs =>
          simp only [cert_pure_eq, cert_bind_ok]
          cases Ecc.Spec.Ecdsa.verifyEncoded curve.curve (if h = 256 then sha256 else sha384)
            point message rs <;> rfl
      case ed25519.ed25519 pk =>
        simp only [cert_pure_eq, cert_bind_ok]
        cases Ecc.Spec.Ed25519.verify sha512 pk message sig <;> rfl
      case mlDsa.mlDsa ks pk ss =>
        by_cases h : ks ≠ ss
        · simp only
          rw [ite_eq_left h, ite_eq_left h]; rfl
        · simp only
          rw [ite_eq_right h, ite_eq_right h]
          simp only [cert_pure_eq, cert_bind_ok]
          cases mlDsaVerify ss pk message sig <;> rfl
      case rsa.rsa use k sa =>
        simp only
        cases (Rsa.Spec.X509.signatureAllowed use sa).mapError Error.rsaUse with
        | error e => rfl
        | ok u =>
          simp only [cert_bind_ok]
          change _ = (if rsaVerifies sa k message sig then _ else _)
          unfold rsaVerifies
          exact fin _
      all_goals rfl

/-- The scheme of an accepted RSA algorithm. -/
theorem rsa_scheme_spec (s : rsa_verify.x509.SignatureAlgorithm)
    (h : rsaSigAllowed (RsaVerify.sigAlgOf s) = true) (k : Bytes) (r : Rsa.Spec.PublicKey)
    (hk : rsaPublicKey k = .ok r) (hr : rsaKeyAllowed r = true) :
    signature.rsa_scheme s ⦃ scheme => KeyFor scheme k ∧ ∀ message sig,
      schemeValid scheme k message sig = rsaVerifies (RsaVerify.sigAlgOf s) r message sig ⦄ := by
  have valid : ∀ sa message sig, rsaValid sa k message sig = rsaVerifies sa r message sig := by
    intro sa message sig; simp only [rsaValid, hk]
  cases s with
  | Pkcs1v15 h' =>
    cases h' <;>
      first
      | (simp only [signature.rsa_scheme, WP.spec_ok, schemeValid, valid, RsaVerify.sigAlgOf,
          RsaVerify.idS, implies_true, and_true]
         exact ⟨r, hk, hr⟩)
      | (exfalso; revert h; simp [rsaSigAllowed, RsaVerify.sigAlgOf, RsaVerify.idS, rsaHashAllowed])
  | Pss p =>
    obtain ⟨hash, mgf, salt⟩ := p
    simp only [rsaSigAllowed, RsaVerify.sigAlgOf, RsaVerify.pssIdOf, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [RsaVerify.sigAlgOf, RsaVerify.pssIdOf, h2, h3]
    cases hash <;>
      first
      | (simp only [signature.rsa_scheme, WP.spec_ok, schemeValid, valid, pssScheme,
          RsaVerify.idS, implies_true, and_true]
         exact ⟨r, hk, hr⟩)
      | (exfalso; revert h1; simp [RsaVerify.idS, rsaHashAllowed])

/-- A scheme checks what the specification checks for the pair it was chosen for. -/
theorem scheme_spec (key : signature.PublicKey) (key' : PublicKey) (hk : KeyRel key key')
    (s : signature.SignatureAlgorithm) (s' : SignatureAlgorithm) (hs : SigRel s s')
    (message sig : Bytes) :
    signature.scheme key s ⦃ x => match x with
      | .Err e => checkDecoded key' s' message sig = .error (errE e)
      | .Ok scheme => ∃ k, signature.PublicKey.octets key = ok k ∧ KeyFor scheme (bytes k.val) ∧
          checkDecoded key' s' message sig =
            if schemeValid scheme (bytes k.val) message sig then .ok () else .error .badSignature ⦄ := by
  have bad : ∀ {b : Bool}, ((.ok b : Except X509.Spec.Error Bool) >>= fun ok =>
      if ok then .ok () else .error Error.badSignature) =
        if b then .ok () else .error Error.badSignature := rfl
  unfold signature.scheme
  cases key with
  | Ec c k =>
    cases key' with
    | ec c' p =>
      obtain ⟨rfl, rfl, hlen, hhead⟩ := hk
      cases s with
      | Ecdsa b =>
        cases s' with
        | ecdsa h =>
          have hb : h = if b then 384 else 256 := hs
          subst hb
          cases c <;> cases b <;>
            (simp only [Bool.false_eq_true, ite_true, ite_false, WP.spec_ok]
             exact ⟨k, rfl, ⟨hlen, hhead⟩, rfl⟩)
        | _ => exact hs.elim
      | _ => cases s' <;> first | exact hs.elim | (simp only [WP.spec_ok]; exact rfl)
    | _ => exact hk.elim
  | Ed25519 k =>
    cases key' with
    | ed25519 p =>
      obtain ⟨rfl, hlen⟩ := hk
      cases s with
      | Ed25519 =>
        cases s' with
        | ed25519 => simp only [WP.spec_ok]; exact ⟨k, rfl, hlen, rfl⟩
        | _ => exact hs.elim
      | _ => cases s' <;> first | exact hs.elim | (simp only [WP.spec_ok]; exact rfl)
    | _ => exact hk.elim
  | MlDsa set k =>
    cases key' with
    | mlDsa set' p =>
      obtain ⟨rfl, rfl, hlen⟩ := hk
      cases s with
      | MlDsa t =>
        cases s' with
        | mlDsa t' =>
          have ht : t' = setOf t := hs
          subst ht
          cases set <;> cases t <;>
            first
            | (simp only [WP.spec_ok]; exact ⟨k, rfl, hlen, rfl⟩)
            | (simp only [WP.spec_ok]; exact rfl)
        | _ => exact hs.elim
      | _ => cases s' <;> first | exact hs.elim | (simp only [WP.spec_ok]; exact rfl)
    | _ => exact hk.elim
  | Rsa u k =>
    cases key' with
    | rsa u' r =>
      obtain ⟨rfl, hsalt, hr, hpol⟩ := hk
      cases s with
      | Rsa t =>
        cases s' with
        | rsa t' =>
          obtain ⟨rfl, hsalt', hal⟩ := hs
          simp only
          refine WP.spec_bind (RsaVerify.signature_allowed_spec u t hsalt hsalt') ?_
          intro x hx
          simp only [checkDecoded, ← hx]
          cases x with
          | Err e => simp only [RsaVerify.exceptOf, WP.spec_ok, useErr_eq]; exact rfl
          | Ok v =>
            simp only [RsaVerify.exceptOf, Except.mapError, cert_bind_ok]
            refine WP.spec_bind (rsa_scheme_spec t hal _ r hr hpol) ?_
            rintro scheme ⟨h1, h2⟩
            simp only [WP.spec_ok]
            exact ⟨k, rfl, h1, by rw [h2]⟩
        | _ => exact hs.elim
      | _ => cases s' <;> first | exact hs.elim | (simp only [WP.spec_ok]; exact rfl)
    | _ => exact hk.elim

/-- **`verify_signature` is the specification's `verifySignature`**, for every key and algorithm
that decoded, with a verifier that is sound. -/
theorem verify_signature_spec {V : Type} {inst : signature.Verifier V} {v : V}
    (hv : Sound inst v) (key : signature.PublicKey) (key' : PublicKey) (hk : KeyRel key key')
    (a : cert.AlgorithmIdentifier) (ha : AlgOk a) (message : Slice Std.U8) (value : der.BitString)
    (hlen : message.length + value.bytes.length ≤ Usize.max) :
    signature.verify_signature inst v key a message value ⦃ x =>
      Match (fun _ _ => True) x
        (verifySignature key' (algOf a) (bytes message.val) (bitsOf value)) ⦄ := by
  unfold signature.verify_signature
  rw [verifySignature_eq]
  matches (signature_algorithm_decode_spec a ha) with s s' hs hr
  refine WP.spec_bind (octets_bits value) ?_
  rintro o ⟨ho, ho'⟩
  rw [← ho]
  cases o with
  | none => simp only [Option.map_none, WP.spec_ok]; exact rfl
  | some octets =>
    have := ho' octets rfl
    subst this
    simp only [Option.map_some]
    refine WP.spec_bind (scheme_spec key key' hk s s' hr (bytes message.val)
      (bytes value.bytes.val)) ?_
    rintro (scheme | e) h
    · obtain ⟨k, h1, h2, h3⟩ := h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, h1]
      refine WP.spec_bind (hv scheme k message value.bytes h2 hlen) ?_
      rintro _ rfl
      rw [h3]
      split
      · simp only [WP.spec_ok, match_ok_ok]
      · simp only [WP.spec_ok]; exact rfl
    · rw [h]; refused

end X509Verify
