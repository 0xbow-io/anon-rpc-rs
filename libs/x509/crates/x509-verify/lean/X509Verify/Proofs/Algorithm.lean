import X509Verify.Proofs.PublicKey

/-!
# Signature algorithms (RFC 5758 §3.2, RFC 8410 §3, RFC 4055 §3 and §5, RFC 9881 §2)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem oid_ecdsa256 : decodeOid (bytes signature.ECDSA_WITH_SHA256.val) = .ok ecdsaWithSha256 := by
  oid_const signature.ECDSA_WITH_SHA256 [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]
theorem oid_ecdsa384 : decodeOid (bytes signature.ECDSA_WITH_SHA384.val) = .ok ecdsaWithSha384 := by
  oid_const signature.ECDSA_WITH_SHA384 [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03]

/-- The RSA algorithms the profile accepts: the specification's policy. -/
def rsaSigAllowed : Rsa.Spec.X509.SignatureAlgorithm → Bool
  | .pkcs1v15 h => rsaHashAllowed h
  | .pss p => decide (rsaHashAllowed p.hash ∧ p.mgfHash = p.hash ∧ p.sLen = rsaHashLen p.hash)

/-- What decoding guarantees about an algorithm. -/
def SigRel : signature.SignatureAlgorithm → SignatureAlgorithm → Prop
  | .Ecdsa b, .ecdsa h => h = if b then 384 else 256
  | .Ed25519, .ed25519 => True
  | .Rsa s, .rsa t => t = RsaVerify.sigAlgOf s ∧ RsaVerify.SigSaltOk s ∧ rsaSigAllowed t = true
  | .MlDsa s, .mlDsa s' => s' = setOf s
  | _, _ => False

theorem rsa_hash_len_spec (h : rsa_verify.hash_id.HashId) :
    signature.rsa_hash_len h ⦃ o => (o.isSome = rsaHashAllowed (RsaVerify.idS h)) ∧
      ∀ n, o = some n → n.val = rsaHashLen (RsaVerify.idS h) ∧ n.val < 128 ⦄ := by
  cases h <;> simp [signature.rsa_hash_len, WP.spec_ok, rsaHashAllowed, RsaVerify.idS, rsaHashLen]

theorem hash_id_eq (a b : rsa_verify.hash_id.HashId) :
    x509_verify.rsa_verify.hash_id.HashId.Insts.CoreCmpPartialEqHashId.eq a b =
      ok (decide (RsaVerify.idS a = RsaVerify.idS b)) := by
  cases a <;> cases b <;> simp [
    x509_verify.rsa_verify.hash_id.HashId.Insts.CoreCmpPartialEqHashId.eq, read_discriminant,
    rsa_verify.hash_id.HashId.read_discriminant, RsaVerify.idS]

theorem rsa_allowed_spec (s : rsa_verify.x509.SignatureAlgorithm) (hs : RsaVerify.SigSaltOk s) :
    signature.rsa_allowed s ⦃ b => b = rsaSigAllowed (RsaVerify.sigAlgOf s) ⦄ := by
  unfold signature.rsa_allowed
  cases s with
  | Pkcs1v15 h =>
    simp only
    refine WP.spec_bind (rsa_hash_len_spec h) ?_
    rintro o ⟨ho, -⟩
    simp only [WP.spec_ok, rsaSigAllowed, RsaVerify.sigAlgOf, ← ho]
    cases o <;> rfl
  | Pss p =>
    simp only
    refine WP.spec_bind (rsa_hash_len_spec p.hash) ?_
    rintro o ⟨ho, hn⟩
    simp only [rsaSigAllowed, RsaVerify.sigAlgOf, RsaVerify.pssIdOf, ← ho]
    cases o with
    | none => simp [WP.spec_ok]
    | some n =>
      obtain ⟨h1, h2⟩ := hn n rfl
      simp only [hash_id_eq, bind_ok, Option.isSome_some, true_and]
      have hp : 0 ≤ RsaVerify.intOf p.salt_length.val := hs
      by_cases he : RsaVerify.idS p.mgf_hash = RsaVerify.idS p.hash
      · simp only [he, decide_true, ite_true, true_and]
        simp only [lift, bind_ok]
        refine WP.spec_mono (RsaVerify.equals_spec _ _) ?_
        rintro _ rfl
        rw [intOf_octet n h2, decide_eq_decide, ← h1]
        omega
      · simp only [he, decide_false, Bool.false_eq_true, ite_false, false_and, WP.spec_ok]

/-! ## `SignatureAlgorithm::decode` -/

theorem rsaIdOf {a : cert.AlgorithmIdentifier} (ha : AlgOk a) :
    RsaVerify.oidOf a.algorithm.val = arcs a.algorithm := oidOf_eq ha.oid

theorem sigAlgorithm_decode_eq (a : X509.Spec.AlgorithmIdentifier) :
    SignatureAlgorithm.decode a =
      if a.algorithm = ecdsaWithSha256 then requireAbsent a >>= fun _ => .ok (.ecdsa 256)
      else if a.algorithm = ecdsaWithSha384 then requireAbsent a >>= fun _ => .ok (.ecdsa 384)
      else if a.algorithm = idEd25519 then requireAbsent a >>= fun _ => .ok .ed25519
      else match mlDsaSetOf a.algorithm with
      | some set => requireAbsent a >>= fun _ => .ok (.mlDsa set)
      | none =>
        if a.algorithm = Rsa.Spec.Asn1.idRsassaPss ∨
            (Rsa.Spec.X509.pkcs1v15HashOf a.algorithm).isSome then
          rsaAlgorithm a >>= fun i =>
            (Rsa.Spec.X509.signatureAlgorithm i).mapError .rsaAlgorithm >>= fun s =>
              if rsaSigAllowed s then .ok (.rsa s) else .error .unsupportedAlgorithm
        else .error .unsupportedAlgorithm := by
  unfold SignatureAlgorithm.decode
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases mlDsaSetOf a.algorithm with
  | some set => rfl
  | none =>
    simp only
    split
    · cases rsaAlgorithm a with
      | error e => rfl
      | ok i =>
        simp only [cert_bind_ok]
        cases (Rsa.Spec.X509.signatureAlgorithm i).mapError Error.rsaAlgorithm with
        | error e => rfl
        | ok s =>
          simp only [cert_bind_ok]
          cases s with
          | pkcs1v15 h => rfl
          | pss p => simp only [rsaSigAllowed, decide_eq_true_eq]; rfl
    · rfl

theorem rsa_signature_algorithm_spec (a : cert.AlgorithmIdentifier) (ha : AlgOk a) :
    (do
      let r ← signature.rsa_parameters a
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue ai =>
        let r1 ← rsa_verify.x509.signature_algorithm ai
        match r1 with
        | core.result.Result.Ok s =>
          let b4 ← signature.rsa_allowed s
          if b4
          then ok (core.result.Result.Ok (signature.SignatureAlgorithm.Rsa s))
          else ok (core.result.Result.Err error.Error.UnsupportedAlgorithm)
        | core.result.Result.Err e => ok (core.result.Result.Err (error.Error.RsaAlgorithm e))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          signature.SignatureAlgorithm (core.convert.FromSame error.Error) residual) ⦃ x =>
      Match SigRel x (rsaAlgorithm (algOf a) >>= fun i =>
        (Rsa.Spec.X509.signatureAlgorithm i).mapError .rsaAlgorithm >>= fun s =>
          if rsaSigAllowed s then .ok (.rsa s) else .error .unsupportedAlgorithm) ⦄ := by
  matches (rsa_parameters_spec a ha) with i j hs hr
  obtain ⟨rfl, hi⟩ := hr
  refine WP.spec_bind (RsaVerify.signature_algorithm_spec i) ?_
  rintro r ⟨hsalt, hr⟩
  rw [← hr]
  cases r with
  | Err e =>
    simp only [RsaVerify.exceptOf, WP.spec_ok, algErr_eq]
    exact rfl
  | Ok s =>
    simp only [RsaVerify.exceptOf, Except.mapError, cert_bind_ok]
    refine WP.spec_bind (rsa_allowed_spec s (hsalt s rfl)) ?_
    rintro _ rfl
    by_cases h : rsaSigAllowed (RsaVerify.sigAlgOf s) = true
    · simp only [h, ite_true, WP.spec_ok, match_ok_ok]
      exact ⟨rfl, hsalt s rfl, h⟩
    · simp only [h, Bool.false_eq_true, ite_false, WP.spec_ok]; exact rfl

/-- **`SignatureAlgorithm::decode` accepts the algorithms the specification accepts**, with its
refusals. -/
theorem signature_algorithm_decode_spec (a : cert.AlgorithmIdentifier) (ha : AlgOk a) :
    signature.SignatureAlgorithm.decode a ⦃ x =>
      Match SigRel x (SignatureAlgorithm.decode (algOf a)) ⦄ := by
  unfold signature.SignatureAlgorithm.decode
  rw [sigAlgorithm_decode_eq]
  simp only [is_spec ha oid_ecdsa256, is_spec ha oid_ecdsa384, bind_ok, decide_eq_true_eq,
    is_spec ha oid_ed25519, is_spec ha oid_pss,
    show (algOf a).algorithm = arcs a.algorithm from rfl]
  split
  · matches (require_absent_spec a) with u v hs hr
    simp only [WP.spec_ok]; exact rfl
  split
  · matches (require_absent_spec a) with u v hs hr
    simp only [WP.spec_ok]; exact rfl
  split
  · matches (require_absent_spec a) with u v hs hr
    simp only [WP.spec_ok]; exact trivial
  refine WP.spec_bind (ml_dsa_set_spec ha.oid) ?_
  intro o ho
  rw [← ho]
  cases o with
  | some set =>
    simp only [Option.map_some]
    matches (require_absent_spec a) with u v hs hr
    simp only [WP.spec_ok]; exact rfl
  | none =>
    simp only [Option.map_none]
    split
    · rename_i h
      rw [ite_eq_left (Or.inl h)]
      exact rsa_signature_algorithm_spec a ha
    · rename_i h
      refine WP.spec_bind (RsaVerify.pkcs1v15_hash_of_spec a.algorithm) ?_
      intro o ho
      rw [rsaIdOf ha] at ho
      rw [← ho]
      cases o with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, Option.map_none, Option.isSome_none,
          Bool.false_eq_true, or_false, h, ite_true, ite_false, WP.spec_ok]
        exact rfl
      | some q =>
        simp only [core.option.Option.is_none, Option.isNone_some, Option.map_some, Option.isSome_some,
          or_true, Bool.false_eq_true, ite_true, ite_false]
        exact rsa_signature_algorithm_spec a ha

end X509Verify
