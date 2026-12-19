import X509Verify.Proofs.RsaParams

/-!
# RSASSA-PSS-params and RSA algorithm identifiers (RFC 4055 section 3.1)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Optional fields -/

section
variable {α β : Type}

/-- A field's value, if the field is present. -/
def optField (f : α → β) (ok : α → Prop) (a : Option α) (b : Option β) : Prop :=
  b = a.map f ∧ ∀ x, a = some x → ok x

theorem mapM_none (f : X509.Spec.Der.Tlv → Except X509.Spec.Error β) :
    (none : Option X509.Spec.Der.Tlv).mapM f = .ok none := rfl
theorem mapM_some (f : X509.Spec.Der.Tlv → Except X509.Spec.Error β) (t : X509.Spec.Der.Tlv) :
    (some t).mapM f = (f t >>= fun b => .ok (some b)) := rfl
end

theorem optional_hash_spec (e : Option reader.Element) :
    signature.optional_hash_algorithm e ⦃ x =>
      Match (optField RsaVerify.hashAlgOf (fun h => RsaOidOk h.algorithm)) x
        ((e.map elt).mapM rsaHashAlgorithm) ⦄ := by
  unfold signature.optional_hash_algorithm
  cases e with
  | none =>
    rw [Option.map_none, mapM_none]
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨rfl, nofun⟩
  | some e =>
    simp only [Option.map_some, mapM_some]
    matches (hash_algorithm_in_spec e.contents (elt e) rfl) with a b hs hr
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hr.1]; rfl, fun x hx => by cases hx; exact hr.2⟩

theorem optional_mask_spec (e : Option reader.Element) :
    signature.optional_mask_gen e ⦃ x =>
      Match (optField RsaVerify.maskGenOf RsaMaskOk) x ((e.map elt).mapM rsaMaskGen) ⦄ := by
  unfold signature.optional_mask_gen
  cases e with
  | none =>
    rw [Option.map_none, mapM_none]
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨rfl, nofun⟩
  | some e =>
    simp only [Option.map_some, mapM_some]
    matches (mask_gen_in_spec e.contents (elt e) rfl) with a b hs hr
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hr.1]; rfl, fun x hx => by cases hx; exact hr.2⟩

/-- The INTEGER in an explicitly tagged field. -/
def fieldInteger (t : X509.Spec.Der.Tlv) : Except X509.Spec.Error Int := parseAll integer t.contents

theorem optional_integer_spec (e : Option reader.Element) :
    signature.optional_integer e ⦃ x =>
      Match (optField (fun i => RsaVerify.intOf i.val) RsaIntOk) x
        ((e.map elt).mapM fieldInteger) ⦄ := by
  unfold signature.optional_integer
  cases e with
  | none =>
    rw [Option.map_none, mapM_none]
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨rfl, nofun⟩
  | some e =>
    simp only [Option.map_some, mapM_some, fieldInteger, elt_contents]
    have h := integer_in_spec e.contents
    generalize parseAll integer (bytes e.contents.val) = y at h
    matches h with a b hs hr
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hr.1]; rfl, fun x hx => by cases hx; exact hr.2⟩

/-! ## Explicit defaults -/

structure RsaPssOk (p : rsa_verify.asn1.RsassaPssParams) : Prop where
  hash : ∀ h, p.hash_algorithm = some h → RsaOidOk h.algorithm
  mask : ∀ m, p.mask_gen_algorithm = some m → RsaMaskOk m
  salt : ∀ i, p.salt_length = some i → RsaIntOk i
  trailer : ∀ i, p.trailer_field = some i → RsaIntOk i

/-- A `HashAlgorithm` that is `sha1` with `NULL` parameters. -/
def sha1Null (h : Rsa.Spec.Asn1.HashAlgorithm) : Bool :=
  h.algorithm == Rsa.Spec.Asn1.idSha1 && (match h.parameters with | .null => true | _ => false)

/-- A `MaskGenAlgorithm` that is `mgf1SHA1`. -/
def mgf1Sha1 (m : Rsa.Spec.Asn1.MaskGenAlgorithm) : Bool :=
  m.algorithm == Rsa.Spec.Asn1.idMgf1 &&
    (match m.parameters with | .hashAlgorithm h => sha1Null h | _ => false)

/-- A field encoded as its DEFAULT. -/
def explicitDefault (p : Rsa.Spec.Asn1.RsassaPssParams) : Bool :=
  p.hashAlgorithm.any sha1Null || p.maskGenAlgorithm.any mgf1Sha1 ||
    decide (p.saltLength = some 20) || decide (p.trailerField = some 1)

theorem sha1_null_spec (h : rsa_verify.asn1.HashAlgorithm) (hk : RsaOidOk h.algorithm) :
    signature.sha1_null h = ok (sha1Null (RsaVerify.hashAlgOf h)) := by
  unfold signature.sha1_null sha1Null
  cases hp : h.parameters <;>
    simp [RsaVerify.hashAlgOf, RsaVerify.simpleOf, hp, eq_const hk oid_sha1]
  by_cases hg : RsaVerify.oidOf h.algorithm.val = Rsa.Spec.Asn1.idSha1 <;> simp [hg]

theorem mgf1_sha1_spec (m : rsa_verify.asn1.MaskGenAlgorithm) (hk : RsaMaskOk m) :
    signature.mgf1_sha1 m = ok (mgf1Sha1 (RsaVerify.maskGenOf m)) := by
  unfold signature.mgf1_sha1 mgf1Sha1
  cases hp : m.parameters with
  | HashAlgorithm h =>
    simp only [RsaVerify.maskGenOf, RsaVerify.maskGenParamsOf, hp, eq_const hk.oid oid_mgf1, bind_ok,
      sha1_null_spec h (hk.hash h hp)]
    by_cases hg : RsaVerify.oidOf m.algorithm.val = Rsa.Spec.Asn1.idMgf1 <;> simp [hg]
  | _ => simp [RsaVerify.maskGenOf, RsaVerify.maskGenParamsOf, hp]

theorem intOf_octet (v : Std.U8) (hv : v.val < 128) :
    RsaVerify.intOf (Array.to_slice (Array.make 1#usize [v])).val = v.val := by
  have : ¬ 128 ≤ v.val := by omega
  simp [Array.make, Array.val_to_slice, RsaVerify.intOf, RsaVerify.osn, this]

theorem default_integer_spec (i : Option (Slice Std.U8)) (v : Std.U8) (hv : v.val < 128) :
    signature.default_integer i v =
      ok (decide (i.map (fun x => RsaVerify.intOf x.val) = some (v.val : Int))) := by
  cases i with
  | none => simp [signature.default_integer]
  | some i =>
    obtain ⟨b, hb, he⟩ := spec_returns
      (RsaVerify.equals_spec i (Array.to_slice (Array.make 1#usize [v])))
    rw [intOf_octet v hv] at he
    simp [signature.default_integer, lift, hb, he]

theorem explicit_default_spec (p : rsa_verify.asn1.RsassaPssParams) (hp : RsaPssOk p) :
    signature.explicit_default p = ok (explicitDefault (RsaVerify.pssParamsOf p)) := by
  have h1 : signature.default_hash p.hash_algorithm =
      ok ((p.hash_algorithm.map RsaVerify.hashAlgOf).any sha1Null) := by
    cases h : p.hash_algorithm with
    | none => rfl
    | some x => simp [signature.default_hash, sha1_null_spec x (hp.hash x h)]
  have h2 : signature.default_mask_gen p.mask_gen_algorithm =
      ok ((p.mask_gen_algorithm.map RsaVerify.maskGenOf).any mgf1Sha1) := by
    cases h : p.mask_gen_algorithm with
    | none => rfl
    | some x => simp [signature.default_mask_gen, mgf1_sha1_spec x (hp.mask x h)]
  have h3 := default_integer_spec p.salt_length 20#u8 (by simp)
  have h4 := default_integer_spec p.trailer_field 1#u8 (by simp)
  unfold signature.explicit_default explicitDefault
  simp only [h1, h2, h3, h4, bind_ok, RsaVerify.pssParamsOf]
  generalize (p.hash_algorithm.map RsaVerify.hashAlgOf).any sha1Null = a
  generalize (p.mask_gen_algorithm.map RsaVerify.maskGenOf).any mgf1Sha1 = b
  cases a <;> cases b <;> simp
  split <;> simp_all

/-! ## RSASSA-PSS-params -/

/-- The specification's refusal of fields encoded as their DEFAULT. -/
def pssDefaults (hash : Option Rsa.Spec.Asn1.HashAlgorithm) (mask : Option Rsa.Spec.Asn1.MaskGenAlgorithm)
    (salt trailer : Option Int) : Parser Rsa.Spec.Asn1.RsassaPssParams := do
  let sha1Null := fun (h : Rsa.Spec.Asn1.HashAlgorithm) =>
    h.algorithm == Rsa.Spec.Asn1.idSha1 && (match h.parameters with | .null => true | _ => false)
  if hash.any sha1Null ∨ salt = some 20 ∨ trailer = some 1 then
    throw (.der .explicitDefault)
  if let some mg := mask then
    if mg.algorithm = Rsa.Spec.Asn1.idMgf1 then
      if let .hashAlgorithm ha := mg.parameters then
        if sha1Null ha then throw (.der .explicitDefault)
  pure ⟨hash, mask, salt, trailer⟩

theorem pssDefaults_eq (hash : Option Rsa.Spec.Asn1.HashAlgorithm)
    (mask : Option Rsa.Spec.Asn1.MaskGenAlgorithm) (salt trailer : Option Int) (s : Bytes) :
    pssDefaults hash mask salt trailer s =
      if explicitDefault ⟨hash, mask, salt, trailer⟩ then .error (.der .explicitDefault)
      else .ok (⟨hash, mask, salt, trailer⟩, s) := by
  unfold pssDefaults explicitDefault
  change (ite (hash.any sha1Null ∨ salt = some 20 ∨ trailer = some 1) _ _ :
    Parser Rsa.Spec.Asn1.RsassaPssParams) s = _
  by_cases h : hash.any sha1Null ∨ salt = some 20 ∨ trailer = some 1
  · rw [ite_eq_left h, ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto)]
    rfl
  · rw [ite_eq_right h]
    simp only [not_or, Bool.not_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, decide_false, Bool.false_or, Bool.or_false]
    cases mask with
    | none => rfl
    | some mg =>
      obtain ⟨o, ps⟩ := mg
      by_cases ho : o = Rsa.Spec.Asn1.idMgf1
      · subst ho
        cases ps with
        | hashAlgorithm ha =>
          simp only [Option.any_some, mgf1Sha1, beq_self_eq_true, Bool.true_and]
          change _ = ite (sha1Null ha = true) _ _
          by_cases hs : sha1Null ha = true
          · rw [ite_eq_left hs]
            change (ite (sha1Null ha = true) _ _ : Parser Rsa.Spec.Asn1.RsassaPssParams) s = _
            rw [ite_eq_left hs]; rfl
          · rw [ite_eq_right hs]
            change (ite (sha1Null ha = true) _ _ : Parser Rsa.Spec.Asn1.RsassaPssParams) s = _
            rw [ite_eq_right hs]; rfl
        | _ => rfl
      · have : mgf1Sha1 ⟨o, ps⟩ = false := by simp [mgf1Sha1, ho]
        simp only [Option.any_some, this, Bool.false_eq_true, ite_false]
        change (ite (o = Rsa.Spec.Asn1.idMgf1) _ _ : Parser Rsa.Spec.Asn1.RsassaPssParams) s = _
        rw [ite_eq_right ho]; rfl

/-- The contents of `RSASSA-PSS-params`. -/
def pssFields : Parser Rsa.Spec.Asn1.RsassaPssParams := do
  let h ← optionalElement (ctxC 0)
  let m ← optionalElement (ctxC 1)
  let s ← optionalElement (ctxC 2)
  let tr ← optionalElement (ctxC 3)
  let hash ← StateT.lift (h.mapM rsaHashAlgorithm)
  let mask ← StateT.lift (m.mapM rsaMaskGen)
  let salt ← StateT.lift (s.mapM fieldInteger)
  let trailer ← StateT.lift (tr.mapM fieldInteger)
  pssDefaults hash mask salt trailer

theorem rsaPssParams_eq (t : X509.Spec.Der.Tlv) : rsaPssParams t =
    if t.tag ≠ tagSequence then .error .algorithmParameters else parseAll pssFields t.contents := by
  by_cases ht : t.tag ≠ tagSequence
  · rw [ite_eq_left ht]; unfold rsaPssParams; rw [ite_eq_left ht]; rfl
  · rw [ite_eq_right ht]; unfold rsaPssParams; rw [ite_eq_right ht]; rfl

theorem rsa_pss_params_spec (e : reader.Element) :
    signature.rsa_pss_params e ⦃ x =>
      Match (fun a b => b = RsaVerify.pssParamsOf a ∧ RsaPssOk a) x (rsaPssParams (elt e)) ⦄ := by
  unfold signature.rsa_pss_params
  rw [rsaPssParams_eq, tag_ne, bind_ok, tag_SEQUENCE, elt_tag]
  by_cases ht : tag e.tag = tagSequence
  · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ne_eq, not_true,
      elt_contents]
    unfold pssFields
    tags
    accepted
    reads (optional_spec (inBounds_new e.contents) (ctag true 0#u32) (T := ctxC 0) rfl)
      with p0 q0 r0 hs0 hr0 hb0
    obtain ⟨rfl, _⟩ := hr0
    reads (optional_spec hb0 (ctag true 1#u32) (T := ctxC 1) rfl) with p1 q1 r1 hs1 hr1 hb1
    obtain ⟨rfl, _⟩ := hr1
    reads (optional_spec hb1 (ctag true 2#u32) (T := ctxC 2) rfl) with p2 q2 r2 hs2 hr2 hb2
    obtain ⟨rfl, _⟩ := hr2
    reads (optional_spec hb2 (ctag true 3#u32) (T := ctxC 3) rfl) with p3 q3 r3 hs3 hr3 hb3
    rcases hr3 with ⟨rfl, _⟩
    matches (optional_hash_spec p0) with h0 h0' hs4 hr4
    rcases hr4 with ⟨rfl, ho0⟩
    matches (optional_mask_spec p1) with m1 m1' hs5 hr5
    rcases hr5 with ⟨rfl, ho1⟩
    matches (optional_integer_spec p2) with i2 i2' hs6 hr6
    rcases hr6 with ⟨rfl, ho2⟩
    matches (optional_integer_spec p3) with i3 i3' hs7 hr7
    rcases hr7 with ⟨rfl, ho3⟩
    have hok : RsaPssOk ⟨h0, m1, i2, i3⟩ := ⟨ho0, ho1, ho2, ho3⟩
    rw [explicit_default_spec _ hok, bind_ok]
    have he : RsaVerify.pssParamsOf ⟨h0, m1, i2, i3⟩ = ⟨h0.map RsaVerify.hashAlgOf,
      m1.map RsaVerify.maskGenOf, i2.map fun i => RsaVerify.intOf i.val,
      i3.map fun i => RsaVerify.intOf i.val⟩ := rfl
    simp only [pssDefaults_eq, he]
    generalize explicitDefault _ = d
    cases d with
    | true =>
      simp only [ite_true, cert_bind_err, WP.spec_ok]
      exact rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      accepted
      finishes hb3
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨he.symm, hok⟩
  · simp [ht, errE]

/-! ## AlgorithmIdentifier -/

structure RsaAlgOk (a : rsa_verify.asn1.AlgorithmIdentifier) : Prop where
  oid : RsaOidOk a.algorithm
  pss : ∀ p, a.parameters = .RsassaPss p → RsaPssOk p

/-- The specification's reading of the parameters `p` of the algorithm `o`. -/
def presentParameters (o : List Nat) (p : X509.Spec.Der.Tlv) :
    Except X509.Spec.Error Rsa.Spec.Asn1.AlgorithmParameters :=
  if p.tag = tagNull then liftDer (decodeNull p.contents) >>= fun _ => .ok .null
  else if o = Rsa.Spec.Asn1.idRsassaPss then rsaPssParams p >>= fun q => .ok (.rsassaPss q)
  else .ok (.other ⟨p.encoding.toArray⟩)

theorem rsaAlgorithm_eq (a : X509.Spec.AlgorithmIdentifier) : rsaAlgorithm a =
    match a.parameters with
    | none => .ok ⟨a.algorithm, .absent⟩
    | some p => presentParameters a.algorithm p >>= fun q => .ok ⟨a.algorithm, q⟩ := by
  obtain ⟨o, p, e⟩ := a
  cases p with
  | none => rfl
  | some p =>
    unfold rsaAlgorithm presentParameters
    simp only
    by_cases hn : p.tag = tagNull
    · simp only [hn, ite_true]
      cases decodeNull p.contents <;> rfl
    · simp only [hn, ite_false]
      by_cases hm : o = Rsa.Spec.Asn1.idRsassaPss
      · simp only [hm, ite_true]
        cases rsaPssParams p <;> rfl
      · simp only [hm, ite_false]; rfl

theorem present_parameters_spec {o : Slice Std.U8} (ho : decodeOid (bytes o.val) = .ok (arcs o))
    (e : reader.Element) :
    signature.present_parameters o e ⦃ x =>
      Match (fun a b => b = RsaVerify.algParamsOf a ∧ ∀ p, a = .RsassaPss p → RsaPssOk p) x
        (presentParameters (arcs o) (elt e)) ⦄ := by
  unfold signature.present_parameters presentParameters
  tags
  rw [tag_eq, bind_ok, show tag (utag 5#u32) = tagNull from rfl]
  by_cases hn : tag e.tag = tagNull
  · simp only [elt_tag, elt_contents, hn, decide_true, ite_true]
    agrees (decode_null_spec e.contents) with u w hs hr
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨rfl, nofun⟩
  · simp only [elt_tag, elt_contents, hn, decide_false, Bool.false_eq_true, ite_false]
    rw [eq_const ho oid_pss, bind_ok]
    by_cases hm : arcs o = Rsa.Spec.Asn1.idRsassaPss
    · simp only [hm, decide_true, ite_true]
      matches (rsa_pss_params_spec e) with p q hs hr
      obtain ⟨rfl, hpk⟩ := hr
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨rfl, fun p hp => by cases hp; exact hpk⟩
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok, match_ok_ok]
      refine ⟨?_, nofun⟩
      simp only [RsaVerify.algParamsOf, oct_eq]; rfl

theorem rsa_parameters_spec (a : cert.AlgorithmIdentifier) (ha : AlgOk a) :
    signature.rsa_parameters a ⦃ x =>
      Match (fun x b => b = RsaVerify.identifierOf x ∧ RsaAlgOk x) x (rsaAlgorithm (algOf a)) ⦄ := by
  obtain ⟨hi, hok⟩ := rsaOid_of ha.oid
  unfold signature.rsa_parameters
  rw [rsaAlgorithm_eq]
  cases hp : a.parameters with
  | none =>
    simp only [algOf, hp, Option.map_none, WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hi]; rfl, hok, nofun⟩
  | some e =>
    simp only [algOf, hp, Option.map_some]
    matches (present_parameters_spec ha.oid e) with p q hs hr
    obtain ⟨rfl, hpk⟩ := hr
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hi]; rfl, hok, hpk⟩

end X509Verify
