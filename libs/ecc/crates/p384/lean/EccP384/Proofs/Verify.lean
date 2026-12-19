/-
`src/ecdsa.rs`'s signature decoding and verification against the specification
(`Ecc.Spec.Ecdsa.verifyDigest`, FIPS 186-5 §6.4.2; `Ecc.Spec.Der.decodeSignature?`).

A `Signature` value holds `r` and `s` in `[1, n − 1]`. Its decoders refuse every other pair, and the
specification's verification rejects those, so `verify_fixed_spec` and `verify_der_spec` give the
verdict for every key, digest and signature octets.
-/
import EccP384.Proofs.Card
import EccP384.Proofs.Scalar
import EccEcdsa.Proofs.DerSignature

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

/-! ## Full public-key validation -/

/-- Every point of the curve is in the subgroup the base point generates, because `E(F_p)` has `n`
points: step 4 of full validation accepts what partial validation accepts. -/
theorem full_eq_partial (Q : Point Nat) :
    P384.curve.fullPublicKeyValidation Q = P384.curve.partialPublicKeyValidation Q := by
  unfold Curve.fullPublicKeyValidation
  cases h : P384.curve.partialPublicKeyValidation Q with
  | none => rfl
  | some P =>
    simp only
    rw [ite_eq_left (n_smul (onCurve_of_partial h))]

/-! ## Signatures -/

/-- FIPS 186-5 §6.4.2 step 1's range: `r` and `s` in `[1, n − 1]`. -/
def InRange (σ : Ecdsa.Signature) : Prop :=
  (σ.r ≠ 0 ∧ σ.r < P384.n) ∧ σ.s ≠ 0 ∧ σ.s < P384.n

/-- A signature of the code standing for one of the specification. -/
def SigOf (sig : ecdsa.Signature) (σ : Ecdsa.Signature) : Prop :=
  ∃ r s : P384.Fn, ReprS sig.r r ∧ ReprS sig.s s ∧ r ≠ 0 ∧ s ≠ 0 ∧ σ = ⟨r.val, s.val⟩

/-- A decoder's result for the pair `σ`: the signature where `σ` is in range, else an error. -/
def SigRes (r : core.result.Result ecdsa.Signature Error) (σ : Ecdsa.Signature) : Prop :=
  match r with
  | .Ok sig => SigOf sig σ
  | .Err e => e = Error.InvalidSignature ∧ ¬ InRange σ

theorem val_ne_zero {a : P384.Fn} : a ≠ 0 ↔ a.val ≠ 0 := by
  constructor
  · intro h h0; exact h (_root_.ecc_field.fp_ext h0)
  · rintro h rfl; exact h rfl

theorem sigOf_inRange {sig : ecdsa.Signature} {σ : Ecdsa.Signature} (h : SigOf sig σ) :
    InRange σ := by
  obtain ⟨r, s, _, _, hr, hs, rfl⟩ := h
  exact ⟨⟨val_ne_zero.mp hr, r.isLt⟩, val_ne_zero.mp hs, s.isLt⟩

/-- **The specification rejects every signature out of range.** -/
theorem verify_out_of_range (Q : Point P384.curve.F) (H : Bytes) {σ : Ecdsa.Signature}
    (h : ¬ InRange σ) : Ecdsa.verifyDigest P384.curve Q H σ = false := by
  unfold Ecdsa.verifyDigest
  rw [ite_eq_left]
  unfold InRange at h
  change σ.r = 0 ∨ σ.r ≥ P384.n ∨ σ.s = 0 ∨ σ.s ≥ P384.n
  by_contra hc
  simp only [not_or, not_le, ge_iff_le] at hc
  exact h ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩

theorem ofNat_val {k : Nat} (h : k < P384.n) : (Fp.ofNat k : P384.Fn).val = k :=
  Nat.mod_eq_of_lt h

/-- `Signature::from_be_bytes` reads two 48-octet integers and refuses any out of range. -/
theorem from_be_bytes_spec (r s : Array Std.U8 48#usize) :
    ecdsa.Signature.from_be_bytes r s ⦃ res =>
      SigRes res ⟨octetsToInteger (octs r), octetsToInteger (octs s)⟩ ⦄ := by
  unfold ecdsa.Signature.from_be_bytes
  step as ⟨s1, hs1⟩
  step with from_be_bytesS s1 (by rw [hs1]; simp [Array.to_slice]) as ⟨r1, rb, hrb, hrbi, hr1⟩
  step as ⟨s2, hs2⟩
  step with from_be_bytesS s2 (by rw [hs2]; simp [Array.to_slice]) as ⟨s3, sb, hsb, hsbi, hs3⟩
  rw [hs1, toBytes_to_slice] at hrbi hr1
  rw [hs2, toBytes_to_slice] at hsbi hs3
  step with is_zeroS r1 _ hr1 as ⟨c, hc, hci⟩
  step with is_zeroS s3 _ hs3 as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_or_spec c c1 hc hc1 as ⟨c2, hc2, hc2i⟩
  step with _root_.ecc_field.choice_complement_spec c2 hc2 as ⟨nz, hnz, hnzi⟩
  step with _root_.ecc_field.choice_and_spec rb sb hrb hsb as ⟨c3, hc3, hc3i⟩
  step with _root_.ecc_field.choice_and_spec c3 nz hc3 hnz as ⟨c4, hc4, hc4i⟩
  step with to_bool_spec' c4 as ⟨b, hb⟩
  by_cases h : c4.val ≠ 0
  · rw [ite_eq_left (by rw [hb]; simpa using h), WP.spec_ok]
    obtain ⟨h3, hz⟩ := hc4i.mp h
    have hr := hrbi.mp (hc3i.mp h3).1
    have hs := hsbi.mp (hc3i.mp h3).2
    rw [ite_eq_left hr] at hr1 hci
    rw [ite_eq_left hs] at hs3 hc1i
    have hz' : ¬ (c.val ≠ 0 ∨ c1.val ≠ 0) := fun h' => hz (hnzi.mpr (hc2i.mpr h'))
    refine ⟨_, _, hr1, hs3, fun e => hz' (.inl (hci.mpr e)), fun e => hz' (.inr (hc1i.mpr e)), ?_⟩
    rw [ofNat_val hr, ofNat_val hs]
  · rw [ite_eq_right (by rw [hb]; simpa using h), WP.spec_ok]
    refine ⟨rfl, fun hR => h (hc4i.mpr ⟨hc3i.mpr ⟨hrbi.mpr hR.1.2, hsbi.mpr hR.2.2⟩, ?_⟩)⟩
    rw [ite_eq_left hR.1.2] at hci
    rw [ite_eq_left hR.2.2] at hc1i
    intro h0
    rcases hc2i.mp (hnzi.mp h0) with h' | h'
    · exact hR.1.1 (by rw [← ofNat_val hR.1.2, hci.mp h']; rfl)
    · exact hR.2.1 (by rw [← ofNat_val hR.2.2, hc1i.mp h']; rfl)

theorem octetLen_n : (Ecdsa.bitLen P384.curve.n + 7) / 8 = 48 := by decide +kernel

/-- **`Signature::from_bytes` is the fixed-length form `r ∥ s`** with the range check. -/
theorem from_bytes_spec (bytes : Array Std.U8 96#usize) :
    ecdsa.Signature.from_bytes bytes ⦃ res => ∃ σ,
      Ecdsa.decodeFixed? P384.curve (octs bytes) = some σ ∧ SigRes res σ ⦄ := by
  have hlen : (octs bytes).length = 96 := by simp [octs]
  have hdec : Ecdsa.decodeFixed? P384.curve (octs bytes) =
      some ⟨octetsToInteger ((octs bytes).take 48), octetsToInteger ((octs bytes).drop 48)⟩ := by
    unfold Ecdsa.decodeFixed?
    simp only [octetLen_n, hlen, ite_true]
  rw [hdec]
  unfold ecdsa.Signature.from_bytes
  step as ⟨s, hs⟩
  rw [field_bytes_eq]
  step as ⟨a, b, ha, hb, hav, hbv⟩
  have hs96 : s.length = 96 := by rw [hs]; simp [Array.to_slice]
  have hb48 : b.length = 48 := by rw [hb, hs96]
  have ha' : Slice.len a = 48#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact ha)
  have hb' : Slice.len b = 48#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hb48)
  simp only [core.array.TryFromSharedArraySlice.try_from, ha', hb', ↓reduceDIte,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hbytes : octs bytes = _root_.ecc_field.toBytes s := by rw [hs, toBytes_to_slice]
  have e1 : (octs bytes).take 48 = _root_.ecc_field.toBytes a := by
    rw [hbytes]; simp only [_root_.ecc_field.toBytes, hav, List.map_take]
  have e2 : (octs bytes).drop 48 = _root_.ecc_field.toBytes b := by
    rw [hbytes]; simp only [_root_.ecc_field.toBytes, hbv, List.map_drop]
  rw [e1, e2]
  apply spec_mono (from_be_bytes_spec _ _)
  intro res hres
  unfold octs at hres
  rw [Array.from_val, Array.from_val] at hres
  exact ⟨_, rfl, hres⟩

/-- **`Signature::from_der` is the DER form** with the range check: an error exactly where the
octets aren't the DER encoding of two integers in `[1, n − 1]`. -/
theorem from_der_spec (input : Slice Std.U8) :
    ecdsa.Signature.from_der input ⦃ res =>
      match res with
      | .Ok sig => ∃ σ, Der.decodeSignature? (_root_.ecc_field.toBytes input) = some σ ∧
          SigOf sig σ
      | .Err e => e = Error.InvalidSignature ∧
          ∀ σ, Der.decodeSignature? (_root_.ecc_field.toBytes input) = some σ → ¬ InRange σ ⦄ := by
  unfold ecdsa.Signature.from_der
  apply spec_bind (ecc_ecdsa.Der.decode_signature_spec 48#usize (by simp) (by simp) input)
  intro res hres
  match res, hres with
  | .Ok (r, s), hres =>
    simp only at hres
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_mono (from_be_bytes_spec r s)
    intro res hres'
    cases res with
    | Ok sig => exact ⟨_, hres, hres'⟩
    | Err e =>
      refine ⟨hres'.1, fun σ hσ => ?_⟩
      rw [hres] at hσ
      cases hσ
      exact hres'.2
  | .Err e, hres =>
    simp only at hres
    simp only [core.result.Result.map_err,
      ecdsa.Signature.from_der.closure.Insts.CoreOpsFunctionFnOnceTupleDerErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
    refine ⟨rfl, fun σ hσ hR => hres σ.r σ.s hσ ?_⟩
    have hn : P384.n < 256 ^ (48#usize : Std.Usize).val := by decide +kernel
    exact ⟨lt_trans hR.1.2 hn, lt_trans hR.2.2 hn⟩

/-! ## Verification -/

theorem invMod_val (a : P384.Fn) : Ecdsa.invMod P384.n a.val = (Fp.inv a).val := by
  unfold Ecdsa.invMod
  rw [Nat.mod_eq_of_lt a.isLt]
  rfl

/-- **`verify_prehash` returns the specification's verdict** (FIPS 186-5 §6.4.2) for every key on
the curve, every digest and every signature. -/
theorem verify_prehash_spec (key : ecdh.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P384.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := hsig
  cases Q with
  | infinity => exact absurd hkey (by simp [AffRepr])
  | affine qx qy =>
  unfold ecdsa.verify_prehash ecdh.PublicKey.impl.point sec1.AffinePoint.projective
  set e := Ecdsa.bitsToInt P384.curve.n (_root_.ecc_field.toBytes digest) with he
  step with invertS sig.s s hs as ⟨s_inv, hsi⟩
  step with digest_scalar_spec digest as ⟨f, hf⟩
  step with mulS f s_inv _ _ hf hsi as ⟨u1, hu1⟩
  step with mulS sig.r s_inv _ _ hr hsi as ⟨u2, hu2⟩
  step with mul_base_spec u1 _ hu1 as ⟨p1, hp1⟩
  step with from_affine_spec hkey.1 hkey.2 as ⟨pp, hpp⟩
  step with mul_variable_spec pp _ hpp hQ u2 _ hu2 as ⟨p2, hp2⟩
  step with add_spec hp1 hp2 (onC_smul onC_g _) (onC_smul hQ _) as ⟨p3, hp3⟩
  have hu : (Fp.ofNat e * Fp.inv s : P384.Fn).val = e * Ecdsa.invMod P384.n s.val % P384.n := by
    rw [invMod_val]
    show (e % P384.n) * (Fp.inv s).val % P384.n = _
    rw [Nat.mod_mul_mod]
  have hv : (r * Fp.inv s : P384.Fn).val = r.val * Ecdsa.invMod P384.n s.val % P384.n := by
    rw [invMod_val]; rfl
  rw [hu, hv] at hp3
  have hin : ¬ (r.val = 0 ∨ r.val ≥ P384.n ∨ s.val = 0 ∨ s.val ≥ P384.n) := by
    have := val_ne_zero.mp hr0
    have := val_ne_zero.mp hs0
    have := r.isLt
    have := s.isLt
    omega
  generalize hR : P384.curve.add
    (P384.curve.smul (e * Ecdsa.invMod P384.n s.val % P384.n) P384.curve.g)
    (P384.curve.smul (r.val * Ecdsa.invMod P384.n s.val % P384.n) (.affine qx qy)) = R at hp3
  have hspec : Ecdsa.verifyDigest P384.curve (.affine qx qy) (_root_.ecc_field.toBytes digest)
      ⟨r.val, s.val⟩ =
      match R with
      | .infinity => false
      | .affine xR _ => r.val == xR.toInteger % P384.n := by
    unfold Ecdsa.verifyDigest
    dsimp only
    rw [ite_eq_right (show ¬ (r.val = 0 ∨ r.val ≥ P384.curve.n ∨ s.val = 0 ∨ s.val ≥ P384.curve.n)
      from hin)]
    have hR' : P384.curve.add
      (P384.curve.smul (Ecdsa.bitsToInt P384.curve.n (_root_.ecc_field.toBytes digest) *
        Ecdsa.invMod P384.curve.n s.val % P384.curve.n) P384.curve.g)
      (P384.curve.smul (r.val * Ecdsa.invMod P384.curve.n s.val % P384.curve.n)
        (.affine qx qy)) = R := hR
    rw [hR']
    cases R <;> rfl
  rw [hspec]
  cases R with
  | infinity =>
    apply spec_bind (to_affine_spec hp3)
    rintro ⟨ax, ay, idm⟩ ⟨hidm, hmatch⟩
    simp only at hidm hmatch ⊢
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [ite_eq_left (by rw [hb]; simpa using hmatch)]
    simp
  | affine rx ry =>
    apply spec_bind (to_affine_spec hp3)
    rintro ⟨ax, ay, idm⟩ ⟨hidm, hmatch⟩
    simp only at hidm hmatch ⊢
    obtain ⟨h0, hax, hay⟩ := hmatch
    step with to_bool_spec' idm as ⟨b, hb⟩
    rw [ite_eq_right (by rw [hb]; simpa using h0)]
    step with to_canonicalB ax rx hax as ⟨a, ha⟩
    step with reduced_spec a as ⟨x, hx⟩
    step with ct_eqS x sig.r _ r hx hr as ⟨c, hc, hci⟩
    step with to_bool_spec' c as ⟨b', hb'⟩
    rw [ha] at hci
    have hiff : c.val ≠ 0 ↔ r.val = rx.val % P384.n := by
      rw [hci]
      constructor
      · intro h; rw [← h]; rfl
      · intro h; exact _root_.ecc_field.fp_ext h.symm
    by_cases h : c.val ≠ 0
    · rw [ite_eq_left (by rw [hb']; simpa using h), WP.spec_ok, ite_eq_left]
      exact beq_iff_eq.mpr (hiff.mp h)
    · rw [ite_eq_right (by rw [hb']; simpa using h), WP.spec_ok, ite_eq_right]
      exact fun h' => h (hiff.mpr (beq_iff_eq.mp h'))

/-! ## The verdict for encoded keys and signatures -/

/-- The verdict a caller reads from the three calls: accepted exactly when the key decodes, the
signature decodes and `verify_prehash` returns `Ok`. -/
def verdict (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error)) : Result Bool := do
  let pk ← ecdh.PublicKey.from_sec1 key
  match pk with
  | core.result.Result.Err _ => ok false
  | core.result.Result.Ok pk =>
    let sig ← decode
    match sig with
    | core.result.Result.Err _ => ok false
    | core.result.Result.Ok sig =>
      let verified ← ecdsa.verify_prehash pk digest sig
      match verified with
      | core.result.Result.Err _ => ok false
      | core.result.Result.Ok _ => ok true

/-- The specification's verdict for an encoded key and a signature decoder's output
(SEC 1 v2.0 §4.1.4 step 1 with full public-key validation, then FIPS 186-5 §6.4.2). -/
def specVerdict (key digest : Bytes) (decoded : Option Ecdsa.Signature) : Bool :=
  match decoded with
  | none => false
  | some σ => Ecdsa.verifyEncoded P384.curve id key digest σ

theorem verdict_spec (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (decoded : Option Ecdsa.Signature)
    (hdecode : decode ⦃ r => match r with
      | .Ok sig => ∃ σ, decoded = some σ ∧ SigOf sig σ
      | .Err _ => ∀ σ, decoded = some σ → ¬ InRange σ ⦄) :
    verdict key digest decode ⦃ b => b = specVerdict (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) decoded ⦄ := by
  -- the specification's verdict, with the two validations as one
  have hS : ∀ σ, Ecdsa.verifyEncoded P384.curve id (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) σ =
      match (P384.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
        P384.curve.partialPublicKeyValidation P.toCandidate with
      | none => false
      | some Q => Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest) σ := by
    intro σ
    unfold Ecdsa.verifyEncoded Ecdsa.verify
    cases P384.curve.decodePoint? (_root_.ecc_field.toBytes key) with
    | none => rfl
    | some P =>
      simp only [full_eq_partial, Option.bind_some, id_eq]
      cases P384.curve.partialPublicKeyValidation P.toCandidate <;> rfl
  have hout : ∀ σ, ¬ InRange σ → Ecdsa.verifyEncoded P384.curve id (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) σ = false := by
    intro σ h
    rw [hS]
    split
    · rfl
    · exact verify_out_of_range _ _ h
  unfold verdict
  apply spec_bind (public_key_from_sec1_spec key)
  intro res hres
  cases hV : (P384.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
      P384.curve.partialPublicKeyValidation P.toCandidate with
  | none =>
    rw [hV] at hres
    obtain ⟨e, rfl⟩ := hres
    simp only
    rw [WP.spec_ok]
    unfold specVerdict
    cases decoded with
    | none => rfl
    | some σ => simp only [hS, hV]
  | some Q =>
    rw [hV] at hres
    obtain ⟨pk, rfl, hpk⟩ := hres
    simp only
    have hQ : OnC Q := by
      rw [Option.bind_eq_some_iff] at hV
      obtain ⟨P, _, hP⟩ := hV
      exact onCurve_of_partial hP
    apply spec_bind hdecode
    intro res hres
    cases res with
    | Err e =>
      simp only at hres ⊢
      rw [WP.spec_ok]
      unfold specVerdict
      cases decoded with
      | none => rfl
      | some σ => exact (hout σ (hres σ rfl)).symm
    | Ok sig =>
      obtain ⟨σ, rfl, hσ⟩ := hres
      simp only
      apply spec_bind (verify_prehash_spec pk digest sig Q σ hpk hQ hσ)
      rintro r rfl
      unfold specVerdict
      simp only [hS, hV]
      cases Ecdsa.verifyDigest P384.curve Q (_root_.ecc_field.toBytes digest) σ <;>
        simp [WP.spec_ok]

/-- **ECDSA verification on P-384 returns the specification's verdict for all public key
octets, every digest and every 96-octet signature `r ∥ s`.** -/
theorem verify_fixed_spec (key digest : Slice Std.U8) (sig : Array Std.U8 96#usize) :
    verdict key digest (ecdsa.Signature.from_bytes sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Ecdsa.decodeFixed? P384.curve (octs sig)) ⦄ := by
  apply verdict_spec
  apply spec_mono (from_bytes_spec sig)
  rintro r ⟨σ, hσ, hr⟩
  rw [hσ]
  cases r with
  | Ok sig => exact ⟨σ, rfl, hr⟩
  | Err e => rintro σ' h; cases h; exact hr.2

/-- **ECDSA verification on P-384 returns the specification's verdict for all public key
octets, every digest and every signature octets read as DER.** -/
theorem verify_der_spec (key digest sig : Slice Std.U8) :
    verdict key digest (ecdsa.Signature.from_der sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Der.decodeSignature? (_root_.ecc_field.toBytes sig)) ⦄ := by
  apply verdict_spec
  apply spec_mono (from_der_spec sig)
  intro r hr
  cases r with
  | Ok sig => exact hr
  | Err e => exact hr.2

end ecc_p384
