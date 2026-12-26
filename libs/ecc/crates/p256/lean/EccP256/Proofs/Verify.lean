/-
`src/ecdsa.rs`'s signature decoding and verification against the specification
(`Ecc.Spec.Ecdsa.verifyDigest`, FIPS 186-5 §6.4.2; `Ecc.Spec.Der.decodeSignature?`).

A `Signature` value holds `r` and `s` in `[1, n − 1]`. Its decoders refuse every other pair, and the
specification's verification rejects those, so `verify_fixed_spec` and `verify_der_spec` give the
verdict for every key, digest and signature octets.
-/
import EccP256.Proofs.SecretKey
import EccEcdsa.Proofs.DerSignature

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve

namespace ecc_p256

/-! ## Signatures -/

/-- FIPS 186-5 §6.4.2 step 1's range: `r` and `s` in `[1, n − 1]`. -/
def InRange (σ : Ecdsa.Signature) : Prop :=
  (σ.r ≠ 0 ∧ σ.r < P256.n) ∧ σ.s ≠ 0 ∧ σ.s < P256.n

/-- A signature of the code standing for one of the specification. -/
def SigOf (sig : ecdsa.Signature) (σ : Ecdsa.Signature) : Prop :=
  ∃ r s : P256.Fn, ReprS sig.r r ∧ ReprS sig.s s ∧ r ≠ 0 ∧ s ≠ 0 ∧ σ = ⟨r.val, s.val⟩

/-- A decoder's result for the pair `σ`: the signature where `σ` is in range, else an error. -/
def SigRes (r : core.result.Result ecdsa.Signature Error) (σ : Ecdsa.Signature) : Prop :=
  match r with
  | .Ok sig => SigOf sig σ
  | .Err e => e = Error.InvalidSignature ∧ ¬ InRange σ

theorem sigOf_inRange {sig : ecdsa.Signature} {σ : Ecdsa.Signature} (h : SigOf sig σ) :
    InRange σ := by
  obtain ⟨r, s, _, _, hr, hs, rfl⟩ := h
  exact ⟨⟨val_ne_zero.mp hr, r.isLt⟩, val_ne_zero.mp hs, s.isLt⟩

/-- **The specification rejects every signature out of range.** -/
theorem verify_out_of_range (Q : Point P256.curve.F) (H : Bytes) {σ : Ecdsa.Signature}
    (h : ¬ InRange σ) : Ecdsa.verifyDigest P256.curve Q H σ = false := by
  unfold Ecdsa.verifyDigest
  rw [ite_eq_left]
  unfold InRange at h
  change σ.r = 0 ∨ σ.r ≥ P256.n ∨ σ.s = 0 ∨ σ.s ≥ P256.n
  by_contra hc
  simp only [not_or, not_le, ge_iff_le] at hc
  exact h ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩

/-- `Signature::from_scalars` refuses a zero `r` or `s`. -/
theorem from_scalars_spec (r s : FeS) (a b : P256.Fn) (hr : ReprS r a) (hs : ReprS s b) :
    ecdsa.Signature.from_scalars r s ⦃ res => SigRes res ⟨a.val, b.val⟩ ⦄ := by
  unfold ecdsa.Signature.from_scalars
  step with is_zeroS r a hr as ⟨c, hc, hci⟩
  step with is_zeroS s b hs as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_or_spec c c1 hc hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b', hb'⟩
  by_cases h : c2.val ≠ 0
  · rw [ite_eq_left (by rw [hb']; simpa using h), WP.spec_ok]
    refine ⟨rfl, ?_⟩
    rintro ⟨⟨h1, _⟩, h2, _⟩
    rcases hc2i.mp h with h' | h'
    · exact h1 (by rw [hci.mp h']; rfl)
    · exact h2 (by rw [hc1i.mp h']; rfl)
  · rw [ite_eq_right (by rw [hb']; simpa using h), WP.spec_ok]
    have h' := fun x => h (hc2i.mpr x)
    exact ⟨a, b, hr, hs, fun e => h' (.inl (hci.mpr e)), fun e => h' (.inr (hc1i.mpr e)), rfl⟩

/-- `Signature::from_be_bytes` reads two 32-octet integers and refuses any out of range. -/
theorem from_be_bytes_spec (r s : Array Std.U8 32#usize) :
    ecdsa.Signature.from_be_bytes r s ⦃ res =>
      SigRes res ⟨octetsToInteger (octs r), octetsToInteger (octs s)⟩ ⦄ := by
  unfold ecdsa.Signature.from_be_bytes
  step as ⟨s1, hs1⟩
  step with from_be_bytesS s1 (by rw [hs1]; simp [Array.to_slice]) as ⟨r1, rb, hrb, hrbi, hr1⟩
  step as ⟨s2, hs2⟩
  step with from_be_bytesS s2 (by rw [hs2]; simp [Array.to_slice]) as ⟨s3, sb, hsb, hsbi, hs3⟩
  rw [hs1, toBytes_to_slice] at hrbi hr1
  rw [hs2, toBytes_to_slice] at hsbi hs3
  step with _root_.ecc_field.choice_and_spec rb sb hrb hsb as ⟨c, hc, hci⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  by_cases h : c.val ≠ 0
  · rw [ite_eq_left (by rw [hb]; simpa using h)]
    have hr := hrbi.mp (hci.mp h).1
    have hs := hsbi.mp (hci.mp h).2
    rw [ite_eq_left hr] at hr1
    rw [ite_eq_left hs] at hs3
    have := from_scalars_spec r1 s3 _ _ hr1 hs3
    rwa [ofNat_val hr, ofNat_val hs] at this
  · rw [ite_eq_right (by rw [hb]; simpa using h), WP.spec_ok]
    exact ⟨rfl, fun hR => h (hci.mpr ⟨hrbi.mpr hR.1.2, hsbi.mpr hR.2.2⟩)⟩

theorem octetLen_n : (Ecdsa.bitLen P256.curve.n + 7) / 8 = 32 := by decide +kernel

theorem bitLen_n : Ecdsa.bitLen P256.curve.n = 8 * 32 := by decide +kernel

/-- **`Signature::from_bytes` is the fixed-length form `r ∥ s`** with the range check. -/
theorem from_bytes_spec (bytes : Array Std.U8 64#usize) :
    ecdsa.Signature.from_bytes bytes ⦃ res => ∃ σ,
      Ecdsa.decodeFixed? P256.curve (octs bytes) = some σ ∧ SigRes res σ ⦄ := by
  have hlen : (octs bytes).length = 64 := by simp [octs]
  have hdec : Ecdsa.decodeFixed? P256.curve (octs bytes) =
      some ⟨octetsToInteger ((octs bytes).take 32), octetsToInteger ((octs bytes).drop 32)⟩ := by
    unfold Ecdsa.decodeFixed?
    simp only [octetLen_n, hlen, ite_true]
  rw [hdec]
  unfold ecdsa.Signature.from_bytes
  step as ⟨s, hs⟩
  rw [field_bytes_eq]
  step as ⟨a, b, ha, hb, hav, hbv⟩
  have hs64 : s.length = 64 := by rw [hs]; simp [Array.to_slice]
  have hb32 : b.length = 32 := by rw [hb, hs64]
  have ha' : Slice.len a = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact ha)
  have hb' : Slice.len b = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hb32)
  simp only [core.array.TryFromSharedArraySlice.try_from, ha', hb', ↓reduceDIte,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hbytes : octs bytes = _root_.ecc_field.toBytes s := by rw [hs, toBytes_to_slice]
  have e1 : (octs bytes).take 32 = _root_.ecc_field.toBytes a := by
    rw [hbytes]; simp only [_root_.ecc_field.toBytes, hav, List.map_take]
  have e2 : (octs bytes).drop 32 = _root_.ecc_field.toBytes b := by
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
  apply spec_bind (ecc_ecdsa.Der.decode_signature_spec 32#usize (by simp) (by simp) input)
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
    have hn : P256.n < 256 ^ (32#usize : Std.Usize).val := by decide +kernel
    exact ⟨lt_trans hR.1.2 hn, lt_trans hR.2.2 hn⟩

/-! ## The digest -/

/-- The `digest_scalar` loop: the digest's leftmost octets, right-aligned in 32. -/
theorem digest_scalar_loop_spec (digest : Slice Std.U8) (used : Std.Usize)
    (hu : used.val = min digest.val.length 32) :
    ecdsa.digest_scalar_loop digest used (Array.repeat 32#usize 0#u8) 0#usize ⦃ e =>
      octs e = List.replicate (32 - used.val) 0 ++ (_root_.ecc_field.toBytes digest).take 32 ⦄ := by
  unfold ecdsa.digest_scalar_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => used.val - x.2.val)
    (fun x => x.2.val ≤ used.val ∧ ∀ t < 32, x.1.val.getD t 0#u8 =
      if 32 - used.val ≤ t ∧ t < 32 - used.val + x.2.val
        then digest.val.getD (t - (32 - used.val)) 0#u8 else 0#u8)
  · rintro ⟨e, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold ecdsa.digest_scalar_loop.body
    rw [field_bytes_eq]
    split
    · have hlt : i.val < used.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, ?_, by omega⟩
      intro t ht
      have hi3' : i3.val = 32 - used.val + i.val := by rw [hi3, hi2]
      rw [ha, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, hi3', hi4]
      by_cases hti : 32 - used.val + i.val = t
      · rw [ite_eq_left hti, ite_eq_left (by simp; omega), Option.getD_some,
          ite_eq_left (by omega), show t - (32 - used.val) = i.val by omega, hi1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [ite_eq_right hti, ← List.getD_eq_getElem?_getD, hinv t ht]
        by_cases h : 32 - used.val ≤ t ∧ t < 32 - used.val + i.val
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    · have hiu : i.val = used.val := by scalar_tac
      rw [WP.spec_ok]
      have hlen : e.val.length = 32 := by simp
      apply List.ext_getElem
      · simp [octs, _root_.ecc_field.toBytes]; omega
      · intro t h1 h2
        have ht : t < 32 := by simpa [octs] using h1
        have h := hinv t ht
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
        simp only [octs, List.getElem_map, h]
        by_cases hc : 32 - used.val ≤ t
        · rw [ite_eq_left ⟨hc, by omega⟩, List.getElem_append_right (by simpa using hc)]
          simp only [List.length_replicate, List.getElem_take, _root_.ecc_field.toBytes,
            List.getElem_map]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        · rw [ite_eq_right (by omega), List.getElem_append_left (by simp; omega)]
          simp
  · refine ⟨by simp, fun t ht => ?_⟩
    rw [ite_eq_right (by simp)]
    rw [Std.Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-- **`digest_scalar` is FIPS 186-5 §6.4.1 step 2's `e` modulo `n`**, for a digest of any
length. -/
theorem digest_scalar_spec (digest : Slice Std.U8) :
    ecdsa.digest_scalar digest ⦃ e => ReprS e
      (Fp.ofNat (Ecdsa.bitsToInt P256.curve.n (_root_.ecc_field.toBytes digest))) ⦄ := by
  unfold ecdsa.digest_scalar
  rw [ecc_ecdsa.Digest.bitsToInt_eq _ 32 bitLen_n, field_bytes_eq]
  set L := digest.val.length with hL
  step with (show (if Slice.len digest < 32#usize then ok (Slice.len digest) else ok 32#usize)
      ⦃ used => used.val = min L 32 ⦄ by
    split
    · rename_i h; rw [WP.spec_ok]; have := Slice.len_val digest; scalar_tac
    · rename_i h; rw [WP.spec_ok]; have := Slice.len_val digest; scalar_tac) as ⟨used, hu⟩
  step with digest_scalar_loop_spec digest used hu as ⟨e, he⟩
  have h := scalar_reduced_spec e
  rwa [he, ecc_ecdsa.Der.octets_zero_append] at h

/-! ## Verification -/

theorem invMod_val (a : P256.Fn) : Ecdsa.invMod P256.n a.val = (Fp.inv a).val := by
  unfold Ecdsa.invMod
  rw [Nat.mod_eq_of_lt a.isLt]
  rfl

/-- `differs` compares a scalar with the integer of four limbs, at or above `n` or not. -/
theorem differs_spec (x : FeS) (a : P256.Fn) (hx : ReprS x a) (value : Array Std.U64 4#usize) :
    ecdsa.differs x value ⦃ c => c.val = 0 ↔ a.val = _root_.ecc_field.val value ⦄ := by
  unfold ecdsa.differs
  step with from_canonicalS value as ⟨other, below, hb, hbi, ho⟩
  step with ct_eqS x other a _ hx ho as ⟨c, hc, hci⟩
  step with _root_.ecc_field.choice_and_spec c below hc hb as ⟨c1, hc1, hc1i⟩
  apply spec_mono (_root_.ecc_field.choice_complement_spec c1 hc1)
  rintro d ⟨_, hd⟩
  rw [hd, hc1i, hci, hbi]
  constructor
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h2] at h1
    rw [h1, ofNat_val h2]
  · intro h
    have h2 : _root_.ecc_field.val value < P256.n := h ▸ a.isLt
    refine ⟨?_, h2⟩
    rw [ite_eq_left h2]
    apply _root_.ecc_field.fp_ext
    rw [ofNat_val h2, h]

/-- **`verify_prehash` returns the specification's verdict** (FIPS 186-5 §6.4.2) for every key on
the curve, every digest and every signature. -/
theorem verify_prehash_spec (key : keys.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P256.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest P256.curve Q (_root_.ecc_field.toBytes digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := hsig
  cases Q with
  | infinity => exact absurd hkey (by simp [AffRepr])
  | affine qx qy =>
  unfold ecdsa.verify_prehash keys.PublicKey.impl.point sec1.AffinePoint.projective
    ecdsa.double_mul sec1.ProjectivePoint.to_point
  set e := Ecdsa.bitsToInt P256.curve.n (_root_.ecc_field.toBytes digest) with he
  step with invertS sig.s s hs as ⟨s_inv, hsi⟩
  step with digest_scalar_spec digest as ⟨f, hf⟩
  step with mulS f s_inv _ _ hf hsi as ⟨u1, hu1⟩
  step with mulS sig.r s_inv _ _ hr hsi as ⟨u2, hu2⟩
  step with from_affine_spec hkey.1 hkey.2 as ⟨pp, hpp⟩
  step with mul_base_spec u1 _ hu1 as ⟨p1, hp1⟩
  step with mul_variable_spec hpp hQ u2 _ hu2 as ⟨p2, hp2⟩
  step with add_spec hp1 hp2 (onC_smul onC_g _) (onC_smul hQ _) as ⟨p3, hp3⟩
  have hu : (Fp.ofNat e * Fp.inv s : P256.Fn).val = e * Ecdsa.invMod P256.n s.val % P256.n := by
    rw [invMod_val]
    show (e % P256.n) * (Fp.inv s).val % P256.n = _
    rw [Nat.mod_mul_mod]
  have hv : (r * Fp.inv s : P256.Fn).val = r.val * Ecdsa.invMod P256.n s.val % P256.n := by
    rw [invMod_val]; rfl
  rw [hu, hv] at hp3
  have hin : ¬ (r.val = 0 ∨ r.val ≥ P256.n ∨ s.val = 0 ∨ s.val ≥ P256.n) := by
    have := val_ne_zero.mp hr0
    have := val_ne_zero.mp hs0
    have := r.isLt
    have := s.isLt
    omega
  generalize hR : P256.curve.add
    (P256.curve.smul (e * Ecdsa.invMod P256.n s.val % P256.n) P256.curve.g)
    (P256.curve.smul (r.val * Ecdsa.invMod P256.n s.val % P256.n) (.affine qx qy)) = R at hp3
  have hspec : Ecdsa.verifyDigest P256.curve (.affine qx qy) (_root_.ecc_field.toBytes digest)
      ⟨r.val, s.val⟩ =
      match R with
      | .infinity => false
      | .affine xR _ => r.val == xR.toInteger % P256.n := by
    unfold Ecdsa.verifyDigest
    dsimp only
    rw [ite_eq_right (show ¬ (r.val = 0 ∨ r.val ≥ P256.curve.n ∨ s.val = 0 ∨ s.val ≥ P256.curve.n)
      from hin)]
    have hR' : P256.curve.add
      (P256.curve.smul (Ecdsa.bitsToInt P256.curve.n (_root_.ecc_field.toBytes digest) *
        Ecdsa.invMod P256.curve.n s.val % P256.curve.n) P256.curve.g)
      (P256.curve.smul (r.val * Ecdsa.invMod P256.curve.n s.val % P256.curve.n)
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
    simp only [sec1.AffinePoint.from_coordinates_unchecked, sec1.AffinePoint.impl.x, bind_ok]
    step with to_canonicalB ax rx hax as ⟨a, ha⟩
    unfold field.order
    simp only [bind_ok]
    step with reduce_n_spec a as ⟨x_mod_n, hx⟩
    step with differs_spec sig.r r hr x_mod_n as ⟨c, hc⟩
    step with to_bool_spec' c as ⟨b', hb'⟩
    rw [hx, ha] at hc
    by_cases h : c.val = 0
    · rw [ite_eq_right (by rw [hb']; simpa using h), WP.spec_ok, ite_eq_left]
      exact beq_iff_eq.mpr (hc.mp h)
    · rw [ite_eq_left (by rw [hb']; simpa using h), WP.spec_ok, ite_eq_right]
      exact fun h' => h (hc.mpr (beq_iff_eq.mp h'))

/-! ## The verdict for encoded keys and signatures -/

/-- The verdict a caller reads from the three calls: accepted exactly when the key decodes, the
signature decodes and `verify_prehash` returns `Ok`. -/
def verdict (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error)) : Result Bool := do
  let pk ← keys.PublicKey.from_sec1 key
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
  | some σ => Ecdsa.verifyEncoded P256.curve id key digest σ

theorem verdict_spec (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (decoded : Option Ecdsa.Signature)
    (hdecode : decode ⦃ r => match r with
      | .Ok sig => ∃ σ, decoded = some σ ∧ SigOf sig σ
      | .Err _ => ∀ σ, decoded = some σ → ¬ InRange σ ⦄) :
    verdict key digest decode ⦃ b => b = specVerdict (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) decoded ⦄ := by
  -- the specification's verdict, with the two validations as one
  have hS : ∀ σ, Ecdsa.verifyEncoded P256.curve id (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) σ =
      match (P256.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
        P256.curve.partialPublicKeyValidation P.toCandidate with
      | none => false
      | some Q => Ecdsa.verifyDigest P256.curve Q (_root_.ecc_field.toBytes digest) σ := by
    intro σ
    unfold Ecdsa.verifyEncoded Ecdsa.verify
    cases P256.curve.decodePoint? (_root_.ecc_field.toBytes key) with
    | none => rfl
    | some P =>
      simp only [full_eq_partial, Option.bind_some, id_eq]
      cases P256.curve.partialPublicKeyValidation P.toCandidate <;> rfl
  have hout : ∀ σ, ¬ InRange σ → Ecdsa.verifyEncoded P256.curve id (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) σ = false := by
    intro σ h
    rw [hS]
    split
    · rfl
    · exact verify_out_of_range _ _ h
  unfold verdict
  apply spec_bind (public_key_from_sec1_spec key)
  intro res hres
  cases hV : (P256.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
      P256.curve.partialPublicKeyValidation P.toCandidate with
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
      cases Ecdsa.verifyDigest P256.curve Q (_root_.ecc_field.toBytes digest) σ <;>
        simp [WP.spec_ok]

/-- **ECDSA verification on P-256 returns the specification's verdict for all public key
octets, every digest and every 64-octet signature `r ∥ s`.** -/
theorem verify_fixed_spec (key digest : Slice Std.U8) (sig : Array Std.U8 64#usize) :
    verdict key digest (ecdsa.Signature.from_bytes sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Ecdsa.decodeFixed? P256.curve (octs sig)) ⦄ := by
  apply verdict_spec
  apply spec_mono (from_bytes_spec sig)
  rintro r ⟨σ, hσ, hr⟩
  rw [hσ]
  cases r with
  | Ok sig => exact ⟨σ, rfl, hr⟩
  | Err e => rintro σ' h; cases h; exact hr.2

/-- **ECDSA verification on P-256 returns the specification's verdict for all public key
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

end ecc_p256
