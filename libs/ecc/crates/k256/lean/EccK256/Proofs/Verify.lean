/-
`src/ecdsa.rs`'s signature decoding and verification against the specification
(`Ecc.Spec.Ecdsa.verifyDigest`, FIPS 186-5 §6.4.2; `Ecc.Spec.Der.decodeSignature?`).

A `Signature` value holds `r` and `s` in `[1, n − 1]`. Its decoders refuse every other pair, and the
specification's verification rejects those, so `verify_fixed_spec` and `verify_der_spec` give the
verdict for every key, digest and signature octets.
-/
import EccK256.Proofs.SecretKey
import EccK256.Proofs.DoubleMul

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

/-! ## Signatures -/

/-- FIPS 186-5 §6.4.2 step 1's range: `r` and `s` in `[1, n − 1]`. -/
def InRange (σ : Ecdsa.Signature) : Prop :=
  (σ.r ≠ 0 ∧ σ.r < Secp256k1.n) ∧ σ.s ≠ 0 ∧ σ.s < Secp256k1.n

/-- A signature of the code standing for one of the specification. -/
def SigOf (sig : ecdsa.Signature) (σ : Ecdsa.Signature) : Prop :=
  ∃ r s : Secp256k1.Fn, ReprS sig.r r ∧ ReprS sig.s s ∧ r ≠ 0 ∧ s ≠ 0 ∧ σ = ⟨r.val, s.val⟩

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
theorem verify_out_of_range (Q : Point Secp256k1.curve.F) (H : Bytes) {σ : Ecdsa.Signature}
    (h : ¬ InRange σ) : Ecdsa.verifyDigest Secp256k1.curve Q H σ = false := by
  unfold Ecdsa.verifyDigest
  rw [ite_eq_left]
  unfold InRange at h
  change σ.r = 0 ∨ σ.r ≥ Secp256k1.n ∨ σ.s = 0 ∨ σ.s ≥ Secp256k1.n
  by_contra hc
  simp only [not_or, not_le, ge_iff_le] at hc
  exact h ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩

/-- `Signature::from_scalars` refuses a zero `r` or `s`. -/
theorem from_scalars_spec (r s : FeS) (a b : Secp256k1.Fn) (hr : ReprS r a) (hs : ReprS s b) :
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

theorem octetLen_n : (Ecdsa.bitLen Secp256k1.curve.n + 7) / 8 = 32 := by decide +kernel

theorem bitLen_n : Ecdsa.bitLen Secp256k1.curve.n = 8 * 32 := by decide +kernel

/-- **`Signature::from_bytes` is the fixed-length form `r ∥ s`** with the range check. -/
theorem from_bytes_spec (bytes : Array Std.U8 64#usize) :
    ecdsa.Signature.from_bytes bytes ⦃ res => ∃ σ,
      Ecdsa.decodeFixed? Secp256k1.curve (octs bytes) = some σ ∧ SigRes res σ ⦄ := by
  have hlen : (octs bytes).length = 64 := by simp [octs]
  have hdec : Ecdsa.decodeFixed? Secp256k1.curve (octs bytes) =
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

/-! ## The digest -/

/-- **`digest_scalar` is FIPS 186-5 §6.4.1 step 2's `e` modulo `n`** for a 32-octet digest. -/
theorem digest_scalar_spec (digest : Array Std.U8 32#usize) :
    ecdsa.digest_scalar digest ⦃ e => ReprS e
      (Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n (octs digest))) ⦄ := by
  unfold ecdsa.digest_scalar
  have h : Ecdsa.bitsToInt Secp256k1.curve.n (octs digest) = octetsToInteger (octs digest) := by
    unfold Ecdsa.bitsToInt
    simp only
    rw [ite_eq_left (by rw [bitLen_n]; simp [octs])]
  rw [h]
  exact reduce_scalar_spec digest

/-! ## Verification -/

theorem invMod_val (a : Secp256k1.Fn) : Ecdsa.invMod Secp256k1.n a.val = (Fp.inv a).val := by
  unfold Ecdsa.invMod
  rw [Nat.mod_eq_of_lt a.isLt]
  rfl

/-- `differs` compares a scalar with the integer of four limbs, at or above `n` or not. -/
theorem differs_spec (x : FeS) (a : Secp256k1.Fn) (hx : ReprS x a) (value : Array Std.U64 4#usize) :
    ecdsa.differs x value ⦃ c => _root_.ecc_field.IsMask c ∧
      (c.val = 0 ↔ a.val = _root_.ecc_field.val value) ⦄ := by
  unfold ecdsa.differs
  step with from_canonicalS value as ⟨other, below, hb, hbi, ho⟩
  step with ct_eqS x other a _ hx ho as ⟨c, hc, hci⟩
  step with _root_.ecc_field.choice_and_spec c below hc hb as ⟨c1, hc1, hc1i⟩
  apply spec_mono (_root_.ecc_field.choice_complement_spec c1 hc1)
  rintro d ⟨hdm, hd⟩
  refine ⟨hdm, ?_⟩
  rw [hd, hc1i, hci, hbi]
  constructor
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h2] at h1
    rw [h1, ofNat_val h2]
  · intro h
    have h2 : _root_.ecc_field.val value < Secp256k1.n := h ▸ a.isLt
    refine ⟨?_, h2⟩
    rw [ite_eq_left h2]
    apply _root_.ecc_field.fp_ext
    rw [ofNat_val h2, h]

/-- **`verify_prehash` returns the specification's verdict** (FIPS 186-5 §6.4.2) for every key on
the curve, every digest and every signature. -/
theorem verify_prehash_spec (key : keys.PublicKey) (digest : Array Std.U8 32#usize)
    (sig : ecdsa.Signature) (Q : Point Secp256k1.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash key digest sig ⦃ r => r =
      if Ecdsa.verifyDigest Secp256k1.curve Q (octs digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := hsig
  cases Q with
  | infinity => exact absurd hkey (by simp [AffRepr])
  | affine qx qy =>
  unfold ecdsa.verify_prehash keys.PublicKey.impl.point sec1.AffinePoint.projective
    ecdsa.double_mul sec1.ProjectivePoint.to_point
  set e := Ecdsa.bitsToInt Secp256k1.curve.n (octs digest) with he
  step with invertS sig.s s hs as ⟨s_inv, hsi⟩
  step with digest_scalar_spec digest as ⟨f, hf⟩
  step with mulS f s_inv _ _ hf hsi as ⟨u1, hu1⟩
  step with mulS sig.r s_inv _ _ hr hsi as ⟨u2, hu2⟩
  step with from_affine_spec hkey.1 hkey.2 as ⟨pp, hpp⟩
  step with double_mul_vartime_spec u1 u2 _ _ hu1 hu2 hpp hQ as ⟨p3, hp3⟩
  have hu : (Fp.ofNat e * Fp.inv s : Secp256k1.Fn).val = e * Ecdsa.invMod Secp256k1.n s.val % Secp256k1.n := by
    rw [invMod_val]
    show (e % Secp256k1.n) * (Fp.inv s).val % Secp256k1.n = _
    rw [Nat.mod_mul_mod]
  have hv : (r * Fp.inv s : Secp256k1.Fn).val = r.val * Ecdsa.invMod Secp256k1.n s.val % Secp256k1.n := by
    rw [invMod_val]; rfl
  rw [hu, hv] at hp3
  have hin : ¬ (r.val = 0 ∨ r.val ≥ Secp256k1.n ∨ s.val = 0 ∨ s.val ≥ Secp256k1.n) := by
    have := val_ne_zero.mp hr0
    have := val_ne_zero.mp hs0
    have := r.isLt
    have := s.isLt
    omega
  generalize hR : Secp256k1.curve.add
    (Secp256k1.curve.smul (e * Ecdsa.invMod Secp256k1.n s.val % Secp256k1.n) Secp256k1.curve.g)
    (Secp256k1.curve.smul (r.val * Ecdsa.invMod Secp256k1.n s.val % Secp256k1.n) (.affine qx qy)) = R at hp3
  have hspec : Ecdsa.verifyDigest Secp256k1.curve (.affine qx qy) (octs digest)
      ⟨r.val, s.val⟩ =
      match R with
      | .infinity => false
      | .affine xR _ => r.val == xR.toInteger % Secp256k1.n := by
    unfold Ecdsa.verifyDigest
    dsimp only
    rw [ite_eq_right (show ¬ (r.val = 0 ∨ r.val ≥ Secp256k1.curve.n ∨ s.val = 0 ∨ s.val ≥ Secp256k1.curve.n)
      from hin)]
    have hR' : Secp256k1.curve.add
      (Secp256k1.curve.smul (Ecdsa.bitsToInt Secp256k1.curve.n (octs digest) *
        Ecdsa.invMod Secp256k1.curve.n s.val % Secp256k1.curve.n) Secp256k1.curve.g)
      (Secp256k1.curve.smul (r.val * Ecdsa.invMod Secp256k1.curve.n s.val % Secp256k1.curve.n)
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
    step with differs_spec sig.r r hr x_mod_n as ⟨c, _, hc⟩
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
def verdict (key : Slice Std.U8) (digest : Array Std.U8 32#usize)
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
  | some σ => Ecdsa.verifyEncoded Secp256k1.curve id key digest σ

theorem verdict_spec (key : Slice Std.U8) (digest : Array Std.U8 32#usize)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (decoded : Option Ecdsa.Signature)
    (hdecode : decode ⦃ r => match r with
      | .Ok sig => ∃ σ, decoded = some σ ∧ SigOf sig σ
      | .Err _ => ∀ σ, decoded = some σ → ¬ InRange σ ⦄) :
    verdict key digest decode ⦃ b => b = specVerdict (_root_.ecc_field.toBytes key)
      (octs digest) decoded ⦄ := by
  -- the specification's verdict, with the two validations as one
  have hS : ∀ σ, Ecdsa.verifyEncoded Secp256k1.curve id (_root_.ecc_field.toBytes key)
      (octs digest) σ =
      match (Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
        Secp256k1.curve.partialPublicKeyValidation P.toCandidate with
      | none => false
      | some Q => Ecdsa.verifyDigest Secp256k1.curve Q (octs digest) σ := by
    intro σ
    unfold Ecdsa.verifyEncoded Ecdsa.verify
    cases Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes key) with
    | none => rfl
    | some P =>
      simp only [full_eq_partial, Option.bind_some, id_eq]
      cases Secp256k1.curve.partialPublicKeyValidation P.toCandidate <;> rfl
  have hout : ∀ σ, ¬ InRange σ → Ecdsa.verifyEncoded Secp256k1.curve id (_root_.ecc_field.toBytes key)
      (octs digest) σ = false := by
    intro σ h
    rw [hS]
    split
    · rfl
    · exact verify_out_of_range _ _ h
  unfold verdict
  apply spec_bind (public_key_from_sec1_spec key)
  intro res hres
  cases hV : (Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
      Secp256k1.curve.partialPublicKeyValidation P.toCandidate with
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
      cases Ecdsa.verifyDigest Secp256k1.curve Q (octs digest) σ <;>
        simp [WP.spec_ok]

/-- **ECDSA verification on secp256k1 returns the specification's verdict for all public key
octets, every digest and every 64-octet signature `r ∥ s`.** -/
theorem verify_fixed_spec (key : Slice Std.U8) (digest : Array Std.U8 32#usize) (sig : Array Std.U8 64#usize) :
    verdict key digest (ecdsa.Signature.from_bytes sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (octs digest)
        (Ecdsa.decodeFixed? Secp256k1.curve (octs sig)) ⦄ := by
  apply verdict_spec
  apply spec_mono (from_bytes_spec sig)
  rintro r ⟨σ, hσ, hr⟩
  rw [hσ]
  cases r with
  | Ok sig => exact ⟨σ, rfl, hr⟩
  | Err e => rintro σ' h; cases h; exact hr.2

end ecc_k256
