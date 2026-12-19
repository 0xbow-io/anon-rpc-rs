/-
Public key recovery (SEC 1 v2.0 §4.1.6) against the specification. `recover_prehash` returns the
key `recoverAt` gives for every digest, signature and recovery identifier, and `RecoveryFailed`
exactly where it gives none: `r + n` is not below `p`, no point has that `x`, or `Q` is the
identity. For the identifiers the EVM carries, `recoverAt` is the specification's
`recoverPublicKey`. A signature's recovered key is the signer's (`recoverAt_confirmed`).
`recover_prehash_secret` returns the same, by the constant-time multiplications.
-/
import EccK256.Proofs.Encode
import EccK256.Proofs.Sign

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

/-! ## The specification for both values of `j` -/

/-- A point other than the identity, which is no public key (SEC 1 v2.0 §3.2.1). -/
def finite : Point Secp256k1.curve.F → Option (Point Secp256k1.curve.F)
  | .infinity => none
  | .affine x y => some (.affine x y)

/-- SEC 1 v2.0 §4.1.6 for one candidate `R`: the point with `x = r + j n` and the given parity of
`y`, then `Q = r⁻¹ (s R − e G)`. `none` where `x ≥ p`, where no point has that `x`, and where `Q`
is the identity. -/
def recoverAt (H : Bytes) (σ : Ecdsa.Signature) (yParity j : Nat) :
    Option (Point Secp256k1.curve.F) :=
  if σ.r + j * Secp256k1.n ≥ Secp256k1.p then none
  else
    match Secp256k1.curve.decompress? (Fp.ofNat (σ.r + j * Secp256k1.n)) yParity with
    | none => none
    | some R => recoverFrom H σ R
where
  /-- Action 1.6.1 for one `R`. -/
  recoverFrom (H : Bytes) (σ : Ecdsa.Signature) (R : Point Secp256k1.curve.F) :
      Option (Point Secp256k1.curve.F) :=
    finite (Secp256k1.curve.add
      (Secp256k1.curve.smul (Ecdsa.invMod Secp256k1.n σ.r * σ.s % Secp256k1.n) R)
      (Secp256k1.curve.neg (Secp256k1.curve.smul
        (Ecdsa.invMod Secp256k1.n σ.r * Ecdsa.bitsToInt Secp256k1.n H % Secp256k1.n)
        Secp256k1.curve.g)))

theorem recoverAt_eq (H : Bytes) (σ : Ecdsa.Signature) (yParity j X : Nat)
    (h : σ.r + j * Secp256k1.n = X) :
    recoverAt H σ yParity j = if X ≥ Secp256k1.p then none else
      match Secp256k1.curve.decompress? (Fp.ofNat X) yParity with
      | none => none
      | some R => recoverAt.recoverFrom H σ R := by
  subst h; rfl

theorem n_lt_p : Secp256k1.n < Secp256k1.p := by decide +kernel

/-- **For the EVM's identifiers, `recoverAt` is the specification's `recoverPublicKey`.** -/
theorem recoverPublicKey_eq (H : Bytes) {sig : ecdsa.Signature} {σ : Ecdsa.Signature}
    (h : SigOf sig σ) {yParity : Nat} (hy : yParity ≤ 1) :
    Evm.recoverPublicKey H σ yParity = recoverAt H σ yParity 0 := by
  obtain ⟨r, s, _, _, hr0, hs0, rfl⟩ := h
  have h1 := val_ne_zero.mp hr0
  have h2 := val_ne_zero.mp hs0
  have h3 := r.isLt
  have h4 := s.isLt
  have h5 := n_lt_p
  unfold Evm.recoverPublicKey recoverAt
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  cases hR : Secp256k1.curve.decompress? (Fp.ofNat r.val) yParity with
  | none => rfl
  | some R =>
    have hn : Secp256k1.curve.smul Secp256k1.n R = .infinity := n_smul (decompress_onCurve hR)
    simp only
    rw [ite_eq_right (by simpa using hn)]
    unfold recoverAt.recoverFrom
    cases Secp256k1.curve.add
        (Secp256k1.curve.smul (Ecdsa.invMod Secp256k1.n r.val * s.val % Secp256k1.n) R)
        (Secp256k1.curve.neg (Secp256k1.curve.smul
          (Ecdsa.invMod Secp256k1.n r.val * Ecdsa.bitsToInt Secp256k1.n H % Secp256k1.n)
          Secp256k1.curve.g)) <;> rfl

/-! ## `r + n` -/

theorem add_order_loop0_spec (a b : Array Std.U64 4#usize) :
    ecdsa.add_order_loop0 a b (Array.repeat 4#usize 0#u64) 0#u64 0#usize ⦃ r => r.2.val ≤ 1 ∧
      _root_.ecc_field.val r.1 + r.2.val * 2^256 =
        _root_.ecc_field.val a + _root_.ecc_field.val b ⦄ := by
  unfold ecdsa.add_order_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.U64 × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧ x.2.1.val ≤ 1 ∧
      _root_.ecc_field.limbSum x.1.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val)
        = _root_.ecc_field.limbSum a.val x.2.2.val + _root_.ecc_field.limbSum b.val x.2.2.val)
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold ecdsa.add_order_loop0.body
    rw [limbs_eq]
    split
    · have hlt : i.val < 4 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨d, b1, hb1⟩
      step as ⟨d1, b2, hb2⟩
      step as ⟨out', hout⟩
      step with ecc_k256.Arith.from_bool_spec as ⟨bo, hbo⟩
      step as ⟨i', hi'⟩
      have hw : d1.val + 2^64 * bo.val = x.val + y.val + carry.val ∧ bo.val ≤ 1 := by
        rw [hbo]
        have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
        have hyb : y.val < 2^64 := by scalar_tac
        have hxb : x.val < 2^64 := by scalar_tac
        rw [hs] at hb1 hb2
        split_ifs at hb1 hb2 <;> obtain ⟨h1, rfl⟩ := hb1 <;> obtain ⟨h2, rfl⟩ := hb2 <;>
          norm_num <;> omega
      have hlen : i.val < out.val.length := by simp; omega
      refine ⟨by omega, hw.2, ?_, by omega⟩
      subst hout hx hy
      simp only [Array.set_val_eq, hi', _root_.ecc_field.limbSum_set _ _ _ hlen,
        _root_.ecc_field.limbSum_succ]
      have h2 := congrArg (· * 2^(64*i.val)) hw.1
      rw [_root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD] at h2
      simp only [add_mul] at h2
      rw [_root_.ecc_field.pow_succ_limb]
      linarith
    · have : i.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact ⟨hc, hinv⟩
  · exact ⟨by simp, by simp, by simp [_root_.ecc_field.limbSum_zero]⟩

theorem add_order_loop1_spec (value : Array Std.U64 4#usize) :
    ecdsa.add_order_loop1 value (Array.repeat 32#usize 0#u8) 0#usize ⦃ s =>
      octs s = integerToOctets (_root_.ecc_field.val value) 32 ⦄ := by
  have h : ecdsa.add_order_loop1 value (Array.repeat 32#usize 0#u8) 0#usize ⦃ s =>
      ∀ t < 32, (s.val.getD t 0#u8).val =
        _root_.ecc_field.val value / 2^(8 * (32 - 1 - t)) % 256 ⦄ := by
    unfold ecdsa.add_order_loop1
    apply loop.spec_decr_nat (fun (y : Array Std.U8 32#usize × Std.Usize) => 32 - y.2.val)
      (fun y => y.2.val ≤ 32 ∧ ∀ t < y.2.val, (y.1.val.getD t 0#u8).val =
        _root_.ecc_field.val value / 2^(8 * (32 - 1 - t)) % 256)
    · rintro ⟨out, i⟩ ⟨hi, hinv⟩
      simp only at hi hinv ⊢
      unfold ecdsa.add_order_loop1.body
      rw [limbs_eq, field_bytes_eq]
      split
      · have hlt : i.val < 32 := by scalar_tac
        have hk : 4 - 1 - i.val / 8 < 4 := by omega
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have hk6 : i6.val = 4 - 1 - i.val / 8 := by rw [hi6, hi4, hi5]
        step as ⟨i7, hi7⟩
        have h7 : i7.val = _root_.ecc_field.val value / 2^(64 * (4 - 1 - i.val / 8)) % 2^64 := by
          rw [hi7, _root_.ecc_field.getElem_eq_getD _ _ (by simp; omega), hk6]
          exact (_root_.ecc_field.limbSum_limb _ _ _ hk).symm
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨shift, hshift⟩
        step as ⟨i8, hi8⟩
        step as ⟨a, ha⟩
        have hlen0 : 0 < a.length := by simp
        step as ⟨i9, hi9⟩
        have hbyte : i9.val = _root_.ecc_field.val value / 2^(8 * (32 - 1 - i.val)) % 256 := by
          have h0 := _root_.ecc_field.le_byte0 i8 (by rw [← ha]; simp)
          rw [hi9]
          simp only [ha] at h0 ⊢
          rw [h0, hi8, Nat.shiftRight_eq_div_pow, hshift, hi3, hi2, h7,
            show (256 : Nat) = 2^8 by norm_num,
            _root_.ecc_field.limb_bits _ _ _ _ (by omega)]
          congr 3
          omega
        step as ⟨s, hs⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        intro t ht
        subst hs
        simp only [Array.set_val_eq]
        by_cases hti : t = i.val
        · subst hti
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; omega)]
          exact hbyte
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hinv t (by omega)
      · rw [WP.spec_ok]
        intro t ht
        exact hinv t (by scalar_tac)
    · exact ⟨by simp, by simp⟩
  apply spec_mono h
  intro s hs
  apply List.ext_getElem
  · simp [octs, integerToOctets]
  · intro t h1 h2
    have ht : t < 32 := by simpa [octs] using h1
    simp only [octs, integerToOctets, List.getElem_map, List.getElem_range]
    have := hs t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht),
      Option.getD_some] at this
    rw [this, show (256 : Nat) ^ (32 - 1 - t) = 2^(8 * (32 - 1 - t)) by
      rw [pow_mul]; norm_num]

/-- `add_order` is `x + n` as 32 octets, and nothing where it has more. -/
theorem add_order_spec (x : Array Std.U8 32#usize) :
    ecdsa.add_order x ⦃ o => match o with
      | some out => octetsToInteger (octs out) = octetsToInteger (octs x) + Secp256k1.n
      | none => Secp256k1.p ≤ octetsToInteger (octs x) + Secp256k1.n ⦄ := by
  unfold ecdsa.add_order field.order
  step with limbs_of_spec x as ⟨v, hv⟩
  step with add_order_loop0_spec v field.N as ⟨sum, carry, hc, hsum⟩
  rw [val_N, hv] at hsum
  have hlt : _root_.ecc_field.val sum < 2^256 := _root_.ecc_field.val_lt sum
  rw [_root_.ecc_field.bne_zero]
  by_cases h : carry.val = 0
  · rw [ite_eq_right (by simpa using h)]
    rw [h, Nat.zero_mul, Nat.add_zero] at hsum
    step with add_order_loop1_spec sum as ⟨out, hout⟩
    rw [hout, _root_.ecc_field.octetsToInteger_integerToOctets 32 _
      (by rw [show (256 : Nat)^32 = 2^256 by norm_num]; exact hlt), hsum]
  · rw [ite_eq_left (by simpa using h), WP.spec_ok]
    have hp : Secp256k1.p < 2^256 := by decide +kernel
    have h1 : carry.val = 1 := by omega
    rw [h1, Nat.one_mul] at hsum
    show Secp256k1.p ≤ _
    omega

/-! ## Recovery -/

/-- The code's result for an optional key of the specification. -/
def RecRes (r : core.result.Result keys.PublicKey Error) : Option (Point Secp256k1.curve.F) → Prop
  | none => r = .Err Error.RecoveryFailed
  | some P => ∃ pk, r = .Ok pk ∧ AffRepr pk.point P

/-- `recovery_terms`' result for the specification's optional `R`: the scalars of
`Q = u₁ G + u₂ R` with `R`, where action 1.6.1's `Q` is that sum. -/
def TermsOf (H : Bytes) (σ : Ecdsa.Signature)
    (t : core.result.Result (FeS × FeS × sec1.AffinePoint) Error) :
    Option (Point Secp256k1.curve.F) → Prop
  | none => t = .Err Error.RecoveryFailed
  | some R => ∃ u1 u2 ap a b, t = .Ok (u1, u2, ap) ∧ ReprS u1 a ∧ ReprS u2 b ∧ AffRepr ap R ∧
      OnC R ∧ recoverAt.recoverFrom H σ R = finite (Secp256k1.curve.add
        (Secp256k1.curve.smul a.val Secp256k1.curve.g) (Secp256k1.curve.smul b.val R))

/-- Action 1.6.1 as `u₁ G + u₂ R` with `u₁ = −e r⁻¹` and `u₂ = s r⁻¹`. -/
theorem recoverFrom_terms (H : Bytes) (r s : Secp256k1.Fn) {R : Point Secp256k1.curve.F}
    (hR : OnC R) :
    recoverAt.recoverFrom H ⟨r.val, s.val⟩ R = finite (Secp256k1.curve.add
      (Secp256k1.curve.smul (-(Fp.inv r * Fp.ofNat (Ecdsa.bitsToInt Secp256k1.curve.n H)) :
        Secp256k1.Fn).val Secp256k1.curve.g)
      (Secp256k1.curve.smul (Fp.inv r * s : Secp256k1.Fn).val R)) := by
  set e := Ecdsa.bitsToInt Secp256k1.curve.n H with he
  have hv : (Fp.inv r * s : Secp256k1.Fn).val =
      Ecdsa.invMod Secp256k1.n r.val * s.val % Secp256k1.n := by
    rw [invMod_val]; rfl
  have hu : (Fp.inv r * Fp.ofNat e : Secp256k1.Fn).val =
      Ecdsa.invMod Secp256k1.n r.val * e % Secp256k1.n := by
    rw [invMod_val]
    show (Fp.inv r).val * (e % Secp256k1.n) % Secp256k1.n = _
    rw [Nat.mul_mod_mod]
  unfold recoverAt.recoverFrom
  dsimp only
  congr 1
  rw [hv, show Ecdsa.bitsToInt Secp256k1.n H = e from he.symm, ← hu]
  have h1 := onC_smul onC_g (Fp.inv r * Fp.ofNat e : Secp256k1.Fn).val
  have h2 := onC_smul onC_g (-(Fp.inv r * Fp.ofNat e) : Secp256k1.Fn).val
  have h3 := onC_smul hR (Ecdsa.invMod Secp256k1.n r.val * s.val % Secp256k1.n)
  apply ι_inj (onCurve_add h3 (onCurve_neg h1)) (onCurve_add h2 h3)
  rw [ι_add h2 h3, ι_add h3 (onCurve_neg h1), ι_neg h1, ι_smul onC_g, ι_smul onC_g, add_comm,
    add_left_inj, eq_comm, eq_neg_iff_add_eq_zero, ← add_smul]
  rw [nsmul_congr onC_g (b := 0), zero_nsmul]
  generalize (Fp.inv r * Fp.ofNat e : Secp256k1.Fn) = a
  push_cast
  rw [_root_.ecc_field.fp_neg_val, ZMod.natCast_mod, Nat.cast_sub a.isLt.le, ZMod.natCast_self]
  ring

/-- **`recovery_terms` is SEC 1 v2.0 §4.1.6 up to action 1.6.1**: `RecoveryFailed` where there is
no `R`, and otherwise scalars and `R` whose `u₁ G + u₂ R` is the key action 1.6.1 computes. -/
theorem recovery_terms_spec (digest : Array Std.U8 32#usize) (sig : ecdsa.Signature)
    (v : ecdsa.RecoveryId) (σ : Ecdsa.Signature) (hsig : SigOf sig σ) :
    ecdsa.recovery_terms digest sig v ⦃ t => ∃ o, TermsOf (octs digest) σ t o ∧
      recoverAt (octs digest) σ v.y_odd.toNat v.x_reduced.toNat =
        o.bind (recoverAt.recoverFrom (octs digest) σ) ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := hsig
  have hrn := r.isLt
  have hnp := n_lt_p
  have hodd : v.y_odd.toNat = if v.y_odd then 1 else 0 := by cases v.y_odd <;> rfl
  unfold ecdsa.recovery_terms
  step as ⟨sl, back, hsl, hback⟩
  step with write_be_bytesS sig.r r hr sl (by rw [hsl]; simp) as ⟨s1, hs1⟩
  have hl := toBytes_length hs1
  have hx : octetsToInteger (octs (back s1)) = r.val := by
    rw [hback, octs, Array.from_slice_val _ _ (by simpa [Slice.length] using hl)]
    show octetsToInteger (_root_.ecc_field.toBytes s1) = _
    rw [hs1]
    exact _root_.ecc_field.octetsToInteger_integerToOctets 32 _
      (lt_trans hrn (by decide +kernel))
  -- the decompression of any 32 octets
  have hdec (x : Array Std.U8 32#usize) (X : Nat) (hX : octetsToInteger (octs x) = X) :
      sec1.decompress x v.y_odd ⦃ res => AffRes res (if X ≥ Secp256k1.p then none else
        Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat) ⦄ := by
    apply spec_mono (decompress_spec x v.y_odd _ hodd)
    intro res hres
    change AffRes res (match (Fp.ofOctets? (octs x) : Option Secp256k1.curve.F) with
      | none => none
      | some xe => Secp256k1.curve.decompress? xe v.y_odd.toNat) at hres
    by_cases h : X ≥ Secp256k1.p
    · rw [ite_eq_left h]
      have : (Fp.ofOctets? (octs x) : Option Secp256k1.curve.F) = none := by
        unfold Fp.ofOctets?
        exact dite_eq_right (by rw [hX]; exact not_lt.mpr h)
      rwa [this] at hres
    · rw [ite_eq_right h]
      have : (Fp.ofOctets? (octs x) : Option Secp256k1.curve.F) = some (Fp.ofNat X) := by
        unfold Fp.ofOctets?
        refine (dite_eq_left (by rw [hX]; exact not_le.mp h)).trans (congrArg some ?_)
        apply _root_.ecc_field.fp_ext
        show octetsToInteger (octs x) = X % Secp256k1.p
        rw [hX, Nat.mod_eq_of_lt (not_le.mp h)]
      rwa [this] at hres
  -- from the decompression on
  have hrest (res : core.result.Result sec1.AffinePoint Error) (X : Nat)
      (hres : AffRes res (if X ≥ Secp256k1.p then none else
        Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat)) :
      (do
        let r1 ← core.result.Result.map_err
          ecdsa.recovery_terms.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError res ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r_inv ←
            ecc_field.element.Fe.invert
              field.ScalarField.Insts.Ecc_fieldElementFieldParams4 sig.r
          let f ← ecdsa.digest_scalar digest
          let f1 ←
            ecc_field.element.Fe.mul
              field.ScalarField.Insts.Ecc_fieldElementFieldParams4 r_inv f
          let u1 ←
            ecc_field.element.Fe.neg
              field.ScalarField.Insts.Ecc_fieldElementFieldParams4 f1
          let u2 ←
            ecc_field.element.Fe.mul
              field.ScalarField.Insts.Ecc_fieldElementFieldParams4 r_inv
              sig.s
          ok (core.result.Result.Ok (u1, u2, val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (FeS × FeS × sec1.AffinePoint) (core.convert.FromSame Error) residual) ⦃ t =>
        TermsOf (octs digest) ⟨r.val, s.val⟩ t (if X ≥ Secp256k1.p then none else
          Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat) ⦄ := by
    by_cases hX : X ≥ Secp256k1.p
    · rw [ite_eq_left hX] at hres ⊢
      obtain ⟨e, rfl⟩ := hres
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        ecdsa.recovery_terms.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact (WP.spec_ok _).mpr rfl
    · rw [ite_eq_right hX] at hres ⊢
      cases hR : Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat with
      | none =>
        rw [hR] at hres
        obtain ⟨e, rfl⟩ := hres
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ecdsa.recovery_terms.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact (WP.spec_ok _).mpr rfl
      | some R =>
        rw [hR] at hres
        obtain ⟨ap, rfl, hap⟩ := hres
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with invertS sig.r r hr as ⟨r_inv, hri⟩
        step with digest_scalar_spec digest as ⟨f, hf⟩
        step with mulS r_inv f _ _ hri hf as ⟨f1, hf1⟩
        step with negS f1 _ hf1 as ⟨u1, hu1⟩
        step with mulS r_inv sig.s _ _ hri hs as ⟨u2, hu2⟩
        exact ⟨u1, u2, ap, _, _, rfl, hu1, hu2, hap, decompress_onCurve hR,
          recoverFrom_terms (octs digest) r s (decompress_onCurve hR)⟩
  have hbind (X : Nat) : (if X ≥ Secp256k1.p then none else
      match Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat with
      | none => none
      | some R => recoverAt.recoverFrom (octs digest) ⟨r.val, s.val⟩ R) =
      (if X ≥ Secp256k1.p then none else
        Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat).bind
        (recoverAt.recoverFrom (octs digest) ⟨r.val, s.val⟩) := by
    split
    · rfl
    · cases Secp256k1.curve.decompress? (Fp.ofNat X) v.y_odd.toNat <;> rfl
  by_cases hj : v.x_reduced = true
  · rw [ite_eq_left hj, hj]
    obtain ⟨X, hX⟩ : ∃ X, r.val + Secp256k1.n = X := ⟨_, rfl⟩
    rw [recoverAt_eq _ ⟨r.val, s.val⟩ _ _ X
      (by simp only [Bool.toNat_true, Nat.one_mul]; exact hX), hbind]
    step with add_order_spec (back s1) as ⟨o, ho⟩
    rw [hx, hX] at ho
    cases o with
    | none =>
      simp only at ho
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact (WP.spec_ok _).mpr ⟨none, rfl, by rw [ite_eq_left ho]⟩
    | some x =>
      simp only at ho
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply spec_bind (hdec x X ho)
      intro res hres
      exact spec_mono (hrest res X hres) fun t ht => ⟨_, ht, rfl⟩
  · have hj' : v.x_reduced = false := by simpa using hj
    rw [ite_eq_right hj, hj']
    rw [recoverAt_eq _ ⟨r.val, s.val⟩ _ _ r.val
      (by simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]), hbind]
    apply spec_bind (hdec (back s1) _ hx)
    intro res hres
    exact spec_mono (hrest _ _ hres) fun t ht => ⟨_, ht, rfl⟩

/-- `recovered_key`: the key of a point other than the identity. -/
theorem recovered_key_spec {q : point.ProjectivePoint} {Q : Point Secp256k1.curve.F}
    (hq : PointRepr q Q) : ecdsa.recovered_key q ⦃ r => RecRes r (finite Q) ⦄ := by
  unfold ecdsa.recovered_key keys.PublicKey.from_affine
  apply spec_bind (to_point_spec hq)
  intro p hp
  cases p with
  | Identity =>
    cases Q with
    | infinity => exact (WP.spec_ok _).mpr rfl
    | affine x y => exact absurd hp (by simp [PointOf])
  | Affine ap =>
    cases Q with
    | infinity => exact absurd hp (by simp [PointOf, AffRepr])
    | affine x y =>
      simp only [bind_ok]
      exact (WP.spec_ok _).mpr ⟨_, rfl, hp⟩

/-- **`recover_prehash` is SEC 1 v2.0 §4.1.6** for every digest, signature and recovery
identifier: it returns the key of `recoverAt`, and `RecoveryFailed` exactly where there is none. -/
theorem recover_prehash_spec (digest : Array Std.U8 32#usize) (sig : ecdsa.Signature)
    (v : ecdsa.RecoveryId) (σ : Ecdsa.Signature) (hsig : SigOf sig σ) :
    ecdsa.recover_prehash digest sig v ⦃ r =>
      RecRes r (recoverAt (octs digest) σ v.y_odd.toNat v.x_reduced.toNat) ⦄ := by
  unfold ecdsa.recover_prehash
  apply spec_bind (recovery_terms_spec digest sig v σ hsig)
  rintro t ⟨o, ht, ho⟩
  rw [ho]
  cases o with
  | none =>
    obtain rfl := ht
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).mpr rfl
  | some R =>
    obtain ⟨u1, u2, ap, a, b, rfl, h1, h2, hap, hR, hrec⟩ := ht
    obtain ⟨x, y, rfl⟩ : ∃ x y, R = .affine x y := by
      cases R with
      | infinity => exact absurd hap id
      | affine x y => exact ⟨x, y, rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_some, hrec]
    unfold sec1.AffinePoint.projective ecdsa.double_mul
    step with from_affine_spec hap.1 hap.2 as ⟨pp, hpp⟩
    step with double_mul_vartime_spec u1 u2 _ _ h1 h2 hpp hR as ⟨q, hq⟩
    exact recovered_key_spec hq

/-- **`recover_prehash_secret` is SEC 1 v2.0 §4.1.6**, as `recover_prehash` is: the key of
`recoverAt`, and `RecoveryFailed` exactly where there is none. -/
theorem recover_prehash_secret_spec (digest : Array Std.U8 32#usize) (sig : ecdsa.Signature)
    (v : ecdsa.RecoveryId) (σ : Ecdsa.Signature) (hsig : SigOf sig σ) :
    ecdsa.recover_prehash_secret digest sig v ⦃ r =>
      RecRes r (recoverAt (octs digest) σ v.y_odd.toNat v.x_reduced.toNat) ⦄ := by
  unfold ecdsa.recover_prehash_secret
  step with guard_set_spec
  apply spec_bind (recovery_terms_spec digest sig v σ hsig)
  rintro t ⟨o, ht, ho⟩
  rw [ho]
  cases o with
  | none =>
    obtain rfl := ht
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).mpr rfl
  | some R =>
    obtain ⟨u1, u2, ap, a, b, rfl, h1, h2, hap, hR, hrec⟩ := ht
    obtain ⟨x, y, rfl⟩ : ∃ x y, R = .affine x y := by
      cases R with
      | infinity => exact absurd hap id
      | affine x y => exact ⟨x, y, rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_some, hrec]
    unfold sec1.AffinePoint.projective
    step with mul_base_spec u1 a h1 as ⟨p1, hp1⟩
    step with from_affine_spec hap.1 hap.2 as ⟨pp, hpp⟩
    step with mul_variable_spec hpp hR u2 b h2 as ⟨p2, hp2⟩
    step with add_spec hp1 hp2 (onC_smul onC_g _) (onC_smul hR _) as ⟨q, hq⟩
    step with wipeS
    step with wipeS
    exact recovered_key_spec hq

end ecc_k256
