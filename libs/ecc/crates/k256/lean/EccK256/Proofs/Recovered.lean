/-
Signing and recovery agree: the key recovered from a released signature and its identifier is the
signer's (`recover_signed`), and every key `recover_prehash` returns verifies the signature it
came from (`recovered_verifies`). The recovery identifier's byte form is here too.
-/
import EccK256.Proofs.Recover

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace EccK256.Curve

theorem four_e : 4 * ((Secp256k1.p + 1) / 4) = Secp256k1.p + 1 := by decide +kernel

/-- **A point of the curve decompresses from its `x` and the parity of its `y`.** -/
theorem decompress_point {x y : Secp256k1.curve.F} (h : OnC (.affine x y)) :
    Secp256k1.curve.decompress? x (y.val % 2) = some (.affine x y) := by
  have hy : toZ y ^ 2 = toZ x ^ 3 + (Secp256k1.b : Z) := by
    have := (onCurve_iff _).mp h
    simpa only [mapP, OnK] using this
  rw [ecc_k256.decompress_eq_gen, ecc_k256.sqrt_eq]
  have hα : toZ (x * x * x + Secp256k1.curve.aF * x + Secp256k1.curve.bF) = toZ y ^ 2 := by
    erw [toZ_add, toZ_add, toZ_mul, toZ_mul, toZ_mul]
    rw [show toZ Secp256k1.curve.aF = 0 from toZ_zero, zero_mul, add_zero, hy]
    rw [show toZ Secp256k1.curve.bF = (Secp256k1.b : Z) from toZ_bF]
    ring
  generalize (x * x * x + Secp256k1.curve.aF * x + Secp256k1.curve.bF) = α at hα ⊢
  have hβ : toZ (Fp.pow α ((Secp256k1.p + 1) / 4)) ^ 2 = toZ y ^ 2 := by
    rw [ecc_k256.toZ_pow, hα, ← pow_mul, ← pow_mul, show 2 * ((Secp256k1.p + 1) / 4 * 2) =
      4 * ((Secp256k1.p + 1) / 4) by ring, four_e, pow_succ, ZMod.pow_card, sq]
  generalize (Fp.pow α ((Secp256k1.p + 1) / 4) : Secp256k1.curve.F) = β at hβ ⊢
  rw [ite_eq_left (by apply toZ_injective; erw [toZ_mul]; rw [← sq, hβ, hα]), Option.map_some]
  congr 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ with h1 | h1
  · obtain rfl := toZ_injective h1
    exact ite_eq_left rfl
  · have h2 : β = -y := toZ_injective (by rw [h1]; exact (toZ_neg y).symm)
    subst h2
    have := neg_parity h
    have := Nat.mod_lt y.val (show 0 < 2 by decide)
    rw [ite_eq_right (by omega)]
    apply toZ_injective
    erw [toZ_neg, toZ_neg]
    exact neg_neg _

end EccK256.Curve

namespace ecc_k256

/-- The identifier's parity and `j`, and `x = r + j n`. -/
theorem pointId_parts (x y : Secp256k1.curve.F) :
    pointId x y % 2 = y.val % 2 ∧
      x.val % Secp256k1.n + pointId x y / 2 * Secp256k1.n = x.val := by
  have hx : x.val < Secp256k1.p := x.isLt
  have h2 : Secp256k1.p < 2 * Secp256k1.n := by decide +kernel
  have h0 : 0 < Secp256k1.n := by decide
  unfold pointId
  have := Nat.mod_lt y.val (show 0 < 2 by decide)
  by_cases h : x.val ≥ Secp256k1.n
  · rw [ite_eq_left h]
    refine ⟨by omega, ?_⟩
    rw [show (y.val % 2 + 2) / 2 = 1 by omega, Nat.one_mul, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h]
    refine ⟨by omega, ?_⟩
    rw [show (y.val % 2 + 0) / 2 = 0 by omega, Nat.zero_mul, Nat.mod_eq_of_lt (by omega)]
    rfl

/-- `r⁻¹ (s R − e G)` for the `R` verification computes is the key. -/
theorem recoverFrom_rPoint {Q : Point Secp256k1.curve.F} (hQ : OnC Q) (hQ0 : Q ≠ .infinity)
    {H : Bytes} {r s : Nat} (hr0 : r ≠ 0) (hrn : r < Secp256k1.n) (hs0 : s ≠ 0)
    (hsn : s < Secp256k1.n) :
    recoverAt.recoverFrom H ⟨r, s⟩ (rPoint Q H ⟨r, s⟩) = some Q := by
  have hR := onC_rPoint hQ H ⟨r, s⟩
  have h1 := onC_smul hR (Ecdsa.invMod Secp256k1.n r * s % Secp256k1.n)
  have h2 := onC_smul onC_g
    (Ecdsa.invMod Secp256k1.n r * Ecdsa.bitsToInt Secp256k1.n H % Secp256k1.n)
  have key : Secp256k1.curve.add
      (Secp256k1.curve.smul (Ecdsa.invMod Secp256k1.n r * s % Secp256k1.n)
        (rPoint Q H ⟨r, s⟩))
      (Secp256k1.curve.neg (Secp256k1.curve.smul
        (Ecdsa.invMod Secp256k1.n r * Ecdsa.bitsToInt Secp256k1.n H % Secp256k1.n)
        Secp256k1.curve.g)) = Q := by
    apply ι_inj (onCurve_add h1 (onCurve_neg h2)) hQ
    rw [ι_add h1 (onCurve_neg h2), ι_neg h2, ι_smul hR, ι_smul onC_g, ι_rPoint hQ, nsmul_add,
      smul_smul, smul_smul]
    simp only
    have hri := invMod_mul hr0 hrn
    have hsi := invMod_mul hs0 hsn
    generalize Ecdsa.invMod Secp256k1.n r = a at *
    generalize Ecdsa.invMod Secp256k1.n s = w at *
    generalize Ecdsa.bitsToInt Secp256k1.n H = e at *
    rw [nsmul_congr onC_g (b := a * e % Secp256k1.n) (by
        push_cast
        rw [ZMod.natCast_mod, ZMod.natCast_mod]
        push_cast
        linear_combination (a : ZMod Secp256k1.n) * e * hsi),
      nsmul_congr hQ (b := 1) (by
        push_cast
        rw [ZMod.natCast_mod]
        push_cast
        linear_combination (a : ZMod Secp256k1.n) * r * hsi + hri), one_smul]
    abel
  unfold recoverAt.recoverFrom
  simp only
  rw [key]
  cases Q with
  | infinity => exact absurd rfl hQ0
  | affine x y => rfl

/-- **Recovery gives back the key** from a signature that verification confirms with its
identifier. -/
theorem recoverAt_confirmed {Q : Point Secp256k1.curve.F} (hQ : OnC Q) (hQ0 : Q ≠ .infinity)
    {H : Bytes} {q : Ecdsa.Signature × Nat} {sig : ecdsa.Signature} (hsig : SigOf sig q.1)
    (h : Confirmed Q H q) : recoverAt H q.1 (q.2 % 2) (q.2 / 2) = some Q := by
  obtain ⟨σ, v⟩ := q
  obtain ⟨r, s, _, _, hr0, hs0, rfl⟩ := hsig
  obtain ⟨x, y, hR, hr, hv⟩ := h
  simp only at hR hr hv ⊢
  subst hv
  obtain ⟨h1, h2⟩ := pointId_parts x y
  rw [recoverAt_eq H ⟨r.val, s.val⟩ _ _ x.val (by simp only; rw [hr]; exact h2), h1,
    ite_eq_right (by have : x.val < Secp256k1.p := x.isLt; omega)]
  have hx : (Fp.ofNat x.val : Secp256k1.curve.F) = x :=
    _root_.ecc_field.fp_ext (Nat.mod_eq_of_lt x.isLt)
  rw [hx, decompress_point (hR ▸ onC_rPoint hQ H ⟨r.val, s.val⟩), ← hR]
  exact recoverFrom_rPoint hQ hQ0 (val_ne_zero.mp hr0) r.isLt (val_ne_zero.mp hs0) s.isLt

theorem recNat_parts (v : ecdsa.RecoveryId) :
    v.y_odd.toNat = recNat v % 2 ∧ v.x_reduced.toNat = recNat v / 2 := by
  obtain ⟨a, b⟩ := v
  cases a <;> cases b <;> decide

/-- **The key recovered from a released signature is the signer's**: `recover_prehash` on what
`sign_prehash` returns gives the key standing for `d G`. -/
theorem recover_signed (key : keys.SecretKey) (d : Secp256k1.Fn)
    (digest : Array Std.U8 32#usize) (hkey : KeyOf key d) :
    (do
      let r ← ecdsa.sign_prehash key digest
      match r with
      | .Ok (sig, v) => do
        let pk ← ecdsa.recover_prehash digest sig v
        ok (some pk)
      | .Err _ => ok none) ⦃ o => ∀ r, o = some r → ∃ pk, r = .Ok pk ∧
        AffRepr pk.point (Secp256k1.curve.smul d.val Secp256k1.curve.g) ⦄ := by
  apply spec_bind (sign_prehash_spec key d digest hkey)
  intro r hr
  rw [specSign_lowS d.val (val_ne_zero.mp hkey.ne_zero) d.isLt] at hr
  cases hσ : specSign d.val (octs digest) with
  | none =>
    rw [hσ] at hr
    obtain rfl : r = _ := hr
    exact (WP.spec_ok _).mpr (by simp)
  | some q =>
    rw [hσ] at hr
    obtain ⟨⟨sig, v⟩, rfl, h1, h2⟩ := hr
    simp only at h1 h2 ⊢
    apply spec_bind (recover_prehash_spec digest sig v _ h1)
    intro res hres
    obtain ⟨h3, h4⟩ := recNat_parts v
    rw [h3, h4, h2] at hres
    have hne := smul_ne_infinity onC_g EccK256.Order.g_ne_infinity
      (Nat.pos_of_ne_zero (val_ne_zero.mp hkey.ne_zero)) d.isLt
    rw [recoverAt_confirmed (onC_smul onC_g _) hne h1 (confirmed_specSign hσ).2] at hres
    obtain ⟨pk, rfl, hpk⟩ := hres
    refine (WP.spec_ok _).mpr ?_
    rintro r hr
    cases hr
    exact ⟨pk, rfl, hpk⟩

/-- **Every recovered key verifies the signature it came from.** -/
theorem recovered_verifies {H : Bytes} {σ : Ecdsa.Signature} {sig : ecdsa.Signature}
    (hsig : SigOf sig σ) {yParity j : Nat} (hj : j ≤ 1) {Q : Point Secp256k1.curve.F}
    (h : recoverAt H σ yParity j = some Q) :
    OnC Q ∧ Ecdsa.verifyDigest Secp256k1.curve Q H σ = true := by
  obtain ⟨r, s, _, _, hr0, hs0, rfl⟩ := hsig
  have hr0' := val_ne_zero.mp hr0
  have hs0' := val_ne_zero.mp hs0
  have hrn := r.isLt
  have hsn := s.isLt
  obtain ⟨X, hX⟩ : ∃ X, r.val + j * Secp256k1.n = X := ⟨_, rfl⟩
  rw [recoverAt_eq H ⟨r.val, s.val⟩ _ _ X hX] at h
  split at h
  · cases h
  rename_i hx
  cases hR : Secp256k1.curve.decompress? (Fp.ofNat X) yParity with
  | none => simp only [hR] at h; cases h
  | some R =>
  simp only [hR] at h
  have hRon := decompress_onCurve hR
  unfold recoverAt.recoverFrom at h
  simp only at h
  have h1 := onC_smul hRon (Ecdsa.invMod Secp256k1.n r.val * s.val % Secp256k1.n)
  have h2 := onC_smul onC_g
    (Ecdsa.invMod Secp256k1.n r.val * Ecdsa.bitsToInt Secp256k1.n H % Secp256k1.n)
  have hon := onCurve_add h1 (onCurve_neg h2)
  have hQe : Secp256k1.curve.add
      (Secp256k1.curve.smul (Ecdsa.invMod Secp256k1.n r.val * s.val % Secp256k1.n) R)
      (Secp256k1.curve.neg (Secp256k1.curve.smul
        (Ecdsa.invMod Secp256k1.n r.val * Ecdsa.bitsToInt Secp256k1.n H % Secp256k1.n)
        Secp256k1.curve.g)) = Q := by
    revert h
    generalize Secp256k1.curve.add _ _ = T
    cases T with
    | infinity => intro h; cases h
    | affine x y => intro h; exact Option.some.inj h
  rw [hQe] at hon
  refine ⟨hon, ?_⟩
  have hRp : rPoint Q H ⟨r.val, s.val⟩ = R := by
    apply ι_inj (onC_rPoint hon _ _) hRon
    rw [ι_rPoint hon, ← hQe, ι_add h1 (onCurve_neg h2), ι_neg h2, ι_smul hRon, ι_smul onC_g]
    simp only
    have hri := invMod_mul hr0' hrn
    have hsi := invMod_mul hs0' hsn
    generalize Ecdsa.invMod Secp256k1.n r.val = a at *
    generalize Ecdsa.invMod Secp256k1.n s.val = w at *
    generalize Ecdsa.bitsToInt Secp256k1.n H = e at *
    rw [nsmul_add, neg_nsmul, smul_smul, smul_smul,
      nsmul_congr hRon (b := 1) (by
        push_cast
        rw [ZMod.natCast_mod]
        push_cast
        linear_combination (w : ZMod Secp256k1.n) * s.val * hri + hsi),
      nsmul_congr onC_g (a := r.val * w * (a * e % Secp256k1.n)) (b := e * w) (by
        push_cast
        rw [ZMod.natCast_mod]
        push_cast
        linear_combination (w : ZMod Secp256k1.n) * e * hri), one_smul]
    abel
  rw [verifyDigest_eq, ite_eq_right (show ¬ (r.val = 0 ∨ r.val ≥ Secp256k1.n ∨ s.val = 0 ∨
    s.val ≥ Secp256k1.n) by omega), hRp]
  rw [decompress_eq_gen] at hR
  cases hs : (Fp.sqrt? (Fp.ofNat X * Fp.ofNat X *
      Fp.ofNat X + Secp256k1.curve.aF *
        Fp.ofNat X + Secp256k1.curve.bF) :
      Option Secp256k1.curve.F) with
  | none => rw [hs] at hR; cases hR
  | some β =>
    rw [hs] at hR
    cases hR
    refine beq_iff_eq.mpr ?_
    show r.val = X % Secp256k1.p % Secp256k1.n
    rw [Nat.mod_eq_of_lt (not_le.mp hx), ← hX, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrn]

/-! ## The identifier's byte -/

/-- `to_byte` is the identifier's number. -/
theorem to_byte_spec (v : ecdsa.RecoveryId) :
    ecdsa.RecoveryId.to_byte v ⦃ b => b.val = recNat v ⦄ := by
  obtain ⟨a, b⟩ := v
  unfold ecdsa.RecoveryId.to_byte
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  cases a <;> cases b <;> simp [hi, hi1, hi2, recNat, U8.size, U8.numBits]

/-- **`from_byte` accepts exactly the bytes 0 to 3**, and gives the identifier of that number. -/
theorem from_byte_spec (b : Std.U8) :
    ecdsa.RecoveryId.from_byte b ⦃ o => match o with
      | some v => b.val ≤ 3 ∧ recNat v = b.val
      | none => b.val > 3 ⦄ := by
  unfold ecdsa.RecoveryId.from_byte ecdsa.RecoveryId.new
  split
  · rename_i h
    rw [WP.spec_ok]
    show b.val > 3
    scalar_tac
  · rename_i h
    have hb : b.val ≤ 3 := by scalar_tac
    have : b = 0#u8 ∨ b = 1#u8 ∨ b = 2#u8 ∨ b = 3#u8 := by
      have : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
      rcases this with h | h | h | h
      · exact .inl (UScalar.eq_of_val_eq h)
      · exact .inr (.inl (UScalar.eq_of_val_eq h))
      · exact .inr (.inr (.inl (UScalar.eq_of_val_eq h)))
      · exact .inr (.inr (.inr (UScalar.eq_of_val_eq h)))
    simp only [lift, bind_ok]
    rw [WP.spec_ok]
    refine ⟨hb, ?_⟩
    rcases this with rfl | rfl | rfl | rfl <;> decide

end ecc_k256
