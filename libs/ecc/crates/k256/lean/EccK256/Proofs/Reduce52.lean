/-
The reductions of `src/base_field.rs` and its conversions to and from four 64-bit limbs.

`weak` folds the bits of limb 4 above `2^256` once and carries, so its value is the input's less
`x (2^256 − K)`, where `x` is the number of multiples of `2^256` folded. `normalize` then
subtracts `p` when the value is at least `p`, so its value is the canonical one, below `p`.
-/
import EccK256.Proofs.Field52
import EccField.Proofs.Choice

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

namespace ecc_k256
open Arith

/-- `weak` keeps `val − x 2^256 + x K` for `x = t_4 / 2^48`, with `K = 2^256 − p`. -/
theorem weak_spec (t : Array Std.U64 5#usize) (h : Bounded (2^64 - 2^50) (2^62) t) :
    base_field.FieldElement.weak t ⦃ r => Bounded (2^52) (2^48 + 2^12) r.n ∧
      val52 r.n + 2^256 * (limb t 4 / 2^48) = val52 t + 4294968273 * (limb t 4 / 2^48) ⦄ := by
  obtain ⟨t0, t1, t2, t3, t4, ht⟩ := arr5_cases t
  rw [ht] at h ⊢
  obtain ⟨b0, b1, b2, b3, b4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp h
  unfold base_field.FieldElement.weak
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with shr64 (k := 48) (s := 48#i32) (by rfl) (by norm_num) b4 as ⟨x, hx, bx⟩
  step with and48 t4 as ⟨t4', ht4', bt4'⟩
  step with mul64 bx (show base_field.C.val < 2^33 by rw [c_val]; norm_num) (by norm_num)
    as ⟨f, hf, bf⟩
  rw [c_val] at hf
  have bf' : f.val < 2^48 := by omega
  clear bf
  step with add64 b0 bf' (by norm_num) as ⟨u0, hu0, bu0⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) (u64_lt u0) as ⟨c0, hc0, bc0⟩
  have bc0' : c0.val < 2^12 := by omega
  step with add64 b1 bc0' (by norm_num) as ⟨u1, hu1, bu1⟩
  step with and52 u0 as ⟨r0, hr0, br0⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) (u64_lt u1) as ⟨c1, hc1, bc1⟩
  have bc1' : c1.val < 2^12 := by omega
  step with add64 b2 bc1' (by norm_num) as ⟨u2, hu2, bu2⟩
  step with and52 u1 as ⟨r1, hr1, br1⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) (u64_lt u2) as ⟨c2, hc2, bc2⟩
  have bc2' : c2.val < 2^12 := by omega
  step with add64 b3 bc2' (by norm_num) as ⟨u3, hu3, bu3⟩
  step with and52 u2 as ⟨r2, hr2, br2⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) (u64_lt u3) as ⟨c3, hc3, bc3⟩
  have bc3' : c3.val < 2^12 := by omega
  step with add64 bt4' bc3' (by norm_num) as ⟨r4, hr4, br4⟩
  step with and52 u3 as ⟨r3, hr3, br3⟩
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr ⟨br0, br1, br2, br3, br4⟩, ?_⟩
  rw [val52_make5, val52_make5]
  show _ + 2^256 * (t4.val / 2^48) = _ + 4294968273 * (t4.val / 2^48)
  omega

/-- The same as a congruence modulo `p`, within the bound every operation keeps. -/
theorem weak_cong (t : Array Std.U64 5#usize) (h : Bounded (2^64 - 2^50) (2^62) t) :
    base_field.FieldElement.weak t ⦃ r => Tight r.n ∧ Cong (val52 r.n) (val52 t) ⦄ := by
  apply spec_mono (weak_spec t h)
  rintro r ⟨⟨h0, h1, h2, h3, h4⟩, hv⟩
  exact ⟨⟨h0, h1, h2, h3, by omega⟩, cast_fold _ _ _ hv⟩

theorem P_eq : base_field.P = Array.make 5#usize [4503595332402223#u64, 4503599627370495#u64,
    4503599627370495#u64, 4503599627370495#u64, 281474976710655#u64] := by
  unfold base_field.P base_field.M52 base_field.M48; rfl

/-- Three 52-bit limbs and to the mask exactly when each is the mask. -/
theorem ones_iff {a b c : Nat} (ha : a < 2^52) (hb : b < 2^52) (hc : c < 2^52) :
    a &&& b &&& c = 2^52 - 1 ↔ a = 2^52 - 1 ∧ b = 2^52 - 1 ∧ c = 2^52 - 1 := by
  constructor
  · intro h
    have h1 : a &&& b &&& c ≤ a &&& b := Nat.and_le_left
    have h2 : a &&& b ≤ a := Nat.and_le_left
    have h3 : a &&& b ≤ b := Nat.and_le_right
    have h4 : a &&& b &&& c ≤ c := Nat.and_le_right
    omega
  · rintro ⟨rfl, rfl, rfl⟩; decide

theorem p_eq : Secp256k1.p = 2^256 - 4294968273 := by decide +kernel

/-- **`normalize` returns the canonical value**, the representative below `p`. -/
theorem normalize_spec (a : base_field.FieldElement) (h : Tight a.n) :
    base_field.FieldElement.normalize a ⦃ r => Bounded (2^52) (2^48) r.n ∧
      val52 r.n = val52 a.n % Secp256k1.p ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := h
  unfold base_field.FieldElement.normalize
  step with weak_spec a.n ⟨by omega, by omega, by omega, by omega, by omega⟩ as ⟨w, hw, hwv⟩
  have hwlt : val52 w.n < 2^256 + 4294968273 := by unfold val52 at hwv ⊢; omega
  have hwm : val52 w.n % Secp256k1.p = val52 a.n % Secp256k1.p := by
    rw [p_eq]; omega
  rw [← hwm]
  clear hwv hwm b0 b1 b2 b3 b4
  obtain ⟨t0, t1, t2, t3, t4, ht⟩ := arr5_cases w.n
  rw [ht] at hw hwlt ⊢
  rw [val52_make5] at hwlt ⊢
  obtain ⟨b0, b1, b2, b3, b4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hw
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok,
    P_eq]
  step as ⟨n1, hn1⟩
  step as ⟨n2, hn2⟩
  step with shr64 (k := 48) (s := 48#i32) (by rfl) (by norm_num) b4 as ⟨x, hx, bx⟩
  step with _root_.ecc_field.choice_from_eq_spec as ⟨c4, hc4, hc4'⟩
  step with _root_.ecc_field.choice_from_eq_spec as ⟨co, hco, hco'⟩
  step with _root_.ecc_field.choice_and_spec c4 co hc4 hco as ⟨ca, hca, hca'⟩
  step as ⟨pm, hpm⟩
  step with overflowing_sub_borrow as ⟨d, b, hb⟩
  step with from_bool_spec as ⟨bw, hbw⟩
  step with _root_.ecc_field.choice_from_bit_spec bw (by rw [hbw]; cases b <;> decide)
    as ⟨c3, hc3, hc3'⟩
  step with _root_.ecc_field.choice_and_spec ca c3 hca hc3 as ⟨c, hc, hc'⟩
  unfold _root_.ct_choice.choice.Choice.mask
  simp only [bind_ok]
  have hone : c.val ≠ 0 ↔ t4.val = 2^48 - 1 ∧ (t1.val = 2^52 - 1 ∧ t2.val = 2^52 - 1 ∧
      t3.val = 2^52 - 1) ∧ 4503595332402223 ≤ t0.val := by
    rw [hc', hca', hc4', hco', hc3', hbw, hb, and_assoc, ← ones_iff b1 b2 b3]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [UScalar.eq_equiv, m48_val]
    · rw [UScalar.eq_equiv, m52_val, hn2, UScalar.val_and, hn1, UScalar.val_and]
    · simp only [decide_eq_true_eq]
      split <;> omega
  step with and_one hc as ⟨i6, hi6⟩
  step with or_bits x i6 (by omega) (by rw [hi6]; split <;> omega) as ⟨top, htop, htop'⟩
  have htopv : top.val = if Secp256k1.p ≤ t0.val + 2^52 * t1.val + 2^104 * t2.val +
      2^156 * t3.val + 2^208 * t4.val then 1 else 0 := by
    rw [p_eq]
    by_cases hc0 : c.val = 0
    · rw [ite_eq_left hc0] at hi6
      have := mt hone.mpr (not_not.mpr hc0)
      split <;> omega
    · rw [ite_eq_right hc0] at hi6
      have := hone.mp hc0
      split <;> omega
  clear htop hi6 hone hc' hc hc3 hc3' hca hca' hco hco' hc4 hc4' hn1 hn2 hbw hb hpm
  step with mul64 (show top.val < 2 by omega)
    (show base_field.C.val < 2^33 by rw [c_val]; norm_num) (by norm_num) as ⟨f, hf, bf⟩
  rw [c_val] at hf
  step with add64 b0 bf (by norm_num) as ⟨u0, hu0, bu0⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bu0 as ⟨e0, he0, be0⟩
  have be0' : e0.val < 2 := by omega
  step with add64 b1 be0' (by norm_num) as ⟨u1, hu1, bu1⟩
  step with and52 u0 as ⟨r0, hr0, br0⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bu1 as ⟨e1, he1, be1⟩
  have be1' : e1.val < 2 := by omega
  step with add64 b2 be1' (by norm_num) as ⟨u2, hu2, bu2⟩
  step with and52 u1 as ⟨r1, hr1, br1⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bu2 as ⟨e2, he2, be2⟩
  have be2' : e2.val < 2 := by omega
  step with add64 b3 be2' (by norm_num) as ⟨u3, hu3, bu3⟩
  step with and52 u2 as ⟨r2, hr2, br2⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) bu3 as ⟨e3, he3, be3⟩
  have be3' : e3.val < 2 := by omega
  step with add64 b4 be3' (by norm_num) as ⟨u4, hu4, bu4⟩
  step with and52 u3 as ⟨r3, hr3, br3⟩
  step with and48 u4 as ⟨r4, hr4, br4⟩
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr ⟨br0, br1, br2, br3, br4⟩, ?_⟩
  rw [val52_make5]
  split at htopv
  · rename_i hge
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [p_eq] at hge ⊢; omega)]
    rw [p_eq] at hge ⊢
    omega
  · rename_i hlt
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [p_eq] at hlt
    omega

/-! ## Four 64-bit limbs -/

/-- Four 64-bit limbs as 52-bit limbs of the same value. -/
theorem from_u64_limbs_spec (x : Array Std.U64 4#usize) :
    base_field.FieldElement.from_u64_limbs x ⦃ r => Bounded (2^52) (2^48) r.n ∧
      val52 r.n = _root_.ecc_field.val x ⦄ := by
  obtain ⟨x0, x1, x2, x3, hx⟩ := arr4_cases x
  rw [hx]
  have l0 := u64_lt x0; have l1 := u64_lt x1; have l2 := u64_lt x2; have l3 := u64_lt x3
  unfold base_field.FieldElement.from_u64_limbs
  simp only [index_make4_0, index_make4_1, index_make4_2, index_make4_3, bind_ok]
  step with and52 x0 as ⟨r0, hr0, br0⟩
  step with shr64 (k := 52) (s := 52#i32) (by rfl) (by norm_num) l0 as ⟨a1, ha1, _⟩
  step with shl64' (k := 12) (s := 12#i32) (by rfl) (by norm_num) as ⟨c1, hc1⟩
  step with or_spec' (x := a1) (k := 12) (by omega) hc1 as ⟨o1, ho1⟩
  step with and52 o1 as ⟨r1, hr1, br1⟩
  step with shr64 (k := 40) (s := 40#i32) (by rfl) (by norm_num) l1 as ⟨a2, ha2, _⟩
  step with shl64' (k := 24) (s := 24#i32) (by rfl) (by norm_num) as ⟨c2, hc2⟩
  step with or_spec' (x := a2) (k := 24) (by omega) hc2 as ⟨o2, ho2⟩
  step with and52 o2 as ⟨r2, hr2, br2⟩
  step with shr64 (k := 28) (s := 28#i32) (by rfl) (by norm_num) l2 as ⟨a3, ha3, _⟩
  step with shl64' (k := 36) (s := 36#i32) (by rfl) (by norm_num) as ⟨c3, hc3⟩
  step with or_spec' (x := a3) (k := 36) (by omega) hc3 as ⟨o3, ho3⟩
  step with and52 o3 as ⟨r3, hr3, br3⟩
  step with shr64 (k := 16) (s := 16#i32) (by rfl) (by norm_num) l3 as ⟨r4, hr4, _⟩
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr ⟨br0, br1, br2, br3, by omega⟩, ?_⟩
  rw [val52_make5, val_make4]
  omega

/-- **`to_canonical` is the canonical value** in four 64-bit limbs. -/
theorem to_canonical_spec (a : base_field.FieldElement) (h : Tight a.n) :
    base_field.FieldElement.to_canonical a ⦃ r =>
      _root_.ecc_field.val r = val52 a.n % Secp256k1.p ⦄ := by
  unfold base_field.FieldElement.to_canonical
  step with normalize_spec a h as ⟨w, hw, hwv⟩
  rw [← hwv]
  obtain ⟨t0, t1, t2, t3, t4, ht⟩ := arr5_cases w.n
  rw [ht] at hw ⊢
  obtain ⟨b0, b1, b2, b3, b4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hw
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with shl64' (k := 52) (s := 52#i32) (by rfl) (by norm_num) as ⟨c0, hc0⟩
  step with or_spec' (k := 52) b0 hc0 as ⟨r0, hr0⟩
  step with shr64 (k := 12) (s := 12#i32) (by rfl) (by norm_num) b1 as ⟨a1, ha1, _⟩
  step with shl64' (k := 40) (s := 40#i32) (by rfl) (by norm_num) as ⟨c1, hc1⟩
  step with or_spec' (x := a1) (k := 40) (by omega) hc1 as ⟨r1, hr1⟩
  step with shr64 (k := 24) (s := 24#i32) (by rfl) (by norm_num) b2 as ⟨a2, ha2, _⟩
  step with shl64' (k := 28) (s := 28#i32) (by rfl) (by norm_num) as ⟨c2, hc2⟩
  step with or_spec' (x := a2) (k := 28) (by omega) hc2 as ⟨r2, hr2⟩
  step with shr64 (k := 36) (s := 36#i32) (by rfl) (by norm_num) b3 as ⟨a3, ha3, _⟩
  step with shl64' (k := 16) (s := 16#i32) (by rfl) (by norm_num) as ⟨c3, hc3⟩
  step with or_spec' (x := a3) (k := 16) (by omega) hc3 as ⟨r3, hr3⟩
  rw [val52_make5, val_make4]
  omega

theorem val_P : _root_.ecc_field.val field.P = Secp256k1.p := by
  unfold field.P; decide +kernel

/-- `borrow_below_p` is the borrow out of `value − p`. -/
theorem borrow_below_p_spec (value : Array Std.U64 4#usize) :
    base_field.FieldElement.borrow_below_p value ⦃ b => b.val ≤ 1 ∧
      (b.val = 1 ↔ _root_.ecc_field.val value < Secp256k1.p) ⦄ := by
  unfold base_field.FieldElement.borrow_below_p base_field.FieldElement.borrow_below_p_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ x.1.val ≤ 1 ∧ ∃ D < 2^(64*x.2.val),
      D + _root_.ecc_field.limbSum field.P.val x.2.val
        = _root_.ecc_field.limbSum value.val x.2.val + x.1.val * 2^(64*x.2.val))
  · rintro ⟨borrow, i⟩ ⟨hi, hb, D, hD, hinv⟩
    simp only at hi hb hD hinv ⊢
    unfold base_field.FieldElement.borrow_below_p_loop.body
    split
    · have hlt : i.val < 4 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨d, b1, hb1⟩
      step as ⟨d1, b2, hb2⟩
      step as ⟨bo, hbo⟩
      step as ⟨i', hi'⟩
      have hw : d1.val + y.val + borrow.val = x.val + 2^64 * bo.val ∧ bo.val ≤ 1 := by
        rw [hbo]
        have hyb := u64_lt y
        rw [u64_size] at hb1 hb2
        split_ifs at hb1 hb2 <;> obtain ⟨h1, rfl⟩ := hb1 <;> obtain ⟨h2, rfl⟩ := hb2 <;>
          norm_num <;> omega
      refine ⟨by omega, hw.2, ⟨D + d1.val * 2^(64*i.val), ?_, ?_⟩, by omega⟩
      · rw [hi', _root_.ecc_field.pow_succ_limb]
        have := Nat.mul_le_mul_right (2^(64*i.val)) (show d1.val ≤ 2^64 - 1 by
          have := u64_lt d1; omega)
        have h1 : 1 ≤ 2^(64*i.val) := Nat.one_le_two_pow
        rw [Nat.sub_mul] at this
        have h2 : 1 * 2^(64*i.val) ≤ 2^64 * 2^(64*i.val) := Nat.mul_le_mul_right _ (by norm_num)
        rw [mul_comm (2^(64*i.val))]
        omega
      · subst hx hy
        simp only [hi', _root_.ecc_field.limbSum_succ]
        have h2 := congrArg (· * 2^(64*i.val)) hw.1
        rw [_root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD] at h2
        simp only [add_mul] at h2
        rw [_root_.ecc_field.pow_succ_limb]
        linarith
    · have hi4 : i.val = 4 := by scalar_tac
      rw [WP.spec_ok, ← val_P]
      refine ⟨hb, ?_⟩
      rw [hi4] at hinv hD
      have hv : _root_.ecc_field.val value < 2^256 := _root_.ecc_field.val_lt value
      change D + _root_.ecc_field.val field.P = _root_.ecc_field.val value + _ at hinv
      rcases (by omega : borrow.val = 0 ∨ borrow.val = 1) with h | h <;> rw [h] at hinv ⊢ <;>
        omega
  · exact ⟨by simp, by simp, 0, by simp, by simp [_root_.ecc_field.limbSum_zero]⟩

end ecc_k256
