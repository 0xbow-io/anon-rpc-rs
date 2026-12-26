/-
The limb code of `src/field/radix51.rs`, proven on the extracted code: the masks, the carries
`weak_reduce` and `carry`, the sums and differences, and the products `mul`, `square` and
`mul_a24`, each against `F = ZMod p` through `val51`, with every limb bound radix51.rs states.
-/
import Ecc25519.Proofs.Basic
import EccField.Proofs.Limbs
import Mathlib

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519

/-! ## Five-limb arrays -/

theorem arr5_cases (a : Array Std.U64 5#usize) :
    ∃ x0 x1 x2 x3 x4, a = Array.make 5#usize [x0, x1, x2, x3, x4] := by
  have hl : a.val.length = 5 := a.property
  obtain ⟨x0, x1, x2, x3, x4, h⟩ : ∃ x0 x1 x2 x3 x4, a.val = [x0, x1, x2, x3, x4] := by
    rcases hv : a.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l⟩⟩⟩⟩⟩⟩ <;>
      simp_all
  exact ⟨x0, x1, x2, x3, x4, Aeneas.Std.Array.ext _ _ (by simp [h])⟩

section
variable {α : Type} (x0 x1 x2 x3 x4 : α)

@[simp] theorem index_make5_0 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 0#usize = ok x0 := rfl
@[simp] theorem index_make5_1 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 1#usize = ok x1 := rfl
@[simp] theorem index_make5_2 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 2#usize = ok x2 := rfl
@[simp] theorem index_make5_3 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 3#usize = ok x3 := rfl
@[simp] theorem index_make5_4 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 4#usize = ok x4 := rfl
end

section
variable (x0 x1 x2 x3 x4 : Std.U64)

@[simp] theorem limb_make5_0 : limb (Array.make 5#usize [x0, x1, x2, x3, x4]) 0 = x0.val := rfl
@[simp] theorem limb_make5_1 : limb (Array.make 5#usize [x0, x1, x2, x3, x4]) 1 = x1.val := rfl
@[simp] theorem limb_make5_2 : limb (Array.make 5#usize [x0, x1, x2, x3, x4]) 2 = x2.val := rfl
@[simp] theorem limb_make5_3 : limb (Array.make 5#usize [x0, x1, x2, x3, x4]) 3 = x3.val := rfl
@[simp] theorem limb_make5_4 : limb (Array.make 5#usize [x0, x1, x2, x3, x4]) 4 = x4.val := rfl

theorem val51_make5 :
    val51 (Array.make 5#usize [x0, x1, x2, x3, x4]) =
      x0.val + 2^51 * x1.val + 2^102 * x2.val + 2^153 * x3.val + 2^204 * x4.val := rfl

theorem bounded_make5 (b : Nat) :
    Bounded b (Array.make 5#usize [x0, x1, x2, x3, x4]) ↔
      x0.val < b ∧ x1.val < b ∧ x2.val < b ∧ x3.val < b ∧ x4.val < b := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    interval_cases i <;> simpa
end

theorem u64_lt (x : Std.U64) : x.val < 2^64 := by scalar_tac

/-! ## Constants -/

@[step] theorem mask_spec : field.radix51.MASK ⦃ m => m = 2251799813685247#u64 ⦄ := by
  unfold field.radix51.MASK
  step*

theorem u64_size : U64.size = 2^64 := by simp [U64.size, U64.numBits]

theorem u64_size_eq : U64.size = 2^64 := u64_size

theorem u64_lit_val (n : Nat) (h) : (U64.ofNat n h).val = n := by simp

theorem u128_lit_val (n : Nat) (h) : (U128.ofNat n h).val = n := by simp

theorem mask51_val : (2251799813685247#u64).val = 2^51 - 1 := rfl

theorem land_mask51 (x : Nat) : x &&& 2251799813685247 = x % 2^51 :=
  Nat.and_two_pow_sub_one_eq_mod x 51

/-- Closes a goal of limb arithmetic: the masks, shifts and casts as `%`, `/` and values. -/
macro "limb_tac" : tactic => `(tactic| (
  subst_vars
  try simp only [UScalar.val_and, UScalar.val_or, Nat.shiftRight_eq_div_pow, land_mask51,
    U64.max_eq, U128.max_eq, limb_make5_0, limb_make5_1, limb_make5_2, limb_make5_3,
    limb_make5_4, IScalar.toNat, mask51_val, Ecc25519.p, u64_size, u64_lit_val, u128_lit_val, Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod] at *
  omega))

/-! ## `F_p` -/

theorem two_pow_255 : ((2 : F) ^ 255) = 19 := by
  have h : ((2^255 - 19 : Nat) : F) = 0 := ZMod.natCast_self _
  have e : (2^255 : Nat) = (2^255 - 19) + 19 := by norm_num
  have h2 : ((2^255 : Nat) : F) = ((19 : Nat) : F) := by rw [e, Nat.cast_add, h, zero_add]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  exact h2

/-- A Nat identity with `2^255` on one side and `19` on the other holds in `F`. -/
theorem cast_fold (A B k : Nat) (h : A + 2^255 * k = B + 19 * k) : (A : F) = B := by
  have h' := congrArg (fun n : Nat => (n : F)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [two_pow_255] at h'
  exact add_right_cancel h'

/-! ## `weak_reduce` -/

theorem weak_reduce_spec (l : Array Std.U64 5#usize) :
    field.radix51.FieldElement.weak_reduce l ⦃ r =>
      limb r 0 = limb l 0 % 2^51 + 19 * (limb l 4 / 2^51) ∧
      limb r 1 = limb l 1 % 2^51 + limb l 0 / 2^51 ∧
      limb r 2 = limb l 2 % 2^51 + limb l 1 / 2^51 ∧
      limb r 3 = limb l 3 % 2^51 + limb l 2 / 2^51 ∧
      limb r 4 = limb l 4 % 2^51 + limb l 3 / 2^51 ⦄ := by
  obtain ⟨l0, l1, l2, l3, l4, rfl⟩ := arr5_cases l
  unfold field.radix51.FieldElement.weak_reduce
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  have := u64_lt l0; have := u64_lt l1; have := u64_lt l2; have := u64_lt l3; have := u64_lt l4
  step* <;> limb_tac

theorem weak_elem (l r : Array Std.U64 5#usize) (hl : Bounded (2^54) l)
    (h : limb r 0 = limb l 0 % 2^51 + 19 * (limb l 4 / 2^51) ∧
      limb r 1 = limb l 1 % 2^51 + limb l 0 / 2^51 ∧
      limb r 2 = limb l 2 % 2^51 + limb l 1 / 2^51 ∧
      limb r 3 = limb l 3 % 2^51 + limb l 2 / 2^51 ∧
      limb r 4 = limb l 4 % 2^51 + limb l 3 / 2^51) :
    Carried r ∧ (val51 r : F) = val51 l := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have b0 := hl 0 (by omega); have b1 := hl 1 (by omega); have b2 := hl 2 (by omega)
  have b3 := hl 3 (by omega); have b4 := hl 4 (by omega)
  refine ⟨fun i hi => ?_, cast_fold _ _ (limb l 4 / 2^51) ?_⟩
  · interval_cases i <;> omega
  · unfold val51; omega

@[step] theorem weak_reduce_elem_spec (l : Array Std.U64 5#usize) (hl : Bounded (2^54) l) :
    field.radix51.FieldElement.weak_reduce l ⦃ r => Carried r ∧ (val51 r : F) = val51 l ⦄ :=
  WP.spec_mono (weak_reduce_spec l) (fun r h => weak_elem l r hl h)

theorem carried_make5 {x0 x1 x2 x3 x4 : Std.U64} (h : Carried (Array.make 5#usize [x0, x1, x2, x3, x4])) :
    x0.val < 2^51 + 2^13 ∧ x1.val < 2^51 + 2^13 ∧ x2.val < 2^51 + 2^13 ∧ x3.val < 2^51 + 2^13 ∧
      x4.val < 2^51 + 2^13 := (bounded_make5 _ _ _ _ _ _).mp h

/-! ## Sums and differences -/

theorem p_cast : ((p : Nat) : F) = 0 := ZMod.natCast_self _

/-- `add`: the carried sum of two carried elements. -/
theorem fe_add_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.add a b ⦃ c => Elem c (x + y) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := arr5_cases a
  obtain ⟨b0, b1, b2, b3, b4, rfl⟩ := arr5_cases b
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := carried_make5 hca
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := carried_make5 hcb
  unfold field.radix51.FieldElement.add
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step*
  · rw [bounded_make5]; omega
  · refine ⟨a_post, ?_⟩
    unfold Ecc25519.Repr at hra hrb ⊢
    rw [a_post1, ← hra, ← hrb, val51_make5, val51_make5, val51_make5, i2_post, i5_post, i8_post,
      i11_post, i14_post]
    push_cast; ring

/-- `TWO_P`: `2p` in radix `2^51`. -/
@[step] theorem two_p_spec : field.radix51.TWO_P ⦃ t => t = Array.make 5#usize
    [4503599627370458#u64, 4503599627370494#u64, 4503599627370494#u64, 4503599627370494#u64,
      4503599627370494#u64] ⦄ := by
  unfold field.radix51.TWO_P
  step*
  subst_vars
  apply Aeneas.Std.Array.ext
  simp only [Array.make_val, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq <;> limb_tac

theorem sub_repr {l a b : Nat} {x y : F} (e : l + b = a + 2 * p) (ha : (a : F) = x)
    (hb : (b : F) = y) : (l : F) = x - y := by
  have h := congrArg (Nat.cast : ℕ → F) e
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, p_cast, mul_zero, add_zero, ha, hb] at h
  linear_combination h

/-- `sub`: the carried difference of two carried elements, through `a + 2p - b`. -/
theorem fe_sub_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.sub a b ⦃ c => Elem c (x - y) ⦄ := by
  obtain ⟨u0, u1, u2, u3, u4, rfl⟩ := arr5_cases a
  obtain ⟨v0, v1, v2, v3, v4, rfl⟩ := arr5_cases b
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := carried_make5 hca
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := carried_make5 hcb
  unfold field.radix51.FieldElement.sub
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with two_p_spec as ⟨t, ht⟩
  subst ht
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step*
  · rw [bounded_make5]; limb_tac
  · refine ⟨a1_post, ?_⟩
    unfold Ecc25519.Repr at hra hrb ⊢
    rw [a1_post1]
    exact sub_repr (by rw [val51_make5, val51_make5, val51_make5]; limb_tac) hra hrb

/-- `sub_uncarried`: `a + 2p - b` with limbs below `2^53` (below `2^52.6`, as radix51.rs says). -/
theorem fe_sub_uncarried_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.sub_uncarried a b ⦃ c => LooseElem c (x - y) ⦄ := by
  obtain ⟨u0, u1, u2, u3, u4, rfl⟩ := arr5_cases a
  obtain ⟨v0, v1, v2, v3, v4, rfl⟩ := arr5_cases b
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := carried_make5 hca
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := carried_make5 hcb
  unfold field.radix51.FieldElement.sub_uncarried
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with two_p_spec as ⟨t, ht⟩
  subst ht
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step*
  refine ⟨(bounded_make5 _ _ _ _ _ _).mpr (by limb_tac), ?_⟩
  unfold Ecc25519.Repr at hra hrb ⊢
  exact sub_repr (by rw [val51_make5, val51_make5, val51_make5]; limb_tac) hra hrb

/-- `add_uncarried`: `a + b` with limbs below `2^53`. -/
theorem fe_add_uncarried_spec (a b : field.FieldElement) (x y : F) (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.add_uncarried a b ⦃ c => LooseElem c (x + y) ⦄ := by
  obtain ⟨u0, u1, u2, u3, u4, rfl⟩ := arr5_cases a
  obtain ⟨v0, v1, v2, v3, v4, rfl⟩ := arr5_cases b
  obtain ⟨hca, hra⟩ := ha
  obtain ⟨hcb, hrb⟩ := hb
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := carried_make5 hca
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := carried_make5 hcb
  unfold field.radix51.FieldElement.add_uncarried
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step*
  refine ⟨(bounded_make5 _ _ _ _ _ _).mpr (by limb_tac), ?_⟩
  unfold Ecc25519.Repr at hra hrb ⊢
  rw [← hra, ← hrb, val51_make5, val51_make5, val51_make5, i2_post, i5_post, i8_post, i11_post,
    i14_post]
  push_cast; ring

/-! ## Products -/

@[step] theorem product_spec (a b : Std.U64) :
    field.radix51.product a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold field.radix51.product
  have := u64_lt a; have := u64_lt b
  have : a.val * b.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  step*

@[step] theorem low_spec (x : Std.U128) : field.radix51.low x ⦃ y => y.val = x.val % 2^64 ⦄ := by
  unfold field.radix51.low
  simp [UScalar.cast_val_eq]

/-- `carry`: column sums below `2^113`, the top one below `2^110`, as a carried element of their
value. -/
@[step] theorem carry_spec (x0 x1 x2 x3 x4 : Std.U128) (h0 : x0.val < 2^113) (h1 : x1.val < 2^113)
    (h2 : x2.val < 2^113) (h3 : x3.val < 2^113) (h4 : x4.val < 2^110) :
    field.radix51.FieldElement.carry (Array.make 5#usize [x0, x1, x2, x3, x4]) ⦃ r =>
      Carried r ∧ Ecc25519.Repr r
        ((x0.val + 2^51 * x1.val + 2^102 * x2.val + 2^153 * x3.val + 2^204 * x4.val : Nat) : F) ⦄ := by
  unfold field.radix51.FieldElement.carry
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step as ⟨i2, hi2, _hi2⟩
  have e2 : i2.val = x0.val / 2^51 := by rw [hi2, Nat.shiftRight_eq_div_pow]
  have b2 : i2.val < 2^62 := by omega
  step as ⟨c1, hc1⟩
  step as ⟨i4, hi4, _hi4⟩
  have e4 : i4.val = c1.val / 2^51 := by rw [hi4, Nat.shiftRight_eq_div_pow]
  have b4 : i4.val < 2^63 := by omega
  step as ⟨c2, hc2⟩
  step as ⟨i6, hi6, _hi6⟩
  have e6 : i6.val = c2.val / 2^51 := by rw [hi6, Nat.shiftRight_eq_div_pow]
  have b6 : i6.val < 2^63 := by omega
  step as ⟨c3, hc3⟩
  step as ⟨i8, hi8, _hi8⟩
  have e8 : i8.val = c3.val / 2^51 := by rw [hi8, Nat.shiftRight_eq_div_pow]
  have b8 : i8.val < 2^63 := by omega
  step as ⟨c4, hc4⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  subst hi10
  step as ⟨i11, hi11, _hi11⟩
  have e11 : i11.val = x0.val % 2^51 := by
    rw [hi11, UScalar.val_and, mask51_val, Nat.and_two_pow_sub_one_eq_mod, hi9]; omega
  step as ⟨i12, hi12, _hi12⟩
  have e12 : i12.val = c4.val / 2^51 := by rw [hi12, Nat.shiftRight_eq_div_pow]
  have b12 : i12.val < 2^60 := by omega
  step as ⟨i13, hi13⟩
  have e13 : i13.val = i12.val := by rw [hi13]; omega
  step as ⟨i14, hi14⟩
  step as ⟨r0, hr0⟩
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16, _hi16⟩
  have e16 : i16.val = c1.val % 2^51 := by
    rw [hi16, UScalar.val_and, mask51_val, Nat.and_two_pow_sub_one_eq_mod, hi15]; omega
  step as ⟨i17, hi17, _hi17⟩
  have e17 : i17.val = r0.val / 2^51 := by rw [hi17, Nat.shiftRight_eq_div_pow]
  step as ⟨r1, hr1⟩
  step as ⟨i18, hi18, _hi18⟩
  have e18 : i18.val = r0.val % 2^51 := by
    rw [hi18, UScalar.val_and, mask51_val, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨i19, hi19⟩
  step as ⟨i20, hi20, _hi20⟩
  have e20 : i20.val = c2.val % 2^51 := by
    rw [hi20, UScalar.val_and, mask51_val, Nat.and_two_pow_sub_one_eq_mod, hi19]; omega
  step as ⟨i21, hi21⟩
  step as ⟨i22, hi22, _hi22⟩
  have e22 : i22.val = c3.val % 2^51 := by
    rw [hi22, UScalar.val_and, mask51_val, Nat.and_two_pow_sub_one_eq_mod, hi21]; omega
  step as ⟨i23, hi23⟩
  step as ⟨i24, hi24, _hi24⟩
  have e24 : i24.val = c4.val % 2^51 := by
    rw [hi24, UScalar.val_and, mask51_val, Nat.and_two_pow_sub_one_eq_mod, hi23]; omega
  refine ⟨(bounded_make5 _ _ _ _ _ _).mpr (by omega), ?_⟩
  unfold Ecc25519.Repr
  rw [val51_make5]
  apply cast_fold _ _ i12.val
  omega

/-- The columns of `mul` stand for the product: `2^255 = 19` folds the high half back. -/
theorem mul_cols (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c1 c2 c3 c4 : Nat) (e1 : c1 = 19 * b1)
    (e2 : c2 = 19 * b2) (e3 : c3 = 19 * b3) (e4 : c4 = 19 * b4) :
    (((a0 * b0 + a4 * c1 + a3 * c2 + a2 * c3 + a1 * c4) +
      2^51 * (a1 * b0 + a0 * b1 + a4 * c2 + a3 * c3 + a2 * c4) +
      2^102 * (a2 * b0 + a1 * b1 + a0 * b2 + a4 * c3 + a3 * c4) +
      2^153 * (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3 + a4 * c4) +
      2^204 * (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) : Nat) : F) =
    ((a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4 : Nat) : F) *
      ((b0 + 2^51 * b1 + 2^102 * b2 + 2^153 * b3 + 2^204 * b4 : Nat) : F) := by
  subst e1 e2 e3 e4
  push_cast
  linear_combination (-((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 : F) +
    2^51 * (a2 * b4 + a3 * b3 + a4 * b2) + 2^102 * (a3 * b4 + a4 * b3) + 2^153 * (a4 * b4))) *
    two_pow_255

/-- `mul`: the carried product of two elements with limbs below `2^53`. -/
theorem fe_mul_spec (a b : field.FieldElement) (x y : F) (ha : LooseElem a x)
    (hb : LooseElem b y) :
    field.radix51.FieldElement.mul a b ⦃ c => Elem c (x * y) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := arr5_cases a
  obtain ⟨b0, b1, b2, b3, b4, rfl⟩ := arr5_cases b
  obtain ⟨hla, hra⟩ := ha
  obtain ⟨hlb, hrb⟩ := hb
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := (bounded_make5 _ _ _ _ _ _).mp hla
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := (bounded_make5 _ _ _ _ _ _).mp hlb
  unfold field.radix51.FieldElement.mul
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step as ⟨b1_19, e1⟩
  step as ⟨b2_19, e2⟩
  step as ⟨b3_19, e3⟩
  step as ⟨b4_19, e4⟩
  have p_a0_b0 : a0.val * b0.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha0 hb0
  have p_a4_b1_19 : a4.val * b1_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha4 (by omega : b1_19.val < 19 * 2^53)
  have p_a3_b2_19 : a3.val * b2_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha3 (by omega : b2_19.val < 19 * 2^53)
  have p_a2_b3_19 : a2.val * b3_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha2 (by omega : b3_19.val < 19 * 2^53)
  have p_a1_b4_19 : a1.val * b4_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha1 (by omega : b4_19.val < 19 * 2^53)
  have p_a1_b0 : a1.val * b0.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha1 hb0
  have p_a0_b1 : a0.val * b1.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha0 hb1
  have p_a4_b2_19 : a4.val * b2_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha4 (by omega : b2_19.val < 19 * 2^53)
  have p_a3_b3_19 : a3.val * b3_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha3 (by omega : b3_19.val < 19 * 2^53)
  have p_a2_b4_19 : a2.val * b4_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha2 (by omega : b4_19.val < 19 * 2^53)
  have p_a2_b0 : a2.val * b0.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha2 hb0
  have p_a1_b1 : a1.val * b1.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha1 hb1
  have p_a0_b2 : a0.val * b2.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha0 hb2
  have p_a4_b3_19 : a4.val * b3_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha4 (by omega : b3_19.val < 19 * 2^53)
  have p_a3_b4_19 : a3.val * b4_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha3 (by omega : b4_19.val < 19 * 2^53)
  have p_a3_b0 : a3.val * b0.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha3 hb0
  have p_a2_b1 : a2.val * b1.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha2 hb1
  have p_a1_b2 : a1.val * b2.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha1 hb2
  have p_a0_b3 : a0.val * b3.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha0 hb3
  have p_a4_b4_19 : a4.val * b4_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha4 (by omega : b4_19.val < 19 * 2^53)
  have p_a4_b0 : a4.val * b0.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha4 hb0
  have p_a3_b1 : a3.val * b1.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha3 hb1
  have p_a2_b2 : a2.val * b2.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha2 hb2
  have p_a1_b3 : a1.val * b3.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha1 hb3
  have p_a0_b4 : a0.val * b4.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha0 hb4
  step*
  refine ⟨c_post, ?_⟩
  unfold Ecc25519.Repr at c_post1 hra hrb ⊢
  rw [c_post1, ← hra, ← hrb, val51_make5, val51_make5,
    ← mul_cols a0.val a1.val a2.val a3.val a4.val b0.val b1.val b2.val b3.val b4.val b1_19.val
      b2_19.val b3_19.val b4_19.val e1 e2 e3 e4]
  congr 1
  omega

/-- The columns of `square` stand for the square. -/
theorem sq_cols (a0 a1 a2 a3 a4 d0 d1 d2 d3 e3 e4 : Nat) (h0 : d0 = 2 * a0) (h1 : d1 = 2 * a1)
    (h2 : d2 = 2 * a2) (h3 : d3 = 2 * a3) (g3 : e3 = 19 * a3) (g4 : e4 = 19 * a4) :
    (((a0 * a0 + d1 * e4 + d2 * e3) + 2^51 * (a3 * e3 + d0 * a1 + d2 * e4) +
      2^102 * (a1 * a1 + d0 * a2 + d3 * e4) + 2^153 * (a4 * e4 + d0 * a3 + d1 * a2) +
      2^204 * (a2 * a2 + d0 * a4 + d1 * a3) : Nat) : F) =
    ((a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4 : Nat) : F) ^ 2 := by
  subst h0 h1 h2 h3 g3 g4
  push_cast
  linear_combination (-((2 * a1 * a4 + 2 * a2 * a3 : F) + 2^51 * (2 * a2 * a4 + a3 * a3) +
    2^102 * (2 * a3 * a4) + 2^153 * (a4 * a4))) * two_pow_255

/-- `square`: the carried square of an element with limbs below `2^53`. -/
theorem fe_square_spec (a : field.FieldElement) (x : F) (ha : LooseElem a x) :
    field.radix51.FieldElement.square a ⦃ c => Elem c (x ^ 2) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := arr5_cases a
  obtain ⟨hla, hra⟩ := ha
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := (bounded_make5 _ _ _ _ _ _).mp hla
  unfold field.radix51.FieldElement.square
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step as ⟨d0, e0⟩
  step as ⟨d1, e1⟩
  step as ⟨d2, e2⟩
  step as ⟨d3, e3⟩
  step as ⟨a3_19, g3⟩
  step as ⟨a4_19, g4⟩
  have p_a0_a0 : a0.val * a0.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha0 ha0
  have p_d1_a4_19 : d1.val * a4_19.val < 2 * 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' (by omega : d1.val < 2 * 2^53) (by omega : a4_19.val < 19 * 2^53)
  have p_d2_a3_19 : d2.val * a3_19.val < 2 * 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' (by omega : d2.val < 2 * 2^53) (by omega : a3_19.val < 19 * 2^53)
  have p_a3_a3_19 : a3.val * a3_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha3 (by omega : a3_19.val < 19 * 2^53)
  have p_d0_a1 : d0.val * a1.val < 2 * 2^53 * (2^53) := Nat.mul_lt_mul'' (by omega : d0.val < 2 * 2^53) ha1
  have p_d2_a4_19 : d2.val * a4_19.val < 2 * 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' (by omega : d2.val < 2 * 2^53) (by omega : a4_19.val < 19 * 2^53)
  have p_a1_a1 : a1.val * a1.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha1 ha1
  have p_d0_a2 : d0.val * a2.val < 2 * 2^53 * (2^53) := Nat.mul_lt_mul'' (by omega : d0.val < 2 * 2^53) ha2
  have p_d3_a4_19 : d3.val * a4_19.val < 2 * 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' (by omega : d3.val < 2 * 2^53) (by omega : a4_19.val < 19 * 2^53)
  have p_a4_a4_19 : a4.val * a4_19.val < 2^53 * (19 * 2^53) := Nat.mul_lt_mul'' ha4 (by omega : a4_19.val < 19 * 2^53)
  have p_d0_a3 : d0.val * a3.val < 2 * 2^53 * (2^53) := Nat.mul_lt_mul'' (by omega : d0.val < 2 * 2^53) ha3
  have p_d1_a2 : d1.val * a2.val < 2 * 2^53 * (2^53) := Nat.mul_lt_mul'' (by omega : d1.val < 2 * 2^53) ha2
  have p_a2_a2 : a2.val * a2.val < 2^53 * (2^53) := Nat.mul_lt_mul'' ha2 ha2
  have p_d0_a4 : d0.val * a4.val < 2 * 2^53 * (2^53) := Nat.mul_lt_mul'' (by omega : d0.val < 2 * 2^53) ha4
  have p_d1_a3 : d1.val * a3.val < 2 * 2^53 * (2^53) := Nat.mul_lt_mul'' (by omega : d1.val < 2 * 2^53) ha3
  step*
  refine ⟨c_post, ?_⟩
  unfold Ecc25519.Repr at c_post1 hra ⊢
  rw [c_post1, ← hra, val51_make5,
    ← sq_cols a0.val a1.val a2.val a3.val a4.val d0.val d1.val d2.val d3.val a3_19.val a4_19.val
      e0 e1 e2 e3 g3 g4]
  congr 1
  omega

/-- `mul_a24`: the carried product by `a24 = 121665` of an element with limbs below `2^53`. -/
theorem fe_mul_a24_spec (a : field.FieldElement) (x : F) (ha : LooseElem a x) :
    field.radix51.FieldElement.mul_a24 a ⦃ c => Elem c (121665 * x) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := arr5_cases a
  obtain ⟨hla, hra⟩ := ha
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := (bounded_make5 _ _ _ _ _ _).mp hla
  unfold field.radix51.FieldElement.mul_a24
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step*
  refine ⟨c_post, ?_⟩
  unfold Ecc25519.Repr at c_post1 hra ⊢
  rw [c_post1, ← hra, val51_make5, show (121665 : F) = ((121665 : ℕ) : F) by norm_num,
    ← Nat.cast_mul]
  congr 1
  omega

/-! ## Selection and swapping -/

theorem getD_set {α : Type} (l : List α) (i k : Nat) (x d : α) (hi : i < l.length) :
    (l.set i x).getD k d = if k = i then x else l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem arr_eq_of_getD {α : Type} {n : Std.Usize} (x y : Array α n) (d : α)
    (h : ∀ k < n.val, x.val.getD k d = y.val.getD k d) : x = y := by
  apply Aeneas.Std.Array.ext
  have hx := x.property; have hy := y.property
  apply List.ext_getElem (by rw [hx, hy])
  intro k h1 h2
  have := h k (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    using this

theorem len5 {α : Type} (a : Array α 5#usize) : a.val.length = 5 := a.property

theorem limbs_eq : field.radix51.LIMBS = 5#usize := by unfold field.radix51.LIMBS; rfl

theorem select_loop_spec (a b : field.FieldElement) (mask : Std.U64)
    (hm : _root_.ecc_field.IsMask mask) (out : Array Std.U64 5#usize) (i : Std.Usize)
    (hi : i.val ≤ 5)
    (hinv : ∀ k < i.val, out.val.getD k 0#u64 = (if mask.val = 0 then a else b).val.getD k 0#u64) :
    field.radix51.FieldElement.select_loop a b mask out i ⦃ r =>
      r = if mask.val = 0 then a else b ⦄ := by
  unfold field.radix51.FieldElement.select_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Array Std.U64 5#usize × Std.Usize) =>
      5 - x.2.2.2.val)
    (fun x => x.1 = a ∧ x.2.1 = b ∧ x.2.2.2.val ≤ 5 ∧ ∀ k < x.2.2.2.val,
      x.2.2.1.val.getD k 0#u64 = (if mask.val = 0 then a else b).val.getD k 0#u64)
  · rintro ⟨a', b', out, i⟩ ⟨rfl, rfl, hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.radix51.FieldElement.select_loop.body
    rw [limbs_eq]
    split
    · have hi5 : i.val < 5 := by scalar_tac
      step*
      have hlen : i.val < out.val.length := by rw [len5]; omega
      have hw : i5 = if mask.val = 0 then i1 else i2 := by
        apply UScalar.eq_of_val_eq
        rw [i5_post, UScalar.eq_of_val_eq i4_post, UScalar.eq_of_val_eq i3_post,
          _root_.ecc_field.select_word i1 i2 mask hm]
        split <;> rfl
      subst a1_post
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      simp only [Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      split
      · rename_i hki
        subst hki
        rw [hw, i1_post, i2_post]
        split <;> simp only [List.getD_eq_getElem?_getD] <;>
          rw [List.getElem?_eq_getElem (by rw [len5]; omega)] <;> rfl
      · rename_i hki
        exact hinv k (by omega)
    · rw [WP.spec_ok]
      exact arr_eq_of_getD _ _ 0#u64 (fun k hk => hinv k (by scalar_tac))
  · exact ⟨rfl, rfl, hi, hinv⟩

/-- `select`: `a` for a clear choice and `b` for a set one, as arrays. -/
theorem fe_select_spec (a b : field.FieldElement) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    field.radix51.FieldElement.select a b c ⦃ r => r = if c.val = 0 then a else b ⦄ := by
  unfold field.radix51.FieldElement.select _root_.ct_choice.choice.Choice.mask
  simp only [bind_ok]
  apply WP.spec_bind (select_loop_spec a b c hc _ 0#usize (by simp) (fun k hk => by simp at hk))
  intro r hr
  simpa using hr

theorem swap_word (a b c : Std.U64) (hc : _root_.ecc_field.IsMask c) :
    (b ^^^ (c &&& (a ^^^ b))).val = if c.val = 0 then b.val else a.val := by
  have : a ^^^ b = b ^^^ a := UScalar.eq_of_val_eq (by rw [UScalar.val_xor, UScalar.val_xor,
    Nat.xor_comm])
  rw [this]
  exact _root_.ecc_field.select_word b a c hc

theorem swap_loop_spec (a b : field.FieldElement) (mask : Std.U64)
    (hm : _root_.ecc_field.IsMask mask) :
    field.radix51.FieldElement.swap_loop a b mask 0#usize ⦃ r =>
      r = if mask.val = 0 then (a, b) else (b, a) ⦄ := by
  unfold field.radix51.FieldElement.swap_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Std.Usize) => 5 - x.2.2.val)
    (fun x => x.2.2.val ≤ 5 ∧ ∀ k < 5,
      x.1.val.getD k 0#u64 =
        (if k < x.2.2.val then (if mask.val = 0 then a else b) else a).val.getD k 0#u64 ∧
      x.2.1.val.getD k 0#u64 =
        (if k < x.2.2.val then (if mask.val = 0 then b else a) else b).val.getD k 0#u64)
  · rintro ⟨a', b', i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.radix51.FieldElement.swap_loop.body
    rw [limbs_eq]
    split
    · have hi5 : i.val < 5 := by scalar_tac
      step*
      have hlen1 : i.val < a'.val.length := by rw [len5]; omega
      have hlen2 : i.val < b'.val.length := by rw [len5]; omega
      have ga : a'.val.getD i.val 0#u64 = a.val.getD i.val 0#u64 := by
        have := (hinv i.val hi5).1; simpa using this
      have gb : b'.val.getD i.val 0#u64 = b.val.getD i.val 0#u64 := by
        have := (hinv i.val hi5).2; simpa using this
      have e1 : i1 = a.val.getD i.val 0#u64 := by
        rw [i1_post, ← ga, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen1]; rfl
      have e2 : i2 = b.val.getD i.val 0#u64 := by
        rw [i2_post, ← gb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen2]; rfl
      have w4 : i4 = if mask.val = 0 then i1 else i2 := by
        apply UScalar.eq_of_val_eq
        rw [i4_post, UScalar.eq_of_val_eq t_post, UScalar.eq_of_val_eq i3_post,
          _root_.ecc_field.select_word i1 i2 mask hm]
        split <;> rfl
      have w5 : i5 = if mask.val = 0 then i2 else i1 := by
        apply UScalar.eq_of_val_eq
        rw [i5_post, UScalar.eq_of_val_eq t_post, UScalar.eq_of_val_eq i3_post,
          swap_word i1 i2 mask hm]
        split <;> rfl
      subst a1_post a2_post
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      simp only [Array.set_val_eq, getD_set _ _ _ _ _ hlen1, getD_set _ _ _ _ _ hlen2]
      by_cases hki : k = i.val
      · subst hki
        have hlt : i.val < i6.val := by omega
        by_cases hm0 : mask.val = 0 <;> simp [hm0, w4, w5, e1, e2, hlt]
      · have hiff : k < i6.val ↔ k < i.val := by omega
        simp only [hki, ite_false, hiff]
        exact hinv k hk
    · rw [WP.spec_ok]
      have h5 : i.val = 5 := by scalar_tac
      have ha' : a' = if mask.val = 0 then a else b := arr_eq_of_getD _ _ 0#u64 (fun k hk => by
        have := (hinv k hk).1; simp only [h5, show k < 5 from hk, ite_true] at this; exact this)
      have hb' : b' = if mask.val = 0 then b else a := arr_eq_of_getD _ _ 0#u64 (fun k hk => by
        have := (hinv k hk).2; simp only [h5, show k < 5 from hk, ite_true] at this; exact this)
      rw [ha', hb']
      by_cases hm0 : mask.val = 0 <;> simp [hm0]
  · exact ⟨by simp, fun k hk => by simp⟩

/-- `swap`: the two elements exchanged for bit 1 and left for bit 0, as arrays. -/
theorem fe_swap_spec (a b : field.FieldElement) (bit : Std.U64) (hbit : bit.val ≤ 1) :
    field.radix51.FieldElement.swap a b bit ⦃ r =>
      r = if bit.val = 0 then (a, b) else (b, a) ⦄ := by
  unfold field.radix51.FieldElement.swap
  step with _root_.ecc_field.wrapping_neg_spec bit as ⟨mask, hmask⟩
  have hm : _root_.ecc_field.IsMask mask := by
    unfold _root_.ecc_field.IsMask
    rcases (by omega : bit.val = 0 ∨ bit.val = 1) with h | h <;> rw [hmask, h] <;> norm_num
  have hz : mask.val = 0 ↔ bit.val = 0 := by
    rcases (by omega : bit.val = 0 ∨ bit.val = 1) with h | h <;> rw [hmask, h] <;> norm_num
  apply WP.spec_mono (swap_loop_spec a b mask hm)
  intro r hr
  rw [hr]
  by_cases h : bit.val = 0
  · simp [h, hz.mpr h]
  · simp [h, show ¬ mask.val = 0 from fun h' => h (hz.mp h')]

end ecc_25519
