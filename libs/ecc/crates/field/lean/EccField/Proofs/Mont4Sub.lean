/-
`mont4::sub` of `src/mont4.rs`, proven on the extracted code for every input. Written by
`scripts/gen_mont6_proofs.py` from `EccField/Funs.lean`; do not edit. The proof steps through the
extraction, then proves the function's value identity with one `linear_combination` whose
coefficients the script found.
-/
import EccField.Proofs.MontBase

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- `mont4::sub`: `a - b mod p` for `a` and `b` below `p`. -/
theorem mont4_sub_spec (a b p : Array Std.U64 4#usize) (ha : val a < val p) (hb : val b < val p) :
    mont4.sub a b p ⦃ r => val r = (val a + val p - val b) % val p ⦄ := by
  unfold mont4.sub
  step as ⟨i, h_i⟩
  step as ⟨i1, h_i1⟩
  step as ⟨i2, h_i2⟩
  step as ⟨x1, x2, e_x1, b_x2⟩
  step as ⟨i3, h_i3⟩
  step as ⟨i4, h_i4⟩
  step as ⟨i5, h_i5⟩
  step as ⟨x3, x4, e_x3, b_x4⟩
  step as ⟨i6, h_i6⟩
  step as ⟨i7, h_i7⟩
  step as ⟨i8, h_i8⟩
  step as ⟨x5, x6, e_x5, b_x6⟩
  step as ⟨i9, h_i9⟩
  step as ⟨i10, h_i10⟩
  step as ⟨i11, h_i11⟩
  step as ⟨x7, x8, e_x7, b_x8⟩
  step as ⟨i12, h_i12, _⟩
  have bit_i12 : i12.val ≤ 1 := by rw [h_i12, xor_one_bit _ b_x8]; exact Nat.sub_le 1 _
  step with mask_of_bit_spec i12 bit_i12 as ⟨x9, m1_x9, m2_x9⟩
  step as ⟨i13, h_i13⟩
  step as ⟨i14, h_i14, _⟩
  step as ⟨x10, x11, e_x10, b_x11⟩
  step as ⟨i15, h_i15⟩
  step as ⟨i16, h_i16, _⟩
  step as ⟨x12, x13, e_x12, b_x13⟩
  step as ⟨i17, h_i17⟩
  step as ⟨i18, h_i18, _⟩
  step as ⟨x14, x15, e_x14, b_x15⟩
  step as ⟨i19, h_i19⟩
  step as ⟨i20, h_i20, _⟩
  step as ⟨x16, c_x16, e_x16, b_c_x16⟩
  have r_i : i.val = (a.val.getD 0 0#u64).val := read_limb4 a 0 (by decide) i h_i
  have r_i3 : i3.val = (a.val.getD 1 0#u64).val := read_limb4 a 1 (by decide) i3 h_i3
  have r_i6 : i6.val = (a.val.getD 2 0#u64).val := read_limb4 a 2 (by decide) i6 h_i6
  have r_i9 : i9.val = (a.val.getD 3 0#u64).val := read_limb4 a 3 (by decide) i9 h_i9
  have r_i1 : i1.val = (b.val.getD 0 0#u64).val := read_limb4 b 0 (by decide) i1 h_i1
  have r_i4 : i4.val = (b.val.getD 1 0#u64).val := read_limb4 b 1 (by decide) i4 h_i4
  have r_i7 : i7.val = (b.val.getD 2 0#u64).val := read_limb4 b 2 (by decide) i7 h_i7
  have r_i10 : i10.val = (b.val.getD 3 0#u64).val := read_limb4 b 3 (by decide) i10 h_i10
  have r_i13 : i13.val = (p.val.getD 0 0#u64).val := read_limb4 p 0 (by decide) i13 h_i13
  have r_i15 : i15.val = (p.val.getD 1 0#u64).val := read_limb4 p 1 (by decide) i15 h_i15
  have r_i17 : i17.val = (p.val.getD 2 0#u64).val := read_limb4 p 2 (by decide) i17 h_i17
  have r_i19 : i19.val = (p.val.getD 3 0#u64).val := read_limb4 p 3 (by decide) i19 h_i19
  have v_a : val a = i.val + 2^64 * i3.val + 2^128 * i6.val + 2^192 * i9.val := by rw [val_four, ← r_i, ← r_i3, ← r_i6, ← r_i9]
  have v_b : val b = i1.val + 2^64 * i4.val + 2^128 * i7.val + 2^192 * i10.val := by rw [val_four, ← r_i1, ← r_i4, ← r_i7, ← r_i10]
  have v_p : val p = i13.val + 2^64 * i15.val + 2^128 * i17.val + 2^192 * i19.val := by rw [val_four, ← r_i13, ← r_i15, ← r_i17, ← r_i19]
  have n_i2 : i2.val + i1.val + 1 = 2^64 := by rw [h_i2]; exact not_val i1
  have n_i5 : i5.val + i4.val + 1 = 2^64 := by rw [h_i5]; exact not_val i4
  have n_i8 : i8.val + i7.val + 1 = 2^64 := by rw [h_i8]; exact not_val i7
  have n_i11 : i11.val + i10.val + 1 = 2^64 := by rw [h_i11]; exact not_val i10
  have a_i14 : i14.val = if x9.val = 0 then 0 else i13.val := by rw [h_i14]; exact and_mask_right i13 x9 m1_x9
  have a_i16 : i16.val = if x9.val = 0 then 0 else i15.val := by rw [h_i16]; exact and_mask_right i15 x9 m1_x9
  have a_i18 : i18.val = if x9.val = 0 then 0 else i17.val := by rw [h_i18]; exact and_mask_right i17 x9 m1_x9
  have a_i20 : i20.val = if x9.val = 0 then 0 else i19.val := by rw [h_i20]; exact and_mask_right i19 x9 m1_x9
  have s1 : x1.val + 2^64 * x3.val + 2^128 * x5.val + 2^192 * x7.val + 2^256 * x8.val + val b = val a + 2^256 := by
    rw [v_a, v_b]
    zify at n_i2 n_i5 n_i8 n_i11 e_x1 e_x3 e_x5 e_x7 ⊢
    linear_combination n_i2 + e_x1 + ((2:ℤ)^64) * n_i5 + ((2:ℤ)^64) * e_x3 + ((2:ℤ)^128) * n_i8 + ((2:ℤ)^128) * e_x5 + ((2:ℤ)^192) * n_i11 + ((2:ℤ)^192) * e_x7
  have s2 : x10.val + 2^64 * x12.val + 2^128 * x14.val + 2^192 * x16.val + 2^256 * c_x16.val = x1.val + 2^64 * x3.val + 2^128 * x5.val + 2^192 * x7.val + (i14.val + 2^64 * i16.val + 2^128 * i18.val + 2^192 * i20.val) := by
    zify at e_x10 e_x12 e_x14 e_x16 ⊢
    linear_combination e_x10 + ((2:ℤ)^64) * e_x12 + ((2:ℤ)^128) * e_x14 + ((2:ℤ)^192) * e_x16
  have hcorr : i14.val + 2^64 * i16.val + 2^128 * i18.val + 2^192 * i20.val = if x9.val = 0 then 0 else val p := by
    rw [v_p]
    by_cases hm0 : x9.val = 0
    · simp only [a_i14, a_i16, a_i18, a_i20, hm0, ↓reduceIte]; ring
    · simp only [a_i14, a_i16, a_i18, a_i20, hm0, ↓reduceIte]
  have hP : val p < 2^256 := by
    have := val_lt p; simpa using this
  rw [val_make4]
  exact final_sub (val a) (val b) (val p) _ _ _ _ _ _ x9 ha hb hP (sum4_lt _ _ _ _)
    (sum4_lt _ _ _ _) b_x8 b_c_x16
    s1 s2 (by rw [m2_x9]; exact bit_flip _ _ b_x8 (by rw [h_i12]; exact xor_one_bit _ b_x8)) hcorr
    rfl

end ecc_field
