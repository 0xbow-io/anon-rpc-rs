/-
`mont6::sub` of `src/mont6.rs`, proven on the extracted code for every input. Written by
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
/-- `mont6::sub`: `a - b mod p` for `a` and `b` below `p`. -/
theorem mont6_sub_spec (a b p : Array Std.U64 6#usize) (ha : val a < val p) (hb : val b < val p) :
    mont6.sub a b p ⦃ r => val r = (val a + val p - val b) % val p ⦄ := by
  unfold mont6.sub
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
  step as ⟨i12, h_i12⟩
  step as ⟨i13, h_i13⟩
  step as ⟨i14, h_i14⟩
  step as ⟨x9, x10, e_x9, b_x10⟩
  step as ⟨i15, h_i15⟩
  step as ⟨i16, h_i16⟩
  step as ⟨i17, h_i17⟩
  step as ⟨x11, x12, e_x11, b_x12⟩
  step as ⟨i18, h_i18, _⟩
  have bit_i18 : i18.val ≤ 1 := by rw [h_i18, xor_one_bit _ b_x12]; exact Nat.sub_le 1 _
  step with mask_of_bit_spec i18 bit_i18 as ⟨x13, m1_x13, m2_x13⟩
  step as ⟨i19, h_i19⟩
  step as ⟨i20, h_i20, _⟩
  step as ⟨x14, x15, e_x14, b_x15⟩
  step as ⟨i21, h_i21⟩
  step as ⟨i22, h_i22, _⟩
  step as ⟨x16, x17, e_x16, b_x17⟩
  step as ⟨i23, h_i23⟩
  step as ⟨i24, h_i24, _⟩
  step as ⟨x18, x19, e_x18, b_x19⟩
  step as ⟨i25, h_i25⟩
  step as ⟨i26, h_i26, _⟩
  step as ⟨x20, x21, e_x20, b_x21⟩
  step as ⟨i27, h_i27⟩
  step as ⟨i28, h_i28, _⟩
  step as ⟨x22, x23, e_x22, b_x23⟩
  step as ⟨i29, h_i29⟩
  step as ⟨i30, h_i30, _⟩
  step as ⟨x24, c_x24, e_x24, b_c_x24⟩
  have r_i : i.val = (a.val.getD 0 0#u64).val := read_limb a 0 (by decide) i h_i
  have r_i3 : i3.val = (a.val.getD 1 0#u64).val := read_limb a 1 (by decide) i3 h_i3
  have r_i6 : i6.val = (a.val.getD 2 0#u64).val := read_limb a 2 (by decide) i6 h_i6
  have r_i9 : i9.val = (a.val.getD 3 0#u64).val := read_limb a 3 (by decide) i9 h_i9
  have r_i12 : i12.val = (a.val.getD 4 0#u64).val := read_limb a 4 (by decide) i12 h_i12
  have r_i15 : i15.val = (a.val.getD 5 0#u64).val := read_limb a 5 (by decide) i15 h_i15
  have r_i1 : i1.val = (b.val.getD 0 0#u64).val := read_limb b 0 (by decide) i1 h_i1
  have r_i4 : i4.val = (b.val.getD 1 0#u64).val := read_limb b 1 (by decide) i4 h_i4
  have r_i7 : i7.val = (b.val.getD 2 0#u64).val := read_limb b 2 (by decide) i7 h_i7
  have r_i10 : i10.val = (b.val.getD 3 0#u64).val := read_limb b 3 (by decide) i10 h_i10
  have r_i13 : i13.val = (b.val.getD 4 0#u64).val := read_limb b 4 (by decide) i13 h_i13
  have r_i16 : i16.val = (b.val.getD 5 0#u64).val := read_limb b 5 (by decide) i16 h_i16
  have r_i19 : i19.val = (p.val.getD 0 0#u64).val := read_limb p 0 (by decide) i19 h_i19
  have r_i21 : i21.val = (p.val.getD 1 0#u64).val := read_limb p 1 (by decide) i21 h_i21
  have r_i23 : i23.val = (p.val.getD 2 0#u64).val := read_limb p 2 (by decide) i23 h_i23
  have r_i25 : i25.val = (p.val.getD 3 0#u64).val := read_limb p 3 (by decide) i25 h_i25
  have r_i27 : i27.val = (p.val.getD 4 0#u64).val := read_limb p 4 (by decide) i27 h_i27
  have r_i29 : i29.val = (p.val.getD 5 0#u64).val := read_limb p 5 (by decide) i29 h_i29
  have v_a : val a = i.val + 2^64 * i3.val + 2^128 * i6.val + 2^192 * i9.val + 2^256 * i12.val + 2^320 * i15.val := by rw [val_six, ← r_i, ← r_i3, ← r_i6, ← r_i9, ← r_i12, ← r_i15]
  have v_b : val b = i1.val + 2^64 * i4.val + 2^128 * i7.val + 2^192 * i10.val + 2^256 * i13.val + 2^320 * i16.val := by rw [val_six, ← r_i1, ← r_i4, ← r_i7, ← r_i10, ← r_i13, ← r_i16]
  have v_p : val p = i19.val + 2^64 * i21.val + 2^128 * i23.val + 2^192 * i25.val + 2^256 * i27.val + 2^320 * i29.val := by rw [val_six, ← r_i19, ← r_i21, ← r_i23, ← r_i25, ← r_i27, ← r_i29]
  have n_i2 : i2.val + i1.val + 1 = 2^64 := by rw [h_i2]; exact not_val i1
  have n_i5 : i5.val + i4.val + 1 = 2^64 := by rw [h_i5]; exact not_val i4
  have n_i8 : i8.val + i7.val + 1 = 2^64 := by rw [h_i8]; exact not_val i7
  have n_i11 : i11.val + i10.val + 1 = 2^64 := by rw [h_i11]; exact not_val i10
  have n_i14 : i14.val + i13.val + 1 = 2^64 := by rw [h_i14]; exact not_val i13
  have n_i17 : i17.val + i16.val + 1 = 2^64 := by rw [h_i17]; exact not_val i16
  have a_i20 : i20.val = if x13.val = 0 then 0 else i19.val := by rw [h_i20]; exact and_mask_right i19 x13 m1_x13
  have a_i22 : i22.val = if x13.val = 0 then 0 else i21.val := by rw [h_i22]; exact and_mask_right i21 x13 m1_x13
  have a_i24 : i24.val = if x13.val = 0 then 0 else i23.val := by rw [h_i24]; exact and_mask_right i23 x13 m1_x13
  have a_i26 : i26.val = if x13.val = 0 then 0 else i25.val := by rw [h_i26]; exact and_mask_right i25 x13 m1_x13
  have a_i28 : i28.val = if x13.val = 0 then 0 else i27.val := by rw [h_i28]; exact and_mask_right i27 x13 m1_x13
  have a_i30 : i30.val = if x13.val = 0 then 0 else i29.val := by rw [h_i30]; exact and_mask_right i29 x13 m1_x13
  have s1 : x1.val + 2^64 * x3.val + 2^128 * x5.val + 2^192 * x7.val + 2^256 * x9.val + 2^320 * x11.val + 2^384 * x12.val + val b = val a + 2^384 := by
    rw [v_a, v_b]
    zify at n_i2 n_i5 n_i8 n_i11 n_i14 n_i17 e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 ⊢
    linear_combination n_i2 + e_x1 + ((2:ℤ)^64) * n_i5 + ((2:ℤ)^64) * e_x3 + ((2:ℤ)^128) * n_i8 + ((2:ℤ)^128) * e_x5 + ((2:ℤ)^192) * n_i11 + ((2:ℤ)^192) * e_x7 + ((2:ℤ)^256) * n_i14 + ((2:ℤ)^256) * e_x9 + ((2:ℤ)^320) * n_i17 + ((2:ℤ)^320) * e_x11
  have s2 : x14.val + 2^64 * x16.val + 2^128 * x18.val + 2^192 * x20.val + 2^256 * x22.val + 2^320 * x24.val + 2^384 * c_x24.val = x1.val + 2^64 * x3.val + 2^128 * x5.val + 2^192 * x7.val + 2^256 * x9.val + 2^320 * x11.val + (i20.val + 2^64 * i22.val + 2^128 * i24.val + 2^192 * i26.val + 2^256 * i28.val + 2^320 * i30.val) := by
    zify at e_x14 e_x16 e_x18 e_x20 e_x22 e_x24 ⊢
    linear_combination e_x14 + ((2:ℤ)^64) * e_x16 + ((2:ℤ)^128) * e_x18 + ((2:ℤ)^192) * e_x20 + ((2:ℤ)^256) * e_x22 + ((2:ℤ)^320) * e_x24
  have hcorr : i20.val + 2^64 * i22.val + 2^128 * i24.val + 2^192 * i26.val + 2^256 * i28.val + 2^320 * i30.val = if x13.val = 0 then 0 else val p := by
    rw [v_p]
    by_cases hm0 : x13.val = 0
    · simp only [a_i20, a_i22, a_i24, a_i26, a_i28, a_i30, hm0, ↓reduceIte]; ring
    · simp only [a_i20, a_i22, a_i24, a_i26, a_i28, a_i30, hm0, ↓reduceIte]
  have hP : val p < 2^384 := by
    have := val_lt p; simpa using this
  rw [val_make6]
  exact final_sub (val a) (val b) (val p) _ _ _ _ _ _ x13 ha hb hP (sum6_lt _ _ _ _ _ _)
    (sum6_lt _ _ _ _ _ _) b_x12 b_c_x24
    s1 s2 (by rw [m2_x13]; exact bit_flip _ _ b_x12 (by rw [h_i18]; exact xor_one_bit _ b_x12)) hcorr
    rfl

end ecc_field
