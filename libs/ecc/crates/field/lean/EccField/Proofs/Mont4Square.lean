/-
`mont4::square` of `src/mont4.rs`, proven on the extracted code for every input. Written by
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
/-- `mont4::square`: `a^2 R^-1 mod p` for `a` below `p`. -/
theorem mont4_square_spec (a p : Array Std.U64 4#usize) (inv : Std.U64) (hinv : NegInv (val p) inv)
    (ha : val a < val p) :
    mont4.square a p inv ⦃ r => val r < val p ∧ val r * 2^256 % val p = val a * val a % val p ⦄ := by
  unfold mont4.square
  step as ⟨i, h_i⟩
  step as ⟨i1, h_i1⟩
  step as ⟨x1, x2, e_x1⟩
  step as ⟨i2, h_i2⟩
  step as ⟨x3, x4, e_x3⟩
  step as ⟨i3, h_i3⟩
  step as ⟨x5, x6, e_x5⟩
  step as ⟨x7, x8, e_x7⟩
  step as ⟨x9, x10, e_x9⟩
  step as ⟨x11, x12, e_x11⟩
  step as ⟨x13, h_x13, _⟩
  step as ⟨i4, h_i4, _⟩
  step as ⟨i5, h_i5, _⟩
  step as ⟨x14, h_x14, _⟩
  step as ⟨i6, h_i6, _⟩
  step as ⟨i7, h_i7, _⟩
  step as ⟨x15, h_x15, _⟩
  step as ⟨i8, h_i8, _⟩
  step as ⟨i9, h_i9, _⟩
  step as ⟨x16, h_x16, _⟩
  step as ⟨i10, h_i10, _⟩
  step as ⟨i11, h_i11, _⟩
  step as ⟨x17, h_x17, _⟩
  step as ⟨i12, h_i12, _⟩
  step as ⟨i13, h_i13, _⟩
  step as ⟨x18, h_x18, _⟩
  step as ⟨x19, h_x19, _⟩
  step as ⟨x20, x21, e_x20⟩
  step as ⟨x22, x23, e_x22, b_x23⟩
  step as ⟨x24, x25, e_x24⟩
  step as ⟨x26, x27, e_x26, b_x27⟩
  step as ⟨x28, x29, e_x28⟩
  step as ⟨x30, x31, e_x30, b_x31⟩
  step as ⟨x32, x33, e_x32⟩
  step as ⟨x34, h_x34⟩
  step as ⟨x35, h_x35⟩
  step as ⟨i14, h_i14⟩
  step as ⟨d_x36, x36, e_d_x36⟩
  step as ⟨i15, h_i15⟩
  step as ⟨x37, x38, e_x37⟩
  step as ⟨i16, h_i16⟩
  step as ⟨x39, x40, e_x39⟩
  step as ⟨i17, h_i17⟩
  step as ⟨x41, x42, e_x41⟩
  step as ⟨x43, x44, e_x43, b_x44⟩
  step as ⟨x45, h_x45⟩
  step as ⟨d_x46, x46, e_d_x46⟩
  step as ⟨x47, x48, e_x47⟩
  step as ⟨x49, x50, e_x49⟩
  step as ⟨x51, x52, e_x51⟩
  step as ⟨x53, x54, e_x53, b_x54⟩
  step as ⟨x55, h_x55⟩
  step as ⟨d_x56, x56, e_d_x56⟩
  step as ⟨x57, x58, e_x57⟩
  step as ⟨x59, x60, e_x59⟩
  step as ⟨x61, x62, e_x61⟩
  step as ⟨x63, x64, e_x63, b_x64⟩
  step as ⟨x65, h_x65⟩
  step as ⟨d_x66, x66, e_d_x66⟩
  step as ⟨x67, x68, e_x67⟩
  step as ⟨x69, x70, e_x69⟩
  step as ⟨x71, x72, e_x71⟩
  step as ⟨x73, x74, e_x73, b_x74⟩
  step as ⟨i18, h_i18⟩
  step as ⟨x75, x76, e_x75, b_x76⟩
  step as ⟨i19, h_i19⟩
  step as ⟨x77, x78, e_x77, b_x78⟩
  step as ⟨i20, h_i20⟩
  step as ⟨x79, x80, e_x79, b_x80⟩
  step as ⟨i21, h_i21⟩
  step as ⟨x81, x82, e_x81, b_x82⟩
  step as ⟨d_x83, x83, e_d_x83, b_x83⟩
  have bit_x83 : x83.val ≤ 1 := b_x83
  step with mask_of_bit_spec x83 bit_x83 as ⟨x84, m1_x84, m2_x84⟩
  step with select_spec _ _ x84 m1_x84 as ⟨r, hr⟩
  have r_i : i.val = (a.val.getD 0 0#u64).val := read_limb4 a 0 (by decide) i h_i
  have r_i1 : i1.val = (a.val.getD 1 0#u64).val := read_limb4 a 1 (by decide) i1 h_i1
  have r_i2 : i2.val = (a.val.getD 2 0#u64).val := read_limb4 a 2 (by decide) i2 h_i2
  have r_i3 : i3.val = (a.val.getD 3 0#u64).val := read_limb4 a 3 (by decide) i3 h_i3
  have r_i14 : i14.val = (p.val.getD 0 0#u64).val := read_limb4 p 0 (by decide) i14 h_i14
  have r_i15 : i15.val = (p.val.getD 1 0#u64).val := read_limb4 p 1 (by decide) i15 h_i15
  have r_i16 : i16.val = (p.val.getD 2 0#u64).val := read_limb4 p 2 (by decide) i16 h_i16
  have r_i17 : i17.val = (p.val.getD 3 0#u64).val := read_limb4 p 3 (by decide) i17 h_i17
  have v_a : val a = i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val := by rw [val_four, ← r_i, ← r_i1, ← r_i2, ← r_i3]
  have v_p : val p = i14.val + 2^64 * i15.val + 2^128 * i16.val + 2^192 * i17.val := by rw [val_four, ← r_i14, ← r_i15, ← r_i16, ← r_i17]
  have hinv0 : (i14.val * inv.val + 1) % 2^64 = 0 := by rw [r_i14]; exact neg_inv_word p inv (by decide) hinv
  have z_d_x36 : d_x36.val = 0 := dropped_zero d_x36 x36 x20 x35 i14 inv hinv0 h_x35 e_d_x36
  have z_d_x46 : d_x46.val = 0 := dropped_zero d_x46 x46 x37 x45 i14 inv hinv0 h_x45 e_d_x46
  have z_d_x56 : d_x56.val = 0 := dropped_zero d_x56 x56 x47 x55 i14 inv hinv0 h_x55 e_d_x56
  have z_d_x66 : d_x66.val = 0 := dropped_zero d_x66 x66 x57 x65 i14 inv hinv0 h_x65 e_d_x66
  have dbl_x14 : x14.val + 2^64 * i7.val = 2 * x3.val + i5.val := by rw [h_x14, UScalar.val_or, h_i4, h_i5, h_i7]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x15 : x15.val + 2^64 * i9.val = 2 * x7.val + i7.val := by rw [h_x15, UScalar.val_or, h_i6, h_i7, h_i9]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x16 : x16.val + 2^64 * i11.val = 2 * x9.val + i9.val := by rw [h_x16, UScalar.val_or, h_i8, h_i9, h_i11]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x17 : x17.val + 2^64 * i13.val = 2 * x11.val + i11.val := by rw [h_x17, UScalar.val_or, h_i10, h_i11, h_i13]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x18 : x18.val + 2^64 * x19.val = 2 * x12.val + i13.val := by rw [h_x18, UScalar.val_or, h_i12, h_i13, h_x19]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x13 : x13.val + 2^64 * i5.val = 2 * x1.val := by rw [h_x13, h_i5]; exact shl_one _ (u64_lt _)
  have isq : (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) = x20.val + 2^64 * x22.val + 2^128 * x24.val + 2^192 * x26.val + 2^256 * x28.val + 2^320 * x30.val + 2^384 * x32.val + 2^448 * (x19.val + x33.val) := by
    zify at e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 dbl_x13 dbl_x14 dbl_x15 dbl_x16 dbl_x17 dbl_x18 e_x20 e_x22 e_x24 e_x26 e_x28 e_x30 e_x32 ⊢
    linear_combination ((-(2:ℤ)^65)) * e_x1 + ((-(2:ℤ)^129)) * e_x3 + ((-(2:ℤ)^193)) * e_x5 + ((-(2:ℤ)^193)) * e_x7 + ((-(2:ℤ)^257)) * e_x9 + ((-(2:ℤ)^321)) * e_x11 + ((-(2:ℤ)^64)) * dbl_x13 + ((-(2:ℤ)^128)) * dbl_x14 + ((-(2:ℤ)^192)) * dbl_x15 + ((-(2:ℤ)^256)) * dbl_x16 + ((-(2:ℤ)^320)) * dbl_x17 + ((-(2:ℤ)^384)) * dbl_x18 + ((-(1:ℤ))) * e_x20 + ((-(2:ℤ)^64)) * e_x22 + ((-(2:ℤ)^128)) * e_x24 + ((-(2:ℤ)^192)) * e_x26 + ((-(2:ℤ)^256)) * e_x28 + ((-(2:ℤ)^320)) * e_x30 + ((-(2:ℤ)^384)) * e_x32
  have nw : x19.val + x33.val < 2^64 := by
    have hA : val a < 2^256 := by have := val_lt a; simpa using this
    have := Nat.mul_lt_mul'' hA hA
    rw [v_a, isq] at this
    exact nowrap _ _ 448 (this.trans_eq (by norm_num))
  have w_x34 : x34.val = x19.val + x33.val := by rw [h_x34]; exact wrapping_add_small _ _ nw
  have ident : (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) + (x35.val + 2^64 * x45.val + 2^128 * x55.val + 2^192 * x65.val) * (i14.val + 2^64 * i15.val + 2^128 * i16.val + 2^192 * i17.val) = 2^256 * (x67.val + 2^64 * x69.val + 2^128 * x71.val + 2^192 * x73.val + 2^256 * x74.val) + (d_x36.val + 2^64 * d_x46.val + 2^128 * d_x56.val + 2^192 * d_x66.val) := by
    zify at e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 dbl_x13 dbl_x14 dbl_x15 dbl_x16 dbl_x17 dbl_x18 e_x20 e_x22 e_x24 e_x26 e_x28 e_x30 e_x32 w_x34 e_d_x36 e_x37 e_x39 e_x41 e_x43 e_d_x46 e_x47 e_x49 e_x51 e_x53 e_d_x56 e_x57 e_x59 e_x61 e_x63 e_d_x66 e_x67 e_x69 e_x71 e_x73 ⊢
    linear_combination ((-(2:ℤ)^65)) * e_x1 + ((-(2:ℤ)^129)) * e_x3 + ((-(2:ℤ)^193)) * e_x5 + ((-(2:ℤ)^193)) * e_x7 + ((-(2:ℤ)^257)) * e_x9 + ((-(2:ℤ)^321)) * e_x11 + ((-(2:ℤ)^64)) * dbl_x13 + ((-(2:ℤ)^128)) * dbl_x14 + ((-(2:ℤ)^192)) * dbl_x15 + ((-(2:ℤ)^256)) * dbl_x16 + ((-(2:ℤ)^320)) * dbl_x17 + ((-(2:ℤ)^384)) * dbl_x18 + ((-(1:ℤ))) * e_x20 + ((-(2:ℤ)^64)) * e_x22 + ((-(2:ℤ)^128)) * e_x24 + ((-(2:ℤ)^192)) * e_x26 + ((-(2:ℤ)^256)) * e_x28 + ((-(2:ℤ)^320)) * e_x30 + ((-(2:ℤ)^384)) * e_x32 + ((-(2:ℤ)^448)) * w_x34 + ((-(1:ℤ))) * e_d_x36 + ((-(2:ℤ)^64)) * e_x37 + ((-(2:ℤ)^128)) * e_x39 + ((-(2:ℤ)^192)) * e_x41 + ((-(2:ℤ)^256)) * e_x43 + ((-(2:ℤ)^64)) * e_d_x46 + ((-(2:ℤ)^128)) * e_x47 + ((-(2:ℤ)^192)) * e_x49 + ((-(2:ℤ)^256)) * e_x51 + ((-(2:ℤ)^320)) * e_x53 + ((-(2:ℤ)^128)) * e_d_x56 + ((-(2:ℤ)^192)) * e_x57 + ((-(2:ℤ)^256)) * e_x59 + ((-(2:ℤ)^320)) * e_x61 + ((-(2:ℤ)^384)) * e_x63 + ((-(2:ℤ)^192)) * e_d_x66 + ((-(2:ℤ)^256)) * e_x67 + ((-(2:ℤ)^320)) * e_x69 + ((-(2:ℤ)^384)) * e_x71 + ((-(2:ℤ)^448)) * e_x73
  have n_i18 : i18.val + i14.val + 1 = 2^64 := by rw [h_i18]; exact not_val i14
  have n_i19 : i19.val + i15.val + 1 = 2^64 := by rw [h_i19]; exact not_val i15
  have n_i20 : i20.val + i16.val + 1 = 2^64 := by rw [h_i20]; exact not_val i16
  have n_i21 : i21.val + i17.val + 1 = 2^64 := by rw [h_i21]; exact not_val i17
  have s3 : x75.val + 2^64 * x77.val + 2^128 * x79.val + 2^192 * x81.val + 2^256 * x82.val + val p = x67.val + 2^64 * x69.val + 2^128 * x71.val + 2^192 * x73.val + 2^256 := by
    rw [v_p]
    zify at n_i18 n_i19 n_i20 n_i21 e_x75 e_x77 e_x79 e_x81 ⊢
    linear_combination n_i18 + e_x75 + ((2:ℤ)^64) * n_i19 + ((2:ℤ)^64) * e_x77 + ((2:ℤ)^128) * n_i20 + ((2:ℤ)^128) * e_x79 + ((2:ℤ)^192) * n_i21 + ((2:ℤ)^192) * e_x81
  have h169 : d_x83.val + 2^64 * x83.val = x74.val + 18446744073709551615 + x82.val := by
    simpa only [u64_max_val, u64_rmax] using e_d_x83
  have hP : val p < 2^256 := by
    have := val_lt p; simpa using this
  simp only [z_d_x36, z_d_x46, z_d_x56, z_d_x66, mul_zero, add_zero] at ident
  rw [← v_a, ← v_p] at ident
  have hT := below_two_p (val a) (val a) (val p) _ _ ha (ha.trans hP) (sum4_lt _ _ _ _) ident.symm
  rw [val_make4, val_make4] at hr
  have hrv := final_reduce (val p) _ _ _ _ _ _ _ x84 hP hT (sum4_lt _ _ _ _)
    (sum4_lt _ _ _ _) b_x82 s3 (u64_lt _) h169 m2_x84 hr
  refine ⟨by rw [hrv]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha), ?_⟩
  rw [hrv]
  exact mont_congr _ _ _ _ _ _ ident.symm

end ecc_field
