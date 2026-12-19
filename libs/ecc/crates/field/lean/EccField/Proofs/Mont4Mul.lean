/-
`mont4::mul` of `src/mont4.rs`, proven on the extracted code for every input. Written by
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
/-- `mont4::mul`: `a b R^-1 mod p` for `a` below `p` and every `b`. -/
theorem mont4_mul_spec (a b p : Array Std.U64 4#usize) (inv : Std.U64) (hinv : NegInv (val p) inv)
    (ha : val a < val p) :
    mont4.mul a b p inv ⦃ r => val r < val p ∧ val r * 2^256 % val p = val a * val b % val p ⦄ := by
  unfold mont4.mul
  step as ⟨i, h_i⟩
  step as ⟨i1, h_i1⟩
  step as ⟨x1, x2, e_x1⟩
  step as ⟨i2, h_i2⟩
  step as ⟨x3, x4, e_x3⟩
  step as ⟨i3, h_i3⟩
  step as ⟨x5, x6, e_x5⟩
  step as ⟨i4, h_i4⟩
  step as ⟨x7, x8, e_x7⟩
  step as ⟨i5, h_i5⟩
  step as ⟨x9, x10, e_x9⟩
  step as ⟨x11, x12, e_x11⟩
  step as ⟨x13, x14, e_x13⟩
  step as ⟨x15, x16, e_x15⟩
  step as ⟨i6, h_i6⟩
  step as ⟨x17, x18, e_x17⟩
  step as ⟨x19, x20, e_x19⟩
  step as ⟨x21, x22, e_x21⟩
  step as ⟨x23, x24, e_x23⟩
  step as ⟨i7, h_i7⟩
  step as ⟨x25, x26, e_x25⟩
  step as ⟨x27, x28, e_x27⟩
  step as ⟨x29, x30, e_x29⟩
  step as ⟨x31, x32, e_x31⟩
  step as ⟨x33, h_x33⟩
  step as ⟨i8, h_i8⟩
  step as ⟨d_x34, x34, e_d_x34⟩
  step as ⟨i9, h_i9⟩
  step as ⟨x35, x36, e_x35⟩
  step as ⟨i10, h_i10⟩
  step as ⟨x37, x38, e_x37⟩
  step as ⟨i11, h_i11⟩
  step as ⟨x39, x40, e_x39⟩
  step as ⟨x41, x42, e_x41, b_x42⟩
  step as ⟨x43, h_x43⟩
  step as ⟨d_x44, x44, e_d_x44⟩
  step as ⟨x45, x46, e_x45⟩
  step as ⟨x47, x48, e_x47⟩
  step as ⟨x49, x50, e_x49⟩
  step as ⟨x51, x52, e_x51, b_x52⟩
  step as ⟨x53, h_x53⟩
  step as ⟨d_x54, x54, e_d_x54⟩
  step as ⟨x55, x56, e_x55⟩
  step as ⟨x57, x58, e_x57⟩
  step as ⟨x59, x60, e_x59⟩
  step as ⟨x61, x62, e_x61, b_x62⟩
  step as ⟨x63, h_x63⟩
  step as ⟨d_x64, x64, e_d_x64⟩
  step as ⟨x65, x66, e_x65⟩
  step as ⟨x67, x68, e_x67⟩
  step as ⟨x69, x70, e_x69⟩
  step as ⟨x71, x72, e_x71, b_x72⟩
  step as ⟨i12, h_i12⟩
  step as ⟨x73, x74, e_x73, b_x74⟩
  step as ⟨i13, h_i13⟩
  step as ⟨x75, x76, e_x75, b_x76⟩
  step as ⟨i14, h_i14⟩
  step as ⟨x77, x78, e_x77, b_x78⟩
  step as ⟨i15, h_i15⟩
  step as ⟨x79, x80, e_x79, b_x80⟩
  step as ⟨d_x81, x81, e_d_x81, b_x81⟩
  have bit_x81 : x81.val ≤ 1 := b_x81
  step with mask_of_bit_spec x81 bit_x81 as ⟨x82, m1_x82, m2_x82⟩
  step with select_spec _ _ x82 m1_x82 as ⟨r, hr⟩
  have r_i : i.val = (a.val.getD 0 0#u64).val := read_limb4 a 0 (by decide) i h_i
  have r_i5 : i5.val = (a.val.getD 1 0#u64).val := read_limb4 a 1 (by decide) i5 h_i5
  have r_i6 : i6.val = (a.val.getD 2 0#u64).val := read_limb4 a 2 (by decide) i6 h_i6
  have r_i7 : i7.val = (a.val.getD 3 0#u64).val := read_limb4 a 3 (by decide) i7 h_i7
  have r_i1 : i1.val = (b.val.getD 0 0#u64).val := read_limb4 b 0 (by decide) i1 h_i1
  have r_i2 : i2.val = (b.val.getD 1 0#u64).val := read_limb4 b 1 (by decide) i2 h_i2
  have r_i3 : i3.val = (b.val.getD 2 0#u64).val := read_limb4 b 2 (by decide) i3 h_i3
  have r_i4 : i4.val = (b.val.getD 3 0#u64).val := read_limb4 b 3 (by decide) i4 h_i4
  have r_i8 : i8.val = (p.val.getD 0 0#u64).val := read_limb4 p 0 (by decide) i8 h_i8
  have r_i9 : i9.val = (p.val.getD 1 0#u64).val := read_limb4 p 1 (by decide) i9 h_i9
  have r_i10 : i10.val = (p.val.getD 2 0#u64).val := read_limb4 p 2 (by decide) i10 h_i10
  have r_i11 : i11.val = (p.val.getD 3 0#u64).val := read_limb4 p 3 (by decide) i11 h_i11
  have v_a : val a = i.val + 2^64 * i5.val + 2^128 * i6.val + 2^192 * i7.val := by rw [val_four, ← r_i, ← r_i5, ← r_i6, ← r_i7]
  have v_b : val b = i1.val + 2^64 * i2.val + 2^128 * i3.val + 2^192 * i4.val := by rw [val_four, ← r_i1, ← r_i2, ← r_i3, ← r_i4]
  have v_p : val p = i8.val + 2^64 * i9.val + 2^128 * i10.val + 2^192 * i11.val := by rw [val_four, ← r_i8, ← r_i9, ← r_i10, ← r_i11]
  have hinv0 : (i8.val * inv.val + 1) % 2^64 = 0 := by rw [r_i8]; exact neg_inv_word p inv (by decide) hinv
  have z_d_x34 : d_x34.val = 0 := dropped_zero d_x34 x34 x1 x33 i8 inv hinv0 h_x33 e_d_x34
  have z_d_x44 : d_x44.val = 0 := dropped_zero d_x44 x44 x35 x43 i8 inv hinv0 h_x43 e_d_x44
  have z_d_x54 : d_x54.val = 0 := dropped_zero d_x54 x54 x45 x53 i8 inv hinv0 h_x53 e_d_x54
  have z_d_x64 : d_x64.val = 0 := dropped_zero d_x64 x64 x55 x63 i8 inv hinv0 h_x63 e_d_x64
  have ident : (i.val + 2^64 * i5.val + 2^128 * i6.val + 2^192 * i7.val) * (i1.val + 2^64 * i2.val + 2^128 * i3.val + 2^192 * i4.val) + (x33.val + 2^64 * x43.val + 2^128 * x53.val + 2^192 * x63.val) * (i8.val + 2^64 * i9.val + 2^128 * i10.val + 2^192 * i11.val) = 2^256 * (x65.val + 2^64 * x67.val + 2^128 * x69.val + 2^192 * x71.val + 2^256 * x72.val) + (d_x34.val + 2^64 * d_x44.val + 2^128 * d_x54.val + 2^192 * d_x64.val) := by
    zify at e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 e_x13 e_x15 e_x17 e_x19 e_x21 e_x23 e_x25 e_x27 e_x29 e_x31 e_d_x34 e_x35 e_x37 e_x39 e_x41 e_d_x44 e_x45 e_x47 e_x49 e_x51 e_d_x54 e_x55 e_x57 e_x59 e_x61 e_d_x64 e_x65 e_x67 e_x69 e_x71 ⊢
    linear_combination ((-(1:ℤ))) * e_x1 + ((-(2:ℤ)^64)) * e_x3 + ((-(2:ℤ)^128)) * e_x5 + ((-(2:ℤ)^192)) * e_x7 + ((-(2:ℤ)^64)) * e_x9 + ((-(2:ℤ)^128)) * e_x11 + ((-(2:ℤ)^192)) * e_x13 + ((-(2:ℤ)^256)) * e_x15 + ((-(2:ℤ)^128)) * e_x17 + ((-(2:ℤ)^192)) * e_x19 + ((-(2:ℤ)^256)) * e_x21 + ((-(2:ℤ)^320)) * e_x23 + ((-(2:ℤ)^192)) * e_x25 + ((-(2:ℤ)^256)) * e_x27 + ((-(2:ℤ)^320)) * e_x29 + ((-(2:ℤ)^384)) * e_x31 + ((-(1:ℤ))) * e_d_x34 + ((-(2:ℤ)^64)) * e_x35 + ((-(2:ℤ)^128)) * e_x37 + ((-(2:ℤ)^192)) * e_x39 + ((-(2:ℤ)^256)) * e_x41 + ((-(2:ℤ)^64)) * e_d_x44 + ((-(2:ℤ)^128)) * e_x45 + ((-(2:ℤ)^192)) * e_x47 + ((-(2:ℤ)^256)) * e_x49 + ((-(2:ℤ)^320)) * e_x51 + ((-(2:ℤ)^128)) * e_d_x54 + ((-(2:ℤ)^192)) * e_x55 + ((-(2:ℤ)^256)) * e_x57 + ((-(2:ℤ)^320)) * e_x59 + ((-(2:ℤ)^384)) * e_x61 + ((-(2:ℤ)^192)) * e_d_x64 + ((-(2:ℤ)^256)) * e_x65 + ((-(2:ℤ)^320)) * e_x67 + ((-(2:ℤ)^384)) * e_x69 + ((-(2:ℤ)^448)) * e_x71
  have n_i12 : i12.val + i8.val + 1 = 2^64 := by rw [h_i12]; exact not_val i8
  have n_i13 : i13.val + i9.val + 1 = 2^64 := by rw [h_i13]; exact not_val i9
  have n_i14 : i14.val + i10.val + 1 = 2^64 := by rw [h_i14]; exact not_val i10
  have n_i15 : i15.val + i11.val + 1 = 2^64 := by rw [h_i15]; exact not_val i11
  have s3 : x73.val + 2^64 * x75.val + 2^128 * x77.val + 2^192 * x79.val + 2^256 * x80.val + val p = x65.val + 2^64 * x67.val + 2^128 * x69.val + 2^192 * x71.val + 2^256 := by
    rw [v_p]
    zify at n_i12 n_i13 n_i14 n_i15 e_x73 e_x75 e_x77 e_x79 ⊢
    linear_combination n_i12 + e_x73 + ((2:ℤ)^64) * n_i13 + ((2:ℤ)^64) * e_x75 + ((2:ℤ)^128) * n_i14 + ((2:ℤ)^128) * e_x77 + ((2:ℤ)^192) * n_i15 + ((2:ℤ)^192) * e_x79
  have h169 : d_x81.val + 2^64 * x81.val = x72.val + 18446744073709551615 + x80.val := by
    simpa only [u64_max_val, u64_rmax] using e_d_x81
  have hP : val p < 2^256 := by
    have := val_lt p; simpa using this
  simp only [z_d_x34, z_d_x44, z_d_x54, z_d_x64, mul_zero, add_zero] at ident
  rw [← v_a, ← v_b, ← v_p] at ident
  have hT := below_two_p (val a) (val b) (val p) _ _ ha (by have := val_lt b; simpa using this) (sum4_lt _ _ _ _) ident.symm
  rw [val_make4, val_make4] at hr
  have hrv := final_reduce (val p) _ _ _ _ _ _ _ x82 hP hT (sum4_lt _ _ _ _)
    (sum4_lt _ _ _ _) b_x80 s3 (u64_lt _) h169 m2_x82 hr
  refine ⟨by rw [hrv]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha), ?_⟩
  rw [hrv]
  exact mont_congr _ _ _ _ _ _ ident.symm

end ecc_field
