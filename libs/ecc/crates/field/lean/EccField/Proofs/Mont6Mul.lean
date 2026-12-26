/-
`mont6::mul` of `src/mont6.rs`, proven on the extracted code for every input. Written by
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
/-- `mont6::mul`: `a b R^-1 mod p` for `a` below `p` and every `b`. -/
theorem mont6_mul_spec (a b p : Array Std.U64 6#usize) (inv : Std.U64) (hinv : NegInv (val p) inv)
    (ha : val a < val p) :
    mont6.mul a b p inv ⦃ r => val r < val p ∧ val r * 2^384 % val p = val a * val b % val p ⦄ := by
  unfold mont6.mul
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
  step as ⟨i6, h_i6⟩
  step as ⟨x11, x12, e_x11⟩
  step as ⟨i7, h_i7⟩
  step as ⟨x13, x14, e_x13⟩
  step as ⟨x15, x16, e_x15⟩
  step as ⟨x17, x18, e_x17⟩
  step as ⟨x19, x20, e_x19⟩
  step as ⟨x21, x22, e_x21⟩
  step as ⟨x23, x24, e_x23⟩
  step as ⟨i8, h_i8⟩
  step as ⟨x25, x26, e_x25⟩
  step as ⟨x27, x28, e_x27⟩
  step as ⟨x29, x30, e_x29⟩
  step as ⟨x31, x32, e_x31⟩
  step as ⟨x33, x34, e_x33⟩
  step as ⟨x35, x36, e_x35⟩
  step as ⟨i9, h_i9⟩
  step as ⟨x37, x38, e_x37⟩
  step as ⟨x39, x40, e_x39⟩
  step as ⟨x41, x42, e_x41⟩
  step as ⟨x43, x44, e_x43⟩
  step as ⟨x45, x46, e_x45⟩
  step as ⟨x47, x48, e_x47⟩
  step as ⟨i10, h_i10⟩
  step as ⟨x49, x50, e_x49⟩
  step as ⟨x51, x52, e_x51⟩
  step as ⟨x53, x54, e_x53⟩
  step as ⟨x55, x56, e_x55⟩
  step as ⟨x57, x58, e_x57⟩
  step as ⟨x59, x60, e_x59⟩
  step as ⟨i11, h_i11⟩
  step as ⟨x61, x62, e_x61⟩
  step as ⟨x63, x64, e_x63⟩
  step as ⟨x65, x66, e_x65⟩
  step as ⟨x67, x68, e_x67⟩
  step as ⟨x69, x70, e_x69⟩
  step as ⟨x71, x72, e_x71⟩
  step as ⟨x73, h_x73⟩
  step as ⟨i12, h_i12⟩
  step as ⟨d_x74, x74, e_d_x74⟩
  step as ⟨i13, h_i13⟩
  step as ⟨x75, x76, e_x75⟩
  step as ⟨i14, h_i14⟩
  step as ⟨x77, x78, e_x77⟩
  step as ⟨i15, h_i15⟩
  step as ⟨x79, x80, e_x79⟩
  step as ⟨i16, h_i16⟩
  step as ⟨x81, x82, e_x81⟩
  step as ⟨i17, h_i17⟩
  step as ⟨x83, x84, e_x83⟩
  step as ⟨x85, x86, e_x85, b_x86⟩
  step as ⟨x87, h_x87⟩
  step as ⟨d_x88, x88, e_d_x88⟩
  step as ⟨x89, x90, e_x89⟩
  step as ⟨x91, x92, e_x91⟩
  step as ⟨x93, x94, e_x93⟩
  step as ⟨x95, x96, e_x95⟩
  step as ⟨x97, x98, e_x97⟩
  step as ⟨x99, x100, e_x99, b_x100⟩
  step as ⟨x101, h_x101⟩
  step as ⟨d_x102, x102, e_d_x102⟩
  step as ⟨x103, x104, e_x103⟩
  step as ⟨x105, x106, e_x105⟩
  step as ⟨x107, x108, e_x107⟩
  step as ⟨x109, x110, e_x109⟩
  step as ⟨x111, x112, e_x111⟩
  step as ⟨x113, x114, e_x113, b_x114⟩
  step as ⟨x115, h_x115⟩
  step as ⟨d_x116, x116, e_d_x116⟩
  step as ⟨x117, x118, e_x117⟩
  step as ⟨x119, x120, e_x119⟩
  step as ⟨x121, x122, e_x121⟩
  step as ⟨x123, x124, e_x123⟩
  step as ⟨x125, x126, e_x125⟩
  step as ⟨x127, x128, e_x127, b_x128⟩
  step as ⟨x129, h_x129⟩
  step as ⟨d_x130, x130, e_d_x130⟩
  step as ⟨x131, x132, e_x131⟩
  step as ⟨x133, x134, e_x133⟩
  step as ⟨x135, x136, e_x135⟩
  step as ⟨x137, x138, e_x137⟩
  step as ⟨x139, x140, e_x139⟩
  step as ⟨x141, x142, e_x141, b_x142⟩
  step as ⟨x143, h_x143⟩
  step as ⟨d_x144, x144, e_d_x144⟩
  step as ⟨x145, x146, e_x145⟩
  step as ⟨x147, x148, e_x147⟩
  step as ⟨x149, x150, e_x149⟩
  step as ⟨x151, x152, e_x151⟩
  step as ⟨x153, x154, e_x153⟩
  step as ⟨x155, x156, e_x155, b_x156⟩
  step as ⟨i18, h_i18⟩
  step as ⟨x157, x158, e_x157, b_x158⟩
  step as ⟨i19, h_i19⟩
  step as ⟨x159, x160, e_x159, b_x160⟩
  step as ⟨i20, h_i20⟩
  step as ⟨x161, x162, e_x161, b_x162⟩
  step as ⟨i21, h_i21⟩
  step as ⟨x163, x164, e_x163, b_x164⟩
  step as ⟨i22, h_i22⟩
  step as ⟨x165, x166, e_x165, b_x166⟩
  step as ⟨i23, h_i23⟩
  step as ⟨x167, x168, e_x167, b_x168⟩
  step as ⟨d_x169, x169, e_d_x169, b_x169⟩
  have bit_x169 : x169.val ≤ 1 := b_x169
  step with mask_of_bit_spec x169 bit_x169 as ⟨x170, m1_x170, m2_x170⟩
  step with select_spec _ _ x170 m1_x170 as ⟨r, hr⟩
  have r_i : i.val = (a.val.getD 0 0#u64).val := read_limb a 0 (by decide) i h_i
  have r_i7 : i7.val = (a.val.getD 1 0#u64).val := read_limb a 1 (by decide) i7 h_i7
  have r_i8 : i8.val = (a.val.getD 2 0#u64).val := read_limb a 2 (by decide) i8 h_i8
  have r_i9 : i9.val = (a.val.getD 3 0#u64).val := read_limb a 3 (by decide) i9 h_i9
  have r_i10 : i10.val = (a.val.getD 4 0#u64).val := read_limb a 4 (by decide) i10 h_i10
  have r_i11 : i11.val = (a.val.getD 5 0#u64).val := read_limb a 5 (by decide) i11 h_i11
  have r_i1 : i1.val = (b.val.getD 0 0#u64).val := read_limb b 0 (by decide) i1 h_i1
  have r_i2 : i2.val = (b.val.getD 1 0#u64).val := read_limb b 1 (by decide) i2 h_i2
  have r_i3 : i3.val = (b.val.getD 2 0#u64).val := read_limb b 2 (by decide) i3 h_i3
  have r_i4 : i4.val = (b.val.getD 3 0#u64).val := read_limb b 3 (by decide) i4 h_i4
  have r_i5 : i5.val = (b.val.getD 4 0#u64).val := read_limb b 4 (by decide) i5 h_i5
  have r_i6 : i6.val = (b.val.getD 5 0#u64).val := read_limb b 5 (by decide) i6 h_i6
  have r_i12 : i12.val = (p.val.getD 0 0#u64).val := read_limb p 0 (by decide) i12 h_i12
  have r_i13 : i13.val = (p.val.getD 1 0#u64).val := read_limb p 1 (by decide) i13 h_i13
  have r_i14 : i14.val = (p.val.getD 2 0#u64).val := read_limb p 2 (by decide) i14 h_i14
  have r_i15 : i15.val = (p.val.getD 3 0#u64).val := read_limb p 3 (by decide) i15 h_i15
  have r_i16 : i16.val = (p.val.getD 4 0#u64).val := read_limb p 4 (by decide) i16 h_i16
  have r_i17 : i17.val = (p.val.getD 5 0#u64).val := read_limb p 5 (by decide) i17 h_i17
  have v_a : val a = i.val + 2^64 * i7.val + 2^128 * i8.val + 2^192 * i9.val + 2^256 * i10.val + 2^320 * i11.val := by rw [val_six, ← r_i, ← r_i7, ← r_i8, ← r_i9, ← r_i10, ← r_i11]
  have v_b : val b = i1.val + 2^64 * i2.val + 2^128 * i3.val + 2^192 * i4.val + 2^256 * i5.val + 2^320 * i6.val := by rw [val_six, ← r_i1, ← r_i2, ← r_i3, ← r_i4, ← r_i5, ← r_i6]
  have v_p : val p = i12.val + 2^64 * i13.val + 2^128 * i14.val + 2^192 * i15.val + 2^256 * i16.val + 2^320 * i17.val := by rw [val_six, ← r_i12, ← r_i13, ← r_i14, ← r_i15, ← r_i16, ← r_i17]
  have hinv0 : (i12.val * inv.val + 1) % 2^64 = 0 := by rw [r_i12]; exact neg_inv_word p inv (by decide) hinv
  have z_d_x74 : d_x74.val = 0 := dropped_zero d_x74 x74 x1 x73 i12 inv hinv0 h_x73 e_d_x74
  have z_d_x88 : d_x88.val = 0 := dropped_zero d_x88 x88 x75 x87 i12 inv hinv0 h_x87 e_d_x88
  have z_d_x102 : d_x102.val = 0 := dropped_zero d_x102 x102 x89 x101 i12 inv hinv0 h_x101 e_d_x102
  have z_d_x116 : d_x116.val = 0 := dropped_zero d_x116 x116 x103 x115 i12 inv hinv0 h_x115 e_d_x116
  have z_d_x130 : d_x130.val = 0 := dropped_zero d_x130 x130 x117 x129 i12 inv hinv0 h_x129 e_d_x130
  have z_d_x144 : d_x144.val = 0 := dropped_zero d_x144 x144 x131 x143 i12 inv hinv0 h_x143 e_d_x144
  have ident : (i.val + 2^64 * i7.val + 2^128 * i8.val + 2^192 * i9.val + 2^256 * i10.val + 2^320 * i11.val) * (i1.val + 2^64 * i2.val + 2^128 * i3.val + 2^192 * i4.val + 2^256 * i5.val + 2^320 * i6.val) + (x73.val + 2^64 * x87.val + 2^128 * x101.val + 2^192 * x115.val + 2^256 * x129.val + 2^320 * x143.val) * (i12.val + 2^64 * i13.val + 2^128 * i14.val + 2^192 * i15.val + 2^256 * i16.val + 2^320 * i17.val) = 2^384 * (x145.val + 2^64 * x147.val + 2^128 * x149.val + 2^192 * x151.val + 2^256 * x153.val + 2^320 * x155.val + 2^384 * x156.val) + (d_x74.val + 2^64 * d_x88.val + 2^128 * d_x102.val + 2^192 * d_x116.val + 2^256 * d_x130.val + 2^320 * d_x144.val) := by
    zify at e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 e_x13 e_x15 e_x17 e_x19 e_x21 e_x23 e_x25 e_x27 e_x29 e_x31 e_x33 e_x35 e_x37 e_x39 e_x41 e_x43 e_x45 e_x47 e_x49 e_x51 e_x53 e_x55 e_x57 e_x59 e_x61 e_x63 e_x65 e_x67 e_x69 e_x71 e_d_x74 e_x75 e_x77 e_x79 e_x81 e_x83 e_x85 e_d_x88 e_x89 e_x91 e_x93 e_x95 e_x97 e_x99 e_d_x102 e_x103 e_x105 e_x107 e_x109 e_x111 e_x113 e_d_x116 e_x117 e_x119 e_x121 e_x123 e_x125 e_x127 e_d_x130 e_x131 e_x133 e_x135 e_x137 e_x139 e_x141 e_d_x144 e_x145 e_x147 e_x149 e_x151 e_x153 e_x155 ⊢
    linear_combination ((-(1:ℤ))) * e_x1 + ((-(2:ℤ)^64)) * e_x3 + ((-(2:ℤ)^128)) * e_x5 + ((-(2:ℤ)^192)) * e_x7 + ((-(2:ℤ)^256)) * e_x9 + ((-(2:ℤ)^320)) * e_x11 + ((-(2:ℤ)^64)) * e_x13 + ((-(2:ℤ)^128)) * e_x15 + ((-(2:ℤ)^192)) * e_x17 + ((-(2:ℤ)^256)) * e_x19 + ((-(2:ℤ)^320)) * e_x21 + ((-(2:ℤ)^384)) * e_x23 + ((-(2:ℤ)^128)) * e_x25 + ((-(2:ℤ)^192)) * e_x27 + ((-(2:ℤ)^256)) * e_x29 + ((-(2:ℤ)^320)) * e_x31 + ((-(2:ℤ)^384)) * e_x33 + ((-(2:ℤ)^448)) * e_x35 + ((-(2:ℤ)^192)) * e_x37 + ((-(2:ℤ)^256)) * e_x39 + ((-(2:ℤ)^320)) * e_x41 + ((-(2:ℤ)^384)) * e_x43 + ((-(2:ℤ)^448)) * e_x45 + ((-(2:ℤ)^512)) * e_x47 + ((-(2:ℤ)^256)) * e_x49 + ((-(2:ℤ)^320)) * e_x51 + ((-(2:ℤ)^384)) * e_x53 + ((-(2:ℤ)^448)) * e_x55 + ((-(2:ℤ)^512)) * e_x57 + ((-(2:ℤ)^576)) * e_x59 + ((-(2:ℤ)^320)) * e_x61 + ((-(2:ℤ)^384)) * e_x63 + ((-(2:ℤ)^448)) * e_x65 + ((-(2:ℤ)^512)) * e_x67 + ((-(2:ℤ)^576)) * e_x69 + ((-(2:ℤ)^640)) * e_x71 + ((-(1:ℤ))) * e_d_x74 + ((-(2:ℤ)^64)) * e_x75 + ((-(2:ℤ)^128)) * e_x77 + ((-(2:ℤ)^192)) * e_x79 + ((-(2:ℤ)^256)) * e_x81 + ((-(2:ℤ)^320)) * e_x83 + ((-(2:ℤ)^384)) * e_x85 + ((-(2:ℤ)^64)) * e_d_x88 + ((-(2:ℤ)^128)) * e_x89 + ((-(2:ℤ)^192)) * e_x91 + ((-(2:ℤ)^256)) * e_x93 + ((-(2:ℤ)^320)) * e_x95 + ((-(2:ℤ)^384)) * e_x97 + ((-(2:ℤ)^448)) * e_x99 + ((-(2:ℤ)^128)) * e_d_x102 + ((-(2:ℤ)^192)) * e_x103 + ((-(2:ℤ)^256)) * e_x105 + ((-(2:ℤ)^320)) * e_x107 + ((-(2:ℤ)^384)) * e_x109 + ((-(2:ℤ)^448)) * e_x111 + ((-(2:ℤ)^512)) * e_x113 + ((-(2:ℤ)^192)) * e_d_x116 + ((-(2:ℤ)^256)) * e_x117 + ((-(2:ℤ)^320)) * e_x119 + ((-(2:ℤ)^384)) * e_x121 + ((-(2:ℤ)^448)) * e_x123 + ((-(2:ℤ)^512)) * e_x125 + ((-(2:ℤ)^576)) * e_x127 + ((-(2:ℤ)^256)) * e_d_x130 + ((-(2:ℤ)^320)) * e_x131 + ((-(2:ℤ)^384)) * e_x133 + ((-(2:ℤ)^448)) * e_x135 + ((-(2:ℤ)^512)) * e_x137 + ((-(2:ℤ)^576)) * e_x139 + ((-(2:ℤ)^640)) * e_x141 + ((-(2:ℤ)^320)) * e_d_x144 + ((-(2:ℤ)^384)) * e_x145 + ((-(2:ℤ)^448)) * e_x147 + ((-(2:ℤ)^512)) * e_x149 + ((-(2:ℤ)^576)) * e_x151 + ((-(2:ℤ)^640)) * e_x153 + ((-(2:ℤ)^704)) * e_x155
  have n_i18 : i18.val + i12.val + 1 = 2^64 := by rw [h_i18]; exact not_val i12
  have n_i19 : i19.val + i13.val + 1 = 2^64 := by rw [h_i19]; exact not_val i13
  have n_i20 : i20.val + i14.val + 1 = 2^64 := by rw [h_i20]; exact not_val i14
  have n_i21 : i21.val + i15.val + 1 = 2^64 := by rw [h_i21]; exact not_val i15
  have n_i22 : i22.val + i16.val + 1 = 2^64 := by rw [h_i22]; exact not_val i16
  have n_i23 : i23.val + i17.val + 1 = 2^64 := by rw [h_i23]; exact not_val i17
  have s3 : x157.val + 2^64 * x159.val + 2^128 * x161.val + 2^192 * x163.val + 2^256 * x165.val + 2^320 * x167.val + 2^384 * x168.val + val p = x145.val + 2^64 * x147.val + 2^128 * x149.val + 2^192 * x151.val + 2^256 * x153.val + 2^320 * x155.val + 2^384 := by
    rw [v_p]
    zify at n_i18 n_i19 n_i20 n_i21 n_i22 n_i23 e_x157 e_x159 e_x161 e_x163 e_x165 e_x167 ⊢
    linear_combination n_i18 + e_x157 + ((2:ℤ)^64) * n_i19 + ((2:ℤ)^64) * e_x159 + ((2:ℤ)^128) * n_i20 + ((2:ℤ)^128) * e_x161 + ((2:ℤ)^192) * n_i21 + ((2:ℤ)^192) * e_x163 + ((2:ℤ)^256) * n_i22 + ((2:ℤ)^256) * e_x165 + ((2:ℤ)^320) * n_i23 + ((2:ℤ)^320) * e_x167
  have h169 : d_x169.val + 2^64 * x169.val = x156.val + 18446744073709551615 + x168.val := by
    simpa only [u64_max_val, u64_rmax] using e_d_x169
  have hP : val p < 2^384 := by
    have := val_lt p; simpa using this
  simp only [z_d_x74, z_d_x88, z_d_x102, z_d_x116, z_d_x130, z_d_x144, mul_zero, add_zero] at ident
  rw [← v_a, ← v_b, ← v_p] at ident
  have hT := below_two_p (val a) (val b) (val p) _ _ ha (by have := val_lt b; simpa using this) (sum6_lt _ _ _ _ _ _) ident.symm
  rw [val_make6, val_make6] at hr
  have hrv := final_reduce (val p) _ _ _ _ _ _ _ x170 hP hT (sum6_lt _ _ _ _ _ _)
    (sum6_lt _ _ _ _ _ _) b_x168 s3 (u64_lt _) h169 m2_x170 hr
  refine ⟨by rw [hrv]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha), ?_⟩
  rw [hrv]
  exact mont_congr _ _ _ _ _ _ ident.symm

end ecc_field
