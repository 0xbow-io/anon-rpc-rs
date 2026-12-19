/-
`mont6::square` of `src/mont6.rs`, proven on the extracted code for every input. Written by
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
/-- `mont6::square`: `a^2 R^-1 mod p` for `a` below `p`. -/
theorem mont6_square_spec (a p : Array Std.U64 6#usize) (inv : Std.U64) (hinv : NegInv (val p) inv)
    (ha : val a < val p) :
    mont6.square a p inv ⦃ r => val r < val p ∧ val r * 2^384 % val p = val a * val a % val p ⦄ := by
  unfold mont6.square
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
  step as ⟨x17, x18, e_x17⟩
  step as ⟨x19, x20, e_x19⟩
  step as ⟨x21, x22, e_x21⟩
  step as ⟨x23, x24, e_x23⟩
  step as ⟨x25, x26, e_x25⟩
  step as ⟨x27, x28, e_x27⟩
  step as ⟨x29, x30, e_x29⟩
  step as ⟨x31, h_x31, _⟩
  step as ⟨i6, h_i6, _⟩
  step as ⟨i7, h_i7, _⟩
  step as ⟨x32, h_x32, _⟩
  step as ⟨i8, h_i8, _⟩
  step as ⟨i9, h_i9, _⟩
  step as ⟨x33, h_x33, _⟩
  step as ⟨i10, h_i10, _⟩
  step as ⟨i11, h_i11, _⟩
  step as ⟨x34, h_x34, _⟩
  step as ⟨i12, h_i12, _⟩
  step as ⟨i13, h_i13, _⟩
  step as ⟨x35, h_x35, _⟩
  step as ⟨i14, h_i14, _⟩
  step as ⟨i15, h_i15, _⟩
  step as ⟨x36, h_x36, _⟩
  step as ⟨i16, h_i16, _⟩
  step as ⟨i17, h_i17, _⟩
  step as ⟨x37, h_x37, _⟩
  step as ⟨i18, h_i18, _⟩
  step as ⟨i19, h_i19, _⟩
  step as ⟨x38, h_x38, _⟩
  step as ⟨i20, h_i20, _⟩
  step as ⟨i21, h_i21, _⟩
  step as ⟨x39, h_x39, _⟩
  step as ⟨i22, h_i22, _⟩
  step as ⟨i23, h_i23, _⟩
  step as ⟨x40, h_x40, _⟩
  step as ⟨x41, h_x41, _⟩
  step as ⟨x42, x43, e_x42⟩
  step as ⟨x44, x45, e_x44, b_x45⟩
  step as ⟨x46, x47, e_x46⟩
  step as ⟨x48, x49, e_x48, b_x49⟩
  step as ⟨x50, x51, e_x50⟩
  step as ⟨x52, x53, e_x52, b_x53⟩
  step as ⟨x54, x55, e_x54⟩
  step as ⟨x56, x57, e_x56, b_x57⟩
  step as ⟨x58, x59, e_x58⟩
  step as ⟨x60, x61, e_x60, b_x61⟩
  step as ⟨x62, x63, e_x62⟩
  step as ⟨x64, h_x64⟩
  step as ⟨x65, h_x65⟩
  step as ⟨i24, h_i24⟩
  step as ⟨d_x66, x66, e_d_x66⟩
  step as ⟨i25, h_i25⟩
  step as ⟨x67, x68, e_x67⟩
  step as ⟨i26, h_i26⟩
  step as ⟨x69, x70, e_x69⟩
  step as ⟨i27, h_i27⟩
  step as ⟨x71, x72, e_x71⟩
  step as ⟨i28, h_i28⟩
  step as ⟨x73, x74, e_x73⟩
  step as ⟨i29, h_i29⟩
  step as ⟨x75, x76, e_x75⟩
  step as ⟨x77, x78, e_x77, b_x78⟩
  step as ⟨x79, h_x79⟩
  step as ⟨d_x80, x80, e_d_x80⟩
  step as ⟨x81, x82, e_x81⟩
  step as ⟨x83, x84, e_x83⟩
  step as ⟨x85, x86, e_x85⟩
  step as ⟨x87, x88, e_x87⟩
  step as ⟨x89, x90, e_x89⟩
  step as ⟨x91, x92, e_x91, b_x92⟩
  step as ⟨x93, h_x93⟩
  step as ⟨d_x94, x94, e_d_x94⟩
  step as ⟨x95, x96, e_x95⟩
  step as ⟨x97, x98, e_x97⟩
  step as ⟨x99, x100, e_x99⟩
  step as ⟨x101, x102, e_x101⟩
  step as ⟨x103, x104, e_x103⟩
  step as ⟨x105, x106, e_x105, b_x106⟩
  step as ⟨x107, h_x107⟩
  step as ⟨d_x108, x108, e_d_x108⟩
  step as ⟨x109, x110, e_x109⟩
  step as ⟨x111, x112, e_x111⟩
  step as ⟨x113, x114, e_x113⟩
  step as ⟨x115, x116, e_x115⟩
  step as ⟨x117, x118, e_x117⟩
  step as ⟨x119, x120, e_x119, b_x120⟩
  step as ⟨x121, h_x121⟩
  step as ⟨d_x122, x122, e_d_x122⟩
  step as ⟨x123, x124, e_x123⟩
  step as ⟨x125, x126, e_x125⟩
  step as ⟨x127, x128, e_x127⟩
  step as ⟨x129, x130, e_x129⟩
  step as ⟨x131, x132, e_x131⟩
  step as ⟨x133, x134, e_x133, b_x134⟩
  step as ⟨x135, h_x135⟩
  step as ⟨d_x136, x136, e_d_x136⟩
  step as ⟨x137, x138, e_x137⟩
  step as ⟨x139, x140, e_x139⟩
  step as ⟨x141, x142, e_x141⟩
  step as ⟨x143, x144, e_x143⟩
  step as ⟨x145, x146, e_x145⟩
  step as ⟨x147, x148, e_x147, b_x148⟩
  step as ⟨i30, h_i30⟩
  step as ⟨x149, x150, e_x149, b_x150⟩
  step as ⟨i31, h_i31⟩
  step as ⟨x151, x152, e_x151, b_x152⟩
  step as ⟨i32, h_i32⟩
  step as ⟨x153, x154, e_x153, b_x154⟩
  step as ⟨i33, h_i33⟩
  step as ⟨x155, x156, e_x155, b_x156⟩
  step as ⟨i34, h_i34⟩
  step as ⟨x157, x158, e_x157, b_x158⟩
  step as ⟨i35, h_i35⟩
  step as ⟨x159, x160, e_x159, b_x160⟩
  step as ⟨d_x161, x161, e_d_x161, b_x161⟩
  have bit_x161 : x161.val ≤ 1 := b_x161
  step with mask_of_bit_spec x161 bit_x161 as ⟨x162, m1_x162, m2_x162⟩
  step with select_spec _ _ x162 m1_x162 as ⟨r, hr⟩
  have r_i : i.val = (a.val.getD 0 0#u64).val := read_limb a 0 (by decide) i h_i
  have r_i1 : i1.val = (a.val.getD 1 0#u64).val := read_limb a 1 (by decide) i1 h_i1
  have r_i2 : i2.val = (a.val.getD 2 0#u64).val := read_limb a 2 (by decide) i2 h_i2
  have r_i3 : i3.val = (a.val.getD 3 0#u64).val := read_limb a 3 (by decide) i3 h_i3
  have r_i4 : i4.val = (a.val.getD 4 0#u64).val := read_limb a 4 (by decide) i4 h_i4
  have r_i5 : i5.val = (a.val.getD 5 0#u64).val := read_limb a 5 (by decide) i5 h_i5
  have r_i24 : i24.val = (p.val.getD 0 0#u64).val := read_limb p 0 (by decide) i24 h_i24
  have r_i25 : i25.val = (p.val.getD 1 0#u64).val := read_limb p 1 (by decide) i25 h_i25
  have r_i26 : i26.val = (p.val.getD 2 0#u64).val := read_limb p 2 (by decide) i26 h_i26
  have r_i27 : i27.val = (p.val.getD 3 0#u64).val := read_limb p 3 (by decide) i27 h_i27
  have r_i28 : i28.val = (p.val.getD 4 0#u64).val := read_limb p 4 (by decide) i28 h_i28
  have r_i29 : i29.val = (p.val.getD 5 0#u64).val := read_limb p 5 (by decide) i29 h_i29
  have v_a : val a = i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val + 2^256 * i4.val + 2^320 * i5.val := by rw [val_six, ← r_i, ← r_i1, ← r_i2, ← r_i3, ← r_i4, ← r_i5]
  have v_p : val p = i24.val + 2^64 * i25.val + 2^128 * i26.val + 2^192 * i27.val + 2^256 * i28.val + 2^320 * i29.val := by rw [val_six, ← r_i24, ← r_i25, ← r_i26, ← r_i27, ← r_i28, ← r_i29]
  have hinv0 : (i24.val * inv.val + 1) % 2^64 = 0 := by rw [r_i24]; exact neg_inv_word p inv (by decide) hinv
  have z_d_x66 : d_x66.val = 0 := dropped_zero d_x66 x66 x42 x65 i24 inv hinv0 h_x65 e_d_x66
  have z_d_x80 : d_x80.val = 0 := dropped_zero d_x80 x80 x67 x79 i24 inv hinv0 h_x79 e_d_x80
  have z_d_x94 : d_x94.val = 0 := dropped_zero d_x94 x94 x81 x93 i24 inv hinv0 h_x93 e_d_x94
  have z_d_x108 : d_x108.val = 0 := dropped_zero d_x108 x108 x95 x107 i24 inv hinv0 h_x107 e_d_x108
  have z_d_x122 : d_x122.val = 0 := dropped_zero d_x122 x122 x109 x121 i24 inv hinv0 h_x121 e_d_x122
  have z_d_x136 : d_x136.val = 0 := dropped_zero d_x136 x136 x123 x135 i24 inv hinv0 h_x135 e_d_x136
  have dbl_x32 : x32.val + 2^64 * i9.val = 2 * x3.val + i7.val := by rw [h_x32, UScalar.val_or, h_i6, h_i7, h_i9]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x33 : x33.val + 2^64 * i11.val = 2 * x11.val + i9.val := by rw [h_x33, UScalar.val_or, h_i8, h_i9, h_i11]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x34 : x34.val + 2^64 * i13.val = 2 * x13.val + i11.val := by rw [h_x34, UScalar.val_or, h_i10, h_i11, h_i13]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x35 : x35.val + 2^64 * i15.val = 2 * x19.val + i13.val := by rw [h_x35, UScalar.val_or, h_i12, h_i13, h_i15]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x36 : x36.val + 2^64 * i17.val = 2 * x21.val + i15.val := by rw [h_x36, UScalar.val_or, h_i14, h_i15, h_i17]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x37 : x37.val + 2^64 * i19.val = 2 * x25.val + i17.val := by rw [h_x37, UScalar.val_or, h_i16, h_i17, h_i19]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x38 : x38.val + 2^64 * i21.val = 2 * x27.val + i19.val := by rw [h_x38, UScalar.val_or, h_i18, h_i19, h_i21]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x39 : x39.val + 2^64 * i23.val = 2 * x29.val + i21.val := by rw [h_x39, UScalar.val_or, h_i20, h_i21, h_i23]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x40 : x40.val + 2^64 * x41.val = 2 * x30.val + i23.val := by rw [h_x40, UScalar.val_or, h_i22, h_i23, h_x41]; exact shl_or _ _ (u64_lt _) (u64_lt _)
  have dbl_x31 : x31.val + 2^64 * i7.val = 2 * x1.val := by rw [h_x31, h_i7]; exact shl_one _ (u64_lt _)
  have isq : (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val + 2^256 * i4.val + 2^320 * i5.val) * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val + 2^256 * i4.val + 2^320 * i5.val) = x42.val + 2^64 * x44.val + 2^128 * x46.val + 2^192 * x48.val + 2^256 * x50.val + 2^320 * x52.val + 2^384 * x54.val + 2^448 * x56.val + 2^512 * x58.val + 2^576 * x60.val + 2^640 * x62.val + 2^704 * (x41.val + x63.val) := by
    zify at e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 e_x13 e_x15 e_x17 e_x19 e_x21 e_x23 e_x25 e_x27 e_x29 dbl_x31 dbl_x32 dbl_x33 dbl_x34 dbl_x35 dbl_x36 dbl_x37 dbl_x38 dbl_x39 dbl_x40 e_x42 e_x44 e_x46 e_x48 e_x50 e_x52 e_x54 e_x56 e_x58 e_x60 e_x62 ⊢
    linear_combination ((-(2:ℤ)^65)) * e_x1 + ((-(2:ℤ)^129)) * e_x3 + ((-(2:ℤ)^193)) * e_x5 + ((-(2:ℤ)^257)) * e_x7 + ((-(2:ℤ)^321)) * e_x9 + ((-(2:ℤ)^193)) * e_x11 + ((-(2:ℤ)^257)) * e_x13 + ((-(2:ℤ)^321)) * e_x15 + ((-(2:ℤ)^385)) * e_x17 + ((-(2:ℤ)^321)) * e_x19 + ((-(2:ℤ)^385)) * e_x21 + ((-(2:ℤ)^449)) * e_x23 + ((-(2:ℤ)^449)) * e_x25 + ((-(2:ℤ)^513)) * e_x27 + ((-(2:ℤ)^577)) * e_x29 + ((-(2:ℤ)^64)) * dbl_x31 + ((-(2:ℤ)^128)) * dbl_x32 + ((-(2:ℤ)^192)) * dbl_x33 + ((-(2:ℤ)^256)) * dbl_x34 + ((-(2:ℤ)^320)) * dbl_x35 + ((-(2:ℤ)^384)) * dbl_x36 + ((-(2:ℤ)^448)) * dbl_x37 + ((-(2:ℤ)^512)) * dbl_x38 + ((-(2:ℤ)^576)) * dbl_x39 + ((-(2:ℤ)^640)) * dbl_x40 + ((-(1:ℤ))) * e_x42 + ((-(2:ℤ)^64)) * e_x44 + ((-(2:ℤ)^128)) * e_x46 + ((-(2:ℤ)^192)) * e_x48 + ((-(2:ℤ)^256)) * e_x50 + ((-(2:ℤ)^320)) * e_x52 + ((-(2:ℤ)^384)) * e_x54 + ((-(2:ℤ)^448)) * e_x56 + ((-(2:ℤ)^512)) * e_x58 + ((-(2:ℤ)^576)) * e_x60 + ((-(2:ℤ)^640)) * e_x62
  have nw : x41.val + x63.val < 2^64 := by
    have hA : val a < 2^384 := by have := val_lt a; simpa using this
    have := Nat.mul_lt_mul'' hA hA
    rw [v_a, isq] at this
    exact nowrap _ _ 704 (this.trans_eq (by norm_num))
  have w_x64 : x64.val = x41.val + x63.val := by rw [h_x64]; exact wrapping_add_small _ _ nw
  have ident : (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val + 2^256 * i4.val + 2^320 * i5.val) * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val + 2^256 * i4.val + 2^320 * i5.val) + (x65.val + 2^64 * x79.val + 2^128 * x93.val + 2^192 * x107.val + 2^256 * x121.val + 2^320 * x135.val) * (i24.val + 2^64 * i25.val + 2^128 * i26.val + 2^192 * i27.val + 2^256 * i28.val + 2^320 * i29.val) = 2^384 * (x137.val + 2^64 * x139.val + 2^128 * x141.val + 2^192 * x143.val + 2^256 * x145.val + 2^320 * x147.val + 2^384 * x148.val) + (d_x66.val + 2^64 * d_x80.val + 2^128 * d_x94.val + 2^192 * d_x108.val + 2^256 * d_x122.val + 2^320 * d_x136.val) := by
    zify at e_x1 e_x3 e_x5 e_x7 e_x9 e_x11 e_x13 e_x15 e_x17 e_x19 e_x21 e_x23 e_x25 e_x27 e_x29 dbl_x31 dbl_x32 dbl_x33 dbl_x34 dbl_x35 dbl_x36 dbl_x37 dbl_x38 dbl_x39 dbl_x40 e_x42 e_x44 e_x46 e_x48 e_x50 e_x52 e_x54 e_x56 e_x58 e_x60 e_x62 w_x64 e_d_x66 e_x67 e_x69 e_x71 e_x73 e_x75 e_x77 e_d_x80 e_x81 e_x83 e_x85 e_x87 e_x89 e_x91 e_d_x94 e_x95 e_x97 e_x99 e_x101 e_x103 e_x105 e_d_x108 e_x109 e_x111 e_x113 e_x115 e_x117 e_x119 e_d_x122 e_x123 e_x125 e_x127 e_x129 e_x131 e_x133 e_d_x136 e_x137 e_x139 e_x141 e_x143 e_x145 e_x147 ⊢
    linear_combination ((-(2:ℤ)^65)) * e_x1 + ((-(2:ℤ)^129)) * e_x3 + ((-(2:ℤ)^193)) * e_x5 + ((-(2:ℤ)^257)) * e_x7 + ((-(2:ℤ)^321)) * e_x9 + ((-(2:ℤ)^193)) * e_x11 + ((-(2:ℤ)^257)) * e_x13 + ((-(2:ℤ)^321)) * e_x15 + ((-(2:ℤ)^385)) * e_x17 + ((-(2:ℤ)^321)) * e_x19 + ((-(2:ℤ)^385)) * e_x21 + ((-(2:ℤ)^449)) * e_x23 + ((-(2:ℤ)^449)) * e_x25 + ((-(2:ℤ)^513)) * e_x27 + ((-(2:ℤ)^577)) * e_x29 + ((-(2:ℤ)^64)) * dbl_x31 + ((-(2:ℤ)^128)) * dbl_x32 + ((-(2:ℤ)^192)) * dbl_x33 + ((-(2:ℤ)^256)) * dbl_x34 + ((-(2:ℤ)^320)) * dbl_x35 + ((-(2:ℤ)^384)) * dbl_x36 + ((-(2:ℤ)^448)) * dbl_x37 + ((-(2:ℤ)^512)) * dbl_x38 + ((-(2:ℤ)^576)) * dbl_x39 + ((-(2:ℤ)^640)) * dbl_x40 + ((-(1:ℤ))) * e_x42 + ((-(2:ℤ)^64)) * e_x44 + ((-(2:ℤ)^128)) * e_x46 + ((-(2:ℤ)^192)) * e_x48 + ((-(2:ℤ)^256)) * e_x50 + ((-(2:ℤ)^320)) * e_x52 + ((-(2:ℤ)^384)) * e_x54 + ((-(2:ℤ)^448)) * e_x56 + ((-(2:ℤ)^512)) * e_x58 + ((-(2:ℤ)^576)) * e_x60 + ((-(2:ℤ)^640)) * e_x62 + ((-(2:ℤ)^704)) * w_x64 + ((-(1:ℤ))) * e_d_x66 + ((-(2:ℤ)^64)) * e_x67 + ((-(2:ℤ)^128)) * e_x69 + ((-(2:ℤ)^192)) * e_x71 + ((-(2:ℤ)^256)) * e_x73 + ((-(2:ℤ)^320)) * e_x75 + ((-(2:ℤ)^384)) * e_x77 + ((-(2:ℤ)^64)) * e_d_x80 + ((-(2:ℤ)^128)) * e_x81 + ((-(2:ℤ)^192)) * e_x83 + ((-(2:ℤ)^256)) * e_x85 + ((-(2:ℤ)^320)) * e_x87 + ((-(2:ℤ)^384)) * e_x89 + ((-(2:ℤ)^448)) * e_x91 + ((-(2:ℤ)^128)) * e_d_x94 + ((-(2:ℤ)^192)) * e_x95 + ((-(2:ℤ)^256)) * e_x97 + ((-(2:ℤ)^320)) * e_x99 + ((-(2:ℤ)^384)) * e_x101 + ((-(2:ℤ)^448)) * e_x103 + ((-(2:ℤ)^512)) * e_x105 + ((-(2:ℤ)^192)) * e_d_x108 + ((-(2:ℤ)^256)) * e_x109 + ((-(2:ℤ)^320)) * e_x111 + ((-(2:ℤ)^384)) * e_x113 + ((-(2:ℤ)^448)) * e_x115 + ((-(2:ℤ)^512)) * e_x117 + ((-(2:ℤ)^576)) * e_x119 + ((-(2:ℤ)^256)) * e_d_x122 + ((-(2:ℤ)^320)) * e_x123 + ((-(2:ℤ)^384)) * e_x125 + ((-(2:ℤ)^448)) * e_x127 + ((-(2:ℤ)^512)) * e_x129 + ((-(2:ℤ)^576)) * e_x131 + ((-(2:ℤ)^640)) * e_x133 + ((-(2:ℤ)^320)) * e_d_x136 + ((-(2:ℤ)^384)) * e_x137 + ((-(2:ℤ)^448)) * e_x139 + ((-(2:ℤ)^512)) * e_x141 + ((-(2:ℤ)^576)) * e_x143 + ((-(2:ℤ)^640)) * e_x145 + ((-(2:ℤ)^704)) * e_x147
  have n_i30 : i30.val + i24.val + 1 = 2^64 := by rw [h_i30]; exact not_val i24
  have n_i31 : i31.val + i25.val + 1 = 2^64 := by rw [h_i31]; exact not_val i25
  have n_i32 : i32.val + i26.val + 1 = 2^64 := by rw [h_i32]; exact not_val i26
  have n_i33 : i33.val + i27.val + 1 = 2^64 := by rw [h_i33]; exact not_val i27
  have n_i34 : i34.val + i28.val + 1 = 2^64 := by rw [h_i34]; exact not_val i28
  have n_i35 : i35.val + i29.val + 1 = 2^64 := by rw [h_i35]; exact not_val i29
  have s3 : x149.val + 2^64 * x151.val + 2^128 * x153.val + 2^192 * x155.val + 2^256 * x157.val + 2^320 * x159.val + 2^384 * x160.val + val p = x137.val + 2^64 * x139.val + 2^128 * x141.val + 2^192 * x143.val + 2^256 * x145.val + 2^320 * x147.val + 2^384 := by
    rw [v_p]
    zify at n_i30 n_i31 n_i32 n_i33 n_i34 n_i35 e_x149 e_x151 e_x153 e_x155 e_x157 e_x159 ⊢
    linear_combination n_i30 + e_x149 + ((2:ℤ)^64) * n_i31 + ((2:ℤ)^64) * e_x151 + ((2:ℤ)^128) * n_i32 + ((2:ℤ)^128) * e_x153 + ((2:ℤ)^192) * n_i33 + ((2:ℤ)^192) * e_x155 + ((2:ℤ)^256) * n_i34 + ((2:ℤ)^256) * e_x157 + ((2:ℤ)^320) * n_i35 + ((2:ℤ)^320) * e_x159
  have h169 : d_x161.val + 2^64 * x161.val = x148.val + 18446744073709551615 + x160.val := by
    simpa only [u64_max_val, u64_rmax] using e_d_x161
  have hP : val p < 2^384 := by
    have := val_lt p; simpa using this
  simp only [z_d_x66, z_d_x80, z_d_x94, z_d_x108, z_d_x122, z_d_x136, mul_zero, add_zero] at ident
  rw [← v_a, ← v_p] at ident
  have hT := below_two_p (val a) (val a) (val p) _ _ ha (ha.trans hP) (sum6_lt _ _ _ _ _ _) ident.symm
  rw [val_make6, val_make6] at hr
  have hrv := final_reduce (val p) _ _ _ _ _ _ _ x162 hP hT (sum6_lt _ _ _ _ _ _)
    (sum6_lt _ _ _ _ _ _) b_x160 s3 (u64_lt _) h169 m2_x162 hr
  refine ⟨by rw [hrv]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha), ?_⟩
  rw [hrv]
  exact mont_congr _ _ _ _ _ _ ident.symm

end ecc_field
