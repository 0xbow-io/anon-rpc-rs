/-
`src/vartime/field.rs`: the variable-time verifier's base field, four 64-bit limbs in Montgomery
form reduced with the shape of P-256's prime. Each operation keeps its result below `p` and is the
operation of `F_p` on the values `a R⁻¹` its limbs stand for.
-/
import EccP256.Funs
import EccField.Proofs.MontBase
import EccP256.Proofs.Curve

open Aeneas Aeneas.Std Result WP
open _root_.ecc_field (val limbSum val_four val_make4 read_limb4 u64_lt getElem_eq_getD)

namespace ecc_p256.vartime.field

set_option exponentiation.threshold 1024

@[step] theorem add_carry_spec (a b : Std.U64) (c : Bool) :
    add_carry a b c ⦃ r => r.1.val + 2^64 * r.2.toNat = a.val + b.val + c.toNat ⦄ := by
  unfold add_carry
  step*
  have hs : U64.size = 2^64 := _root_.ecc_field.u64_size_eq
  have hm : UScalar.max UScalarTy.U64 = 2^64 - 1 := by scalar_tac
  have := u64_lt a; have := u64_lt b; have := u64_lt sum; have := u64_lt sum1
  have hi : i.val ≤ 1 := by rw [i_post]; exact Bool.toNat_le c
  rw [hm] at sum_post sum1_post
  rw [hs] at sum_post sum1_post
  split_ifs at sum_post sum1_post with h1 h2 h2 <;> obtain ⟨e1, rfl⟩ := sum_post <;>
    obtain ⟨e2, rfl⟩ := sum1_post <;> simp <;> omega

@[step] theorem sub_borrow_spec (a b : Std.U64) (c : Bool) :
    sub_borrow a b c ⦃ r => r.1.val + b.val + c.toNat = a.val + 2^64 * r.2.toNat ⦄ := by
  unfold sub_borrow
  step*
  have hs : U64.size = 2^64 := _root_.ecc_field.u64_size_eq
  have hi : i.val ≤ 1 := by rw [i_post]; exact Bool.toNat_le c
  have := u64_lt a; have := u64_lt b; have := u64_lt difference; have := u64_lt difference1
  rw [hs] at difference_post difference1_post
  split_ifs at difference_post difference1_post with h1 h2 h2 <;>
    obtain ⟨e1, rfl⟩ := difference_post <;> obtain ⟨e2, rfl⟩ := difference1_post <;> simp <;> omega

@[step] theorem wide_mul_spec (a b : Std.U64) :
    wide_mul a b ⦃ r => r.1.val + 2^64 * r.2.val = a.val * b.val ⦄ := by
  unfold wide_mul
  step*

theorem val_five (a : Array Std.U64 5#usize) :
    val a = (a.val.getD 0 0#u64).val + 2^64 * (a.val.getD 1 0#u64).val
      + 2^128 * (a.val.getD 2 0#u64).val + 2^192 * (a.val.getD 3 0#u64).val
      + 2^256 * (a.val.getD 4 0#u64).val := by
  unfold val
  simp only [show (5#usize).val = 5 by rfl, _root_.ecc_field.limbSum_succ,
    _root_.ecc_field.limbSum_zero]
  ring

theorem val_make5 (x0 x1 x2 x3 x4 : Std.U64) (h : [x0, x1, x2, x3, x4].length = (5#usize).val) :
    val (Array.make 5#usize [x0, x1, x2, x3, x4] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val := by
  rw [val_five]
  simp [Array.make]

theorem val_eight (a : Array Std.U64 8#usize) :
    val a = (a.val.getD 0 0#u64).val + 2^64 * (a.val.getD 1 0#u64).val
      + 2^128 * (a.val.getD 2 0#u64).val + 2^192 * (a.val.getD 3 0#u64).val
      + 2^256 * (a.val.getD 4 0#u64).val + 2^320 * (a.val.getD 5 0#u64).val
      + 2^384 * (a.val.getD 6 0#u64).val + 2^448 * (a.val.getD 7 0#u64).val := by
  unfold val
  simp only [show (8#usize).val = 8 by rfl, _root_.ecc_field.limbSum_succ,
    _root_.ecc_field.limbSum_zero]
  ring

theorem val_make8 (x0 x1 x2 x3 x4 x5 x6 x7 : Std.U64)
    (h : [x0, x1, x2, x3, x4, x5, x6, x7].length = (8#usize).val) :
    val (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val
        + 2^320 * x5.val + 2^384 * x6.val + 2^448 * x7.val := by
  rw [val_eight]
  simp [Array.make]

@[step] theorem row_spec (w : Std.U64) (b : Array Std.U64 4#usize) :
    row w b ⦃ r => val r = w.val * val b ⦄ := by
  unfold row
  step*
  rename_i c4
  have r0 := read_limb4 b 0 (by decide) i i_post
  have r1' := read_limb4 b 1 (by decide) i1 i1_post
  have r2' := read_limb4 b 2 (by decide) i2 i2_post
  have r3' := read_limb4 b 3 (by decide) i3 i3_post
  rw [val_make5, val_four, ← r0, ← r1', ← r2', ← r3']
  simp only [Bool.toNat_false, add_zero] at r1_post r4_post
  have e : l0.val + 2^64 * r1.val + 2^128 * r2.val + 2^192 * r3.val + 2^256 * r4.val
      + 2^320 * c4.toNat = w.val * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) := by
    zify at l0_post l1_post l2_post l3_post r1_post r2_post r3_post r4_post ⊢
    linear_combination l0_post + 2^64 * l1_post + 2^128 * l2_post + 2^192 * l3_post
      + 2^64 * r1_post + 2^128 * r2_post + 2^192 * r3_post + 2^256 * r4_post
  have hw := u64_lt w
  have hB : i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val < 2^256 := by
    have := u64_lt i; have := u64_lt i1; have := u64_lt i2; have := u64_lt i3; omega
  have hlt : w.val * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) < 2^320 := by
    calc _ < 2^64 * 2^256 := Nat.mul_lt_mul'' hw hB
      _ = 2^320 := by norm_num
  have hc : c4.toNat = 0 := by
    have := Bool.toNat_le c4
    rcases Nat.lt_or_ge c4.toNat 1 with h | h
    · omega
    · exfalso
      have : 2^320 ≤ 2^320 * c4.toNat := Nat.le_mul_of_pos_right _ h
      omega
  rw [hc] at e
  omega

theorem val4_reads (a : Array Std.U64 4#usize) (x0 x1 x2 x3 : Std.U64)
    (h0 : x0 = a.val[0]'(by simp)) (h1 : x1 = a.val[1]'(by simp))
    (h2 : x2 = a.val[2]'(by simp)) (h3 : x3 = a.val[3]'(by simp)) :
    val a = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val := by
  rw [val_four, h0, h1, h2, h3]
  simp only [getElem_eq_getD]

theorem val5_reads (a : Array Std.U64 5#usize) (x0 x1 x2 x3 x4 : Std.U64)
    (h0 : x0 = a.val[0]'(by simp)) (h1 : x1 = a.val[1]'(by simp))
    (h2 : x2 = a.val[2]'(by simp)) (h3 : x3 = a.val[3]'(by simp))
    (h4 : x4 = a.val[4]'(by simp)) :
    val a = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val := by
  rw [val_five, h0, h1, h2, h3, h4]
  simp only [getElem_eq_getD]

theorem drop_carry (v c bound : Nat) (hc : c ≤ 1) (h : v + bound * c < bound) : c = 0 := by
  rcases Nat.lt_or_ge c 1 with h1 | h1
  · omega
  · have : bound ≤ bound * c := Nat.le_mul_of_pos_right _ h1
    omega

@[step] theorem add_row_spec (low : Array Std.U64 4#usize) (w : Std.U64) (b : Array Std.U64 4#usize) :
    add_row low w b ⦃ r => val r = val low + w.val * val b ⦄ := by
  unfold add_row
  step*
  rename_i c5
  have vl := val4_reads low i i2 i4 i6 i_post i2_post i4_post i6_post
  have vn := val5_reads next i1 i3 i5 i7 i8 i1_post i3_post i5_post i7_post i8_post
  rw [val_make5, vl, ← next_post, vn]
  simp only [Bool.toNat_false, add_zero] at w0_post w4_post
  have e : w0.val + 2^64 * w1.val + 2^128 * w2.val + 2^192 * w3.val + 2^256 * w4.val
      + 2^320 * c5.toNat = (i.val + 2^64 * i2.val + 2^128 * i4.val + 2^192 * i6.val)
        + (i1.val + 2^64 * i3.val + 2^128 * i5.val + 2^192 * i7.val + 2^256 * i8.val) := by
    zify at w0_post w1_post w2_post w3_post w4_post ⊢
    linear_combination w0_post + 2^64 * w1_post + 2^128 * w2_post + 2^192 * w3_post
      + 2^256 * w4_post
  have hB := _root_.ecc_field.val_lt b
  have hw := u64_lt w
  have hlow : i.val + 2^64 * i2.val + 2^128 * i4.val + 2^192 * i6.val < 2^256 := by
    have := u64_lt i; have := u64_lt i2; have := u64_lt i4; have := u64_lt i6; omega
  have hprod : w.val * val b + 2^256 ≤ 2^320 := by
    have h1 : w.val * val b ≤ (2^64 - 1) * (2^256 - 1) :=
      Nat.mul_le_mul (by omega) (by simp at hB; omega)
    norm_num at h1 ⊢; omega
  rw [vn] at next_post
  have := drop_carry _ _ (2^320) (Bool.toNat_le c5) (by rw [e, next_post]; omega)
  rw [this] at e
  omega

@[step] theorem product_spec (a b : Array Std.U64 4#usize) :
    product a b ⦃ r => val r = val a * val b ⦄ := by
  unfold product
  step*
  have v0 := val5_reads r0 i16 i1 i2 i3 i4 i16_post i1_post i2_post i3_post i4_post
  have v1 := val5_reads r1 i17 i6 i7 i8 i9 i17_post i6_post i7_post i8_post i9_post
  have v2 := val5_reads r2 i18 i11 i12 i13 i14 i18_post i11_post i12_post i13_post i14_post
  have v3 := val5_reads r3 i19 i20 i21 i22 i23 i19_post i20_post i21_post i22_post i23_post
  have va := val4_reads a i i5 i10 i15 i_post i5_post i10_post i15_post
  rw [v0] at r0_post
  rw [v1, val_make4] at r1_post
  rw [v2, val_make4] at r2_post
  rw [v3, val_make4] at r3_post
  rw [val_make8, va]
  zify at r0_post r1_post r2_post r3_post ⊢
  linear_combination r0_post + 2^64 * r1_post + 2^128 * r2_post + 2^192 * r3_post

theorem wide_high_le (a b lo hi : Std.U64) (h : lo.val + 2^64 * hi.val = a.val * b.val) :
    hi.val ≤ 2^64 - 2 := by
  have ha := u64_lt a; have hb := u64_lt b
  have : a.val * b.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

@[step] theorem square_product_spec (a : Array Std.U64 4#usize) :
    square_product a ⦃ r => val r = val a * val a ⦄ := by
  unfold square_product
  step*
  rename_i dk4
  have hc4 : c4.val = h03.val + carry1.toNat := by
    have := wide_high_le _ _ _ _ l03_post; have := Bool.toNat_le carry1; omega
  have hc5 : c5.val = h13.val + carry3.toNat := by
    have := wide_high_le _ _ _ _ l13_post; have := Bool.toNat_le carry3; omega
  have hc6 : c6.val = h23.val + carry5.toNat := by
    have := wide_high_le _ _ _ _ l23_post; have := Bool.toNat_le carry5; omega
  simp only [Bool.toNat_false, add_zero] at c2_post c31_post c42_post x1_post
  have eC : 2^64 * l01.val + 2^128 * c2.val + 2^192 * c31.val + 2^256 * c42.val
      + 2^320 * c51.val + 2^384 * c6.val = 2^64 * (i.val * i1.val) + 2^128 * (i.val * i2.val)
        + 2^192 * (i.val * i3.val + i1.val * i2.val) + 2^256 * (i1.val * i3.val)
        + 2^320 * (i2.val * i3.val) := by
    zify at l01_post l02_post l03_post l12_post l13_post l23_post c2_post c3_post hc4 c31_post c41_post hc5 c42_post c51_post hc6 ⊢
    linear_combination 2^64 * l01_post + 2^128 * l02_post + 2^192 * l03_post
      + 2^192 * l12_post + 2^256 * l13_post + 2^320 * l23_post + 2^128 * c2_post
      + 2^192 * c3_post + 2^256 * hc4 + 2^192 * c31_post + 2^256 * c41_post + 2^320 * hc5
      + 2^256 * c42_post + 2^320 * c51_post + 2^384 * hc6
  have s0 := _root_.ecc_field.shl_one l01.val (u64_lt l01)
  have s1 := _root_.ecc_field.shl_or c2.val l01.val (u64_lt c2) (u64_lt l01)
  have s2 := _root_.ecc_field.shl_or c31.val c2.val (u64_lt c31) (u64_lt c2)
  have s3 := _root_.ecc_field.shl_or c42.val c31.val (u64_lt c42) (u64_lt c31)
  have s4 := _root_.ecc_field.shl_or c51.val c42.val (u64_lt c51) (u64_lt c42)
  have s5 := _root_.ecc_field.shl_or c6.val c51.val (u64_lt c6) (u64_lt c51)
  rw [UScalar.val_or, i5_post, i6_post] at i7_post
  rw [UScalar.val_or, i8_post, i9_post] at i10_post
  rw [UScalar.val_or, i11_post, i12_post] at i13_post
  rw [UScalar.val_or, i14_post, i15_post] at i16_post
  rw [UScalar.val_or, i17_post, i18_post] at i19_post
  rw [← i4_post] at s0
  rw [← i7_post] at s1
  rw [← i10_post] at s2
  rw [← i13_post] at s3
  rw [← i16_post] at s4
  rw [← i19_post] at s5
  generalize l01.val >>> 63 = t0 at s0 s1
  generalize c2.val >>> 63 = t1 at s1 s2
  generalize c31.val >>> 63 = t2 at s2 s3
  generalize c42.val >>> 63 = t3 at s3 s4
  generalize c51.val >>> 63 = t4 at s4 s5
  generalize c6.val >>> 63 = t5 at s5 i20_post
  have eD : i4.val + 2^64 * i7.val + 2^128 * i10.val + 2^192 * i13.val + 2^256 * i16.val
      + 2^320 * i19.val + 2^384 * i20.val = 2 * (l01.val + 2^64 * c2.val + 2^128 * c31.val
        + 2^192 * c42.val + 2^256 * c51.val + 2^320 * c6.val) := by
    zify at s0 s1 s2 s3 s4 s5 i20_post ⊢
    linear_combination s0 + 2^64 * s1 + 2^128 * s2 + 2^192 * s3 + 2^256 * s4 + 2^320 * s5
      + 2^384 * i20_post
  simp [Array.make] at i21_post i22_post i23_post i24_post i25_post i26_post i27_post
  subst i21_post i22_post i23_post i24_post i25_post i26_post i27_post
  have va := val4_reads a i i1 i2 i3 i_post i1_post i2_post i3_post
  rw [val_make8, va]
  have e : d0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val
      + 2^320 * x5.val + 2^384 * x6.val + 2^448 * x7.val + 2^512 * dk4.toNat
      = (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val)
        * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) := by
    zify at eC eD d0_post d1_post d2_post d3_post x1_post x2_post x3_post x4_post x5_post x6_post x7_post ⊢
    linear_combination 2 * eC + 2^64 * eD + d0_post + 2^128 * d1_post + 2^256 * d2_post
      + 2^384 * d3_post + 2^64 * x1_post + 2^128 * x2_post + 2^192 * x3_post
      + 2^256 * x4_post + 2^320 * x5_post + 2^384 * x6_post + 2^448 * x7_post
  have hA : i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val < 2^256 := by
    have := u64_lt i; have := u64_lt i1; have := u64_lt i2; have := u64_lt i3; omega
  have hsq : (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val)
      * (i.val + 2^64 * i1.val + 2^128 * i2.val + 2^192 * i3.val) < 2^512 := by
    calc _ < 2^256 * 2^256 := Nat.mul_lt_mul'' hA hA
      _ = 2^512 := by norm_num
  have := drop_carry _ _ (2^512) (Bool.toNat_le dk4) (by rw [e]; exact hsq)
  rw [this] at e
  omega

open Ecc.Spec

theorem P_TOP_eq : P_TOP = ok 18446744069414584321#u64 := by
  unfold P_TOP P
  rfl

theorem val_P : val P = P256.p := by
  unfold P
  rw [val_make4]
  rfl

theorem limbs_eq : LIMBS = 4#usize := by unfold LIMBS; rfl

/-- One fold of the reduction: `(low + m p) / 2^64` for the low limb `m`, which `p`'s low limb
`2^64 - 1` makes exact. -/
theorem fold_step (low : Array Std.U64 4#usize) (m : Std.U64) (hm : m = low.val[0]'(by simp))
    (w0 w1 w2 w3 top_low top_high i2 i4 i1 i3 i5 : Std.U64) (c0 c1 c2 c3 : Bool)
    (h_top : top_low.val + 2^64 * top_high.val = m.val * 18446744069414584321)
    (h_i2 : i2.val = m.val <<< 32 % U64.size) (h_i4 : i4.val = m.val >>> 32)
    (h_i1 : i1 = low.val[1]'(by simp)) (h_i3 : i3 = low.val[2]'(by simp))
    (h_i5 : i5 = low.val[3]'(by simp))
    (e0 : w0.val + 2^64 * c0.toNat = i1.val + i2.val + false.toNat)
    (e1 : w1.val + 2^64 * c1.toNat = i3.val + i4.val + c0.toNat)
    (e2 : w2.val + 2^64 * c2.toNat = i5.val + top_low.val + c1.toNat)
    (e3 : w3.val + 2^64 * c3.toNat = top_high.val + (0#u64 : Std.U64).val + c2.toNat) :
    2^64 * (w0.val + 2^64 * w1.val + 2^128 * w2.val + 2^192 * w3.val) = val low + m.val * P256.p := by
  have vl := val4_reads low m i1 i3 i5 hm h_i1 h_i3 h_i5
  have hm64 := u64_lt m
  have hsplit : i2.val + 2^64 * i4.val = 2^32 * m.val := by
    rw [h_i2, h_i4, _root_.ecc_field.u64_size_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have z : (0#u64 : Std.U64).val = 0 := rfl
  simp only [Bool.toNat_false, add_zero, z] at e0 e3
  have e : 2^64 * (w0.val + 2^64 * w1.val + 2^128 * w2.val + 2^192 * w3.val)
      + 2^320 * c3.toNat = val low + m.val * P256.p := by
    rw [vl]
    zify at h_top hsplit e0 e1 e2 e3 ⊢
    simp only [P256.p]
    linear_combination 2^192 * h_top + 2^64 * hsplit + 2^64 * e0 + 2^128 * e1 + 2^192 * e2 + 2^256 * e3
  have hlow := _root_.ecc_field.val_lt low
  have hP : P256.p + 2^192 < 2^256 := by decide
  have := drop_carry _ _ (2^320) (Bool.toNat_le c3) (by
    rw [e]
    have : m.val * P256.p ≤ (2^64 - 1) * P256.p := Nat.mul_le_mul_right _ (by omega)
    simp at hlow
    omega)
  rw [this] at e
  omega

@[step] theorem P_TOP_spec : P_TOP ⦃ x => x.val = 18446744069414584321 ⦄ := by
  rw [P_TOP_eq]; simp

theorem reduce_loop_spec (low : Array Std.U64 4#usize) (fold : Std.Usize) (W0 M : Nat)
    (hf : fold.val ≤ 4) (hM : M < 2^(64*fold.val))
    (hinv : 2^(64*fold.val) * val low = W0 + M * P256.p) :
    reduce_loop low fold ⦃ r => ∃ M', M' < 2^256 ∧ 2^256 * val r = W0 + M' * P256.p ⦄ := by
  unfold reduce_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ ∃ M, M < 2^(64*x.2.val) ∧
      2^(64*x.2.val) * val x.1 = W0 + M * P256.p)
  · rintro ⟨low, fold⟩ ⟨hf, M, hM, hinv⟩
    simp only at hf hM hinv ⊢
    unfold reduce_loop.body
    rw [limbs_eq]
    split
    · step*
      rename_i c3 _
      have hfs := fold_step low m m_post w0 w1 w2 w3 top_low top_high i2 i4 i1 i3 i5 carry carry1
        carry2 c3 (by rw [top_low_post, i_post]) i2_post i4_post i1_post i3_post i5_post w0_post
        w1_post w2_post w3_post
      refine ⟨by scalar_tac, ⟨M + 2^(64*fold.val) * m.val, ?_, ?_⟩, by scalar_tac⟩
      · have := u64_lt m
        rw [fold1_post, show 64 * (fold.val + 1) = 64 * fold.val + 64 by ring, pow_add]
        nlinarith
      · rw [val_make4, fold1_post, show 64 * (fold.val + 1) = 64 * fold.val + 64 by ring,
          pow_add, mul_assoc, hfs, mul_add, hinv]
        ring
    · have : fold.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hM hinv
      exact ⟨M, by simpa using hM, by simpa using hinv⟩
  · exact ⟨hf, M, hM, hinv⟩

theorem reduce_once_spec (value : Array Std.U64 4#usize) (top : Bool)
    (h : val value + 2^256 * top.toNat < 2 * P256.p) :
    reduce_once value top ⦃ r => val r = (val value + 2^256 * top.toNat) % P256.p ⦄ := by
  unfold reduce_once
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨r0, b0, r0_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨r1, b1, r1_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i5, i5_post⟩
  step as ⟨r2, b2, r2_post⟩
  step as ⟨i6, i6_post⟩
  step as ⟨i7, i7_post⟩
  step as ⟨r3, b3, r3_post⟩
  have vv := val4_reads value i i2 i4 i6 i_post i2_post i4_post i6_post
  have vp := val4_reads P i1 i3 i5 i7 i1_post i3_post i5_post i7_post
  rw [val_P] at vp
  simp only [Bool.toNat_false, add_zero] at r0_post
  have e : r0.val + 2^64 * r1.val + 2^128 * r2.val + 2^192 * r3.val + P256.p
      = val value + 2^256 * b3.toNat := by
    rw [vv, vp]
    zify at r0_post r1_post r2_post r3_post ⊢
    linear_combination r0_post + 2^64 * r1_post + 2^128 * r2_post + 2^192 * r3_post
  have hp : P256.p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff := rfl
  have := u64_lt r0; have := u64_lt r1; have := u64_lt r2; have := u64_lt r3
  have hv := _root_.ecc_field.val_lt value
  simp only [show 64 * (4#usize).val = 256 by rfl] at hv
  rw [hp] at e h
  rw [hp]
  cases b3 <;> cases top <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true,
    ↓reduceIte, WP.spec_ok, val_make4] at * <;> omega

theorem val8_reads (a : Array Std.U64 8#usize) (x0 x1 x2 x3 x4 x5 x6 x7 : Std.U64)
    (h0 : x0 = a.val[0]'(by simp)) (h1 : x1 = a.val[1]'(by simp))
    (h2 : x2 = a.val[2]'(by simp)) (h3 : x3 = a.val[3]'(by simp))
    (h4 : x4 = a.val[4]'(by simp)) (h5 : x5 = a.val[5]'(by simp))
    (h6 : x6 = a.val[6]'(by simp)) (h7 : x7 = a.val[7]'(by simp)) :
    val a = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val
      + 2^320 * x5.val + 2^384 * x6.val + 2^448 * x7.val := by
  rw [val_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [getElem_eq_getD]

theorem p_pos : 0 < P256.p := by decide

/-- `reduce`: Montgomery's reduction, `w R^-1 mod p` for `w` below `p R`. -/
@[step] theorem reduce_spec (wide : Array Std.U64 8#usize) (h : val wide < P256.p * 2^256) :
    reduce wide ⦃ r => val r < P256.p ∧ val r * 2^256 % P256.p = val wide % P256.p ⦄ := by
  unfold reduce
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step with reduce_loop_spec (Array.make 4#usize [i, i1, i2, i3] (by simp)) 0#usize (val (Array.make 4#usize [i, i1, i2, i3] (by simp))) 0
    (by simp) (by simp) (by simp) as ⟨low, M, hM, hlow⟩
  step*
  have vlow := val4_reads low i4 i6 i8 i10 i4_post i6_post i8_post i10_post
  have vw := val8_reads wide i i1 i2 i3 i5 i7 i9 i11 i_post i1_post i2_post i3_post i5_post
    i7_post i9_post i11_post
  simp only [Bool.toNat_false, add_zero] at s0_post
  rw [val_make4] at hlow
  have es : val (Array.make 4#usize [s0, s1, s2, s3] (by simp)) + 2^256 * carry3.toNat
      = val low + (i5.val + 2^64 * i7.val + 2^128 * i9.val + 2^192 * i11.val) := by
    rw [val_make4, vlow]
    zify at s0_post s1_post s2_post s3_post ⊢
    linear_combination s0_post + 2^64 * s1_post + 2^128 * s2_post + 2^192 * s3_post
  generalize hSdef : val (Array.make 4#usize [s0, s1, s2, s3] (by simp)) + 2^256 * carry3.toNat
    = S at es
  have hS : 2^256 * S = val wide + M * P256.p := by
    rw [es, mul_add, hlow, vw]; ring
  have hS2 : S < 2 * P256.p := by
    have : M * P256.p < 2^256 * P256.p := Nat.mul_lt_mul_of_pos_right hM p_pos
    nlinarith
  apply spec_mono (reduce_once_spec _ _ (by rw [hSdef]; exact hS2))
  intro r hr
  rw [hSdef] at hr
  refine ⟨by show val r < P256.p; rw [hr]; exact Nat.mod_lt _ p_pos, ?_⟩
  rw [hr, Nat.mod_mul_mod, mul_comm, hS, Nat.add_mul_mod_self_right]

theorem p_val : P256.p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff := rfl

theorem add_nat_spec (a b : Array Std.U64 4#usize) (ha : val a < P256.p) (hb : val b < P256.p) :
    add a b ⦃ r => val r = (val a + val b) % P256.p ⦄ := by
  unfold add
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨s0, c0, s0_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨s1, c1, s1_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i5, i5_post⟩
  step as ⟨s2, c2, s2_post⟩
  step as ⟨i6, i6_post⟩
  step as ⟨i7, i7_post⟩
  step as ⟨s3, c3, s3_post⟩
  have va := val4_reads a i i2 i4 i6 i_post i2_post i4_post i6_post
  have vb := val4_reads b i1 i3 i5 i7 i1_post i3_post i5_post i7_post
  simp only [Bool.toNat_false, add_zero] at s0_post
  have es : val (Array.make 4#usize [s0, s1, s2, s3] (by simp)) + 2^256 * c3.toNat
      = val a + val b := by
    rw [val_make4, va, vb]
    zify at s0_post s1_post s2_post s3_post ⊢
    linear_combination s0_post + 2^64 * s1_post + 2^128 * s2_post + 2^192 * s3_post
  apply spec_mono (reduce_once_spec _ _ (by rw [es]; omega))
  intro r hr
  rw [hr, es]

theorem sub_nat_spec (a b : Array Std.U64 4#usize) (ha : val a < P256.p) (hb : val b < P256.p) :
    sub a b ⦃ r => val r = (val a + P256.p - val b) % P256.p ⦄ := by
  unfold sub
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨d0, b0, d0_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨d1, b1, d1_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i5, i5_post⟩
  step as ⟨d2, b2, d2_post⟩
  step as ⟨i6, i6_post⟩
  step as ⟨i7, i7_post⟩
  step as ⟨d3, b3, d3_post⟩
  have va := val4_reads a i i2 i4 i6 i_post i2_post i4_post i6_post
  have vb := val4_reads b i1 i3 i5 i7 i1_post i3_post i5_post i7_post
  simp only [Bool.toNat_false, add_zero] at d0_post
  have ed : val (Array.make 4#usize [d0, d1, d2, d3] (by simp)) + val b
      = val a + 2^256 * b3.toNat := by
    rw [val_make4, va, vb]
    zify at d0_post d1_post d2_post d3_post ⊢
    linear_combination d0_post + 2^64 * d1_post + 2^128 * d2_post + 2^192 * d3_post
  have hd := _root_.ecc_field.val_lt (Array.make 4#usize [d0, d1, d2, d3] (by simp))
  simp only [show 64 * (4#usize).val = 256 by rfl] at hd
  split
  · rename_i hb3
    step as ⟨j0, j0_post⟩
    step as ⟨r0, e0, r0_post⟩
    step as ⟨j1, j1_post⟩
    step as ⟨r1, e1, r1_post⟩
    step as ⟨j2, j2_post⟩
    step as ⟨r2, e2, r2_post⟩
    step as ⟨j3, j3_post⟩
    step as ⟨r3, e4, r3_post⟩
    have vp := val4_reads P j0 j1 j2 j3 j0_post j1_post j2_post j3_post
    rw [val_P] at vp
    simp only [Bool.toNat_false, add_zero] at r0_post
    have er : val (Array.make 4#usize [r0, r1, r2, r3] (by simp)) + 2^256 * e4.toNat
        = val (Array.make 4#usize [d0, d1, d2, d3] (by simp)) + P256.p := by
      rw [val_make4, val_make4, vp]
      zify at r0_post r1_post r2_post r3_post ⊢
      linear_combination r0_post + 2^64 * r1_post + 2^128 * r2_post + 2^192 * r3_post
    have hr := _root_.ecc_field.val_lt (Array.make 4#usize [r0, r1, r2, r3] (by simp))
    simp only [show 64 * (4#usize).val = 256 by rfl] at hr
    have := Bool.toNat_le e4
    rw [hb3] at ed
    simp only [Bool.toNat_true] at ed
    rw [p_val] at er ha hb ⊢
    omega
  · rename_i hb3
    simp only [Bool.not_eq_true] at hb3
    rw [hb3] at ed
    simp only [Bool.toNat_false, mul_zero, add_zero] at ed
    rw [WP.spec_ok]
    rw [p_val] at ha hb ⊢
    omega

theorem is_canonical_spec (a : Array Std.U64 4#usize) :
    is_canonical a ⦃ r => r = decide (val a < P256.p) ⦄ := by
  unfold is_canonical
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨r0, b0, r0_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨r1, b1, r1_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i5, i5_post⟩
  step as ⟨r2, b2, r2_post⟩
  step as ⟨i6, i6_post⟩
  step as ⟨i7, i7_post⟩
  step as ⟨r3, b3, r3_post⟩
  have va := val4_reads a i i2 i4 i6 i_post i2_post i4_post i6_post
  have vp := val4_reads P i1 i3 i5 i7 i1_post i3_post i5_post i7_post
  rw [val_P] at vp
  simp only [Bool.toNat_false, add_zero] at r0_post
  have e : r0.val + 2^64 * r1.val + 2^128 * r2.val + 2^192 * r3.val + P256.p
      = val a + 2^256 * b3.toNat := by
    rw [va, vp]
    zify at r0_post r1_post r2_post r3_post ⊢
    linear_combination r0_post + 2^64 * r1_post + 2^128 * r2_post + 2^192 * r3_post
  have := u64_lt r0; have := u64_lt r1; have := u64_lt r2; have := u64_lt r3
  have hv := _root_.ecc_field.val_lt a
  simp only [show 64 * (4#usize).val = 256 by rfl] at hv
  have hb3 := Bool.toNat_le b3
  have key : b3.toNat = 1 ↔ val a < P256.p := by rw [p_val] at e ⊢; omega
  cases b3
  · simp only [Bool.toNat_false] at key
    simp only [false_eq_decide_iff]
    exact fun h => absurd (key.mpr h) (by decide)
  · simp only [Bool.toNat_true] at key
    simp only [true_eq_decide_iff]
    exact key.mp trivial

theorem is_zero_spec (a : Array Std.U64 4#usize) :
    is_zero a ⦃ r => r = decide (val a = 0) ⦄ := by
  unfold is_zero
  step*
  have va := val4_reads a i i1 i3 i5 i_post i1_post i3_post i5_post
  rw [va]
  simp only [UScalar.val_or] at i2_post i4_post i6_post
  have h0 : i6 = 0#u64 ↔ i6.val = 0 := _root_.ecc_field.eq_zero_iff_val i6
  rw [i6_post, i4_post, i2_post] at h0
  simp only [Nat.or_eq_zero_iff] at h0
  by_cases hz : i6 = 0#u64
  · simp only [hz, decide_true]
    have := h0.mp hz
    simp only [this.1.1.1, this.1.1.2, this.1.2, this.2]
    simp
  · simp only [hz, decide_false]
    have hn := mt h0.mpr hz
    simp only [not_and_or] at hn
    symm
    simp only [decide_eq_false_iff_not]
    omega

theorem limbs_iff (a b : Array Std.U64 4#usize) :
    val a = val b ↔ (a.val.getD 0 0#u64 = b.val.getD 0 0#u64 ∧ a.val.getD 1 0#u64 = b.val.getD 1 0#u64
      ∧ a.val.getD 2 0#u64 = b.val.getD 2 0#u64 ∧ a.val.getD 3 0#u64 = b.val.getD 3 0#u64) := by
  rw [val_four, val_four]
  have := u64_lt (a.val.getD 0 0#u64); have := u64_lt (a.val.getD 1 0#u64)
  have := u64_lt (a.val.getD 2 0#u64); have := u64_lt (a.val.getD 3 0#u64)
  have := u64_lt (b.val.getD 0 0#u64); have := u64_lt (b.val.getD 1 0#u64)
  have := u64_lt (b.val.getD 2 0#u64); have := u64_lt (b.val.getD 3 0#u64)
  simp only [UScalar.eq_equiv]
  omega

theorem eq_spec (a b : Array Std.U64 4#usize) :
    eq a b ⦃ r => r = decide (val a = val b) ⦄ := by
  unfold eq
  step*
  all_goals
    simp only [getElem_eq_getD] at *
    subst_vars
    simp_all [limbs_iff]

/-! ## The field: the Montgomery form as an element of `F_p` -/

open EccP256.Curve (Z)

/-- `2^-256` in `F_p`. -/
noncomputable def Rinv : Z := ((2 : Z) ^ 256)⁻¹

/-- The element of `F_p` that limbs in Montgomery form stand for: `a 2^-256`. -/
noncomputable def fe (a : Array Std.U64 4#usize) : Z := (val a : Z) * Rinv

/-- Limbs below `p`, as every operation leaves them. -/
abbrev Canon (a : Array Std.U64 4#usize) : Prop := val a < P256.p

theorem two256_ne : (2 : Z) ^ 256 ≠ 0 := pow_ne_zero _ EccP256.Curve.two_ne_zero'

theorem Rinv_ne : Rinv ≠ 0 := inv_ne_zero two256_ne

theorem natCast_eq_of_mod {x y : Nat} (h : x % P256.p = y % P256.p) : (x : Z) = (y : Z) :=
  (ZMod.natCast_eq_natCast_iff' x y P256.p).mpr h

theorem eq_of_natCast {x y : Nat} (hx : x < P256.p) (hy : y < P256.p) (h : (x : Z) = (y : Z)) :
    x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x y P256.p).mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem fe_inj {a b : Array Std.U64 4#usize} (ha : Canon a) (hb : Canon b) :
    fe a = fe b ↔ val a = val b := by
  constructor
  · intro h
    unfold fe at h
    exact eq_of_natCast ha hb (mul_right_cancel₀ Rinv_ne h)
  · intro h; unfold fe; rw [h]

theorem fe_zero_iff {a : Array Std.U64 4#usize} (ha : Canon a) : fe a = 0 ↔ val a = 0 := by
  unfold fe
  rw [mul_eq_zero, or_iff_left Rinv_ne]
  constructor
  · intro h
    have := eq_of_natCast ha p_pos (by rw [h]; simp)
    exact this
  · intro h; rw [h]; simp

theorem mont_eq {r x : Nat} (h : r * 2^256 % P256.p = x % P256.p) :
    (r : Z) = (x : Z) * Rinv := by
  have h' := natCast_eq_of_mod h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [Rinv, ← h', mul_assoc, mul_inv_cancel₀ two256_ne, mul_one]

@[step] theorem mul_spec (a b : Array Std.U64 4#usize) (ha : Canon a) :
    mul a b ⦃ r => Canon r ∧ fe r = fe a * fe b ⦄ := by
  unfold mul
  step as ⟨w, hw⟩
  have hlt : val w < P256.p * 2^256 := by
    rw [hw]
    have := _root_.ecc_field.val_lt b
    simp only [show 64 * (4#usize).val = 256 by rfl] at this
    exact Nat.mul_lt_mul'' ha this
  step with reduce_spec w hlt as ⟨r, hr1, hr2⟩
  refine ⟨hr1, ?_⟩
  unfold fe
  rw [mont_eq hr2, hw]
  push_cast
  ring

@[step] theorem square_spec (a : Array Std.U64 4#usize) (ha : Canon a) :
    square a ⦃ r => Canon r ∧ fe r = fe a * fe a ⦄ := by
  unfold square
  step as ⟨w, hw⟩
  have hlt : val w < P256.p * 2^256 := by
    rw [hw]
    have := _root_.ecc_field.val_lt a
    simp only [show 64 * (4#usize).val = 256 by rfl] at this
    exact Nat.mul_lt_mul'' ha this
  step with reduce_spec w hlt as ⟨r, hr1, hr2⟩
  refine ⟨hr1, ?_⟩
  unfold fe
  rw [mont_eq hr2, hw]
  push_cast
  ring

@[step] theorem add_spec (a b : Array Std.U64 4#usize) (ha : Canon a) (hb : Canon b) :
    add a b ⦃ r => Canon r ∧ fe r = fe a + fe b ⦄ := by
  apply spec_mono (add_nat_spec a b ha hb)
  intro r hr
  refine ⟨by show val r < P256.p; rw [hr]; exact Nat.mod_lt _ p_pos, ?_⟩
  unfold fe
  rw [hr, ZMod.natCast_mod]
  push_cast
  ring

@[step] theorem sub_spec (a b : Array Std.U64 4#usize) (ha : Canon a) (hb : Canon b) :
    sub a b ⦃ r => Canon r ∧ fe r = fe a - fe b ⦄ := by
  apply spec_mono (sub_nat_spec a b ha hb)
  intro r hr
  refine ⟨by show val r < P256.p; rw [hr]; exact Nat.mod_lt _ p_pos, ?_⟩
  unfold fe
  rw [hr, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_self]
  ring

@[step] theorem double_spec (a : Array Std.U64 4#usize) (ha : Canon a) :
    double a ⦃ r => Canon r ∧ fe r = fe a + fe a ⦄ := by
  unfold double
  exact add_spec a a ha ha

theorem val_ZERO : val ZERO = 0 := by
  unfold ZERO
  exact _root_.ecc_field.val_repeat_zero _

@[step] theorem neg_spec (a : Array Std.U64 4#usize) (ha : Canon a) :
    neg a ⦃ r => Canon r ∧ fe r = -fe a ⦄ := by
  unfold neg
  apply spec_mono (sub_spec ZERO a (by show val ZERO < P256.p; rw [val_ZERO]; exact p_pos) ha)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2]
  unfold fe
  rw [val_ZERO]
  simp

theorem is_zero_fe (a : Array Std.U64 4#usize) (ha : Canon a) :
    is_zero a ⦃ r => r = decide (fe a = 0) ⦄ := by
  apply spec_mono (is_zero_spec a)
  intro r hr
  rw [hr]
  exact decide_eq_decide.mpr (fe_zero_iff ha).symm

theorem eq_fe (a b : Array Std.U64 4#usize) (ha : Canon a) (hb : Canon b) :
    eq a b ⦃ r => r = decide (fe a = fe b) ⦄ := by
  apply spec_mono (eq_spec a b)
  intro r hr
  rw [hr]
  exact decide_eq_decide.mpr (fe_inj ha hb).symm

theorem fe_of_mod {a : Array Std.U64 4#usize} {x : Z} {n : Nat} (h : val a % P256.p = n % P256.p)
    (hx : (n : Z) = x * 2^256) : fe a = x := by
  unfold fe Rinv
  rw [natCast_eq_of_mod h, hx, mul_assoc, mul_inv_cancel₀ two256_ne, mul_one]

theorem val_ONE : val ONE = 2^256 % P256.p := by
  unfold ONE; rw [val_make4]; decide

theorem canon_ONE : Canon ONE := by
  show val ONE < P256.p; rw [val_ONE]; exact Nat.mod_lt _ p_pos

theorem fe_ONE : fe ONE = 1 :=
  fe_of_mod (n := 2^256) (by rw [val_ONE, Nat.mod_mod]) (by push_cast; ring)

theorem val_R2 : val R2 = 2^512 % P256.p := by
  unfold R2; rw [val_make4]; decide

theorem canon_R2 : Canon R2 := by
  show val R2 < P256.p; rw [val_R2]; exact Nat.mod_lt _ p_pos

theorem fe_R2 : fe R2 = 2^256 :=
  fe_of_mod (n := 2^512) (by rw [val_R2, Nat.mod_mod]) (by push_cast; ring)

theorem canon_ZERO : Canon ZERO := by
  show val ZERO < P256.p; rw [val_ZERO]; exact p_pos

theorem fe_ZERO : fe ZERO = 0 := by unfold fe; rw [val_ZERO]; simp

/-- `to_montgomery`: limbs below `p` enter Montgomery form as the element they stand for. -/
@[step] theorem to_montgomery_spec (a : Array Std.U64 4#usize) (ha : Canon a) :
    to_montgomery a ⦃ r => Canon r ∧ fe r = (val a : Z) ⦄ := by
  unfold to_montgomery
  apply spec_mono (mul_spec a R2 ha)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, fe_R2]
  unfold fe Rinv
  rw [mul_assoc, inv_mul_cancel₀ two256_ne, mul_one]

/-- Bit `m + s` of `L + 2^m (A + 2^64 T)` for `L` below `2^m` and `s` below 64 is bit `s` of `A`. -/
theorem bit_of_word (L A T m s : Nat) (hL : L < 2^m) (hs : s < 64) :
    (L + 2^m * (A + 2^64 * T)) / 2^(m + s) % 2 = A / 2^s % 2 := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hL, zero_add]
  have h64 : 2^64 = 2^s * 2^(64 - s) := by rw [← pow_add]; congr 1; omega
  rw [h64, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  have : 2^(64 - s) = 2 * 2^(63 - s) := by rw [← pow_succ']; congr 1; omega
  rw [this, mul_assoc, Nat.add_mul_mod_self_left]

/-- Bit `k` of a four-limb value, read from its limb as `invert` reads it. -/
theorem limb_bit (E : Array Std.U64 4#usize) (k : Nat) (hk : k < 256) (x : Std.U64)
    (hx : x.val = (E.val.getD (k / 64) 0#u64).val) :
    x.val / 2^(k % 64) % 2 = val E / 2^k % 2 := by
  rw [val_four]
  have hks : k = 64 * (k / 64) + k % 64 := (Nat.div_add_mod k 64).symm
  have hs : k % 64 < 64 := Nat.mod_lt _ (by decide)
  have hj : k / 64 < 4 := by omega
  generalize k / 64 = j at hks hx hj
  generalize k % 64 = s at hks hs
  subst hks
  have h0 := u64_lt (E.val.getD 0 0#u64); have h1 := u64_lt (E.val.getD 1 0#u64)
  have h2 := u64_lt (E.val.getD 2 0#u64)
  rw [hx]
  interval_cases j
  · have := bit_of_word 0 (E.val.getD 0 0#u64).val ((E.val.getD 1 0#u64).val
      + 2^64 * (E.val.getD 2 0#u64).val + 2^128 * (E.val.getD 3 0#u64).val) 0 s (by simp) hs
    rw [← this]; congr 2; ring
  · have := bit_of_word (E.val.getD 0 0#u64).val (E.val.getD 1 0#u64).val
      ((E.val.getD 2 0#u64).val + 2^64 * (E.val.getD 3 0#u64).val) 64 s h0 hs
    rw [← this]; congr 2; ring
  · have := bit_of_word ((E.val.getD 0 0#u64).val + 2^64 * (E.val.getD 1 0#u64).val)
      (E.val.getD 2 0#u64).val (E.val.getD 3 0#u64).val 128 s (by omega) hs
    rw [← this]; congr 2; ring
  · have := bit_of_word ((E.val.getD 0 0#u64).val + 2^64 * (E.val.getD 1 0#u64).val
      + 2^128 * (E.val.getD 2 0#u64).val) (E.val.getD 3 0#u64).val 0 192 s (by omega) hs
    rw [← this]; congr 2

/-- `p - 2`, the exponent of Fermat's inverse. -/
abbrev Einv : Nat := P256.p - 2

theorem invert_loop_spec (a exponent acc : Array Std.U64 4#usize) (bit : Std.Usize)
    (hE : val exponent = Einv) (hb : bit.val ≤ 256) (hacc : Canon acc)
    (hinv : fe acc = fe a ^ (Einv / 2^bit.val)) :
    invert_loop a exponent acc bit ⦃ r => Canon r ∧ fe r = fe a ^ Einv ⦄ := by
  unfold invert_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.Usize) => x.2.val)
    (fun x => x.2.val ≤ 256 ∧ Canon x.1 ∧ fe x.1 = fe a ^ (Einv / 2^x.2.val))
  · rintro ⟨acc, bit⟩ ⟨hb, hacc, hinv⟩
    simp only at hb hacc hinv ⊢
    unfold invert_loop.body
    split
    · step as ⟨bit1, hbit1⟩
      step with square_spec acc hacc as ⟨acc1, hc1, hf1⟩
      step as ⟨j, hj⟩
      step as ⟨x, hx⟩
      step as ⟨s, hs⟩
      step as ⟨y, hy, hy1⟩
      step as ⟨z, hz⟩
      have hbit : z.val = Einv / 2^bit1.val % 2 := by
        rw [hz, UScalar.val_and, show (1#u64 : Std.U64).val = 1 from rfl, Nat.and_one_is_mod,
          hy, Nat.shiftRight_eq_div_pow, hs, ← hE]
        exact limb_bit exponent bit1.val (by omega) x (by rw [hx, getElem_eq_getD, hj])
      have hsplit : Einv / 2^bit1.val = 2 * (Einv / 2^bit.val) + Einv / 2^bit1.val % 2 := by
        have : bit.val = bit1.val + 1 := by omega
        rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      split
      · rename_i h1
        have hz1 : z.val = 1 := by rw [h1]; rfl
        step with mul_spec acc1 a hc1 as ⟨acc2, hc2, hf2⟩
        refine ⟨by scalar_tac, hc2, ?_, by scalar_tac⟩
        rw [hf2, hf1, hinv, hsplit, ← hbit, hz1]
        ring
      · rename_i h1
        have hz0 : z.val = 0 := by
          have : z.val < 2 := by rw [hbit]; exact Nat.mod_lt _ (by decide)
          have : z.val ≠ 1 := fun h => h1 (UScalar.eq_equiv _ _ |>.mpr h)
          omega
        rw [WP.spec_ok]
        refine ⟨by scalar_tac, hc1, ?_, by scalar_tac⟩
        rw [hf1, hinv, hsplit, ← hbit, hz0]
        ring
    · have : bit.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact ⟨hacc, by simpa using hinv⟩
  · exact ⟨hb, hacc, hinv⟩

theorem P_limbs : P.val = [18446744073709551615#u64, 4294967295#u64, 0#u64,
    18446744069414584321#u64] := by
  unfold P; rfl

/-- `invert`: Fermat's inverse `a^(p - 2)`, which is `a⁻¹`, and zero for zero. -/
@[step] theorem invert_spec (a : Array Std.U64 4#usize) (ha : Canon a) :
    invert a ⦃ r => Canon r ∧ fe r = (fe a)⁻¹ ⦄ := by
  unfold invert
  step as ⟨i, i_post⟩
  have hi : i.val = 18446744073709551615 := by rw [i_post]; simp [P_limbs]
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨bit, bit_post⟩
  have vp := val4_reads P i i2 i3 i4 i_post i2_post i3_post i4_post
  rw [val_P] at vp
  apply spec_mono (invert_loop_spec a _ ONE bit
    (by rw [val_make4, i1_post]; unfold Einv; rw [vp]; omega)
    (by rw [bit_post]) canon_ONE (by
      rw [fe_ONE, bit_post, Nat.div_eq_of_lt (by unfold Einv; rw [p_val]; decide), pow_zero]))
  rintro r ⟨h1, h2⟩
  exact ⟨h1, by rw [h2, EccP256.Curve.inv_eq_pow]⟩

end ecc_p256.vartime.field
