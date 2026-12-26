/-
The functions that WebAssembly compiles from other source, proven by hand: `limbs::mac` and
`safegcd::product`, which multiply 32-bit halves because a 64-bit `u128` product is a call to
`__multi3` there, and `mont::{mul, square, sub_mod}`, which run the loops at every limb count.
`Wasm32Carried.lean` carries every other theorem of the host over on top of these.
-/
import EccField.Wasm32.Transport
import EccField.Proofs.Public
import EccField.Proofs.Mont
import EccField.Proofs.Safegcd

open Aeneas Aeneas.Std Result

namespace ecc_field.wasm32

/-- The schoolbook product of 32-bit halves, as the code sums it. -/
theorem halves (b c : Nat) :
    let p00 := b % 2 ^ 32 * (c % 2 ^ 32)
    let p01 := b % 2 ^ 32 * (c / 2 ^ 32)
    let p10 := b / 2 ^ 32 * (c % 2 ^ 32)
    let p11 := b / 2 ^ 32 * (c / 2 ^ 32)
    let middle := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    p00 % 2 ^ 32 + middle % 2 ^ 32 * 2 ^ 32 +
      2 ^ 64 * (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + middle / 2 ^ 32) = b * c := by
  intro p00 p01 p10 p11 middle
  have e : b * c = p00 + 2 ^ 32 * (p01 + p10) + 2 ^ 64 * p11 := by
    conv_lhs => rw [← Nat.div_add_mod b (2 ^ 32), ← Nat.div_add_mod c (2 ^ 32)]
    simp only [p00, p01, p10, p11]
    ring
  rw [e]
  omega

theorem and_low (x : Std.U64) : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 32

/-- A product of two 32-bit halves, and the sums of the code, fit 64 bits. -/
theorem half_mul {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)

@[step] theorem mac_spec (a b c carry : Std.U64) :
    limbs.mac a b c carry ⦃ r => r.1.val + 2 ^ 64 * r.2.val = a.val + b.val * c.val + carry.val ⦄ := by
  have h := halves b.val c.val
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hc : c.val < 2 ^ 64 := by scalar_tac
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hk : carry.val < 2 ^ 64 := by scalar_tac
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  have hbc : b.val * c.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h00 := half_mul (Nat.mod_lt b.val (by norm_num : 0 < 2 ^ 32)) (Nat.mod_lt c.val (by norm_num : 0 < 2 ^ 32))
  have h01 := half_mul (Nat.mod_lt b.val (by norm_num : 0 < 2 ^ 32)) (show c.val / 2 ^ 32 < 2 ^ 32 by omega)
  have h10 := half_mul (show b.val / 2 ^ 32 < 2 ^ 32 by omega) (Nat.mod_lt c.val (by norm_num : 0 < 2 ^ 32))
  have h11 := half_mul (show b.val / 2 ^ 32 < 2 ^ 32 by omega) (show c.val / 2 ^ 32 < 2 ^ 32 by omega)
  simp only at h
  unfold limbs.mac
  simp only [limbs.mac.LOW]
  step as ⟨b0, hb0⟩; rw [and_low] at hb0
  step as ⟨b1, hb1⟩; rw [Nat.shiftRight_eq_div_pow] at hb1
  step as ⟨c0, hc0⟩; rw [and_low] at hc0
  step as ⟨c1, hc1⟩; rw [Nat.shiftRight_eq_div_pow] at hc1
  rw [← hb0, ← hc0] at h00
  rw [← hb0, ← hc1] at h01
  rw [← hb1, ← hc0] at h10
  rw [← hb1, ← hc1] at h11
  rw [← hb0, ← hb1, ← hc0, ← hc1] at h
  step as ⟨p00, hp00⟩
  step as ⟨p01, hp01⟩
  step as ⟨p10, hp10⟩
  step as ⟨p11, hp11⟩
  rw [← hp00, ← hp01, ← hp10, ← hp11] at h
  rw [← hp00] at h00
  rw [← hp01] at h01
  rw [← hp10] at h10
  rw [← hp11] at h11
  step as ⟨i, hi⟩; rw [Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i1, hi1⟩; rw [and_low] at hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩; rw [and_low] at hi3
  step as ⟨middle, hm⟩
  rw [hi2, hi, hi1, hi3] at hm
  rw [← hm] at h
  step as ⟨i4, hi4⟩; rw [and_low] at hi4
  step as ⟨i5, hi5⟩
  have hi5' : i5.val = 2 ^ 32 * (middle.val % 2 ^ 32) := by
    rw [hi5, Nat.shiftLeft_eq, show U64.size = 2 ^ 32 * 2 ^ 32 by simp [U64.size, U64.numBits],
      Nat.mul_mod_mul_right, Nat.mul_comm]
  step as ⟨lo, hlo⟩
  rw [UScalar.val_or, hi4, hi5', Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))] at hlo
  step as ⟨i6, hi6⟩; rw [Nat.shiftRight_eq_div_pow] at hi6
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩; rw [Nat.shiftRight_eq_div_pow] at hi8
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩; rw [Nat.shiftRight_eq_div_pow] at hi10
  step as ⟨hi, hhi⟩
  have hhi' : hi.val < 2 ^ 64 := by scalar_tac
  have hlo' : lo.val < 2 ^ 64 := by scalar_tac
  step as ⟨i11, hi11⟩
  have e11 : i11.val = hi.val := by rw [hi11]
  step as ⟨i12, hi12⟩
  have e12 : i12.val = 2 ^ 64 * hi.val := by
    rw [hi12, Nat.shiftLeft_eq, e11, Nat.mod_eq_of_lt, Nat.mul_comm]
    simp [U128.size, U128.numBits]; omega
  step as ⟨i13, hi13⟩
  have e13 : i13.val = lo.val := by rw [hi13]
  step as ⟨i14, hi14⟩
  rw [UScalar.val_or, e12, e13, ← Nat.two_pow_add_eq_or_of_lt hlo'] at hi14
  have e14 : i14.val = b.val * c.val := by
    rw [hi14, hhi, hi9, hi7, hi6, hi8, hi10, hlo, ← h]; ring
  step as ⟨i15, hi15⟩
  have e15 : i15.val = a.val := by rw [hi15]
  have hmax2 : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
  step as ⟨i16, hi16⟩
  step as ⟨i17, hi17⟩
  have e17 : i17.val = carry.val := by rw [hi17]
  step as ⟨i18, hi18⟩
  apply WP.spec_mono (ecc_field.split_spec i18)
  rintro r ⟨h1, h2⟩
  rw [h1, h2, ← e14, ← e15, ← e17]
  omega

theorem hcast_u64 (a : Std.I64) :
    ((IScalar.hcast .U64 a : Std.U64).val : Int) = a.val % 2 ^ 64 := by
  rw [IScalar.hcast_val_eq, show UScalarTy.U64.numBits = 64 from rfl,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]

/-- The sign correction `x & (a >> 63) as u64`: `x` where `a` is negative, and 0 elsewhere. -/
theorem sign_word (a : Std.I64) (x : Std.U64) (s : Std.I64) (hs : s.val = a.val / 2 ^ 63) :
    (x &&& IScalar.hcast .U64 s).val = if a.val < 0 then x.val else 0 := by
  have h1 := a.hBounds
  simp only [IScalarTy.I64_numBits_eq] at h1
  norm_num at h1
  split
  · have : s = (-1)#i64 := by apply IScalar.eq_of_val_eq; rw [hs]; show _ = (-1 : Int); omega
    subst this
    rw [UScalar.val_and]
    have hx : x.val < 2 ^ 64 := by scalar_tac
    have : (IScalar.hcast .U64 (-1)#i64 : Std.U64).val = 2 ^ 64 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  · have : s = 0#i64 := by apply IScalar.eq_of_val_eq; rw [hs]; show _ = (0 : Int); omega
    subst this
    rw [UScalar.val_and]
    have : (IScalar.hcast .U64 0#i64 : Std.U64).val = 0 := by decide
    rw [this, Nat.and_zero]

/-- The unsigned product of two's complement words, less `2^64 b` where `a` is negative and
`2^64 a` where `b` is, is the signed product modulo `2^128`. -/
theorem signed_product {a b : Int} {u v hi lo : Nat}
    (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63)
    (hu : (u : Int) = a % 2 ^ 64) (hv : (v : Int) = b % 2 ^ 64)
    (h : hi * 2 ^ 64 + lo = u * v) :
    Int.bmod ((2 ^ 64 * (((hi + (2 ^ 64 - if a < 0 then v else 0)) % 2 ^ 64 +
      (2 ^ 64 - if b < 0 then u else 0)) % 2 ^ 64) + lo : Nat) : Int) (2 ^ 128) = a * b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h1 : -2 ^ 126 ≤ a * b := by
    nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ a + 2 ^ 63) (by linarith : (0 : Int) ≤ 2 ^ 63 - b),
      mul_nonneg (by linarith : (0 : Int) ≤ 2 ^ 63 - a) (by linarith : (0 : Int) ≤ b + 2 ^ 63)]
  have h2 : a * b ≤ 2 ^ 126 := by
    nlinarith [mul_nonneg (by linarith : (0 : Int) ≤ a + 2 ^ 63) (by linarith : (0 : Int) ≤ b + 2 ^ 63),
      mul_nonneg (by linarith : (0 : Int) ≤ 2 ^ 63 - a) (by linarith : (0 : Int) ≤ 2 ^ 63 - b)]
  have hz : (hi : Int) * 2 ^ 64 + lo = u * v := by exact_mod_cast h
  set x : Nat := if a < 0 then v else 0 with hx
  set y : Nat := if b < 0 then u else 0 with hy
  have hx' : x ≤ 2 ^ 64 := by rw [hx]; split <;> omega
  have hy' : y ≤ 2 ^ 64 := by rw [hy]; split <;> omega
  set w : Nat := ((hi + (2 ^ 64 - x)) % 2 ^ 64 + (2 ^ 64 - y)) % 2 ^ 64 with hw
  obtain ⟨k, hk⟩ : ∃ k : Int, (w : Int) = hi - x - y + 2 ^ 64 * k :=
    ⟨(w - hi + x + y) / 2 ^ 64, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : Int, (u : Int) * v - 2 ^ 64 * (x + y) = a * b + 2 ^ 128 * j := by
    by_cases sa : a < 0 <;> by_cases sb : b < 0
    · have e1 : (u : Int) = a + 2 ^ 64 := by omega
      have e2 : (v : Int) = b + 2 ^ 64 := by omega
      refine ⟨-1, ?_⟩; rw [hx, hy, ite_eq_left sa, ite_eq_left sb, e1, e2]; ring
    · have e1 : (u : Int) = a + 2 ^ 64 := by omega
      have e2 : (v : Int) = b := by omega
      refine ⟨0, ?_⟩; rw [hx, hy, ite_eq_left sa, ite_eq_right sb, e1, e2]; push_cast; ring
    · have e1 : (u : Int) = a := by omega
      have e2 : (v : Int) = b + 2 ^ 64 := by omega
      refine ⟨0, ?_⟩; rw [hx, hy, ite_eq_right sa, ite_eq_left sb, e1, e2]; push_cast; ring
    · have e1 : (u : Int) = a := by omega
      have e2 : (v : Int) = b := by omega
      refine ⟨0, ?_⟩; rw [hx, hy, ite_eq_right sa, ite_eq_right sb, e1, e2]; push_cast; ring
  have hfin : ((2 ^ 64 * w + lo : Nat) : Int) = a * b + ((2 ^ 128 : Nat) : Int) * (j + k) := by
    push_cast
    rw [hk]
    linear_combination hz + hj
  rw [hfin, Int.add_mul_bmod_self_left]
  exact Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)

/-- `product`: the exact 128-bit product of two signed words. -/
@[step] theorem product_spec (a b : Std.I64) :
    safegcd.product a b ⦃ c => c.val = a.val * b.val ⦄ := by
  unfold safegcd.product
  simp only [safegcd.product.LOW]
  step as ⟨ua, hua⟩
  step as ⟨ub, hub⟩
  have hb : ua.val < 2 ^ 64 := by scalar_tac
  have hc : ub.val < 2 ^ 64 := by scalar_tac
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  have hbc : ua.val * ub.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h := halves ua.val ub.val
  simp only at h
  have h00 := half_mul (Nat.mod_lt ua.val (by norm_num : 0 < 2 ^ 32)) (Nat.mod_lt ub.val (by norm_num : 0 < 2 ^ 32))
  have h01 := half_mul (Nat.mod_lt ua.val (by norm_num : 0 < 2 ^ 32)) (show ub.val / 2 ^ 32 < 2 ^ 32 by omega)
  have h10 := half_mul (show ua.val / 2 ^ 32 < 2 ^ 32 by omega) (Nat.mod_lt ub.val (by norm_num : 0 < 2 ^ 32))
  have h11 := half_mul (show ua.val / 2 ^ 32 < 2 ^ 32 by omega) (show ub.val / 2 ^ 32 < 2 ^ 32 by omega)
  step as ⟨b0, hb0⟩; rw [and_low] at hb0
  step as ⟨b1, hb1⟩; rw [Nat.shiftRight_eq_div_pow] at hb1
  step as ⟨c0, hc0⟩; rw [and_low] at hc0
  step as ⟨c1, hc1⟩; rw [Nat.shiftRight_eq_div_pow] at hc1
  rw [← hb0, ← hc0] at h00
  rw [← hb0, ← hc1] at h01
  rw [← hb1, ← hc0] at h10
  rw [← hb1, ← hc1] at h11
  rw [← hb0, ← hb1, ← hc0, ← hc1] at h
  step as ⟨p00, hp00⟩
  step as ⟨p01, hp01⟩
  step as ⟨p10, hp10⟩
  step as ⟨p11, hp11⟩
  rw [← hp00, ← hp01, ← hp10, ← hp11] at h
  rw [← hp00] at h00
  rw [← hp01] at h01
  rw [← hp10] at h10
  rw [← hp11] at h11
  step as ⟨i, hi⟩; rw [Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i1, hi1⟩; rw [and_low] at hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩; rw [and_low] at hi3
  step as ⟨middle, hm⟩
  rw [hi2, hi, hi1, hi3] at hm
  rw [← hm] at h
  step as ⟨i4, hi4⟩; rw [and_low] at hi4
  step as ⟨i5, hi5⟩
  have hi5' : i5.val = 2 ^ 32 * (middle.val % 2 ^ 32) := by
    rw [hi5, Nat.shiftLeft_eq, show U64.size = 2 ^ 32 * 2 ^ 32 by simp [U64.size, U64.numBits],
      Nat.mul_mod_mul_right, Nat.mul_comm]
  step as ⟨lo, hlo⟩
  rw [UScalar.val_or, hi4, hi5', Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))] at hlo
  step as ⟨i6, hi6⟩; rw [Nat.shiftRight_eq_div_pow] at hi6
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩; rw [Nat.shiftRight_eq_div_pow] at hi8
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩; rw [Nat.shiftRight_eq_div_pow] at hi10
  step as ⟨hi, hhi⟩
  have hhi' : hi.val < 2 ^ 64 := by scalar_tac
  have hlo' : lo.val < 2 ^ 64 := by scalar_tac
  have e : hi.val * 2 ^ 64 + lo.val = ua.val * ub.val := by
    rw [hhi, hi9, hi7, hi6, hi8, hi10, hlo, ← h]; ring
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  step as ⟨i17, hi17⟩
  step as ⟨hi1, hhi1⟩
  step as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩
  step as ⟨i20, hi20⟩
  step as ⟨i21, hi21⟩
  have e13 : i13.val = if a.val < 0 then ub.val else 0 := by
    rw [hi13, hi12]; exact sign_word a ub i11 (by rw [hi11, Int.shiftRight_eq_div_pow]; norm_num)
  have e17 : i17.val = if b.val < 0 then ua.val else 0 := by
    rw [hi17, hi16]; exact sign_word b ua i15 (by rw [hi15, Int.shiftRight_eq_div_pow]; norm_num)
  have hsize : UScalar.size UScalarTy.U64 = 2 ^ 64 := by
    rw [UScalar.size_UScalarTyU64]; simp [U64.size, U64.numBits]
  have e14 : i14.val = (hi.val + (2 ^ 64 - i13.val)) % 2 ^ 64 := by
    rw [hi14, core.num.U64.wrapping_sub_val_eq, hsize]
  have e1 : hi1.val = (i14.val + (2 ^ 64 - i17.val)) % 2 ^ 64 := by
    rw [hhi1, core.num.U64.wrapping_sub_val_eq, hsize]
  have hlo' : lo.val < 2 ^ 64 := by scalar_tac
  have hhi1' : hi1.val < 2 ^ 64 := by scalar_tac
  have e19 : i19.val = 2 ^ 64 * hi1.val := by
    rw [hi19, Nat.shiftLeft_eq, hi18, Nat.mod_eq_of_lt, Nat.mul_comm]
    simp [U128.size, U128.numBits]; omega
  rw [UScalar.val_or, e19, hi20, ← Nat.two_pow_add_eq_or_of_lt hlo'] at hi21
  have ea : (ua.val : Int) = a.val % 2 ^ 64 := by rw [hua]; exact hcast_u64 a
  have eb : (ub.val : Int) = b.val % 2 ^ 64 := by rw [hub]; exact hcast_u64 b
  have ha := a.hBounds
  have hb' := b.hBounds
  simp only [IScalarTy.I64_numBits_eq] at ha hb'
  norm_num at ha hb'
  rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 128 from rfl, hi21, e1, e14, e13, e17]
  exact signed_product (by norm_num; exact ha) (by norm_num; exact hb') ea eb e

/-- No field has 0 limbs, the count that stands for "unroll none". -/
theorem no_limbs {N : Std.Usize} (hN : 0 < N.val) : N ≠ 0#usize := by rintro rfl; simp at hN

theorem unrolled_four_eq : mont.UNROLLED_FOUR = 0#usize := by unfold mont.UNROLLED_FOUR; rfl

theorem unrolled_eq : mont.UNROLLED = 0#usize := by unfold mont.UNROLLED; rfl

theorem unrolled_mul_eq : mont.UNROLLED_MUL = 0#usize := by unfold mont.UNROLLED_MUL; rfl

carry_over ecc_field.mul_loop_path ecc_field.sub_mod_loop_path

/-- `mul`: Montgomery's product `a b R^-1 mod p` of a value below `p` and any other. -/
@[step] theorem mul_spec {N : Std.Usize} (a b : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    mont.mul a b m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val b % val m.p ⦄ := by
  unfold mont.mul
  rw [unrolled_four_eq, unrolled_mul_eq, ite_eq_right (no_limbs hN), ite_eq_right (no_limbs hN)]
  exact mul_loop_path a b m hN hinv ha

/-- `square`: Montgomery's square `a^2 R^-1 mod p` of a value below `p`. -/
@[step] theorem square_spec {N : Std.Usize} (a : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    mont.square a m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val a % val m.p ⦄ := by
  unfold mont.square
  rw [unrolled_four_eq, unrolled_eq, ite_eq_right (no_limbs hN), ite_eq_right (no_limbs hN)]
  exact mul_spec a a m hN hinv ha

/-- `sub_mod`: `a - b mod p` for values below `p`. -/
@[step] theorem sub_mod_spec {N : Std.Usize} (a b p : Array Std.U64 N)
    (ha : val a < val p) (hb : val b < val p) :
    mont.sub_mod a b p ⦃ r => val r = (val a + val p - val b) % val p ⦄ := by
  unfold mont.sub_mod
  have hN : 0 < N.val := by
    by_contra h
    have h0 : N.val = 0 := by omega
    simp [val, h0, limbSum] at ha
  rw [unrolled_four_eq, unrolled_eq, ite_eq_right (no_limbs hN), ite_eq_right (no_limbs hN)]
  exact sub_mod_loop_path a b p (by omega) ha hb

end ecc_field.wasm32
