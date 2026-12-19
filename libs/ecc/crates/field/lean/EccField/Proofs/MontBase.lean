/-
The facts the proofs of `src/mont4.rs` and `src/mont6.rs` (`Mont4Mul.lean`, `Mont6Mul.lean` and
their siblings, written by `scripts/gen_mont6_proofs.py`) rest on: the value of a four- or
six-limb array, the word operations the straight-line code uses besides the carry steps
(complement, the doubling shifts, the no-wrap of the square's top word), and the closing
arguments shared by the multiplication and the squaring (the bound below `2p` and the final
conditional subtraction) and by the subtraction, for `R = 2^k` at either limb count.
-/
import EccField.Proofs.MontCore

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

theorem val_six (a : Array Std.U64 6#usize) :
    val a = (a.val.getD 0 0#u64).val + 2^64 * (a.val.getD 1 0#u64).val
      + 2^128 * (a.val.getD 2 0#u64).val + 2^192 * (a.val.getD 3 0#u64).val
      + 2^256 * (a.val.getD 4 0#u64).val + 2^320 * (a.val.getD 5 0#u64).val := by
  unfold val
  simp only [show (6#usize).val = 6 by rfl, limbSum_succ, limbSum_zero]
  ring

theorem val_make6 (x0 x1 x2 x3 x4 x5 : Std.U64) (h : [x0, x1, x2, x3, x4, x5].length = (6#usize).val) :
    val (Array.make 6#usize [x0, x1, x2, x3, x4, x5] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val
        + 2^320 * x5.val := by
  rw [val_six]
  simp [Array.make]

theorem val_four (a : Array Std.U64 4#usize) :
    val a = (a.val.getD 0 0#u64).val + 2^64 * (a.val.getD 1 0#u64).val
      + 2^128 * (a.val.getD 2 0#u64).val + 2^192 * (a.val.getD 3 0#u64).val := by
  unfold val
  simp only [show (4#usize).val = 4 by rfl, limbSum_succ, limbSum_zero]
  ring

theorem val_make4 (x0 x1 x2 x3 : Std.U64) (h : [x0, x1, x2, x3].length = (4#usize).val) :
    val (Array.make 4#usize [x0, x1, x2, x3] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val := by
  rw [val_four]
  simp [Array.make]

/-- A limb read by index, as `step` states it, is the limb `val` counts. -/
theorem read_limb (a : Array Std.U64 6#usize) (k : Nat) (hk : k < 6) (v : Std.U64)
    (h : v = a.val[k]'(by simp; omega)) : v.val = (a.val.getD k 0#u64).val := by
  rw [h, getElem_eq_getD]

/-- The same for four limbs. -/
theorem read_limb4 (a : Array Std.U64 4#usize) (k : Nat) (hk : k < 4) (v : Std.U64)
    (h : v = a.val[k]'(by simp; omega)) : v.val = (a.val.getD k 0#u64).val := by
  rw [h, getElem_eq_getD]

theorem not_val (x : Std.U64) : (~~~x).val + x.val + 1 = 2^64 := by
  have hx := u64_lt x
  have : (~~~x).val = 2^64 - 1 - x.val := by
    have h := UScalar.bv_not x
    rw [← UScalar.bv_toNat, h, BitVec.toNat_not, UScalar.bv_toNat]
    rfl
  omega

theorem u64_size_eq : U64.size = 2^64 := by simp; scalar_tac

/-- The shift left by one of the square's doubling, with the bit it pushes out. -/
theorem shl_one (a : Nat) (_ha : a < 2^64) : a <<< 1 % U64.size + 2^64 * (a >>> 63) = 2 * a := by
  rw [u64_size_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- One word of the doubling: `a` shifted left by one, with the top bit of the word below. -/
theorem shl_or (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    (a <<< 1 % U64.size ||| b >>> 63) + 2^64 * (a >>> 63) = 2 * a + b >>> 63 := by
  have hlow : (a <<< 1 % U64.size ||| b >>> 63) = a <<< 1 % U64.size + b >>> 63 := by
    rw [u64_size_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hbit : b / 2^63 < 2 := by omega
    have : a * 2^1 % 2^64 = 2^1 * (a % 2^63) := by omega
    rw [this, ← Nat.two_pow_add_eq_or_of_lt hbit]
  rw [hlow]
  have := shl_one a ha
  omega

theorem shr_bit (a : Nat) (ha : a < 2^64) : a >>> 63 ≤ 1 := by
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem u64_max_val : core.num.U64.MAX.val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem u64_rmax : U64.rMax = 18446744073709551615 := by
  simp [U64.rMax]

theorem and_mask_right (x c : Std.U64) (hc : IsMask c) :
    (x &&& c).val = if c.val = 0 then 0 else x.val := by
  rw [UScalar.val_and, Nat.land_comm, ← UScalar.val_and]
  exact and_mask c x hc

theorem wrapping_add_small (x y : Std.U64) (h : x.val + y.val < 2^64) :
    (core.num.U64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.U64.wrapping_add_val_eq, u64_size, Nat.mod_eq_of_lt h]

theorem wrapping_mul_val (x y : Std.U64) :
    (core.num.U64.wrapping_mul x y).val = x.val * y.val % 2^64 := by
  rw [core.num.U64.wrapping_mul_val_eq, u64_size]

/-- The low word a reduction row drops is zero. -/
theorem dropped_zero (d c x q p0 inv : Std.U64) (hinv : (p0.val * inv.val + 1) % 2^64 = 0)
    (hq : q = core.num.U64.wrapping_mul x inv) (h : d.val + 2^64 * c.val = x.val + q.val * p0.val + 0) :
    d.val = 0 := by
  have hz : (x.val + q.val * p0.val) % 2^64 = 0 := by
    rw [hq, wrapping_mul_val]; exact digit_clears _ _ _ hinv
  have := u64_lt d
  omega

/-- The square's top word does not wrap: `a^2 < R^2`, with the top word at `2^k`. -/
theorem nowrap (L S k : Nat) (h : L + 2^k * S < 2^(k + 64)) : S < 2^64 := by
  rw [pow_add] at h
  by_contra hS
  have : 2^k * 2^64 ≤ 2^k * S := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The subtraction's mask bit is the complement of its borrow. -/
theorem bit_flip (i c : Nat) (hc : c ≤ 1) (h : i = 1 - c) : i = 0 ↔ c = 1 := by omega

/-- Four words are below `2^256`. -/
theorem sum4_lt (x0 x1 x2 x3 : Std.U64) :
    x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val < 2^256 := by
  have := u64_lt x0; have := u64_lt x1; have := u64_lt x2; have := u64_lt x3
  omega

/-- Six words are below `2^384`. -/
theorem sum6_lt (x0 x1 x2 x3 x4 x5 : Std.U64) :
    x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val + 2^320 * x5.val
      < 2^384 := by
  have := u64_lt x0; have := u64_lt x1; have := u64_lt x2
  have := u64_lt x3; have := u64_lt x4; have := u64_lt x5
  omega

/-- The value with its top word is below `2p`, from Montgomery's identity with `R = 2^k`. -/
theorem below_two_p {k : Nat} (A B P Q T : Nat) (hA : A < P) (hB : B < 2^k)
    (hQ : Q < 2^k) (hI : 2^k * T = A * B + Q * P) : T < 2 * P := by
  have h1 : A * B < P * 2^k := Nat.mul_lt_mul'' hA hB
  have h3 : Q * P ≤ 2^k * P := Nat.mul_le_mul_right _ hQ.le
  have : 2^k * T < 2^k * (2 * P) := by rw [hI]; nlinarith
  exact Nat.lt_of_mul_lt_mul_left this

/-- The final conditional subtraction of the multiplication and the squaring: `T - p` where that
is not negative, else `T`, for `T = T_low + R top` below `2p` and `R = 2^k`. `S_low` and `c`
are the difference `T_low + (R - p)` the complement chain computes, and `x169` the carry out of
the top word. -/
theorem final_reduce {k : Nat} (P Tl top Sl c d x169 rv : Nat) (mask : Std.U64) (hP : P < 2^k)
    (hT : Tl + 2^k * top < 2 * P) (_hTl : Tl < 2^k) (hSl : Sl < 2^k) (hc : c ≤ 1)
    (h3 : Sl + 2^k * c + P = Tl + 2^k) (hd : d < 2^64)
    (h169 : d + 2^64 * x169 = top + 18446744073709551615 + c) (hm : mask.val = 0 ↔ x169 = 0)
    (hr : rv = if mask.val = 0 then Tl else Sl) : rv = (Tl + 2^k * top) % P := by
  have htop : top ≤ 1 := by
    by_contra h
    have : 2^k * 2 ≤ 2^k * top := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases (by omega : top = 0 ∨ top = 1) with ht | ht <;> rcases (by omega : c = 0 ∨ c = 1) with hc' | hc'
  all_goals simp only [ht, hc', mul_zero, add_zero, zero_add, mul_one] at h3 h169 hT ⊢
  · -- no top, Tl < p: x169 = 0, so Tl itself
    have : x169 = 0 := by omega
    rw [hr, ite_eq_left (hm.mpr this), Nat.mod_eq_of_lt (by omega)]
  · have : x169 = 1 := by omega
    rw [hr, ite_eq_right (by rw [hm]; omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have : x169 = 1 := by omega
    rw [hr, ite_eq_right (by rw [hm]; omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

/-- Montgomery's congruence from the identity: `T mod p` times `R` is `a b` modulo `p`. -/
theorem mont_congr (A B P Q T R : Nat) (hI : R * T = A * B + Q * P) :
    T % P * R % P = A * B % P := by
  rw [Nat.mod_mul_mod, mul_comm, hI, Nat.add_mul_mod_self_right]

/-- The subtraction's closing argument: `a - b` over the limbs with the borrow (as a carry of
the complement chain, `c1 = 1` when there is none), plus `p` where it borrowed. -/
theorem final_sub {k : Nat} (A B P D c1 E c2 corr rv : Nat) (mask : Std.U64) (hA : A < P)
    (hB : B < P) (_hP : P < 2^k) (hD : D < 2^k) (hE : E < 2^k) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (h1 : D + 2^k * c1 + B = A + 2^k) (h2 : E + 2^k * c2 = D + corr)
    (hm : mask.val = 0 ↔ c1 = 1) (hcorr : corr = if mask.val = 0 then 0 else P)
    (hr : rv = E) : rv = (A + P - B) % P := by
  rcases (by omega : c1 = 0 ∨ c1 = 1) with h | h
  · have : mask.val ≠ 0 := by rw [ne_eq, hm]; omega
    rw [ite_eq_right this] at hcorr
    rw [h] at h1
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases (by omega : c2 = 0 ∨ c2 = 1) with h' | h' <;> rw [h'] at h2 <;> omega
  · have : mask.val = 0 := hm.mpr h
    rw [ite_eq_left this] at hcorr
    rw [h] at h1
    rw [show A + P - B = (A - B) + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rcases (by omega : c2 = 0 ∨ c2 = 1) with h' | h' <;> rw [h'] at h2 <;> omega

end ecc_field
