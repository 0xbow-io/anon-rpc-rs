import AesGcm.Proofs.Gf128Reduce
import AesGcm.Proofs.ClmulSoftNat

/-!
# The twisted key and the two-multiply reduction

The fused AES-GCM pass of `src/aes/armv8.rs` multiplies each block by a twisted power of `H`
and reduces the eight summed products with two `PMULL`s by `0xc2 << 56`, as Gueron and Kounavis
describe for carry-less GHASH. This module proves the algebra in the field `F` of `Gf128`.

`twistNat h` is `h` times `x^-1` (`φ_twist`): Algorithm 1's step `V · x` undoes it
(`vstep_twist`). The carry-less product of a block and a twisted block, read with its
coefficient `k` at bit `255 - k` instead of `254 - k`, is the product of the block and `h`
(`wide_mul_X`). `tredNat` folds that 256-bit value to a block: the two multiplies by
`x^63 + x^62 + x^57` equal `reduce`'s shifts by 1, 2 and 7 (`tred_eq`), so its result is the
product modulo `g` (`φ_tred`).
-/

namespace AesGcm.Gf128

open Aead.Spec Aead.Spec.Gcm Polynomial AesGcm.Clmul AesGcm.ClmulSoft

/-! ## Multiplying by a constant with three set bits -/

theorem clmul_one (n a : Nat) : clmul n a 1 = a % 2 ^ n := by
  induction n with
  | zero => simp [clmul_zero, Nat.mod_one]
  | succ n ih =>
    rw [clmul_succ, ih]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · split <;> simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft,
        Nat.testBit_two_pow, hj, show j < n + 1 by omega, show n ≠ j by omega]
    · by_cases hjn : j = n
      · subst hjn
        split <;> simp_all [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft,
          Nat.testBit_two_pow]
      · split <;> simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft,
          Nat.testBit_two_pow, hj, show ¬ j < n + 1 by omega, Ne.symm hjn]

/-- `0xc2 << 56`, the polynomial `x^63 + x^62 + x^57`, as `FOLD` holds it. -/
def foldK : Nat := 0xc200000000000000

theorem foldK_eq : foldK = (1 <<< 63) ^^^ (1 <<< 62) ^^^ (1 <<< 57) := by
  unfold foldK; rfl

/-- The 64-bit operand times `foldK`, as `PMULL` returns it. -/
def fold64 (a : Nat) : Nat :=
  ((a % 2 ^ 64) <<< 63) ^^^ ((a % 2 ^ 64) <<< 62) ^^^ ((a % 2 ^ 64) <<< 57)

theorem clmul_foldK (a : Nat) : clmul 64 a foldK = fold64 a := by
  rw [foldK_eq, clmul_xor_right, clmul_xor_right, clmul_shiftLeft_right,
    clmul_shiftLeft_right, clmul_shiftLeft_right, clmul_one]
  rfl

/-! ## The reduction -/

/-- The halves of a 128-bit value exchanged, as `vextq_u64::<1>(v, v)` does to a register. -/
def swap64 (q : Nat) : Nat := ((q % 2 ^ 64) <<< 64) ^^^ (q >>> 64)

/-- `reduce_twisted` on the integers: `high` and `low` are the 256-bit sum's halves. -/
def tredNat (high low : Nat) : Nat :=
  let folded := low ^^^ swap64 (fold64 low)
  high ^^^ folded ^^^ fold64 (folded >>> 64)

theorem bxor_cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl

theorem shl_lt (v s n : Nat) (hv : v < 2 ^ n) : v <<< s < 2 ^ (n + s) := by
  rw [Nat.shiftLeft_eq, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hv (by positivity)

theorem fold64_lt (a : Nat) : fold64 a < 2 ^ 127 := by
  have h := Nat.mod_lt a (show 0 < 2 ^ 64 by norm_num)
  have h63 := shl_lt _ 63 _ h
  have h62 : (a % 2 ^ 64) <<< 62 < 2 ^ 127 :=
    lt_of_lt_of_le (shl_lt _ 62 _ h) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have h57 : (a % 2 ^ 64) <<< 57 < 2 ^ 127 :=
    lt_of_lt_of_le (shl_lt _ 57 _ h) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h63 h62) h57

theorem swap64_lt (q : Nat) (hq : q < 2 ^ 128) : swap64 q < 2 ^ 128 := by
  have h := Nat.mod_lt q (show 0 < 2 ^ 64 by norm_num)
  exact Nat.xor_lt_two_pow (shl_lt _ 64 _ h) (shiftRight_lt _ _ hq)

/-- The two folds by `x^63 + x^62 + x^57` are `reduce`'s fold by `1 + x + x^2 + x^7` and its
second fold of the spill. -/
theorem tred_bits (low : Nat) (hl : low < 2 ^ 128) :
    (low ^^^ swap64 (fold64 low)) ^^^ fold64 ((low ^^^ swap64 (fold64 low)) >>> 64) =
      foldR low ^^^ foldR (spillR low) := by
  have hge : ∀ k, 128 ≤ k → low.testBit k = false := fun k hk => testBit_ge low hl k hk
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 128
  · simp only [swap64, fold64, foldR, spillR]
    interval_cases j <;>
      simp (config := { decide := true }) only [Nat.testBit_xor, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, Nat.reduceLeDiff, ge_iff_le, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor,
        Nat.le_refl, Nat.zero_le, hge, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm,
        Bool.xor_self, bxor_cancel]
  · have hf : low ^^^ swap64 (fold64 low) < 2 ^ 128 :=
      Nat.xor_lt_two_pow hl (swap64_lt _ (lt_trans (fold64_lt _) (by norm_num)))
    have hL := Nat.xor_lt_two_pow hf
      (lt_trans (fold64_lt ((low ^^^ swap64 (fold64 low)) >>> 64))
        (by norm_num : (2 : Nat) ^ 127 < 2 ^ 128))
    have hR := Nat.xor_lt_two_pow (foldR_lt _ hl) (foldR_lt _ (spillR_lt low))
    rw [testBit_ge _ hL j (by omega), testBit_ge _ hR j (by omega)]

theorem tredNat_eq (high low : Nat) (hl : low < 2 ^ 128) :
    tredNat high low = high ^^^ (foldR low ^^^ foldR (spillR low)) := by
  rw [← tred_bits low hl]
  simp only [tredNat, Nat.xor_assoc]

/-- `tredNat high low` is `high + x^128 · low` modulo `g`. -/
theorem φ_tred (high low : Nat) (hl : low < 2 ^ 128) :
    φ (tredNat high low) = φ high + AdjoinRoot.mk g (X ^ 128 * toPoly low) := by
  have e1 := toPoly_mul_rPoly low hl
  have e2 := toPoly_mul_rPoly _ (spillR_lt low)
  rw [spillR_spillR, toPoly_zero, mul_zero, add_zero] at e2
  rw [tredNat_eq high low hl, mk_X128_mul, mul_comm rPoly, e1, map_add, mk_X128_mul,
    mul_comm rPoly, e2, φ_xor, φ_xor]
  rfl

/-- The 256-bit product read one place higher: coefficient `k` at bit `255 - k`. -/
theorem wide_mul_X (high low : Nat) (hh : high < 2 ^ 127) (hl : low < 2 ^ 128) :
    wide (high * 2 ^ 128 + low) * X = toPoly high + X ^ 128 * toPoly low := by
  rw [Nat.mul_comm]
  ext k
  rcases k with _ | n
  · have hb : high.testBit 127 = false := Nat.testBit_lt_two_pow hh
    simp [coeff_toPoly, hb]
  · rw [coeff_mul_X, coeff_add, coeff_wide, coeff_X_pow_mul', coeff_toPoly, coeff_toPoly,
      Nat.testBit_two_pow_mul_add high hl]
    by_cases hn : n < 127
    · simp only [show n < 255 by omega, true_and, show ¬ 254 - n < 128 by omega, ite_false,
        show n + 1 < 128 by omega, show ¬ 128 ≤ n + 1 by omega, add_zero,
        show 254 - n - 128 = 127 - (n + 1) by omega]
    · by_cases hn2 : n < 255
      · simp only [hn2, true_and, show 254 - n < 128 by omega, ite_true,
          show ¬ n + 1 < 128 by omega, false_and, ite_false, zero_add, show 128 ≤ n + 1 by omega,
          show n + 1 - 128 < 128 by omega, show 127 - (n + 1 - 128) = 254 - n by omega]
      · simp only [hn2, false_and, ite_false, show ¬ n + 1 < 128 by omega, zero_add,
          show 128 ≤ n + 1 by omega, ite_true, show ¬ n + 1 - 128 < 128 by omega]

/-! ## The twisted key -/

/-- `h · x^-1`: `h` shifted one place towards `x^127`, with `g` folded in when `x^127` falls
off. -/
def twistNat (h : Nat) : Nat :=
  ((h <<< 1) % 2 ^ 128) ^^^ (if h >>> 127 = 1 then 0xc2 * 2 ^ 120 + 1 else 0)

theorem twistNat_lt (h : Nat) : twistNat h < 2 ^ 128 := by
  unfold twistNat
  split
  · exact Nat.xor_lt_two_pow (mod_lt' _) (by norm_num)
  · exact Nat.xor_lt_two_pow (mod_lt' _) (by norm_num)

/-- Algorithm 1's step `V · x` undoes the twist. -/
theorem vstep_twist (h : Nat) (hh : h < 2 ^ 128) :
    (if twistNat h % 2 = 0 then twistNat h >>> 1 else (twistNat h >>> 1) ^^^ R) = h := by
  have hb : h >>> 127 = 0 ∨ h >>> 127 = 1 := by
    have : h >>> 127 < 2 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by norm_num; omega)
    omega
  have hev : ((h <<< 1) % 2 ^ 128) % 2 = 0 := by
    rw [Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 128)]; simp
  rcases hb with hb | hb
  · have e : twistNat h = (h <<< 1) % 2 ^ 128 := by simp [twistNat, hb]
    rw [e, if_pos hev]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hj : j < 127
    · simp [show 1 + j < 128 by omega, show 1 + j - 1 = j by omega]
    · have h0 : h.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have : h < 2 ^ 127 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hb
          omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [show ¬ 1 + j < 128 by omega, h0]
  · have e : twistNat h = (h <<< 1) % 2 ^ 128 ^^^ (0xc2 * 2 ^ 120 + 1) := by simp [twistNat, hb]
    have hod : twistNat h % 2 = 1 := by
      rw [Nat.mod_two_eq_one_iff_testBit_zero, e, Nat.testBit_xor, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft]
      simp
    rw [ite_eq_right_iff.mpr (fun h0 => by omega), e]
    have h127 : h.testBit 127 = true := by
      rw [Nat.testBit, Nat.one_and_eq_mod_two]
      rw [hb]
      rfl
    have hc : ∀ i, i < 127 → (0xc2 * 2 ^ 120 + 1 : Nat).testBit (1 + i) = R.testBit i := by
      intro i hi
      unfold R
      interval_cases i <;> decide
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    by_cases hj : j < 127
    · rw [hc j hj]
      simp [show 1 + j < 128 by omega, show 1 + j - 1 = j by omega]
    · by_cases hj1 : j = 127
      · subst hj1
        rw [h127]
        unfold R
        decide
      · have hz : ∀ v : Nat, v < 2 ^ 128 → v.testBit j = false :=
          fun v hv => testBit_ge v hv j (by omega)
        have hk : (0xc2 * 2 ^ 120 + 1 : Nat).testBit (1 + j) = false :=
          testBit_ge _ (by norm_num) _ (by omega)
        rw [hz h hh, hz R R_lt, hk]
        simp [show ¬ 1 + j < 128 by omega]

/-- The twisted key times `x` is the key. -/
theorem φ_twist (h : Nat) (hh : h < 2 ^ 128) : φ (twistNat h) * AdjoinRoot.root g = φ h := by
  rw [← (vstep_spec (twistNat h) (twistNat_lt h)).2, vstep_twist h hh]

end AesGcm.Gf128
