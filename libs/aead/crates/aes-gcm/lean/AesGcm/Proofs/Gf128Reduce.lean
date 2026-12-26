import AesGcm.Funs
import AesGcm.Proofs.Gf128

/-!
# GHASH's reduction against SP 800-38D section 6.3

`clmul 128 (int X) (int H)` is the product of `X`'s and `H`'s polynomials with its 255
coefficients reflected, coefficient `k` at bit `254 - k` (`wide_clmul`). `reduce`
(`src/ghash/mod.rs`) folds that 256-bit value back to a block with `x^128 = 1 + x + x^2 + x^7`,
so it returns `int(X • H)` (`reduce_mul`). Every step is GF(2)-linear, so the reduction of an
exclusive-or of products is the exclusive-or of the products (`reduce_sum`), which is what the
aggregated PMULL backend relies on when it sums eight products before one reduction.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Gf128

open Aead.Spec Aead.Spec.Gcm Polynomial AesGcm.Clmul

/-- A carry-less product in integer form as a polynomial: coefficient `k` is bit `254 - k`. -/
noncomputable def wide (c : Nat) : (ZMod 2)[X] := poly 255 (fun k => c.testBit (254 - k))

theorem coeff_wide (c k : Nat) :
    (wide c).coeff k = if k < 255 ∧ c.testBit (254 - k) = true then 1 else 0 :=
  coeff_poly _ _ _

theorem wide_xor (a b : Nat) : wide (a ^^^ b) = wide a + wide b := by
  ext k
  simp only [coeff_wide, coeff_add, Nat.testBit_xor]
  by_cases hk : k < 255
  · simp only [hk, true_and]
    exact (zmod2_cases _ _).symm
  · simp [hk]

theorem wide_zero : wide 0 = 0 := by
  ext k
  simp [coeff_wide]

theorem wide_shiftLeft (b i : Nat) (hb : b < 2 ^ 128) (hi : i < 128) :
    wide (b <<< i) = X ^ (127 - i) * toPoly b := by
  ext k
  simp only [coeff_wide, coeff_X_pow_mul', coeff_toPoly, Nat.testBit_shiftLeft]
  by_cases hk : 127 - i ≤ k
  · simp only [hk, ite_true]
    by_cases hk2 : k < 255 - i
    · simp only [show k < 255 by omega, show k - (127 - i) < 128 by omega, true_and,
        show 254 - k ≥ i by omega, decide_true, Bool.true_and,
        show 127 - (k - (127 - i)) = 254 - k - i by omega]
    · simp only [show ¬ k - (127 - i) < 128 by omega, false_and, ite_false]
      by_cases hk3 : k < 255
      · simp [hk3, show ¬ 254 - k ≥ i by omega]
      · simp [hk3]
  · simp only [hk, ite_false]
    rw [testBit_ge b hb _ (by omega)]
    simp

theorem toPoly_eq_reflect (a : Nat) :
    toPoly a = ∑ i ∈ Finset.range 128, if a.testBit i then (X : (ZMod 2)[X]) ^ (127 - i) else 0 := by
  unfold toPoly poly
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  dsimp only
  simp only [show 128 - 1 - i = 127 - i by omega, show 127 - (127 - i) = i by omega]

theorem wide_clmul_fold (a b : Nat) (hb : b < 2 ^ 128) (n : Nat) (hn : n ≤ 128) :
    wide (clmul n a b) =
      (∑ i ∈ Finset.range n, if a.testBit i then (X : (ZMod 2)[X]) ^ (127 - i) else 0) *
        toPoly b := by
  induction n with
  | zero => simp [clmul, wide_zero]
  | succ n ih =>
    unfold clmul at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, add_mul, ← ih (by omega)]
    split
    · rw [wide_xor, wide_shiftLeft b n hb (by omega)]
    · simp

/-- `clmul` is the polynomial product, reflected over 255 coefficients. -/
theorem wide_clmul (a b : Nat) (hb : b < 2 ^ 128) :
    wide (clmul 128 a b) = toPoly a * toPoly b := by
  rw [wide_clmul_fold a b hb 128 le_rfl, ← toPoly_eq_reflect]

/-! ## The reduction -/

/-- `x^0 + x^1 + x^2 + x^7` times a block, below `x^128`: the block shifted right by 0, 1, 2
and 7. -/
def foldR (v : Nat) : Nat := v ^^^ (v >>> 1) ^^^ (v >>> 2) ^^^ (v >>> 7)

/-- The part of `x^0 + x^1 + x^2 + x^7` times a block from `x^128` up, as a block. -/
def spillR (v : Nat) : Nat :=
  ((v <<< 127) % 2 ^ 128) ^^^ ((v <<< 126) % 2 ^ 128) ^^^ ((v <<< 121) % 2 ^ 128)

/-- `reduce` on the integers. -/
def reduceNat (high low : Nat) : Nat :=
  let top := ((high <<< 1) % 2 ^ 128) ||| (low >>> 127)
  let low1 := (low <<< 1) % 2 ^ 128
  let folded := low1 ^^^ (low1 >>> 1) ^^^ (low1 >>> 2) ^^^ (low1 >>> 7)
  let spill := ((low1 <<< 127) % 2 ^ 128) ^^^ ((low1 <<< 126) % 2 ^ 128) ^^^
    ((low1 <<< 121) % 2 ^ 128)
  top ^^^ folded ^^^ spill ^^^ (spill >>> 1) ^^^ (spill >>> 2) ^^^ (spill >>> 7)

theorem mod_lt' (v : Nat) : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by norm_num)

theorem spillR_lt (v : Nat) : spillR v < 2 ^ 128 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (mod_lt' _) (mod_lt' _)) (mod_lt' _)

theorem shiftRight_lt (v s : Nat) (hv : v < 2 ^ 128) : v >>> s < 2 ^ 128 :=
  lt_of_le_of_lt (Nat.shiftRight_le v s) hv

theorem foldR_lt (v : Nat) (hv : v < 2 ^ 128) : foldR v < 2 ^ 128 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv (shiftRight_lt _ _ hv))
    (shiftRight_lt _ _ hv)) (shiftRight_lt _ _ hv)

/-- A block times `1 + x + x^2 + x^7` is `foldR` below `x^128` and `spillR` from `x^128` up. -/
theorem toPoly_mul_rPoly (v : Nat) (hv : v < 2 ^ 128) :
    toPoly v * rPoly = toPoly (foldR v) + X ^ 128 * toPoly (spillR v) := by
  have h1 := toPoly_mul_X_pow v 1 hv (by norm_num)
  have h2 := toPoly_mul_X_pow v 2 hv (by norm_num)
  have h7 := toPoly_mul_X_pow v 7 hv (by norm_num)
  have e : toPoly v * rPoly = toPoly v * X ^ 7 + toPoly v * X ^ 2 + toPoly v * X ^ 1 + toPoly v := by
    unfold rPoly; ring
  rw [e, h1, h2, h7]
  simp only [foldR, spillR, toPoly_xor, show 128 - 1 = 127 by rfl, show 128 - 2 = 126 by rfl,
    show 128 - 7 = 121 by rfl]
  ring

theorem testBit_spillR (v j : Nat) :
    (spillR v).testBit j = (decide (j < 128) &&
      ((decide (j ≥ 127) && v.testBit (j - 127)) ^^ (decide (j ≥ 126) && v.testBit (j - 126)) ^^
        (decide (j ≥ 121) && v.testBit (j - 121)))) := by
  simp only [spillR, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  cases decide (j < 128) <;> simp

/-- The second fold has nothing to spill: `spillR` leaves only bits 121 and up. -/
theorem spillR_spillR (v : Nat) : spillR (spillR v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlow : ∀ m < 121, (spillR v).testBit m = false := by
    intro m hm
    rw [testBit_spillR]
    simp [show ¬ m ≥ 127 by omega, show ¬ m ≥ 126 by omega, show ¬ m ≥ 121 by omega]
  rw [testBit_spillR, Nat.zero_testBit]
  by_cases hj : j < 128
  · rw [hlow (j - 127) (by omega), hlow (j - 126) (by omega), hlow (j - 121) (by omega)]
    simp
  · simp [hj]

/-- The 256-bit carry-less product, shifted left by one, as the block of its coefficients 0 to
127 plus `x^128` times the block of its coefficients 128 to 255. -/
theorem wide_split (high low : Nat) (hl : low < 2 ^ 128) :
    wide (high * 2 ^ 128 + low) =
      toPoly (((high <<< 1) % 2 ^ 128) ||| (low >>> 127)) +
        X ^ 128 * toPoly ((low <<< 1) % 2 ^ 128) := by
  rw [Nat.mul_comm]
  ext k
  simp only [coeff_add, coeff_wide, coeff_X_pow_mul', coeff_toPoly, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_mul_add high hl]
  by_cases hk : k < 127
  · simp only [show k < 255 by omega, true_and, show ¬ 128 ≤ k by omega, ite_false, add_zero,
      show k < 128 by omega, show ¬ 254 - k < 128 by omega, show 127 - k < 128 by omega,
      decide_true, Bool.true_and, show 127 - k ≥ 1 by omega,
      show 254 - k - 128 = 127 - k - 1 by omega]
    rw [testBit_ge low hl (127 + (127 - k)) (by omega)]
    simp
  by_cases hk1 : k = 127
  · subst hk1
    simp
  replace hk : ¬ k < 128 := by omega
  · simp only [hk, false_and, ite_false, zero_add, show 128 ≤ k by omega, ite_true]
    by_cases hk2 : k < 255
    · simp only [hk2, true_and, show 254 - k < 128 by omega, ite_true,
        show k - 128 < 128 by omega, show 127 - (k - 128) < 128 by omega, decide_true,
        Bool.true_and, show 127 - (k - 128) ≥ 1 by omega, show 127 - (k - 128) - 1 = 254 - k by omega]
    · simp only [hk2, false_and, ite_false]
      by_cases hk3 : k - 128 < 128
      · simp [hk3, show ¬ 127 - (k - 128) ≥ 1 by omega]
      · simp [hk3]

/-- `reduce`'s result is the carry-less product modulo `g`. -/
theorem φ_reduceNat (high low : Nat) (hl : low < 2 ^ 128) :
    φ (reduceNat high low) = AdjoinRoot.mk g (wide (high * 2 ^ 128 + low)) := by
  have hlow1 : (low <<< 1) % 2 ^ 128 < 2 ^ 128 := mod_lt' _
  have e1 := toPoly_mul_rPoly _ hlow1
  have e2 := toPoly_mul_rPoly _ (spillR_lt ((low <<< 1) % 2 ^ 128))
  rw [spillR_spillR, toPoly_zero, mul_zero, add_zero] at e2
  rw [wide_split high low hl, map_add, mk_X128_mul, mul_comm rPoly, e1, map_add, mk_X128_mul,
    mul_comm rPoly, e2]
  simp only [reduceNat, φ_xor]
  unfold φ foldR spillR
  simp only [toPoly_xor, map_add]
  ring

theorem reduceNat_eq (high low : Nat) :
    reduceNat high low = (((high <<< 1) % 2 ^ 128) ||| (low >>> 127)) ^^^
      foldR ((low <<< 1) % 2 ^ 128) ^^^ foldR (spillR ((low <<< 1) % 2 ^ 128)) := by
  simp only [reduceNat, foldR, spillR, Nat.xor_assoc]

/-- `reduce`'s result is a block. -/
theorem reduceNat_lt (high low : Nat) (hl : low < 2 ^ 128) : reduceNat high low < 2 ^ 128 := by
  rw [reduceNat_eq]
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.or_lt_two_pow (mod_lt' _) (shiftRight_lt _ _ hl)) (foldR_lt _ (mod_lt' _)))
    (foldR_lt _ (spillR_lt _))

theorem U128_size : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]

/-- `reduce` (`src/ghash/mod.rs`) computes `reduceNat`. -/
@[step] theorem reduce_spec (high low : Std.U128) :
    ghash.reduce high low ⦃ r => r.val = reduceNat high.val low.val ⦄ := by
  unfold ghash.reduce
  step*
  simp_all [reduceNat, U128_size]

theorem mk_wide_clmul (X H : Block) :
    AdjoinRoot.mk g (wide (clmul 128 (int X) (int H))) = ψ X * ψ H := by
  rw [wide_clmul _ _ (int_lt H), map_mul]
  rfl

/-- SP 800-38D section 6.3: given the carry-less product `high · 2^128 + low` of `int(X)` and
`int(H)`, as the soft and PMULL backends return it, `reduce` returns `int(X • H)`. -/
theorem reduce_mul (X H : Block) (high low : Std.U128)
    (h : high.val * 2 ^ 128 + low.val = clmul 128 (int X) (int H)) :
    ghash.reduce high low ⦃ r => r.val = int (mul X H) ⦄ := by
  step as ⟨r, hr⟩
  have hrl : r.val < 2 ^ 128 := by scalar_tac
  apply φ_inj hrl (int_lt _)
  have hl : low.val < 2 ^ 128 := by scalar_tac
  rw [hr, φ_reduceNat _ _ hl, h, mk_wide_clmul]
  exact (ψ_mul X H).symm

theorem mul_add_xor (h1 l1 h2 l2 : Nat) (hl1 : l1 < 2 ^ 128) (hl2 : l2 < 2 ^ 128) :
    (h1 ^^^ h2) * 2 ^ 128 + (l1 ^^^ l2) = (h1 * 2 ^ 128 + l1) ^^^ (h2 * 2 ^ 128 + l2) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.mul_comm _ (2 ^ 128), Nat.testBit_xor,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hl1 hl2),
    Nat.testBit_two_pow_mul_add _ hl1, Nat.testBit_two_pow_mul_add _ hl2]
  split <;> simp

/-- The reduction is GF(2)-linear: reducing an exclusive-or of 256-bit values is the
exclusive-or of their reductions. -/
theorem reduceNat_xor (h1 l1 h2 l2 : Nat) (hl1 : l1 < 2 ^ 128) (hl2 : l2 < 2 ^ 128) :
    reduceNat (h1 ^^^ h2) (l1 ^^^ l2) = reduceNat h1 l1 ^^^ reduceNat h2 l2 := by
  have hl := Nat.xor_lt_two_pow hl1 hl2
  apply φ_inj (reduceNat_lt _ _ hl)
    (Nat.xor_lt_two_pow (reduceNat_lt _ _ hl1) (reduceNat_lt _ _ hl2))
  rw [φ_xor, φ_reduceNat _ _ hl, φ_reduceNat _ _ hl1, φ_reduceNat _ _ hl2,
    mul_add_xor _ _ _ _ hl1 hl2, wide_xor, map_add]

/-- The exclusive-or of a list of numbers, from `init`. -/
def xorList (init : Nat) (l : List Nat) : Nat := l.foldl (· ^^^ ·) init

theorem reduce_sum_aux (ps : List (Block × Block)) (c : Nat) (Z : Block)
    (hc : AdjoinRoot.mk g (wide c) = ψ Z) :
    AdjoinRoot.mk g (wide (xorList c (ps.map fun p => clmul 128 (int p.1) (int p.2)))) =
      ψ ((ps.map fun p => mul p.1 p.2).foldl (Vector.zipWith (· ^^^ ·)) Z) := by
  induction ps generalizing c Z with
  | nil => simpa [xorList] using hc
  | cons p ps ih =>
    simp only [xorList, List.map_cons, List.foldl_cons] at ih ⊢
    apply ih
    rw [wide_xor, map_add, hc, mk_wide_clmul, ψ_xor, ψ_mul]

/-- The aggregated form: when `high · 2^128 + low` is the exclusive-or of the carry-less products
of the pairs `(A_j, B_j)`, `reduce` returns `int(⊕_j A_j • B_j)`. With the pairs
`(Y_0 ⊕ X_1, H^8), (X_2, H^7), …, (X_8, H)` this is one reduction for eight GHASH blocks. -/
theorem reduce_sum (ps : List (Block × Block)) (high low : Std.U128)
    (h : high.val * 2 ^ 128 + low.val = xorList 0 (ps.map fun p => clmul 128 (int p.1) (int p.2))) :
    ghash.reduce high low ⦃ r => r.val = int (xorBlocks (ps.map fun p => mul p.1 p.2)) ⦄ := by
  step as ⟨r, hr⟩
  have hrl : r.val < 2 ^ 128 := by scalar_tac
  apply φ_inj hrl (int_lt _)
  have hl : low.val < 2 ^ 128 := by scalar_tac
  rw [hr, φ_reduceNat _ _ hl, h]
  exact reduce_sum_aux ps 0 (ofInt 0) (by rw [wide_zero, map_zero, ψ_zero])

end AesGcm.Gf128
