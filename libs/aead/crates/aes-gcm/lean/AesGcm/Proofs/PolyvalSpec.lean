import AesGcm.Proofs.Gf128Reduce
import AesGcm.Proofs.ClmulSoftNat
import Aead.Spec.Polyval

/-!
# POLYVAL through GHASH (RFC 8452 appendix A)

RFC 8452's appendix A computes POLYVAL with GHASH: byte-reverse `H` and multiply it by `x` in
GHASH's field (`mulX_GHASH`), byte-reverse every input block, run GHASH, and byte-reverse the
result. This module proves that identity for the specifications (`polyval_eq_ghash`):
`Aead.Spec.Polyval.polyval` of section 3 against `Aead.Spec.Gcm.ghashBlocks` of SP 800-38D.

A POLYVAL block's integer `Polyval.int X` (little-endian) is the GHASH integer of the reversed
block (`int_rev`), so both live in `Gf128.F` through `φ`: POLYVAL's coefficient of `x^k`, bit `k`,
is GHASH's coefficient of `x^(127 - k)`. In that reading the carry-less product is the product of
the reflected polynomials (`wide_clmul`), and each `divX` step leaves the residue
modulo `g` unchanged while the reflected width drops by one, because POLYVAL's modulus reflected
over 129 coefficients is `g` (`W_P`). The 128th step multiplies by `x` (`divX_last`), so
`dot(a, b)` maps to `φ a · φ b · x` (`φ_dot`), and the GHASH key `mulX_GHASH(ByteReverse(H))`
maps to `φ H · x`.
-/

namespace AesGcm.PolyvalSpec

open Aead.Spec Polynomial AesGcm.Gf128 AesGcm.Clmul

/-! ## Reflected polynomials of any width -/

/-- `v` as the polynomial whose coefficient of `x^k` is bit `n - 1 - k`, for `k < n`. -/
noncomputable def W (n v : Nat) : (ZMod 2)[X] := poly n (fun k => v.testBit (n - 1 - k))

theorem coeff_W (n v k : Nat) :
    (W n v).coeff k = if k < n ∧ v.testBit (n - 1 - k) = true then 1 else 0 :=
  coeff_poly _ _ _

theorem W_128 (v : Nat) : W 128 v = toPoly v := rfl

theorem W_255 (v : Nat) : W 255 v = wide v := rfl

theorem W_xor (n a b : Nat) : W n (a ^^^ b) = W n a + W n b := by
  ext k
  simp only [coeff_W, coeff_add, Nat.testBit_xor]
  by_cases hk : k < n
  · simp only [hk, true_and]
    exact (zmod2_cases _ _).symm
  · simp [hk]

theorem W_shift (m n v : Nat) (hv : v < 2 ^ m) (hmn : m ≤ n) : W n v = X ^ (n - m) * W m v := by
  ext k
  simp only [coeff_W, coeff_X_pow_mul']
  by_cases hk : n - m ≤ k
  · have e1 : k - (n - m) < m ↔ k < n := by omega
    have e2 : m - 1 - (k - (n - m)) = n - 1 - k := by omega
    simp only [hk, ite_true, e1, e2]
  · have : v.testBit (n - 1 - k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hk, this]

theorem testBit_half (v j : Nat) : (v / 2).testBit j = v.testBit (j + 1) := by
  rw [show v / 2 = v >>> 1 by simp [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight,
    Nat.add_comm]

theorem W_half (n v : Nat) (hv0 : v % 2 = 0) : W (n - 1) (v / 2) = W n v := by
  ext k
  simp only [coeff_W, testBit_half]
  by_cases hk : k + 1 < n
  · simp only [show k < n - 1 by omega, show k < n by omega, true_and,
      show n - 1 - 1 - k + 1 = n - 1 - k by omega]
  · by_cases hk2 : k + 1 = n
    · have h0 : v.testBit 0 = false := by simp [Nat.testBit_zero, hv0]
      simp [show ¬ k < n - 1 by omega, show n - 1 - k = 0 by omega, h0]
    · simp [show ¬ k < n - 1 by omega, show ¬ k < n by omega]

/-! ## POLYVAL's modulus and `divX` -/

theorem P_lt : Polyval.P < 2 ^ 129 := by unfold Polyval.P; norm_num

theorem P_odd : Polyval.P % 2 = 1 := by unfold Polyval.P; norm_num

theorem testBit_P : ∀ k < 129,
    Polyval.P.testBit (128 - k) = (k == 0 || k == 1 || k == 2 || k == 7 || k == 128) := by
  unfold Polyval.P
  decide

/-- POLYVAL's modulus reflected over 129 coefficients is GHASH's `g`. -/
theorem W_P : W 129 Polyval.P = g := by
  ext k
  rw [coeff_W, show 129 - 1 - k = 128 - k by omega]
  have hg : g.coeff k = if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 7 ∨ k = 128 then 1 else 0 := by
    unfold g
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    by_cases h0 : k = 0
    · subst h0; decide
    by_cases h1 : k = 1
    · subst h1; decide
    by_cases h2 : k = 2
    · subst h2; decide
    by_cases h7 : k = 7
    · subst h7; decide
    by_cases h8 : k = 128
    · subst h8; decide
    simp [h0, h1, h2, h7, h8, Ne.symm h1]
  rw [hg]
  by_cases hk : k < 129
  · rw [testBit_P k hk]
    by_cases h0 : k = 0
    · subst h0; decide
    by_cases h1 : k = 1
    · subst h1; decide
    by_cases h2 : k = 2
    · subst h2; decide
    by_cases h7 : k = 7
    · subst h7; decide
    by_cases h8 : k = 128
    · subst h8; decide
    simp [h0, h1, h2, h7, h8, hk]
  · have : ¬ (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 7 ∨ k = 128) := by omega
    simp [hk, this]

theorem mk_W_P (n : Nat) (hn : 129 ≤ n) : AdjoinRoot.mk g (W n Polyval.P) = 0 := by
  rw [W_shift 129 n _ P_lt hn, W_P, map_mul, AdjoinRoot.mk_self, mul_zero]

theorem two_pow_pred (n : Nat) (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- One `divX` step from width `n ≥ 129`: width `n - 1`, the same residue. -/
theorem divX_step (n v : Nat) (hn : 129 ≤ n) (hv : v < 2 ^ n) :
    Polyval.divX v < 2 ^ (n - 1) ∧
      AdjoinRoot.mk g (W (n - 1) (Polyval.divX v)) = AdjoinRoot.mk g (W n v) := by
  have h2 := two_pow_pred n (by omega)
  unfold Polyval.divX
  split
  · next h0 =>
    exact ⟨by omega, by rw [W_half n v h0]⟩
  · next h1 =>
    have hw : v ^^^ Polyval.P < 2 ^ n :=
      Nat.xor_lt_two_pow hv (lt_of_lt_of_le P_lt (Nat.pow_le_pow_right (by norm_num) hn))
    have hw0 : (v ^^^ Polyval.P) % 2 = 0 := by
      have h := Nat.testBit_xor v Polyval.P 0
      simp only [Nat.testBit_zero, show v % 2 = 1 by omega, P_odd, decide_true,
        Bool.xor_self] at h
      simp only [decide_eq_false_iff_not] at h
      omega
    refine ⟨by omega, ?_⟩
    rw [W_half n _ hw0, W_xor, map_add, mk_W_P n hn, add_zero]

theorem repeat_spec (v : Nat) (hv : v < 2 ^ 255) (j : Nat) (hj : j ≤ 127) :
    Nat.repeat Polyval.divX j v < 2 ^ (255 - j) ∧
      AdjoinRoot.mk g (W (255 - j) (Nat.repeat Polyval.divX j v)) = AdjoinRoot.mk g (W 255 v) := by
  induction j with
  | zero => exact ⟨hv, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := divX_step (255 - j) _ (by omega) h1
    rw [show 255 - j - 1 = 255 - (j + 1) by omega] at h3 h4
    exact ⟨h3, h4.trans h2⟩

/-- The last step, from width 128: the residue times `x`. -/
theorem divX_last (v : Nat) (hv : v < 2 ^ 128) :
    Polyval.divX v < 2 ^ 128 ∧ φ (Polyval.divX v) = φ v * AdjoinRoot.root g := by
  obtain ⟨h1, h2⟩ := divX_step 129 v le_rfl (lt_trans hv (by norm_num))
  refine ⟨h1, ?_⟩
  unfold φ
  rw [← W_128, ← W_128, h2, W_shift 128 129 v hv (by norm_num), map_mul, map_pow, AdjoinRoot.mk_X,
    pow_one, mul_comm]

theorem repeat_succ (f : Nat → Nat) (n a : Nat) : Nat.repeat f (n + 1) a = f (Nat.repeat f n a) :=
  rfl

/-- `dot(a, b)`'s integer, read in GHASH's field, is `φ a · φ b · x`. -/
theorem φ_dot (a b : Nat) (hb : b < 2 ^ 128) :
    Nat.repeat Polyval.divX 128 (Polyval.clmul a b) < 2 ^ 128 ∧
      φ (Nat.repeat Polyval.divX 128 (Polyval.clmul a b)) = φ a * φ b * AdjoinRoot.root g := by
  have hc : Polyval.clmul a b < 2 ^ 255 := ClmulSoft.clmul_lt 128 128 a b (by norm_num) hb
  obtain ⟨h1, h2⟩ := repeat_spec _ hc 127 (by norm_num)
  rw [show 255 - 127 = 128 from rfl] at h1 h2
  obtain ⟨h3, h4⟩ := divX_last _ h1
  rw [show Nat.repeat Polyval.divX 128 (Polyval.clmul a b) =
      Polyval.divX (Nat.repeat Polyval.divX 127 (Polyval.clmul a b)) from repeat_succ _ 127 _]
  refine ⟨h3, ?_⟩
  rw [h4]
  unfold φ
  rw [← W_128, h2, W_255, show Polyval.clmul a b = clmul 128 a b from rfl,
    wide_clmul a b hb, map_mul]

/-! ## Blocks -/

/-- RFC 8452's `ByteReverse`. -/
def rev (X : Vector UInt8 16) : Vector UInt8 16 := X.reverse

theorem rev_rev (X : Vector UInt8 16) : rev (rev X) = X := Vector.reverse_reverse X

theorem ofInt_eq (z : Nat) : Polyval.ofInt z = rev (Gcm.ofInt z) := by
  apply Vector.ext
  intro i hi
  simp only [rev, Polyval.ofInt, Gcm.ofInt, Vector.getElem_reverse, Vector.getElem_ofFn]
  congr 3
  omega

/-- A POLYVAL block's integer is the GHASH integer of the reversed block. -/
theorem int_rev (X : Vector UInt8 16) : Polyval.int X = Gcm.int (rev X) := by
  rw [int_eq]
  unfold Polyval.int leBytesToNum toBytes rev
  rw [Vector.toList_reverse, List.foldl_reverse, Array.foldr_toList]
  rfl

theorem int_lt' (X : Vector UInt8 16) : Polyval.int X < 2 ^ 128 := by
  rw [int_rev]
  exact int_lt _

theorem int_ofInt' (z : Nat) (hz : z < 2 ^ 128) : Polyval.int (Polyval.ofInt z) = z := by
  rw [int_rev, ofInt_eq, rev_rev, int_ofInt z hz]

theorem ψ_rev (X : Vector UInt8 16) : ψ (rev X) = φ (Polyval.int X) := by
  unfold ψ
  rw [int_rev]

theorem rev_xor (A B : Vector UInt8 16) :
    rev (Vector.zipWith (· ^^^ ·) A B) = Vector.zipWith (· ^^^ ·) (rev A) (rev B) := by
  apply Vector.ext
  intro i hi
  simp [rev, Vector.getElem_reverse, Vector.getElem_zipWith]

theorem dot_rev (A B : Vector UInt8 16) :
    ψ (rev (Polyval.dot A B)) = ψ (rev A) * ψ (rev B) * AdjoinRoot.root g := by
  obtain ⟨h1, h2⟩ := φ_dot (Polyval.int A) (Polyval.int B) (int_lt' B)
  unfold Polyval.dot
  rw [ψ_rev, int_ofInt' _ h1, h2, ψ_rev, ψ_rev]

/-- Appendix A's `mulX_GHASH`: SP 800-38D's `V · x` on a GHASH block. -/
def mulX (H : Vector UInt8 16) : Vector UInt8 16 :=
  Gcm.ofInt (if Gcm.int H % 2 = 0 then Gcm.int H >>> 1 else (Gcm.int H >>> 1) ^^^ Gcm.R)

theorem ψ_mulX (H : Vector UInt8 16) : ψ (mulX H) = ψ H * AdjoinRoot.root g := by
  obtain ⟨h1, h2⟩ := vstep_spec (Gcm.int H) (int_lt H)
  unfold ψ mulX
  rw [int_ofInt _ h1, h2]

/-- RFC 8452 appendix A: `POLYVAL(H, X_1, ..., X_n) = ByteReverse(GHASH(mulX_GHASH(ByteReverse(H)),
ByteReverse(X_1), ..., ByteReverse(X_n)))`. -/
theorem polyval_eq_ghash (H : Vector UInt8 16) (Xs : List (Vector UInt8 16)) :
    Polyval.polyval H Xs = rev (Gcm.ghashBlocks (mulX (rev H)) (Xs.map rev)) := by
  have key : ∀ S, rev (Xs.foldl (fun S Xj => Polyval.dot (Vector.zipWith (· ^^^ ·) S Xj) H) S) =
      (Xs.map rev).foldl (fun Y Xi => Gcm.mul (Vector.zipWith (· ^^^ ·) Y Xi) (mulX (rev H)))
        (rev S) := by
    induction Xs with
    | nil => intro S; rfl
    | cons X Xs ih =>
      intro S
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      congr 1
      apply ψ_inj
      rw [dot_rev, ψ_mul, rev_xor, ψ_xor, ψ_mulX]
      ring
  unfold Polyval.polyval Gcm.ghashBlocks
  rw [show Gcm.ofInt 0 = rev (Polyval.ofInt 0) by rw [ofInt_eq, rev_rev], ← key, rev_rev]

end AesGcm.PolyvalSpec
