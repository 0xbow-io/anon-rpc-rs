import AesGcm.Proofs.PolyvalSpec
import AesGcm.Proofs.Gf128Twist

/-!
# POLYVAL's own bit order in the field

The PMULL POLYVAL kernel of `src/polyval/pmull.rs` multiplies blocks in RFC 8452's own bit order:
bit `i` of a block's little-endian integer is the coefficient of `x^i`. This module reads such an
integer in the field `F` of `Gf128` as `ν v = Σ bit_i(v) · Y^i`, where `Y = x^-1` in `F`
(`root_mul_Y`). Then the carry-less product of 64-bit halves is the product (`ν_clmul`), the
fold by `POLY = x^63 + x^62 + x^57` that `factors` and `reduce` run multiplies by `x^-64` of
POLYVAL's field, which is `ρ^64` here (`ν_swapFold`), and RFC 8452's `dot(a, b) = a · b · x^-128`
is `ν a · ν b · ρ^128` (`ν_dot`), since `φ v = ρ^127 · ν v` (`φ_eq_ν`). So POLYVAL is the
Horner fold `S ↦ (S + X) · κ H` with `κ H = ν H · ρ^128` (`ν_polyval`).
-/

namespace AesGcm.PolyvalPmull

open Polynomial AesGcm.Gf128 AesGcm.Clmul AesGcm.ClmulSoft Aead.Spec

scoped notation "ρ" => AdjoinRoot.root AesGcm.Gf128.g

/-! ## Polynomials in POLYVAL's bit order -/

/-- `v` as the polynomial whose coefficient of `x^k` is bit `k`, for `k < n`. -/
noncomputable def up (n v : Nat) : (ZMod 2)[X] := poly n (fun k => v.testBit k)

theorem coeff_up (n v k : Nat) :
    (up n v).coeff k = if k < n ∧ v.testBit k = true then 1 else 0 :=
  coeff_poly _ _ _

theorem up_xor (n a b : Nat) : up n (a ^^^ b) = up n a + up n b := by
  ext k
  simp only [coeff_up, coeff_add, Nat.testBit_xor]
  by_cases hk : k < n
  · simp only [hk, true_and]
    exact (zmod2_cases _ _).symm
  · simp [hk]

theorem up_zero (n : Nat) : up n 0 = 0 := by
  ext k
  simp [coeff_up]

theorem up_widen (n m v : Nat) (hv : v < 2 ^ n) (h : n ≤ m) : up m v = up n v := by
  ext k
  simp only [coeff_up]
  by_cases hk : k < n
  · simp [hk, show k < m by omega]
  · have : v.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hk, this]

theorem up_shl (n s v : Nat) : up (n + s) (v <<< s) = X ^ s * up n v := by
  ext k
  rw [coeff_X_pow_mul', coeff_up, Nat.testBit_shiftLeft]
  by_cases hk : s ≤ k
  · simp only [hk, ↓reduceIte, coeff_up]
    by_cases hk2 : k < n + s
    · simp [hk, hk2, show k - s < n by omega]
    · simp [hk2, show ¬ k - s < n by omega]
  · simp only [hk, ↓reduceIte]
    simp [show ¬ k ≥ s by omega]

theorem up_clmul (n m a b : Nat) (hb : b < 2 ^ m) :
    up (n + m) (clmul n a b) = up n a * up m b := by
  induction n with
  | zero => simp [clmul_zero, up, poly]
  | succ n ih =>
    have hc : clmul n a b < 2 ^ (n + m) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp [clmul_zero]
      · exact lt_of_lt_of_le (clmul_lt n m a b h0 hb)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e1 : up (n + 1 + m) (clmul n a b) = up (n + m) (clmul n a b) :=
      up_widen _ _ _ hc (by omega)
    have e2 : up (n + 1 + m) (b <<< n) = X ^ n * up m b := by
      rw [show n + 1 + m = (m + 1) + n by omega, up_shl, up_widen m (m + 1) b hb (by omega)]
    have e3 : up (n + 1) a = up n a + if a.testBit n then X ^ n else 0 := poly_succ _ _
    rw [clmul_succ, e3]
    by_cases hbit : a.testBit n = true
    · simp only [hbit, ↓reduceIte]
      rw [up_xor, e1, e2, ih]
      ring
    · simp only [hbit, ↓reduceIte, Bool.false_eq_true]
      rw [e1, ih]
      simp

/-! ## `x^-1` in the field -/

theorem two_F : (2 : F) = 0 := by
  have h : (AdjoinRoot.of g) (2 : ZMod 2) = 2 := map_ofNat _ 2
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, map_zero] at h
  exact h.symm

theorem add_self_F (x : F) : x + x = 0 := by
  rw [← two_mul, two_F, zero_mul]

/-- `x^127 + x^6 + x + 1`, the inverse of `x` modulo `g`. -/
noncomputable def Y : F := AdjoinRoot.mk g (X ^ 127 + X ^ 6 + X + 1)

theorem root_mul_Y : ρ * Y = 1 := by
  have h : (X : (ZMod 2)[X]) * (X ^ 127 + X ^ 6 + X + 1) + 1 = g := by
    unfold g
    ring
  have h2 : ρ * Y + 1 = 0 := by
    rw [Y, ← AdjoinRoot.mk_X, ← map_mul, ← map_one (AdjoinRoot.mk g), ← map_add, h,
      AdjoinRoot.mk_self]
  calc ρ * Y = ρ * Y + 1 + 1 := by rw [add_assoc (ρ * Y) 1 1, add_self_F, add_zero]
    _ = 1 := by rw [h2, zero_add]

theorem root_pow_mul_Y_pow (k : Nat) : ρ ^ k * Y ^ k = 1 := by
  rw [← mul_pow, root_mul_Y, one_pow]

theorem root128 : ρ ^ 128 = ρ ^ 7 + ρ ^ 2 + ρ + 1 := by
  have h := mk_X128
  simp only [rPoly, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact h

/-! ## Integers in POLYVAL's bit order -/

/-- A POLYVAL integer as a field element: bit `i` stands for `Y^i = x^-i`. -/
noncomputable def ν (v : Nat) : F := Polynomial.aeval Y (up 128 v)

theorem ν_xor (a b : Nat) : ν (a ^^^ b) = ν a + ν b := by
  simp [ν, up_xor]

theorem ν_zero : ν 0 = 0 := by
  simp [ν, up_zero]

theorem ν_of_lt (n v : Nat) (hv : v < 2 ^ n) (hn : n ≤ 128) : ν v = Polynomial.aeval Y (up n v) := by
  rw [ν, up_widen n 128 v hv hn]

/-- The carry-less product of two halves is the product. -/
theorem ν_clmul (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ν (clmul 64 a b) = ν a * ν b := by
  show Polynomial.aeval Y (up (64 + 64) (clmul 64 a b)) = ν a * ν b
  rw [up_clmul 64 64 a b hb, map_mul, ← ν_of_lt 64 a ha (by norm_num),
    ← ν_of_lt 64 b hb (by norm_num)]

theorem ν_shl64 (v : Nat) (hv : v < 2 ^ 64) : ν (v <<< 64) = Y ^ 64 * ν v := by
  show Polynomial.aeval Y (up (64 + 64) (v <<< 64)) = Y ^ 64 * ν v
  rw [up_shl, map_mul, map_pow, aeval_X, ← ν_of_lt 64 v hv (by norm_num)]

theorem shr64_lt (v : Nat) (hv : v < 2 ^ 128) : v >>> 64 < 2 ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by norm_num; omega)

theorem mod64_lt (v : Nat) : v % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)

/-- A 128-bit integer from its halves. -/
theorem ν_halves (v : Nat) (hv : v < 2 ^ 128) : ν v = ν (v % 2 ^ 64) + Y ^ 64 * ν (v >>> 64) := by
  conv_lhs => rw [halves_eq v]
  rw [ν_xor, ν_shl64 _ (shr64_lt v hv)]

theorem ν_one_shl (s : Nat) (hs : s < 128) : ν (1 <<< s) = Y ^ s := by
  have hb : 1 <<< s < 2 ^ (1 + s) := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [ν_of_lt (1 + s) _ hb (by omega), up_shl, map_mul, map_pow, aeval_X]
  have : up 1 1 = 1 := by simp [up, poly]
  rw [this, map_one, mul_one]

theorem ν_foldK : ν foldK = Y ^ 63 + Y ^ 62 + Y ^ 57 := by
  rw [foldK_eq, ν_xor, ν_xor, ν_one_shl 63 (by norm_num), ν_one_shl 62 (by norm_num),
    ν_one_shl 57 (by norm_num)]

theorem foldK_lt : foldK < 2 ^ 64 := by unfold foldK; norm_num

/-- `x^-64 = x^64 + x^63 + x^62 + x^57` in POLYVAL's field, read here: `ρ^64`. -/
theorem root64 : ρ ^ 64 = Y ^ 64 + ν foldK := by
  rw [ν_foldK]
  have key : ρ ^ 64 * (Y ^ 64 + Y ^ 63 + Y ^ 62 + Y ^ 57) = 1 + ρ + ρ ^ 2 + ρ ^ 7 := by
    have : ρ ^ 64 * (Y ^ 64 + Y ^ 63 + Y ^ 62 + Y ^ 57) =
        (ρ * Y) ^ 64 + ρ * (ρ * Y) ^ 63 + ρ ^ 2 * (ρ * Y) ^ 62 + ρ ^ 7 * (ρ * Y) ^ 57 := by ring
    rw [this, root_mul_Y]
    ring
  calc ρ ^ 64 = (ρ * Y) ^ 64 * ρ ^ 64 := by rw [root_mul_Y, one_pow, one_mul]
    _ = Y ^ 64 * ρ ^ 128 := by ring
    _ = Y ^ 64 * (ρ ^ 64 * (Y ^ 64 + Y ^ 63 + Y ^ 62 + Y ^ 57)) := by rw [root128, key]; ring
    _ = (ρ * Y) ^ 64 * (Y ^ 64 + Y ^ 63 + Y ^ 62 + Y ^ 57) := by ring
    _ = Y ^ 64 + (Y ^ 63 + Y ^ 62 + Y ^ 57) := by rw [root_mul_Y, one_pow, one_mul]; ring

/-- The fold `factors` and `reduce` run: the halves exchanged, plus the low half times `POLY`,
is the value times `x^-64` of POLYVAL's field. -/
theorem ν_swapFold (f : Nat) (hf : f < 2 ^ 128) :
    ν (swap64 f ^^^ clmul 64 (f % 2 ^ 64) foldK) = ρ ^ 64 * ν f := by
  unfold swap64
  rw [ν_xor, ν_xor, ν_shl64 _ (mod64_lt f), ν_clmul _ _ (mod64_lt f) foldK_lt, ν_halves f hf]
  rw [show ρ ^ 64 * (ν (f % 2 ^ 64) + Y ^ 64 * ν (f >>> 64)) =
      ρ ^ 64 * ν (f % 2 ^ 64) + (ρ * Y) ^ 64 * ν (f >>> 64) by ring, root_mul_Y, one_pow, root64]
  ring

/-! ## The spec's field -/

/-- GHASH's reading of an integer is POLYVAL's times `x^127`. -/
theorem φ_eq_ν (v : Nat) : φ v = ρ ^ 127 * ν v := by
  have e1 : φ v = ∑ k ∈ Finset.range 128, if v.testBit (127 - k) then ρ ^ k else 0 := by
    simp only [φ, toPoly, poly, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  have e2 : ν v = ∑ k ∈ Finset.range 128, if v.testBit k then Y ^ k else 0 := by
    simp only [ν, up, poly, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  rw [e1, e2, Finset.mul_sum]
  symm
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp only [show 128 - 1 - k = 127 - k by omega]
  split_ifs
  · rw [show ρ ^ 127 = ρ ^ k * ρ ^ (127 - k) by rw [← pow_add]; congr 1; omega, mul_assoc,
      root_pow_mul_Y_pow, mul_one]
  · rw [mul_zero]

theorem pint_lt (A : Vector UInt8 16) : Polyval.int A < 2 ^ 128 := PolyvalSpec.int_lt' A

/-- RFC 8452's `dot(a, b) = a · b · x^-128`. -/
theorem ν_dot (A B : Vector UInt8 16) :
    ν (Polyval.int (Polyval.dot A B)) = ν (Polyval.int A) * ν (Polyval.int B) * ρ ^ 128 := by
  obtain ⟨h1, h2⟩ := PolyvalSpec.φ_dot (Polyval.int A) (Polyval.int B) (pint_lt B)
  have hD : Polyval.int (Polyval.dot A B) = Nat.repeat Polyval.divX 128
      (Polyval.clmul (Polyval.int A) (Polyval.int B)) := by
    unfold Polyval.dot
    exact PolyvalSpec.int_ofInt' _ h1
  rw [← hD, φ_eq_ν, φ_eq_ν, φ_eq_ν] at h2
  calc _ = (ρ * Y) ^ 127 * ν (Polyval.int (Polyval.dot A B)) := by
        rw [root_mul_Y, one_pow, one_mul]
    _ = Y ^ 127 * (ρ ^ 127 * ν (Polyval.int (Polyval.dot A B))) := by ring
    _ = Y ^ 127 * (ρ ^ 127 * ν (Polyval.int A) * (ρ ^ 127 * ν (Polyval.int B)) * ρ) := by rw [h2]
    _ = (ρ * Y) ^ 127 * (ν (Polyval.int A) * ν (Polyval.int B) * ρ ^ 128) := by ring
    _ = _ := by rw [root_mul_Y, one_pow, one_mul]

theorem pint_xor (A B : Vector UInt8 16) :
    Polyval.int (Vector.zipWith (· ^^^ ·) A B) = Polyval.int A ^^^ Polyval.int B := by
  rw [PolyvalSpec.int_rev, PolyvalSpec.rev_xor, Gf128.int_xor, ← PolyvalSpec.int_rev,
    ← PolyvalSpec.int_rev]

theorem pint_zero : Polyval.int (Polyval.ofInt 0) = 0 := PolyvalSpec.int_ofInt' 0 (by norm_num)

/-- The POLYVAL multiplier of the key `H`: `dot(X, H)` is `ν X · κ H`. -/
noncomputable def κ (H : Vector UInt8 16) : F := ν (Polyval.int H) * ρ ^ 128

/-- Horner's fold of the field values of blocks. -/
noncomputable def horner (k s : F) (xs : List F) : F := xs.foldl (fun s x => (s + x) * k) s

theorem horner_append (k s : F) (a b : List F) : horner k s (a ++ b) = horner k (horner k s a) b := by
  simp [horner, List.foldl_append]

theorem horner_cons (k s x : F) (xs : List F) : horner k s (x :: xs) = horner k ((s + x) * k) xs := rfl

theorem horner_nil (k s : F) : horner k s [] = s := rfl

/-- A block's field value. -/
noncomputable def fv (X : Vector UInt8 16) : F := ν (Polyval.int X)

/-- RFC 8452 section 3's POLYVAL is Horner's fold by `κ H`. -/
theorem ν_polyval (H : Vector UInt8 16) (Xs : List (Vector UInt8 16)) :
    fv (Polyval.polyval H Xs) = horner (κ H) 0 (Xs.map fv) := by
  have key : ∀ S, fv (Xs.foldl (fun S Xj => Polyval.dot (Vector.zipWith (· ^^^ ·) S Xj) H) S) =
      horner (κ H) (fv S) (Xs.map fv) := by
    induction Xs with
    | nil => intro S; rfl
    | cons X Xs ih =>
      intro S
      simp only [List.foldl_cons, List.map_cons, horner_cons]
      rw [ih]
      congr 1
      rw [fv, ν_dot, pint_xor, ν_xor, κ]
      simp only [fv]
      ring
  unfold Polyval.polyval
  rw [key, fv, pint_zero, ν_zero]

theorem bv_inj {A B : Vector UInt8 16} (h : fv A = fv B) : A = B := by
  have h1 : φ (Polyval.int A) = φ (Polyval.int B) := by
    rw [φ_eq_ν, φ_eq_ν]
    unfold fv at h
    rw [h]
  have h2 := φ_inj (pint_lt A) (pint_lt B) h1
  rw [PolyvalSpec.int_rev, PolyvalSpec.int_rev] at h2
  have h3 := Gf128.int_injective h2
  rw [← PolyvalSpec.rev_rev A, ← PolyvalSpec.rev_rev B, h3]

end AesGcm.PolyvalPmull
