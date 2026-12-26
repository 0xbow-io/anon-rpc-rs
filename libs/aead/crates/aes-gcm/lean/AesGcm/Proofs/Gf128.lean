import AesGcm.Proofs.Gf128Bytes
import AesGcm.Proofs.Clmul
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-!
# GF(2^128) and Algorithm 1 against SP 800-38D section 6.3

A block in integer form `v` is the polynomial over GF(2) whose coefficient of `x^k` is bit
`127 - k` of `v` (`toPoly`), and the field is GF(2)[x] modulo `g = x^128 + x^7 + x^2 + x + 1`
(`F`, as `AdjoinRoot g`). Polynomials of degree below 128 are distinct field elements (`φ_inj`),
so a block identity follows from the field identity of its images. Algorithm 1's `X • Y`
(`Aead.Spec.Gcm.mul`) maps to the field product (`ψ_mul`): its `V_i` is `Y · x^i` and its `Z_i`
sums those for the set bits of `X`. The ring laws then give the algebra GHASH's aggregated
backend relies on: `•` is commutative, associative, distributes over `⊕`, and `0^128` absorbs,
so Algorithm 2 over `X_1 … X_m` is `(Y_0 ⊕ X_1) • H^m ⊕ X_2 • H^(m-1) ⊕ … ⊕ X_m • H`.
-/

namespace AesGcm.Gf128

open Aead.Spec Aead.Spec.Gcm Polynomial

/-- One step of Algorithm 1 on `(Z_i, V_i)`, for `x = int(X)`. -/
def mstep (x : Nat) (zv : Nat × Nat) (i : Nat) : Nat × Nat :=
  (if x.testBit (127 - i) then zv.1 ^^^ zv.2 else zv.1,
   if zv.2 % 2 = 0 then zv.2 >>> 1 else (zv.2 >>> 1) ^^^ R)

theorem mul_eq (X Y : Block) :
    mul X Y = ofInt ((List.range 128).foldl (mstep (int X)) (0, int Y)).1 := by
  unfold mul
  generalize List.range 128 = l
  show (match l.foldl (mstep (int X)) (0, int Y) with | (z, _) => ofInt z) = _
  rcases l.foldl (mstep (int X)) (0, int Y) with ⟨z, v⟩
  rfl

/-! ## GF(2)[x] and the GCM field -/

/-- The polynomial over GF(2) whose coefficient of `x^k` is `f k` for `k < n`, and zero above. -/
noncomputable def poly (n : Nat) (f : Nat → Bool) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range n, if f k then (X : (ZMod 2)[X]) ^ k else 0

theorem coeff_poly (n : Nat) (f : Nat → Bool) (k : Nat) :
    (poly n f).coeff k = if k < n ∧ f k = true then 1 else 0 := by
  simp only [poly, finsetSum_coeff]
  have : ∀ b, (if f b = true then (X : (ZMod 2)[X]) ^ b else 0).coeff k =
      if k = b then (if f b = true then 1 else 0) else 0 := by
    intro b
    by_cases hf : f b = true <;> by_cases hb : k = b <;> simp [hf, hb, coeff_X_pow]
  simp only [this, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hk : k < n <;> simp [hk]

theorem poly_succ (n : Nat) (f : Nat → Bool) :
    poly (n + 1) f = poly n f + if f n then (X : (ZMod 2)[X]) ^ n else 0 := by
  simp only [poly, Finset.sum_range_succ]

/-- SP 800-38D section 6.3's bit order: a block in integer form `v` is the polynomial whose
coefficient of `x^k` is bit `127 - k` of `v`. -/
noncomputable def toPoly (v : Nat) : (ZMod 2)[X] := poly 128 (fun k => v.testBit (127 - k))

theorem coeff_toPoly (v k : Nat) :
    (toPoly v).coeff k = if k < 128 ∧ v.testBit (127 - k) = true then 1 else 0 :=
  coeff_poly _ _ _

theorem zmod2_cases (a b : Bool) :
    ((if a = true then 1 else 0 : ZMod 2) + if b = true then 1 else 0) =
      if (a ^^ b) = true then 1 else 0 := by
  cases a <;> cases b <;> decide

theorem toPoly_xor (a b : Nat) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  simp only [coeff_toPoly, coeff_add, Nat.testBit_xor]
  by_cases hk : k < 128
  · simp only [hk, true_and]
    exact (zmod2_cases _ _).symm
  · simp [hk]

theorem toPoly_zero : toPoly 0 = 0 := by
  ext k
  simp [coeff_toPoly]

theorem testBit_ge (v : Nat) (hv : v < 2 ^ 128) (j : Nat) (hj : 128 ≤ j) : v.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hj))

theorem toPoly_inj {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : toPoly a = toPoly b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 128
  · have := congrArg (fun p => p.coeff (127 - j)) h
    simp only [coeff_toPoly, show 127 - j < 128 by omega, true_and,
      show 127 - (127 - j) = j by omega] at this
    cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp [ha', hb'] at this ⊢
  · rw [testBit_ge a ha j (by omega), testBit_ge b hb j (by omega)]

theorem degree_toPoly_lt (v : Nat) : (toPoly v).degree < 128 := by
  show (toPoly v).degree < ((128 : ℕ) : WithBot ℕ)
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  simp [coeff_toPoly]
  omega

/-- SP 800-38D section 6.3's field polynomial `1 + x + x^2 + x^7 + x^128`. -/
noncomputable def g : (ZMod 2)[X] := X ^ 128 + (X ^ 7 + X ^ 2 + X + 1)

theorem g_monic : g.Monic := by unfold g; monicity!

theorem g_natDegree : g.natDegree = 128 := by unfold g; compute_degree!

theorem g_degree : g.degree = 128 := by
  rw [degree_eq_natDegree g_monic.ne_zero, g_natDegree]; rfl

/-- GF(2^128) as SP 800-38D section 6.3 defines it: GF(2)[x] modulo `g`. -/
abbrev F := AdjoinRoot g

/-- A block in integer form as a field element. -/
noncomputable def φ (v : Nat) : F := AdjoinRoot.mk g (toPoly v)

theorem φ_xor (a b : Nat) : φ (a ^^^ b) = φ a + φ b := by
  simp [φ, toPoly_xor]

theorem φ_zero : φ 0 = 0 := by simp [φ, toPoly_zero]

/-- Distinct blocks are distinct field elements: their polynomials have degree below `g`'s. -/
theorem φ_inj {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : φ a = φ b) : a = b := by
  apply toPoly_inj ha hb
  have hd : g ∣ toPoly a - toPoly b := AdjoinRoot.mk_eq_mk.mp h
  have hlt : (toPoly a - toPoly b).degree < g.degree := by
    rw [g_degree]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_toPoly_lt a) (degree_toPoly_lt b))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hd hlt)

/-- `R`'s polynomial, `1 + x + x^2 + x^7`. -/
noncomputable def rPoly : (ZMod 2)[X] := X ^ 7 + X ^ 2 + X + 1

theorem testBit_R : ∀ k < 128, R.testBit (127 - k) = (k == 0 || k == 1 || k == 2 || k == 7) := by
  unfold R
  decide +kernel

theorem toPoly_R : toPoly R = rPoly := by
  ext k
  rw [coeff_toPoly]
  have hr : rPoly.coeff k = if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 7 then 1 else 0 := by
    unfold rPoly
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    by_cases h0 : k = 0
    · subst h0; decide
    by_cases h1 : k = 1
    · subst h1; decide
    by_cases h2 : k = 2
    · subst h2; decide
    by_cases h7 : k = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  rw [hr]
  by_cases hk : k < 128
  · rw [testBit_R k hk]
    by_cases h0 : k = 0
    · subst h0; decide
    by_cases h1 : k = 1
    · subst h1; decide
    by_cases h2 : k = 2
    · subst h2; decide
    by_cases h7 : k = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, hk]
  · have : ¬ (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 7) := by omega
    simp [hk, this]

/-- `x^128 = 1 + x + x^2 + x^7` in the field. -/
theorem mk_X128 : AdjoinRoot.mk g (X ^ 128) = AdjoinRoot.mk g rPoly := by
  apply AdjoinRoot.mk_eq_mk.mpr
  rw [CharTwo.sub_eq_add]
  rfl

theorem mk_X128_mul (p : (ZMod 2)[X]) :
    AdjoinRoot.mk g (X ^ 128 * p) = AdjoinRoot.mk g (rPoly * p) := by
  rw [map_mul, map_mul, mk_X128]

/-- Multiplying by `x^s` shifts a block right by `s` in integer form; the coefficients pushed past
`x^127` land in a second block, from `x^128` up. -/
theorem toPoly_mul_X_pow (v s : Nat) (hv : v < 2 ^ 128) (hs : s ≤ 128) :
    toPoly v * X ^ s = toPoly (v >>> s) + X ^ 128 * toPoly ((v <<< (128 - s)) % 2 ^ 128) := by
  ext k
  simp only [coeff_add, coeff_mul_X_pow', coeff_X_pow_mul', coeff_toPoly, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hk : k < 128
  · have h2 : ¬ 128 ≤ k := by omega
    simp only [h2, ite_false, add_zero, hk, true_and]
    by_cases hsk : s ≤ k
    · simp only [hsk, ite_true, show k - s < 128 by omega, true_and,
        show 127 - (k - s) = s + (127 - k) by omega]
    · simp only [hsk, ite_false]
      rw [testBit_ge v hv _ (by omega)]
      simp
  · have hsk : s ≤ k := by omega
    simp only [hsk, ite_true, hk, false_and, ite_false, zero_add, show 128 ≤ k by omega]
    by_cases hk2 : k < 128 + s
    · have e1 : 127 - (k - 128) < 128 := by omega
      have e2 : 127 - (k - 128) ≥ 128 - s := by omega
      simp only [show k - s < 128 by omega, show k - 128 < 128 by omega, true_and, e1, e2,
        decide_true, Bool.true_and, show 127 - (k - 128) - (128 - s) = 127 - (k - s) by omega]
    · simp only [show ¬ k - s < 128 by omega, false_and, ite_false]
      by_cases hk3 : k - 128 < 128
      · have e2 : ¬ 127 - (k - 128) ≥ 128 - s := by omega
        simp [hk3, e2]
      · simp [hk3]

theorem toPoly_two_pow_127 : toPoly (2 ^ 127) = 1 := by
  ext k
  simp only [coeff_toPoly, Nat.testBit_two_pow, coeff_one]
  by_cases hk : k = 0
  · simp [hk]
  · have : ¬ (127 = 127 - k) := by omega
    simp [hk, this]

theorem shiftLeft_127_mod (v : Nat) : (v <<< 127) % 2 ^ 128 = (v % 2) * 2 ^ 127 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 128 = 2 * 2 ^ 127 by norm_num, Nat.mul_mod_mul_right]

theorem R_lt : R < 2 ^ 128 := by unfold R; decide

theorem mk_toPoly_mul_X (v : Nat) : AdjoinRoot.mk g (toPoly v * X) = φ v * AdjoinRoot.root g := by
  rw [map_mul, AdjoinRoot.mk_X]; rfl

/-- Algorithm 1's `V_{i+1}` from `V_i` is `V_i · x`. -/
theorem vstep_spec (v : Nat) (hv : v < 2 ^ 128) :
    (if v % 2 = 0 then v >>> 1 else (v >>> 1) ^^^ R) < 2 ^ 128 ∧
      φ (if v % 2 = 0 then v >>> 1 else (v >>> 1) ^^^ R) = φ v * AdjoinRoot.root g := by
  have hsh : v >>> 1 < 2 ^ 128 := lt_of_le_of_lt (Nat.shiftRight_le v 1) hv
  have h1 := toPoly_mul_X_pow v 1 hv (by norm_num)
  rw [pow_one, show 128 - 1 = 127 by rfl, shiftLeft_127_mod] at h1
  rw [← mk_toPoly_mul_X, h1]
  split
  · next h0 =>
    refine ⟨hsh, ?_⟩
    rw [h0, Nat.zero_mul, toPoly_zero, mul_zero, add_zero]; rfl
  · next h0 =>
    refine ⟨Nat.xor_lt_two_pow hsh R_lt, ?_⟩
    rw [show v % 2 = 1 by omega, Nat.one_mul, toPoly_two_pow_127, mul_one, map_add, mk_X128,
      φ_xor]
    unfold φ
    rw [toPoly_R]

theorem mk_poly_succ (n : Nat) (f : Nat → Bool) :
    AdjoinRoot.mk g (poly (n + 1) f) =
      AdjoinRoot.mk g (poly n f) + if f n then AdjoinRoot.root g ^ n else 0 := by
  rw [poly_succ, map_add]
  split <;> simp [AdjoinRoot.mk_X]

/-- Algorithm 1 after `n` steps: `V_n = Y · x^n` and `Z_n = Y · (x_0 + … + x_{n-1} x^{n-1})`. -/
theorem fold_spec (x y : Nat) (hy : y < 2 ^ 128) (n : Nat) :
    ((List.range n).foldl (mstep x) (0, y)).1 < 2 ^ 128 ∧
      ((List.range n).foldl (mstep x) (0, y)).2 < 2 ^ 128 ∧
      φ ((List.range n).foldl (mstep x) (0, y)).2 = φ y * AdjoinRoot.root g ^ n ∧
      φ ((List.range n).foldl (mstep x) (0, y)).1 =
        φ y * AdjoinRoot.mk g (poly n (fun k => x.testBit (127 - k))) := by
  induction n with
  | zero => exact ⟨by norm_num, hy, by simp, by simp [poly, φ_zero]⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    generalize (List.range n).foldl (mstep x) (0, y) = r at h1 h2 h3 h4
    obtain ⟨hv1, hv2⟩ := vstep_spec r.2 h2
    unfold mstep
    refine ⟨?_, hv1, ?_, ?_⟩
    · split
      · exact Nat.xor_lt_two_pow h1 h2
      · exact h1
    · simp only
      rw [hv2, h3, pow_succ, mul_assoc]
    · simp only
      rw [mk_poly_succ]
      split
      · next hb =>
        simp only [φ_xor, h3, h4]
        ring
      · next hb =>
        simp only [h4]
        simp

/-- A block as a field element: section 6.3's polynomial of `X`, modulo `g`. -/
noncomputable def ψ (X : Block) : F := φ (int X)

theorem ψ_inj {X Y : Block} (h : ψ X = ψ Y) : X = Y :=
  int_injective (φ_inj (int_lt X) (int_lt Y) h)

theorem ψ_xor (X Y : Block) : ψ (Vector.zipWith (· ^^^ ·) X Y) = ψ X + ψ Y := by
  unfold ψ
  rw [int_xor, φ_xor]

theorem ψ_zero : ψ (ofInt 0) = 0 := by
  unfold ψ
  rw [int_ofInt_zero, φ_zero]

/-- Algorithm 1 computes the product in GF(2^128) of SP 800-38D section 6.3. -/
theorem ψ_mul (X Y : Block) : ψ (mul X Y) = ψ X * ψ Y := by
  obtain ⟨h1, -, -, h4⟩ := fold_spec (int X) (int Y) (int_lt Y) 128
  unfold ψ
  rw [mul_eq, int_ofInt _ h1, h4, mul_comm]
  rfl

/-- Section 6.3: `X • Y = Y • X`. -/
theorem blockMul_comm (X Y : Block) : mul X Y = mul Y X :=
  ψ_inj (by rw [ψ_mul, ψ_mul, mul_comm])

/-- Section 6.3: `(X • Y) • Z = X • (Y • Z)`. -/
theorem blockMul_assoc (X Y Z : Block) : mul (mul X Y) Z = mul X (mul Y Z) :=
  ψ_inj (by rw [ψ_mul, ψ_mul, ψ_mul, ψ_mul, mul_assoc])

/-- Section 6.3: `(X ⊕ Y) • Z = (X • Z) ⊕ (Y • Z)`. -/
theorem blockMul_xor_left (X Y Z : Block) :
    mul (Vector.zipWith (· ^^^ ·) X Y) Z = Vector.zipWith (· ^^^ ·) (mul X Z) (mul Y Z) :=
  ψ_inj (by rw [ψ_mul, ψ_xor, ψ_xor, ψ_mul, ψ_mul, add_mul])

/-- Section 6.3: `X • (Y ⊕ Z) = (X • Y) ⊕ (X • Z)`. -/
theorem blockMul_xor_right (X Y Z : Block) :
    mul X (Vector.zipWith (· ^^^ ·) Y Z) = Vector.zipWith (· ^^^ ·) (mul X Y) (mul X Z) :=
  ψ_inj (by rw [ψ_mul, ψ_xor, ψ_xor, ψ_mul, ψ_mul, mul_add])

/-- Section 6.3: `0^128 • X = 0^128`. -/
theorem blockMul_zero_left (X : Block) : mul (ofInt 0) X = ofInt 0 :=
  ψ_inj (by rw [ψ_mul, ψ_zero, zero_mul])

/-- Section 6.3: `X • 0^128 = 0^128`. -/
theorem blockMul_zero_right (X : Block) : mul X (ofInt 0) = ofInt 0 :=
  ψ_inj (by rw [ψ_mul, ψ_zero, mul_zero])

/-! ## Powers of `H` and the aggregated GHASH -/

/-- The exclusive-or of a list of blocks, from `0^128`: section 6.1's `⊕` over the list. -/
def xorBlocks (l : List Block) : Block := l.foldl (Vector.zipWith (· ^^^ ·)) (ofInt 0)

/-- `H^n` under section 6.3's product; `H^0` is the unit, the block of the polynomial `1`. -/
def hpow (H : Block) : Nat → Block
  | 0 => ofInt (2 ^ 127)
  | n + 1 => mul (hpow H n) H

theorem ψ_one : ψ (ofInt (2 ^ 127)) = 1 := by
  unfold ψ φ
  rw [int_ofInt _ (by norm_num), toPoly_two_pow_127, map_one]

theorem ψ_hpow (H : Block) (n : Nat) : ψ (hpow H n) = ψ H ^ n := by
  induction n with
  | zero => exact ψ_one
  | succ n ih => rw [hpow, ψ_mul, ih, pow_succ]

theorem ψ_foldl_xor (l : List Block) (Z : Block) :
    ψ (l.foldl (Vector.zipWith (· ^^^ ·)) Z) = ψ Z + (l.map ψ).sum := by
  induction l generalizing Z with
  | nil => simp
  | cons X l ih => rw [List.foldl_cons, ih, ψ_xor, List.map_cons, List.sum_cons, add_assoc]

theorem ψ_xorBlocks (l : List Block) : ψ (xorBlocks l) = (l.map ψ).sum := by
  rw [xorBlocks, ψ_foldl_xor, ψ_zero, zero_add]

theorem ψ_ghash_fold (H Y : Block) (Xs : List Block) :
    ψ (Xs.foldl (fun Y Xi => mul (Vector.zipWith (· ^^^ ·) Y Xi) H) Y) =
      ψ Y * ψ H ^ Xs.length + (Xs.mapIdx fun i Xi => ψ Xi * ψ H ^ (Xs.length - i)).sum := by
  induction Xs generalizing Y with
  | nil => simp
  | cons X Xs ih =>
    rw [List.foldl_cons, ih, List.mapIdx_cons, List.sum_cons, ψ_mul, ψ_xor, List.length_cons]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    ring

theorem map_mapIdx' {α β γ : Type} (l : List α) (f : Nat → α → β) (g : β → γ) :
    (l.mapIdx f).map g = l.mapIdx (fun i x => g (f i x)) := by
  symm
  rw [List.mapIdx_eq_iff]
  intro i
  simp
  rfl

/-- Algorithm 2 unrolled: from `Y`, absorbing `X_1, …, X_m` gives
`Y • H^m ⊕ X_1 • H^m ⊕ X_2 • H^(m-1) ⊕ … ⊕ X_m • H`. -/
theorem ghash_fold_eq (H Y : Block) (Xs : List Block) :
    Xs.foldl (fun Y Xi => mul (Vector.zipWith (· ^^^ ·) Y Xi) H) Y =
      xorBlocks (mul Y (hpow H Xs.length) ::
        Xs.mapIdx fun i Xi => mul Xi (hpow H (Xs.length - i))) := by
  apply ψ_inj
  rw [ψ_ghash_fold, ψ_xorBlocks, List.map_cons, List.sum_cons, ψ_mul, ψ_hpow, map_mapIdx']
  simp only [ψ_mul, ψ_hpow]

/-- The aggregated form the PMULL backend computes, for `Xs = X_2, …, X_m`:
`Y_m = (Y_0 ⊕ X_1) • H^m ⊕ X_2 • H^(m-1) ⊕ … ⊕ X_m • H` (section 6.4, Algorithm 2). -/
theorem ghash_fold_cons (H Y X₁ : Block) (Xs : List Block) :
    (X₁ :: Xs).foldl (fun Y Xi => mul (Vector.zipWith (· ^^^ ·) Y Xi) H) Y =
      xorBlocks (mul (Vector.zipWith (· ^^^ ·) Y X₁) (hpow H (Xs.length + 1)) ::
        Xs.mapIdx fun i Xi => mul Xi (hpow H (Xs.length - i))) := by
  have e : mul (mul (Vector.zipWith (· ^^^ ·) Y X₁) H) (hpow H Xs.length) =
      mul (Vector.zipWith (· ^^^ ·) Y X₁) (hpow H (Xs.length + 1)) := by
    apply ψ_inj
    rw [ψ_mul, ψ_mul, ψ_mul, ψ_hpow, ψ_hpow, pow_succ, mul_assoc, mul_comm (ψ H)]
  rw [List.foldl_cons, ghash_fold_eq, e]

end AesGcm.Gf128
