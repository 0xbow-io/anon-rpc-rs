/-
secp256k1's endomorphism `φ(x, y) = (β x, y)`, for the cube root of unity `β` of `src/mul.rs`, is
multiplication by `λ` on every point of the curve (Gallant, Lambert and Vanstone, CRYPTO 2001).

`φ` is additive, since `β³ = 1` turns SEC 1's slopes for `P` and `Q` into `β²` times themselves
for `φ P` and `φ Q` (`phiK_addK`). The group has prime order `n`, so every point is `m G`, and
`φ (m G) = m (φ G)`. The kernel checks `φ G = λ G` once.
-/
import EccK256.Proofs.Card

namespace EccK256.Curve

open Ecc.Spec EccK256.Group

/-- `λ` of `src/mul.rs`. -/
def lam : Nat := 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72

/-- `β` of `src/mul.rs`. -/
def bet : Nat := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

/-- `φ` on the specification's points. -/
def phi : Point Secp256k1.curve.F → Point Secp256k1.curve.F
  | .infinity => .infinity
  | .affine x y => .affine (Fp.ofNat bet * x) y

/-- `φ` over a field. -/
def phiK {K : Type _} [Field K] (β : K) : Point K → Point K
  | .infinity => .infinity
  | .affine x y => .affine (β * x) y

theorem phiK_addK {K : Type _} [Field K] [DecidableEq K] (β : K) (h3 : β ^ 3 = 1) (P Q : Point K) :
    phiK β (addK P Q) = addK (phiK β P) (phiK β Q) := by
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at h3
  have hinv : β⁻¹ = β ^ 2 := by
    rw [inv_eq_iff_eq_inv, ← mul_right_inj' (pow_ne_zero 2 hβ), mul_inv_cancel₀ (pow_ne_zero 2 hβ)]
    linear_combination h3
  cases P with
  | infinity => cases Q <;> rfl
  | affine x1 y1 =>
    cases Q with
    | infinity => rfl
    | affine x2 y2 =>
      show phiK β (if x1 = x2 then (if y1 + y2 = 0 then .infinity else dblK x1 y1)
          else addDistinctK x1 y1 x2 y2) =
        if β * x1 = β * x2 then (if y1 + y2 = 0 then .infinity else dblK (β * x1) y1)
          else addDistinctK (β * x1) y1 (β * x2) y2
      rw [if_congr (mul_right_inj' hβ) rfl rfl]
      by_cases hx : x1 = x2
      · rw [ite_eq_left hx, ite_eq_left hx]
        by_cases hy : y1 + y2 = 0
        · rw [ite_eq_left hy, ite_eq_left hy]; rfl
        · rw [ite_eq_right hy, ite_eq_right hy]
          simp only [dblK, phiK, Point.affine.injEq]
          generalize hl : 3 * x1 * x1 / (2 * y1) = l
          have hl' : 3 * (β * x1) * (β * x1) / (2 * y1) = β ^ 2 * l := by rw [← hl]; ring
          rw [hl']
          constructor
          · linear_combination (-β * l ^ 2) * h3
          · linear_combination (-3 * l * x1 + l ^ 3 * (β ^ 3 + 1)) * h3
      · rw [ite_eq_right hx, ite_eq_right hx]
        simp only [addDistinctK, phiK, Point.affine.injEq]
        generalize hl : (y2 - y1) / (x2 - x1) = l
        have hl' : (y2 - y1) / (β * x2 - β * x1) = β ^ 2 * l := by
          rw [← hl, ← mul_sub, ← hinv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        rw [hl']
        constructor
        · linear_combination (-β * l ^ 2) * h3
        · linear_combination (-(l * (2 * x1 + x2)) + l ^ 3 * (β ^ 3 + 1)) * h3

theorem bet_cube : (toZ (Fp.ofNat bet)) ^ 3 = 1 := by
  rw [toZ_ofNat, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  decide +kernel

theorem mapP_phi (P : Point Secp256k1.curve.F) :
    mapP (phi P) = phiK (toZ (Fp.ofNat bet)) (mapP P) := by
  cases P with
  | infinity => rfl
  | affine x y => simp only [phi, mapP, phiK, toZ_mul]

theorem phi_add (P Q : Point Secp256k1.curve.F) :
    phi (Secp256k1.curve.add P Q) = Secp256k1.curve.add (phi P) (phi Q) := by
  apply mapP_injective
  rw [mapP_phi, mapP_add, mapP_add, mapP_phi, mapP_phi, phiK_addK _ bet_cube]

theorem onC_phi {P : Point Secp256k1.curve.F} (hP : OnC P) : OnC (phi P) := by
  show Secp256k1.curve.onCurve _ = true
  rw [onCurve_iff, mapP_phi]
  have h := (onCurve_iff P).mp hP
  cases P with
  | infinity => trivial
  | affine x y =>
    simp only [mapP, phiK, OnK] at h ⊢
    rw [h, mul_pow, bet_cube, one_mul]

/-- `φ G = λ G`, by the specification's own scalar multiplication. -/
theorem phi_g : phi Secp256k1.curve.g = Secp256k1.curve.smul lam Secp256k1.curve.g := by
  decide +kernel

/-- Every point of the curve is a multiple of `G`: the group has prime order. -/
theorem exists_smul_g {P : Point Secp256k1.curve.F} (hP : OnC P) :
    ∃ m : Nat, P = Secp256k1.curve.smul m Secp256k1.curve.g := by
  have := Fact.mk EccK256.Primes.n_prime
  obtain ⟨m, hm⟩ := mem_multiples_of_prime_card (p := Secp256k1.n) card_E ιg_ne_zero (g' := ι P)
  exact ⟨m, ι_inj hP (onC_smul onC_g m) (by rw [ι_smul onC_g]; exact hm.symm)⟩

/-- `φ` in the group, as a homomorphism on the multiples of `G`. -/
theorem ι_phi_smul (m : Nat) :
    ι (phi (Secp256k1.curve.smul m Secp256k1.curve.g)) = m • ι (phi Secp256k1.curve.g) := by
  induction m with
  | zero => rw [zero_nsmul, Curve.smul, ite_eq_left rfl]; rfl
  | succ m ih =>
    have h : Secp256k1.curve.smul (m + 1) Secp256k1.curve.g =
        Secp256k1.curve.add (Secp256k1.curve.smul m Secp256k1.curve.g) Secp256k1.curve.g := by
      apply ι_inj (onC_smul onC_g _) (onCurve_add (onC_smul onC_g _) onC_g)
      rw [ι_smul onC_g, ι_add (onC_smul onC_g _) onC_g, ι_smul onC_g, succ_nsmul]
    rw [h, phi_add, ι_add (onC_phi (onC_smul onC_g _)) (onC_phi onC_g), ih, succ_nsmul]

/-- **`φ P = λ P` for every point of the curve.** -/
theorem ι_phi {P : Point Secp256k1.curve.F} (hP : OnC P) : ι (phi P) = lam • ι P := by
  obtain ⟨m, rfl⟩ := exists_smul_g hP
  rw [ι_phi_smul, phi_g, ι_smul onC_g, ι_smul onC_g, ← mul_nsmul', ← mul_nsmul', mul_comm]

/-- Multiples of a point of the curve depend only on the factor modulo `n`. -/
theorem zsmul_congr {P : Point Secp256k1.curve.F} {a b : Int}
    (h : (Secp256k1.n : Int) ∣ a - b) : a • ι P = b • ι P := by
  obtain ⟨c, hc⟩ := h
  have h0 : (Secp256k1.n : Int) • ι P = 0 := by
    rw [natCast_zsmul, ← card_E]; exact card_nsmul_eq_zero'
  rw [show a = b + c * (Secp256k1.n : Int) by linear_combination hc, add_zsmul, mul_zsmul, h0,
    zsmul_zero, add_zero]

end EccK256.Curve
