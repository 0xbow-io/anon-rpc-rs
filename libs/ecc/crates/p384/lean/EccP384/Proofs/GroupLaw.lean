/-
SEC 1's group law over a field, `Group.addK`, is Mathlib's group law on the Weierstrass curve
`y² = x³ − 3x + b` (`Wc b`), whose points form an abelian group
(`WeierstrassCurve.Affine.Point.instAddCommGroup`). `toW` sends a point on the curve to Mathlib's
point and turns `addK` into `+` and `negK` into `-`, so sums of points on the curve can be
rearranged by the group axioms. A point on the curve is nonsingular here because its `y` is not
zero, which needs only that the cubic has no root, not the discriminant.
-/
import EccP384.Proofs.Group

namespace EccP384.Group

open Ecc.Spec

variable {K : Type _} [Field K] [DecidableEq K] (b : K)

/-- `y² = x³ − 3x + b` as Mathlib's Weierstrass curve. -/
def Wc : WeierstrassCurve.Affine K := (⟨0, 0, 0, -3, b⟩ : WeierstrassCurve K).toAffine

open Classical in
/-- A point of the curve as Mathlib's point; off the curve it is sent to `0`. -/
noncomputable def toW : Point K → (Wc b).Point
  | .infinity => 0
  | .affine x y => if h : (Wc b).Nonsingular x y then .some x y h else 0

variable (hnr : ∀ x : K, x ^ 3 - 3 * x + b ≠ 0) (h2 : (2 : K) ≠ 0)
include hnr h2

theorem nonsingular_of {x y : K} (h : y ^ 2 = x ^ 3 - 3 * x + b) : (Wc b).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [Wc]
    linear_combination h
  · simp only [Wc]
    have := y_ne_zero b hnr h
    intro h0
    exact this (by
      have : 2 * y = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h)

theorem toW_affine {x y : K} (h : y ^ 2 = x ^ 3 - 3 * x + b) :
    toW b (.affine x y) = .some x y (nonsingular_of b hnr h2 h) := by
  simp only [toW]
  rw [dif_pos (nonsingular_of b hnr h2 h)]

theorem toW_neg {P : Point K} (hP : OnK b P) : toW b (negK P) = -toW b P := by
  cases P with
  | infinity => rfl
  | affine x y =>
    simp only [OnK] at hP
    have hP' : (-y) ^ 2 = x ^ 3 - 3 * x + b := by rw [← hP]; ring
    simp only [negK]
    rw [toW_affine b hnr h2 hP', toW_affine b hnr h2 hP, WeierstrassCurve.Affine.Point.neg_some]
    simp [Wc]

/-- **`addK` is Mathlib's addition** on points of the curve. -/
theorem toW_add {P Q : Point K} (hP : OnK b P) (hQ : OnK b Q) :
    toW b (addK P Q) = toW b P + toW b Q := by
  cases P with
  | infinity => simp [addK, toW]
  | affine x1 y1 =>
    cases Q with
    | infinity => simp [addK, toW]
    | affine x2 y2 =>
      simp only [OnK] at hP hQ
      rw [toW_affine b hnr h2 hP, toW_affine b hnr h2 hQ]
      simp only [addK]
      by_cases hx : x1 = x2
      · subst hx
        rw [if_pos rfl]
        by_cases hy : y1 + y2 = 0
        · rw [if_pos hy]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [Wc]; linear_combination hy)]
          rfl
        · rw [if_neg hy]
          have hne : y1 ≠ (Wc b).negY x1 y2 := by
            simp only [Wc, WeierstrassCurve.Affine.negY]
            intro h; exact hy (by linear_combination h)
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hne]
          have hy1 := y_ne_zero b hnr hP
          have hdbl := onK_dbl b hP hy1 h2
          simp only [dblK] at hdbl ⊢
          rw [toW_affine b hnr h2 hdbl]
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
          simp only [Wc, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
          have h2y : y1 - (-y1 - 0 * x1 - 0) = 2 * y1 := by ring
          rw [h2y]
          constructor <;> ring
      · rw [if_neg hx]
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        have hsum := onK_addDistinct b hP hQ hx
        simp only [addDistinctK] at hsum ⊢
        rw [toW_affine b hnr h2 hsum]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
        have hl : (y2 - y1) / (x2 - x1) = (y1 - y2) / (x1 - x2) := by
          rw [← neg_sub y1 y2, ← neg_sub x1 x2, neg_div_neg_eq]
        rw [hl]
        simp only [Wc, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
        constructor <;> ring

theorem toW_injective {P Q : Point K} (hP : OnK b P) (hQ : OnK b Q) (h : toW b P = toW b Q) :
    P = Q := by
  cases P with
  | infinity =>
    cases Q with
    | infinity => rfl
    | affine x y =>
      simp only [OnK] at hQ
      rw [toW_affine b hnr h2 hQ] at h
      exact absurd h.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  | affine x1 y1 =>
    simp only [OnK] at hP
    rw [toW_affine b hnr h2 hP] at h
    cases Q with
    | infinity => exact absurd h (WeierstrassCurve.Affine.Point.some_ne_zero _)
    | affine x2 y2 =>
      simp only [OnK] at hQ
      rw [toW_affine b hnr h2 hQ] at h
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at h
      rw [h.1, h.2]

end EccP384.Group
