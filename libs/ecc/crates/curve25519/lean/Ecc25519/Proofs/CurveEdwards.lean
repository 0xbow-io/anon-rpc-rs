/-
The twisted Edwards curve `−x² + y² = 1 + d x² y²` (RFC 8032 §5.1, SP 800-186 §2.1.3 with
`a = −1`) over any field in which `d` is not a square and `−1` is: the addition law of
SP 800-186 Appendix A.1.3 is complete (its denominators `1 ± d x₁x₂y₁y₂` never vanish on the
curve) and keeps points on the curve.

Completeness is Bernstein and Lange's argument ("Faster addition and doubling on elliptic
curves", Theorem 3.3) with `x ↦ i x`, `i² = −1`: if `ε = d x₁x₂y₁y₂` had `ε² = 1`, then
`(i x₁ + ε y₁)² = d x₁²y₁² (i x₂ + y₂)²` for both square roots `i` of `−1`, and `d` not a
square forces `y₂ = 0`, so `ε = 0`. The identities on the curve are `linear_combination`
certificates.
-/
import Mathlib
import Ecc.Spec.Edwards

namespace Ecc25519.Edwards

open Ecc.Spec

variable {K : Type _} [Field K]

/-- `−x² + y² = 1 + d x² y²`: SP 800-186 §2.1.3's equation with `a = −1`. -/
def OnE (d : K) (P : EdwardsPoint K) : Prop := -P.x ^ 2 + P.y ^ 2 = 1 + d * P.x ^ 2 * P.y ^ 2

/-- SP 800-186 Appendix A.1.3's addition law with `a = −1`. -/
def addE (d : K) (P Q : EdwardsPoint K) : EdwardsPoint K :=
  ⟨(P.x * Q.y + Q.x * P.y) / (1 + d * P.x * Q.x * P.y * Q.y),
    (P.y * Q.y + P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y)⟩

/-- `−(x, y) = (−x, y)`. -/
def negE (P : EdwardsPoint K) : EdwardsPoint K := ⟨-P.x, P.y⟩

theorem addE_comm (d : K) (P Q : EdwardsPoint K) : addE d P Q = addE d Q P := by
  simp only [addE, EdwardsPoint.mk.injEq]
  constructor <;> congr 1 <;> ring

variable {d : K} (hd : ∀ t : K, t ^ 2 ≠ d)
include hd

/-- `1 + d y² ≠ 0` and `1 − d x² ≠ 0`: either would make `d` a square. -/
theorem one_add_d_sq_ne (hi : ∃ i : K, i ^ 2 = -1) (y : K) : 1 + d * y ^ 2 ≠ 0 := by
  obtain ⟨i, hi⟩ := hi
  intro h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  exact hd (i / y) (by field_simp; linear_combination hi - h)

theorem one_sub_d_sq_ne (x : K) : 1 - d * x ^ 2 ≠ 0 := by
  intro h
  have hx : x ≠ 0 := by rintro rfl; simp at h
  exact hd (1 / x) (by rw [div_pow, one_pow, div_eq_iff (pow_ne_zero 2 hx)]; linear_combination h)

theorem d_ne_neg_one (hi : ∃ i : K, i ^ 2 = -1) : d ≠ -1 := by
  intro h
  have := one_add_d_sq_ne hd hi 1
  rw [h] at this
  exact this (by ring)

/-- No two points on the curve have `(d x₁x₂y₁y₂)² = 1`. -/
theorem eps_sq_ne_one (hi : ∃ i : K, i ^ 2 = -1) (h2 : (2 : K) ≠ 0) {x1 y1 x2 y2 : K}
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2' : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    (d * x1 * x2 * y1 * y2) ^ 2 ≠ 1 := by
  obtain ⟨i, hi⟩ := hi
  intro hε
  set ε := d * x1 * x2 * y1 * y2 with hεd
  have hne : ε ≠ 0 := by rintro h0; rw [h0] at hε; simp at hε
  have hx1 : x1 ≠ 0 := by rintro rfl; simp [hεd] at hne
  have hy1 : y1 ≠ 0 := by rintro rfl; simp [hεd] at hne
  have hy2 : y2 ≠ 0 := by rintro rfl; simp [hεd] at hne
  have key : ∀ j : K, j ^ 2 = -1 → j * x2 + y2 = 0 := by
    intro j hj
    by_contra hne'
    apply hd ((j * x1 + ε * y1) / (x1 * y1 * (j * x2 + y2)))
    rw [div_pow, div_eq_iff (by simp [hx1, hy1, hne'])]
    linear_combination (x1 ^ 2 - d * x1 ^ 2 * y1 ^ 2 * x2 ^ 2) * hj
      + (2 * j * x1 * y1 + ε + d * x1 * x2 * y1 * y2) * hεd + h1 + (y1 ^ 2 - 1) * hε
      - d * x1 ^ 2 * y1 ^ 2 * h2'
  have k1 := key i hi
  have k2 := key (-i) (by rw [neg_sq]; exact hi)
  apply hy2
  have : 2 * y2 = 0 := by linear_combination k1 + k2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h2
  · exact h

/-- **Completeness**: on the curve, `1 + d x₁x₂y₁y₂ ≠ 0`. -/
theorem complete_add (hi : ∃ i : K, i ^ 2 = -1) (h2 : (2 : K) ≠ 0) {P Q : EdwardsPoint K}
    (hP : OnE d P) (hQ : OnE d Q) : 1 + d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  intro h
  exact eps_sq_ne_one hd hi h2 hP hQ (by linear_combination (d * P.x * Q.x * P.y * Q.y - 1) * h)

/-- **Completeness**: on the curve, `1 − d x₁x₂y₁y₂ ≠ 0`. -/
theorem complete_sub (hi : ∃ i : K, i ^ 2 = -1) (h2 : (2 : K) ≠ 0) {P Q : EdwardsPoint K}
    (hP : OnE d P) (hQ : OnE d Q) : 1 - d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  intro h
  exact eps_sq_ne_one hd hi h2 hP hQ (by linear_combination (-(d * P.x * Q.x * P.y * Q.y) - 1) * h)

omit hd in
/-- The sum's equation, cleared of denominators, multiplied by `(1 + d y₁²)³ (1 + d y₂²)³`. -/
theorem onE_add_poly {x1 y1 x2 y2 : K} (h1 : (1 + d * y1 ^ 2) * x1 ^ 2 = y1 ^ 2 - 1)
    (h2 : (1 + d * y2 ^ 2) * x2 ^ 2 = y2 ^ 2 - 1) :
    (1 + d * y1 ^ 2) ^ 3 * (1 + d * y2 ^ 2) ^ 3 *
      (-(x1 * y2 + x2 * y1) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2
        + (y1 * y2 + x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2
        - (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2
        - d * (x1 * y2 + x2 * y1) ^ 2 * (y1 * y2 + x1 * x2) ^ 2) = 0 := by
  linear_combination (-d^9*x1^2*x2^4*y1^8*y2^10 - 3*d^8*x1^2*x2^4*y1^8*y2^8 - 2*d^8*x1^2*x2^4*y1^6*y2^10 - d^8*x2^4*y1^8*y2^10 + d^8*x2^4*y1^6*y2^10 - 3*d^7*x1^2*x2^4*y1^8*y2^6 - 5*d^7*x1^2*x2^4*y1^6*y2^8 - d^7*x1^2*x2^4*y1^4*y2^10 - d^7*x1^2*x2^2*y1^6*y2^10 - 4*d^7*x2^4*y1^8*y2^8 - d^7*x2^4*y1^6*y2^10 + 3*d^7*x2^4*y1^6*y2^8 + d^7*x2^4*y1^4*y2^10 + d^7*x2^2*y1^8*y2^10 + 2*d^7*x2^2*y1^6*y2^8 - d^6*x1^2*x2^4*y1^8*y2^4 - 3*d^6*x1^2*x2^4*y1^6*y2^6 - d^6*x1^2*x2^4*y1^4*y2^8 - 3*d^6*x1^2*x2^2*y1^6*y2^8 - 2*d^6*x1^2*x2^2*y1^4*y2^10 - d^6*x1^2*x2^2*y1^4*y2^8 - 6*d^6*x2^4*y1^8*y2^6 - 4*d^6*x2^4*y1^6*y2^8 + 2*d^6*x2^4*y1^6*y2^6 + 2*d^6*x2^4*y1^4*y2^8 + 3*d^6*x2^2*y1^8*y2^8 + d^6*x2^2*y1^6*y2^10 + 4*d^6*x2^2*y1^6*y2^8 + 6*d^6*x2^2*y1^6*y2^6 + d^6*x2^2*y1^4*y2^10 + 4*d^6*x2^2*y1^4*y2^8 - d^6*y1^6*y2^10 + d^5*x1^2*x2^4*y1^6*y2^4 + 3*d^5*x1^2*x2^4*y1^4*y2^6 + d^5*x1^2*x2^4*y1^2*y2^8 - 3*d^5*x1^2*x2^2*y1^6*y2^6 - 6*d^5*x1^2*x2^2*y1^4*y2^8 - 3*d^5*x1^2*x2^2*y1^4*y2^6 - d^5*x1^2*x2^2*y1^2*y2^10 - 2*d^5*x1^2*x2^2*y1^2*y2^8 - 4*d^5*x2^4*y1^8*y2^4 - 6*d^5*x2^4*y1^6*y2^6 - 2*d^5*x2^4*y1^6*y2^4 - 2*d^5*x2^4*y1^4*y2^6 - d^5*x2^4*y1^2*y2^8 + 3*d^5*x2^2*y1^8*y2^6 + 3*d^5*x2^2*y1^6*y2^8 + 12*d^5*x2^2*y1^6*y2^6 + 6*d^5*x2^2*y1^6*y2^4 + 10*d^5*x2^2*y1^4*y2^8 + 13*d^5*x2^2*y1^4*y2^6 + d^5*x2^2*y1^2*y2^10 + 3*d^5*x2^2*y1^2*y2^8 - 3*d^5*y1^6*y2^8 - 2*d^5*y1^4*y2^10 - d^5*y1^4*y2^8 + d^4*x1^2*x2^4*y1^6*y2^2 + 5*d^4*x1^2*x2^4*y1^4*y2^4 + 3*d^4*x1^2*x2^4*y1^2*y2^6 - d^4*x1^2*x2^2*y1^6*y2^4 - 6*d^4*x1^2*x2^2*y1^4*y2^6 - 3*d^4*x1^2*x2^2*y1^4*y2^4 - 3*d^4*x1^2*x2^2*y1^2*y2^8 - 6*d^4*x1^2*x2^2*y1^2*y2^6 - d^4*x1^2*x2^2*y2^8 - d^4*x2^4*y1^8*y2^2 - 4*d^4*x2^4*y1^6*y2^4 - 3*d^4*x2^4*y1^6*y2^2 - 8*d^4*x2^4*y1^4*y2^4 - 4*d^4*x2^4*y1^2*y2^6 + d^4*x2^2*y1^8*y2^4 + 3*d^4*x2^2*y1^6*y2^6 + 12*d^4*x2^2*y1^6*y2^4 + 2*d^4*x2^2*y1^6*y2^2 + 24*d^4*x2^2*y1^4*y2^6 + 15*d^4*x2^2*y1^4*y2^4 + 6*d^4*x2^2*y1^2*y2^8 + 11*d^4*x2^2*y1^2*y2^6 + d^4*x2^2*y2^8 - 3*d^4*y1^6*y2^6 - 6*d^4*y1^4*y2^8 - 3*d^4*y1^4*y2^6 - d^4*y1^2*y2^10 - 2*d^4*y1^2*y2^8 + 2*d^3*x1^2*x2^4*y1^4*y2^2 + 3*d^3*x1^2*x2^4*y1^2*y2^4 - 2*d^3*x1^2*x2^2*y1^4*y2^4 - d^3*x1^2*x2^2*y1^4*y2^2 - 3*d^3*x1^2*x2^2*y1^2*y2^6 - 6*d^3*x1^2*x2^2*y1^2*y2^4 - 3*d^3*x1^2*x2^2*y2^6 - d^3*x2^4*y1^6*y2^2 - d^3*x2^4*y1^6 - 7*d^3*x2^4*y1^4*y2^2 - 6*d^3*x2^4*y1^2*y2^4 + d^3*x2^2*y1^6*y2^4 + 4*d^3*x2^2*y1^6*y2^2 + 22*d^3*x2^2*y1^4*y2^4 + 7*d^3*x2^2*y1^4*y2^2 + 12*d^3*x2^2*y1^2*y2^6 + 15*d^3*x2^2*y1^2*y2^4 + 4*d^3*x2^2*y2^6 - d^3*y1^6*y2^4 - 6*d^3*y1^4*y2^6 - 3*d^3*y1^4*y2^4 - 3*d^3*y1^2*y2^8 - 6*d^3*y1^2*y2^6 - d^3*y2^8 + d^2*x1^2*x2^4*y1^2*y2^2 - d^2*x1^2*x2^2*y1^2*y2^4 - 2*d^2*x1^2*x2^2*y1^2*y2^2 - 3*d^2*x1^2*x2^2*y2^4 - 2*d^2*x2^4*y1^4 - 4*d^2*x2^4*y1^2*y2^2 + 7*d^2*x2^2*y1^4*y2^2 + d^2*x2^2*y1^4 + 10*d^2*x2^2*y1^2*y2^4 + 9*d^2*x2^2*y1^2*y2^2 + 6*d^2*x2^2*y2^4 - 2*d^2*y1^4*y2^4 - d^2*y1^4*y2^2 - 3*d^2*y1^2*y2^6 - 6*d^2*y1^2*y2^4 - 3*d^2*y2^6 - d*x1^2*x2^2*y2^2 - d*x2^4*y1^2 + 3*d*x2^2*y1^2*y2^2 + 2*d*x2^2*y1^2 + 4*d*x2^2*y2^2 - d*y1^2*y2^4 - 2*d*y1^2*y2^2 - 3*d*y2^4 + x2^2 - y2^2) * h1 + (-d^7*x2^2*y1^10*y2^8 + 2*d^7*x2^2*y1^8*y2^8 - d^7*x2^2*y1^6*y2^8 - 3*d^6*x2^2*y1^10*y2^6 - d^6*x2^2*y1^8*y2^8 + 5*d^6*x2^2*y1^8*y2^6 + 2*d^6*x2^2*y1^6*y2^8 - 2*d^6*x2^2*y1^6*y2^6 - d^6*x2^2*y1^4*y2^8 + d^6*y1^8*y2^8 - d^6*y1^6*y2^8 - d^6*y1^6*y2^6 - 3*d^5*x2^2*y1^10*y2^4 - 3*d^5*x2^2*y1^8*y2^6 + 3*d^5*x2^2*y1^8*y2^4 + 4*d^5*x2^2*y1^6*y2^6 - d^5*x2^2*y1^4*y2^6 + 3*d^5*y1^8*y2^6 + 2*d^5*y1^6*y2^8 - 3*d^5*y1^6*y2^6 - 3*d^5*y1^6*y2^4 - 2*d^5*y1^4*y2^8 - 3*d^5*y1^4*y2^6 - d^4*x2^2*y1^10*y2^2 - 3*d^4*x2^2*y1^8*y2^4 - d^4*x2^2*y1^8*y2^2 + 2*d^4*x2^2*y1^6*y2^2 - d^4*x2^2*y1^4*y2^6 + 3*d^4*x2^2*y1^4*y2^4 + d^4*x2^2*y1^2*y2^6 + 3*d^4*y1^8*y2^4 + 6*d^4*y1^6*y2^6 - 3*d^4*y1^6*y2^4 - 3*d^4*y1^6*y2^2 + d^4*y1^4*y2^8 - 6*d^4*y1^4*y2^6 - 9*d^4*y1^4*y2^4 - d^4*y1^2*y2^8 - 3*d^4*y1^2*y2^6 - d^3*x2^2*y1^8*y2^2 - d^3*x2^2*y1^8 - 4*d^3*x2^2*y1^6*y2^2 + d^3*x2^2*y1^6 - 3*d^3*x2^2*y1^4*y2^4 + 5*d^3*x2^2*y1^4*y2^2 + 3*d^3*x2^2*y1^2*y2^4 + d^3*y1^8*y2^2 + 6*d^3*y1^6*y2^4 - d^3*y1^6*y2^2 - d^3*y1^6 + 3*d^3*y1^4*y2^6 - 6*d^3*y1^4*y2^4 - 9*d^3*y1^4*y2^2 - 3*d^3*y1^2*y2^6 - 9*d^3*y1^2*y2^4 - d^3*y2^6 - 2*d^2*x2^2*y1^6 - 3*d^2*x2^2*y1^4*y2^2 + 2*d^2*x2^2*y1^4 + 3*d^2*x2^2*y1^2*y2^2 + 2*d^2*y1^6*y2^2 + 3*d^2*y1^4*y2^4 - 2*d^2*y1^4*y2^2 - 3*d^2*y1^4 - 3*d^2*y1^2*y2^4 - 9*d^2*y1^2*y2^2 - 3*d^2*y2^4 - d*x2^2*y1^4 + d*x2^2*y1^2 + d*y1^4*y2^2 - d*y1^2*y2^2 - 3*d*y1^2 - 3*d*y2^2 - 1) * h2

/-- The sum of two points on the curve is on the curve. -/
theorem onE_add (hi : ∃ i : K, i ^ 2 = -1) (h2 : (2 : K) ≠ 0) {P Q : EdwardsPoint K}
    (hP : OnE d P) (hQ : OnE d Q) : OnE d (addE d P Q) := by
  have hp := complete_add hd hi h2 hP hQ
  have hm := complete_sub hd hi h2 hP hQ
  have k := onE_add_poly (x1 := P.x) (y1 := P.y) (x2 := Q.x) (y2 := Q.y) (d := d)
    (by unfold OnE at hP; linear_combination -hP) (by unfold OnE at hQ; linear_combination -hQ)
  have hD := mul_ne_zero (pow_ne_zero 3 (one_add_d_sq_ne hd hi P.y))
    (pow_ne_zero 3 (one_add_d_sq_ne hd hi Q.y))
  have k' := (mul_eq_zero.mp k).resolve_left hD
  unfold OnE addE
  simp only
  generalize 1 + d * P.x * Q.x * P.y * Q.y = a at hp k' ⊢
  generalize 1 - d * P.x * Q.x * P.y * Q.y = b at hm k' ⊢
  field_simp
  linear_combination k'

omit hd in
theorem onE_neg {P : EdwardsPoint K} (hP : OnE d P) : OnE d (negE P) := by
  unfold OnE negE at *
  simp only
  linear_combination hP

end Ecc25519.Edwards
