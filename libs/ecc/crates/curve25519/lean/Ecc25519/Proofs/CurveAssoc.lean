/-
Associativity of Edwards25519's affine addition law (`a = −1`), over any field where the law is
complete: `(P + Q) + R = P + (Q + R)` for points on the curve. Each coordinate's two sides,
cleared of denominators, differ by a combination of the three curve equations; the cofactors
come from division by `{e₁, e₂, e₃}`, a Gröbner basis because their leading monomials
`x_i² y_i²` are coprime.
-/
import Ecc25519.Proofs.CurveEdwards

namespace Ecc25519.Edwards

open Ecc.Spec

variable {K : Type _} [Field K] {d : K}

section Poly

variable {x1 y1 x2 y2 x3 y3 : K}
  (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
  (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
  (h3 : -x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2)
include h1 h2 h3

theorem assoc_x_poly :
    ((x1 * y2 + x2 * y1) * (1 - d * x1 * x2 * y1 * y2) * y3 +
        (y1 * y2 + x1 * x2) * (1 + d * x1 * x2 * y1 * y2) * x3) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3) +
        d * x1 * (x2 * y3 + x3 * y2) * y1 * (y2 * y3 + x2 * x3)) =
    (x1 * (y2 * y3 + x2 * x3) * (1 + d * x2 * x3 * y2 * y3) +
        y1 * (x2 * y3 + x3 * y2) * (1 - d * x2 * x3 * y2 * y3)) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2) +
        d * (x1 * y2 + x2 * y1) * x3 * (y1 * y2 + x1 * x2) * y3) := by
  linear_combination (-d^2*x1*x2^4*x3^2*y2^3*y3 - d^2*x1*x2^3*x3*y2^4*y3^2 + d^2*x2^4*x3*y1*y2^3*y3^2 + d^2*x2^3*x3^2*y1*y2^4*y3 - d*x1*x2^4*x3^2*y2*y3 - d*x1*x2^3*x3^3*y2^2 - d*x1*x2^3*x3*y2^2 + d*x1*x2^2*y2^3*y3^3 - d*x1*x2^2*y2^3*y3 + d*x1*x2*x3*y2^4*y3^2 + d*x2^4*x3*y1*y2*y3^2 + d*x2^3*y1*y2^2*y3^3 - d*x2^3*y1*y2^2*y3 - d*x2^2*x3^3*y1*y2^3 - d*x2^2*x3*y1*y2^3 - d*x2*x3^2*y1*y2^4*y3) * h1 + (d^2*x1^2*x2^2*x3^3*y1*y2*y3^2 - d^2*x1^2*x2*x3^2*y1*y2^2*y3^3 - d^2*x1*x2^2*x3^2*y1^2*y2*y3^3 + d^2*x1*x2*x3^3*y1^2*y2^2*y3^2 + d*x1^3*x2^2*x3^2*y2*y3 + d*x1^3*x2*x3^3*y3^2 + d*x1^3*x2*x3*y2^2*y3^2 + d*x1^3*x3^2*y2*y3^3 - d*x1^2*x2^2*x3*y1*y2*y3^2 - d*x1^2*x2*x3^2*y1*y2^2*y3 + d*x1^2*x2*x3^2*y1*y3^3 + d*x1^2*x3^3*y1*y2*y3^2 - d*x1*x2^2*x3^2*y1^2*y2*y3 + d*x1*x2^2*x3^2*y2*y3 - d*x1*x2*x3^3*y1^2*y3^2 + d*x1*x2*x3^3*y3^2 - d*x1*x2*x3*y1^2*y2^2*y3^2 + d*x1*x2*x3*y2^2*y3^2 - d*x1*x3^2*y1^2*y2*y3^3 + d*x1*x3^2*y2*y3^3 + d*x2^2*x3*y1^3*y2*y3^2 - d*x2^2*x3*y1*y2*y3^2 + d*x2*x3^2*y1^3*y2^2*y3 - d*x2*x3^2*y1^3*y3^3 - d*x2*x3^2*y1*y2^2*y3 + d*x2*x3^2*y1*y3^3 - d*x3^3*y1^3*y2*y3^2 + d*x3^3*y1*y2*y3^2 + x1^3*x2*x3^3 - x1^3*x2*x3*y3^2 + x1^3*x2*x3 + x1^3*x3^2*y2*y3 - x1^3*y2*y3^3 + x1^3*y2*y3 + x1^2*x2*x3^2*y1*y3 - x1^2*x2*y1*y3^3 + x1^2*x2*y1*y3 + x1^2*x3^3*y1*y2 - x1^2*x3*y1*y2*y3^2 + x1^2*x3*y1*y2 - x1*x2*x3^3*y1^2 + x1*x2*x3^3 + x1*x2*x3*y1^2*y3^2 - x1*x2*x3*y1^2 - x1*x2*x3*y3^2 + x1*x2*x3 - x1*x3^2*y1^2*y2*y3 + x1*x3^2*y2*y3 + x1*y1^2*y2*y3^3 - x1*y1^2*y2*y3 - x1*y2*y3^3 + x1*y2*y3 - x2*x3^2*y1^3*y3 + x2*x3^2*y1*y3 + x2*y1^3*y3^3 - x2*y1^3*y3 - x2*y1*y3^3 + x2*y1*y3 - x3^3*y1^3*y2 + x3^3*y1*y2 + x3*y1^3*y2*y3^2 - x3*y1^3*y2 - x3*y1*y2*y3^2 + x3*y1*y2) * h2 + (-d*x1^2*x2^2*x3*y1*y2 + d*x1^2*x2*y1*y2^2*y3 + d*x1*x2^2*y1^2*y2*y3 - d*x1*x2*x3*y1^2*y2^2 - x1^3*x2^3*x3 - x1^3*x2^2*y2*y3 + x1^3*x2*x3*y2^2 - x1^3*x2*x3 + x1^3*y2^3*y3 - x1^3*y2*y3 - x1^2*x2^3*y1*y3 - x1^2*x2^2*x3*y1*y2 + x1^2*x2*y1*y2^2*y3 - x1^2*x2*y1*y3 + x1^2*x3*y1*y2^3 - x1^2*x3*y1*y2 + x1*x2^3*x3*y1^2 - x1*x2^3*x3 + x1*x2^2*y1^2*y2*y3 - x1*x2^2*y2*y3 - x1*x2*x3*y1^2*y2^2 + x1*x2*x3*y1^2 + x1*x2*x3*y2^2 - x1*x2*x3 - x1*y1^2*y2^3*y3 + x1*y1^2*y2*y3 + x1*y2^3*y3 - x1*y2*y3 + x2^3*y1^3*y3 - x2^3*y1*y3 + x2^2*x3*y1^3*y2 - x2^2*x3*y1*y2 - x2*y1^3*y2^2*y3 + x2*y1^3*y3 + x2*y1*y2^2*y3 - x2*y1*y3 - x3*y1^3*y2^3 + x3*y1^3*y2 + x3*y1*y2^3 - x3*y1*y2) * h3

theorem assoc_y_poly :
    ((y1 * y2 + x1 * x2) * y3 * (1 + d * x1 * x2 * y1 * y2) +
        (x1 * y2 + x2 * y1) * x3 * (1 - d * x1 * x2 * y1 * y2)) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3) -
        d * x1 * (x2 * y3 + x3 * y2) * y1 * (y2 * y3 + x2 * x3)) =
    (y1 * (y2 * y3 + x2 * x3) * (1 + d * x2 * x3 * y2 * y3) +
        x1 * (x2 * y3 + x3 * y2) * (1 - d * x2 * x3 * y2 * y3)) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2) -
        d * (x1 * y2 + x2 * y1) * x3 * (y1 * y2 + x1 * x2) * y3) := by
  linear_combination (d^2*x1*x2^4*x3*y2^3*y3^2 + d^2*x1*x2^3*x3^2*y2^4*y3 - d^2*x2^4*x3^2*y1*y2^3*y3 - d^2*x2^3*x3*y1*y2^4*y3^2 + d*x1*x2^4*x3*y2*y3^2 + d*x1*x2^3*y2^2*y3^3 - d*x1*x2^3*y2^2*y3 - d*x1*x2^2*x3^3*y2^3 - d*x1*x2^2*x3*y2^3 - d*x1*x2*x3^2*y2^4*y3 - d*x2^4*x3^2*y1*y2*y3 - d*x2^3*x3^3*y1*y2^2 - d*x2^3*x3*y1*y2^2 + d*x2^2*y1*y2^3*y3^3 - d*x2^2*y1*y2^3*y3 + d*x2*x3*y1*y2^4*y3^2) * h1 + (d^2*x1^2*x2^2*x3^2*y1*y2*y3^3 - d^2*x1^2*x2*x3^3*y1*y2^2*y3^2 - d^2*x1*x2^2*x3^3*y1^2*y2*y3^2 + d^2*x1*x2*x3^2*y1^2*y2^2*y3^3 - d*x1^3*x2^2*x3*y2*y3^2 - d*x1^3*x2*x3^2*y2^2*y3 + d*x1^3*x2*x3^2*y3^3 + d*x1^3*x3^3*y2*y3^2 + d*x1^2*x2^2*x3^2*y1*y2*y3 + d*x1^2*x2*x3^3*y1*y3^2 + d*x1^2*x2*x3*y1*y2^2*y3^2 + d*x1^2*x3^2*y1*y2*y3^3 + d*x1*x2^2*x3*y1^2*y2*y3^2 - d*x1*x2^2*x3*y2*y3^2 + d*x1*x2*x3^2*y1^2*y2^2*y3 - d*x1*x2*x3^2*y1^2*y3^3 - d*x1*x2*x3^2*y2^2*y3 + d*x1*x2*x3^2*y3^3 - d*x1*x3^3*y1^2*y2*y3^2 + d*x1*x3^3*y2*y3^2 - d*x2^2*x3^2*y1^3*y2*y3 + d*x2^2*x3^2*y1*y2*y3 - d*x2*x3^3*y1^3*y3^2 + d*x2*x3^3*y1*y3^2 - d*x2*x3*y1^3*y2^2*y3^2 + d*x2*x3*y1*y2^2*y3^2 - d*x3^2*y1^3*y2*y3^3 + d*x3^2*y1*y2*y3^3 + x1^3*x2*x3^2*y3 - x1^3*x2*y3^3 + x1^3*x2*y3 + x1^3*x3^3*y2 - x1^3*x3*y2*y3^2 + x1^3*x3*y2 + x1^2*x2*x3^3*y1 - x1^2*x2*x3*y1*y3^2 + x1^2*x2*x3*y1 + x1^2*x3^2*y1*y2*y3 - x1^2*y1*y2*y3^3 + x1^2*y1*y2*y3 - x1*x2*x3^2*y1^2*y3 + x1*x2*x3^2*y3 + x1*x2*y1^2*y3^3 - x1*x2*y1^2*y3 - x1*x2*y3^3 + x1*x2*y3 - x1*x3^3*y1^2*y2 + x1*x3^3*y2 + x1*x3*y1^2*y2*y3^2 - x1*x3*y1^2*y2 - x1*x3*y2*y3^2 + x1*x3*y2 - x2*x3^3*y1^3 + x2*x3^3*y1 + x2*x3*y1^3*y3^2 - x2*x3*y1^3 - x2*x3*y1*y3^2 + x2*x3*y1 - x3^2*y1^3*y2*y3 + x3^2*y1*y2*y3 + y1^3*y2*y3^3 - y1^3*y2*y3 - y1*y2*y3^3 + y1*y2*y3) * h2 + (-d*x1^2*x2^2*y1*y2*y3 + d*x1^2*x2*x3*y1*y2^2 + d*x1*x2^2*x3*y1^2*y2 - d*x1*x2*y1^2*y2^2*y3 - x1^3*x2^3*y3 - x1^3*x2^2*x3*y2 + x1^3*x2*y2^2*y3 - x1^3*x2*y3 + x1^3*x3*y2^3 - x1^3*x3*y2 - x1^2*x2^3*x3*y1 - x1^2*x2^2*y1*y2*y3 + x1^2*x2*x3*y1*y2^2 - x1^2*x2*x3*y1 + x1^2*y1*y2^3*y3 - x1^2*y1*y2*y3 + x1*x2^3*y1^2*y3 - x1*x2^3*y3 + x1*x2^2*x3*y1^2*y2 - x1*x2^2*x3*y2 - x1*x2*y1^2*y2^2*y3 + x1*x2*y1^2*y3 + x1*x2*y2^2*y3 - x1*x2*y3 - x1*x3*y1^2*y2^3 + x1*x3*y1^2*y2 + x1*x3*y2^3 - x1*x3*y2 + x2^3*x3*y1^3 - x2^3*x3*y1 + x2^2*y1^3*y2*y3 - x2^2*y1*y2*y3 - x2*x3*y1^3*y2^2 + x2*x3*y1^3 + x2*x3*y1*y2^2 - x2*x3*y1 - y1^3*y2^3*y3 + y1^3*y2*y3 + y1*y2^3*y3 - y1*y2*y3) * h3

end Poly

variable (hd : ∀ t : K, t ^ 2 ≠ d) (hi : ∃ i : K, i ^ 2 = -1) (h2 : (2 : K) ≠ 0)
include hd hi h2

/-- **Associativity** of the complete law on the curve. -/
theorem addE_assoc {P Q R : EdwardsPoint K} (hP : OnE d P) (hQ : OnE d Q) (hR : OnE d R) :
    addE d (addE d P Q) R = addE d P (addE d Q R) := by
  have hPQ := onE_add hd hi h2 hP hQ
  have hQR := onE_add hd hi h2 hQ hR
  have bL := complete_add hd hi h2 hPQ hR
  have eL := complete_sub hd hi h2 hPQ hR
  have bR := complete_add hd hi h2 hP hQR
  have eR := complete_sub hd hi h2 hP hQR
  have b12 := complete_add hd hi h2 hP hQ
  have e12 := complete_sub hd hi h2 hP hQ
  have b23 := complete_add hd hi h2 hQ hR
  have e23 := complete_sub hd hi h2 hQ hR
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  obtain ⟨x3, y3⟩ := R
  unfold OnE at hP hQ hR
  unfold addE at bL eL bR eR ⊢
  simp only at hP hQ hR bL eL bR eR b12 e12 b23 e23 ⊢
  have kx := assoc_x_poly hP hQ hR
  have ky := assoc_y_poly hP hQ hR
  generalize hA : x1 * y2 + x2 * y1 = A at *
  generalize hC : y1 * y2 + x1 * x2 = C at *
  generalize hB : 1 + d * x1 * x2 * y1 * y2 = b at *
  generalize hE : 1 - d * x1 * x2 * y1 * y2 = e at *
  generalize hA' : x2 * y3 + x3 * y2 = A' at *
  generalize hC' : y2 * y3 + x2 * x3 = C' at *
  generalize hB' : 1 + d * x2 * x3 * y2 * y3 = b' at *
  generalize hE' : 1 - d * x2 * x3 * y2 * y3 = e' at *
  have hDL : b * e + d * A * x3 * C * y3 ≠ 0 := by
    have : b * e + d * A * x3 * C * y3 = b * e * (1 + d * (A / b) * x3 * (C / e) * y3) := by
      field_simp
    rw [this]; exact mul_ne_zero (mul_ne_zero b12 e12) bL
  have hDR : b' * e' + d * x1 * A' * y1 * C' ≠ 0 := by
    have : b' * e' + d * x1 * A' * y1 * C' = b' * e' * (1 + d * x1 * (A' / b') * y1 * (C' / e')) := by
      field_simp
    rw [this]; exact mul_ne_zero (mul_ne_zero b23 e23) bR
  have hEL : b * e - d * A * x3 * C * y3 ≠ 0 := by
    have : b * e - d * A * x3 * C * y3 = b * e * (1 - d * (A / b) * x3 * (C / e) * y3) := by
      field_simp
    rw [this]; exact mul_ne_zero (mul_ne_zero b12 e12) eL
  have hER : b' * e' - d * x1 * A' * y1 * C' ≠ 0 := by
    have : b' * e' - d * x1 * A' * y1 * C' = b' * e' * (1 - d * x1 * (A' / b') * y1 * (C' / e')) := by
      field_simp
    rw [this]; exact mul_ne_zero (mul_ne_zero b23 e23) eR
  rw [EdwardsPoint.mk.injEq]
  constructor
  · have hl : (A / b * y3 + x3 * (C / e)) / (1 + d * (A / b) * x3 * (C / e) * y3) =
        (A * e * y3 + C * b * x3) / (b * e + d * A * x3 * C * y3) := by
      rw [div_eq_div_iff bL hDL]; field_simp
    have hr : (x1 * (C' / e') + A' / b' * y1) / (1 + d * x1 * (A' / b') * y1 * (C' / e')) =
        (x1 * C' * b' + y1 * A' * e') / (b' * e' + d * x1 * A' * y1 * C') := by
      rw [div_eq_div_iff bR hDR]; field_simp
    rw [hl, hr, div_eq_div_iff hDL hDR]
    linear_combination kx
  · have hl : (C / e * y3 + A / b * x3) / (1 - d * (A / b) * x3 * (C / e) * y3) =
        (C * y3 * b + A * x3 * e) / (b * e - d * A * x3 * C * y3) := by
      rw [div_eq_div_iff eL hEL]; field_simp
    have hr : (y1 * (C' / e') + x1 * (A' / b')) / (1 - d * x1 * (A' / b') * y1 * (C' / e')) =
        (y1 * C' * b' + x1 * A' * e') / (b' * e' - d * x1 * A' * y1 * C') := by
      rw [div_eq_div_iff eR hER]; field_simp
    rw [hl, hr, div_eq_div_iff hEL hER]
    linear_combination ky

end Ecc25519.Edwards
