/-
Jacobian coordinates for `y² = x³ − 3x + b` over any field: `(X : Y : Z)` with `Z ≠ 0` stands for
`(X / Z², Y / Z³)`. The doubling and addition formulas of the variable-time verifiers
(`src/vartime/point.rs` of P-256 and of P-384) give the coordinates of SEC 1's `dblK` and
`addDistinctK` (`EccP384.Group`), so these lemmas are the algebra the code's proofs rest on.
-/
import EccP384.Proofs.Group

namespace EccP384.Jacobian

open Ecc.Spec EccP384.Group

variable {K : Type _} [Field K]

/-- The doubling of `src/vartime/point.rs` with `a = −3` at `(x Z², y Z³, Z)`. -/
theorem dbl_ok {x y Z : K} (hz : Z ≠ 0) (hy : y ≠ 0) (h2 : (2 : K) ≠ 0) :
    let X := x * Z^2
    let Y := y * Z^3
    let alpha := 3 * ((X - Z^2) * (X + Z^2))
    let beta := X * Y^2
    let X3 := alpha^2 - 8 * beta
    let Z3 := 2 * (Y * Z)
    let Y3 := alpha * (4 * beta - X3) - 8 * (Y^2)^2
    Z3 ≠ 0 ∧ dblK x y = .affine (X3 / Z3^2) (Y3 / Z3^3) := by
  intro X Y alpha beta X3 Z3 Y3
  have hZ3 : Z3 ≠ 0 := by
    simp only [Z3, Y]
    exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero hy (pow_ne_zero _ hz)) hz)
  refine ⟨hZ3, ?_⟩
  simp only [dblK, Point.affine.injEq]
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  constructor
  · simp only [X3, Z3, alpha, beta, X, Y]
    field_simp
    ring
  · simp only [Y3, X3, Z3, alpha, beta, X, Y]
    field_simp
    ring

/-- The addition of `src/vartime/point.rs` (`finish`) for points with `x₁ ≠ x₂`, from
`U₁ = x₁ W²`, `S₁ = y₁ W³`, `H = (x₂ − x₁) W²` and `r = (y₂ − y₁) W³`. -/
theorem add_ok {x1 y1 x2 y2 W : K} (hW : W ≠ 0) (hx : x1 ≠ x2) :
    let H := (x2 - x1) * W^2
    let r := (y2 - y1) * W^3
    let U1 := x1 * W^2
    let S1 := y1 * W^3
    let Z3 := W * H
    let X3 := r^2 - H * H^2 - 2 * (U1 * H^2)
    let Y3 := r * (U1 * H^2 - X3) - S1 * (H * H^2)
    Z3 ≠ 0 ∧ addDistinctK x1 y1 x2 y2 = .affine (X3 / Z3^2) (Y3 / Z3^3) := by
  intro H r U1 S1 Z3 X3 Y3
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hZ3 : Z3 ≠ 0 := by
    simp only [Z3, H]
    exact mul_ne_zero hW (mul_ne_zero hd (pow_ne_zero _ hW))
  refine ⟨hZ3, ?_⟩
  simp only [addDistinctK, Point.affine.injEq]
  constructor
  · simp only [X3, Z3, H, r, U1]
    field_simp
    ring
  · simp only [Y3, X3, Z3, H, r, U1, S1]
    field_simp
    ring

end EccP384.Jacobian
