/-
The complete addition formulas for `a = −3` of Renes, Costello and Batina, "Complete addition
formulas for prime order elliptic curves" (EUROCRYPT 2016, Algorithms 4, 5 and 6), which
`src/point.rs` implements, against the group law of SEC 1 v2.0 §2.2.1, over any field.

`rcbAdd`, `rcbAddAffine` and `rcbDouble` are the algorithms step for step, in the order and with
the operand order `point.rs` uses, so the extracted code's results are these expressions. A point
`(X : Y : Z)` stands for `O` when it is `(0 : Y : 0)` with `Y ≠ 0`, and for `(X/Z, Y/Z)` when
`Z ≠ 0` (`ProjOkK`). For points on `y² = x³ − 3x + b`, the formulas' results stand for the sum
the affine rules give (`addK`, SEC 1's five rules), as long as `x³ − 3x + b` has no root: the
formulas' only exceptional pairs are those whose difference has order two, and a point of order
two is a root. P-384 meets that (`EccP384.Proofs.Curve`).

Each case reduces to points with `Z = 1` because the formulas are homogeneous, of degree 2 in each
operand of an addition and 4 in a doubling. The identities on the curve are `linear_combination`
certificates: the multiples of the two curve equations that the difference of the two sides is.
-/
import Mathlib
import Ecc.Spec.Weierstrass

namespace EccP384.Group

open Ecc.Spec

section Formulas

variable {K : Type _} [Add K] [Sub K] [Mul K]

/-- Algorithm 4's steps 19 to 43, which Algorithm 5's steps 12 to 36 share. -/
def rcbTail (b t0 t1 t2 t3 t4 y3 : K) : K × K × K :=
  let z3 := b * t2
  let x3 := y3 - z3
  let z3 := x3 + x3
  let x3 := x3 + z3
  let z3 := t1 - x3
  let x3 := t1 + x3
  let y3 := b * y3
  let t1 := t2 + t2
  let t2 := t1 + t2
  let y3 := y3 - t2
  let y3 := y3 - t0
  let t1 := y3 + y3
  let y3 := t1 + y3
  let t1 := t0 + t0
  let t0 := t1 + t0
  let t0 := t0 - t2
  let t1 := t4 * y3
  let t2 := t0 * y3
  let y3 := x3 * z3
  let y3 := y3 + t2
  let x3 := t3 * x3
  let x3 := x3 - t1
  let z3 := t4 * z3
  let t1 := t3 * t0
  let z3 := z3 + t1
  (x3, y3, z3)

/-- Algorithm 4, `(X1 : Y1 : Z1) + (X2 : Y2 : Z2)`. -/
def rcbAdd (b X1 Y1 Z1 X2 Y2 Z2 : K) : K × K × K :=
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := X1 + Y1
  let t4 := X2 + Y2
  let t3 := t3 * t4
  let t4 := t0 + t1
  let t3 := t3 - t4
  let t4 := Y1 + Z1
  let x3 := Y2 + Z2
  let t4 := t4 * x3
  let x3 := t1 + t2
  let t4 := t4 - x3
  let x3 := X1 + Z1
  let y3 := X2 + Z2
  let x3 := x3 * y3
  let y3 := t0 + t2
  let y3 := x3 - y3
  rcbTail b t0 t1 t2 t3 t4 y3

/-- Algorithm 5, `(X1 : Y1 : Z1) + (x2, y2)`. -/
def rcbAddAffine (b X1 Y1 Z1 x2 y2 : K) : K × K × K :=
  let t0 := X1 * x2
  let t1 := Y1 * y2
  let t3 := x2 + y2
  let t4 := X1 + Y1
  let t3 := t3 * t4
  let t4 := t0 + t1
  let t3 := t3 - t4
  let t4 := y2 * Z1
  let t4 := t4 + Y1
  let y3 := x2 * Z1
  let y3 := y3 + X1
  rcbTail b t0 t1 Z1 t3 t4 y3

/-- Algorithm 6, `2 (X : Y : Z)`. -/
def rcbDouble (b X Y Z : K) : K × K × K :=
  let t0 := X * X
  let t1 := Y * Y
  let t2 := Z * Z
  let t3 := X * Y
  let t3 := t3 + t3
  let z3 := X * Z
  let z3 := z3 + z3
  let y3 := b * t2
  let y3 := y3 - z3
  let x3 := y3 + y3
  let y3 := x3 + y3
  let x3 := t1 - y3
  let y3 := t1 + y3
  let y3 := x3 * y3
  let x3 := x3 * t3
  let t3 := t2 + t2
  let t2 := t2 + t3
  let z3 := b * z3
  let z3 := z3 - t2
  let z3 := z3 - t0
  let t3 := z3 + z3
  let z3 := z3 + t3
  let t3 := t0 + t0
  let t0 := t3 + t0
  let t0 := t0 - t2
  let t0 := t0 * z3
  let y3 := y3 + t0
  let t0 := Y * Z
  let t0 := t0 + t0
  let z3 := t0 * z3
  let x3 := x3 - z3
  let z3 := t0 * t1
  let z3 := z3 + z3
  let z3 := z3 + z3
  (x3, y3, z3)

end Formulas

section Field

variable {K : Type _} [Field K]

/-- `P` lies on `y² = x³ − 3x + b`. -/
def OnK (b : K) : Point K → Prop
  | .infinity => True
  | .affine x y => y ^ 2 = x ^ 3 - 3 * x + b

/-- `(X : Y : Z)` stands for `P`: `O` as `(0 : Y : 0)` with `Y ≠ 0`, `(x, y)` as
`(x Z : y Z : Z)` with `Z ≠ 0`. -/
def ProjOkK (X Y Z : K) : Point K → Prop
  | .infinity => X = 0 ∧ Y ≠ 0 ∧ Z = 0
  | .affine x y => Z ≠ 0 ∧ X = x * Z ∧ Y = y * Z

/-- `ProjOkK` of a triple. -/
def ProjOkT (r : K × K × K) (P : Point K) : Prop := ProjOkK r.1 r.2.1 r.2.2 P

/-- SEC 1 v2.0 §2.2.1 rule 5 with `a = −3`. -/
def dblK (x y : K) : Point K :=
  let l := (3 * x * x - 3) / (2 * y)
  let x3 := l * l - 2 * x
  .affine x3 (l * (x - x3) - y)

/-- SEC 1 v2.0 §2.2.1 rule 4. -/
def addDistinctK (x1 y1 x2 y2 : K) : Point K :=
  let l := (y2 - y1) / (x2 - x1)
  let x3 := l * l - x1 - x2
  .affine x3 (l * (x1 - x3) - y1)

/-- SEC 1 v2.0 §2.2.1's group law, as `Curve.add` states it, over `K`. -/
def addK [DecidableEq K] : Point K → Point K → Point K
  | .infinity, q => q
  | p, .infinity => p
  | .affine x1 y1, .affine x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 then .infinity else dblK x1 y1
    else addDistinctK x1 y1 x2 y2

/-- SEC 1 v2.0 §2.2.1 rule 3. -/
def negK : Point K → Point K
  | .infinity => .infinity
  | .affine x y => .affine x (-y)

variable (b : K)

theorem rcbAdd_homog (μ ν X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcbAdd b (μ * X1) (μ * Y1) (μ * Z1) (ν * X2) (ν * Y2) (ν * Z2) =
      let r := rcbAdd b X1 Y1 Z1 X2 Y2 Z2
      (μ ^ 2 * ν ^ 2 * r.1, μ ^ 2 * ν ^ 2 * r.2.1, μ ^ 2 * ν ^ 2 * r.2.2) := by
  simp only [rcbAdd, rcbTail, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem rcbDouble_homog (μ X Y Z : K) :
    rcbDouble b (μ * X) (μ * Y) (μ * Z) =
      let r := rcbDouble b X Y Z
      (μ ^ 4 * r.1, μ ^ 4 * r.2.1, μ ^ 4 * r.2.2) := by
  simp only [rcbDouble, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Algorithm 5 is Algorithm 4 with `Z2 = 1`. -/
theorem rcbAddAffine_eq (X1 Y1 Z1 x2 y2 : K) :
    rcbAddAffine b X1 Y1 Z1 x2 y2 = rcbAdd b X1 Y1 Z1 x2 y2 1 := by
  simp only [rcbAddAffine, rcbAdd, rcbTail, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Algorithm 6 is Algorithm 4 on a point and itself, for a point on the projective curve. -/
theorem rcbDouble_eq (X Y Z : K)
    (h : Y ^ 2 * Z = X ^ 3 - 3 * X * Z ^ 2 + b * Z ^ 3) :
    rcbDouble b X Y Z = rcbAdd b X Y Z X Y Z := by
  simp only [rcbDouble, rcbAdd, rcbTail, Prod.mk.injEq]
  refine ⟨by ring, by ring, by linear_combination (6 * Y) * h⟩

theorem projOkK_scale {X Y Z c : K} {P : Point K} (h : ProjOkK X Y Z P) (hc : c ≠ 0) :
    ProjOkK (c * X) (c * Y) (c * Z) P := by
  cases P with
  | infinity =>
    obtain ⟨hx, hy, hz⟩ := h
    exact ⟨by rw [hx, mul_zero], mul_ne_zero hc hy, by rw [hz, mul_zero]⟩
  | affine x y =>
    obtain ⟨hz, hx, hy⟩ := h
    exact ⟨mul_ne_zero hc hz, by rw [hx]; ring, by rw [hy]; ring⟩

/-- A point that `(X : Y : Z)` stands for, on the curve, makes `(X, Y, Z)` a solution of the
projective equation. -/
theorem proj_equation {X Y Z : K} {P : Point K} (h : ProjOkK X Y Z P) (hP : OnK b P) :
    Y ^ 2 * Z = X ^ 3 - 3 * X * Z ^ 2 + b * Z ^ 3 := by
  cases P with
  | infinity =>
    obtain ⟨hx, -, hz⟩ := h
    rw [hx, hz]; ring
  | affine x y =>
    obtain ⟨-, hx, hy⟩ := h
    simp only [OnK] at hP
    rw [hx, hy]
    linear_combination Z ^ 3 * hP

/-- Rule 3 keeps a point on the curve. -/
theorem onK_neg {P : Point K} (hP : OnK b P) : OnK b (negK P) := by
  cases P with
  | infinity => trivial
  | affine x y =>
    simp only [negK, OnK] at hP ⊢
    rw [← hP]; ring

/-- `O + Q` with `Q = (x2 Z2 : y2 Z2 : Z2)`. -/
theorem rcbAdd_inf_left (Y1 x2 y2 Z2 : K) :
    rcbAdd b 0 Y1 0 (x2 * Z2) (y2 * Z2) Z2 =
      (Y1 ^ 2 * Z2 ^ 2 * (x2 * y2), Y1 ^ 2 * Z2 ^ 2 * (y2 * y2), Y1 ^ 2 * Z2 ^ 2 * y2) := by
  simp only [rcbAdd, rcbTail, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- `P + O` with `P = (x1 Z1 : y1 Z1 : Z1)`. -/
theorem rcbAdd_inf_right (x1 y1 Z1 Y2 : K) :
    rcbAdd b (x1 * Z1) (y1 * Z1) Z1 0 Y2 0 =
      (Y2 ^ 2 * Z1 ^ 2 * (x1 * y1), Y2 ^ 2 * Z1 ^ 2 * (y1 * y1), Y2 ^ 2 * Z1 ^ 2 * y1) := by
  simp only [rcbAdd, rcbTail, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem rcbAdd_inf_inf (Y1 Y2 : K) :
    rcbAdd b 0 Y1 0 0 Y2 0 = (0, Y1 ^ 2 * Y2 ^ 2, 0) := by
  simp only [rcbAdd, rcbTail, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- A point on the curve, with `Z = 1`, plus itself: `(x(2P) Z3 : y(2P) Z3 : Z3)` with
`Z3 = 8 y³`. -/
theorem rcbAdd_self {x1 y1 : K} (hP : y1 ^ 2 = x1 ^ 3 - 3 * x1 + b) :
    let r := rcbAdd b x1 y1 1 x1 y1 1
    r.2.2 = 8 * y1 ^ 3 ∧
      r.1 = 2 * y1 * ((3 * x1 ^ 2 - 3) ^ 2 - 8 * x1 * y1 ^ 2) ∧
      r.2.1 = (3 * x1 ^ 2 - 3) * (12 * x1 * y1 ^ 2 - (3 * x1 ^ 2 - 3) ^ 2) - 8 * y1 ^ 4 := by
  simp only [rcbAdd, rcbTail]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-6 * y1) * hP
  · linear_combination (18 * x1 * y1) * hP
  · linear_combination (9 * b - 27 * x1 ^ 3 + 9 * x1 + 9 * y1 ^ 2) * hP

/-- The affine sum of two points with different `x` is on the curve. -/
theorem onK_addDistinct {x1 y1 x2 y2 : K} (hP : y1 ^ 2 = x1 ^ 3 - 3 * x1 + b)
    (hQ : y2 ^ 2 = x2 ^ 3 - 3 * x2 + b) (hx : x1 ≠ x2) : OnK b (addDistinctK x1 y1 x2 y2) := by
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  simp only [addDistinctK, OnK]
  set d := x2 - x1 with hd_def
  set Mx := (y2 - y1) ^ 2 - (x1 + x2) * d ^ 2
  set Ny := (y2 - y1) * (x1 * d ^ 2 - Mx) - y1 * d ^ 3
  have hpoly : Ny ^ 2 = Mx ^ 3 - 3 * Mx * d ^ 4 + b * d ^ 6 := by
    simp only [Ny, Mx, d]
    linear_combination (b*x1^3 - 3*b*x1^2*x2 + 3*b*x1*x2^2 - b*x2^3 - x1^6 + 3*x1^5*x2 + x1^3*y1^2 - 2*x1^3*y1*y2 - 9*x1^3*x2^3 - 3*x1^3*x2 - 3*x1^2*y1^2*x2 + 6*x1^2*y1*x2*y2 + 12*x1^2*x2^4 + 9*x1^2*x2^2 + 3*x1*y1^2*x2^2 - 6*x1*y1*x2^2*y2 - 6*x1*x2^5 - 9*x1*x2^3 - y1^2*x2^3 + 2*y1*x2^3*y2 + x2^6 + 3*x2^4) * hP + (-b*x1^3 + 3*b*x1^2*x2 - 3*b*x1*x2^2 + b*x2^3 + x1^6 - 6*x1^5*x2 + 12*x1^4*x2^2 + 3*x1^4 + 2*x1^3*y1*y2 - 9*x1^3*x2^3 - 9*x1^3*x2 - x1^3*y2^2 - 6*x1^2*y1*x2*y2 + 9*x1^2*x2^2 + 3*x1^2*x2*y2^2 + 6*x1*y1*x2^2*y2 + 3*x1*x2^5 - 3*x1*x2^3 - 3*x1*x2^2*y2^2 - 2*y1*x2^3*y2 - x2^6 + x2^3*y2^2) * hQ
  have hx3 : (y2 - y1) / d * ((y2 - y1) / d) - x1 - x2 = Mx / d ^ 2 := by
    simp only [Mx]; field_simp; ring
  have hy3 : (y2 - y1) / d * (x1 - ((y2 - y1) / d * ((y2 - y1) / d) - x1 - x2)) - y1 =
      Ny / d ^ 3 := by
    rw [hx3]; simp only [Ny]; field_simp
  rw [hy3, hx3]
  field_simp
  linear_combination hpoly

/-- The double of a point with `y ≠ 0` is on the curve. -/
theorem onK_dbl {x y : K} (hP : y ^ 2 = x ^ 3 - 3 * x + b) (hy : y ≠ 0) (h2 : (2 : K) ≠ 0) :
    OnK b (dblK x y) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  simp only [dblK, OnK]
  set L := 3 * x ^ 2 - 3
  set Mx := L ^ 2 - 8 * x * y ^ 2
  set Ny := L * (12 * x * y ^ 2 - L ^ 2) - 8 * y ^ 4
  have hpoly : Ny ^ 2 = Mx ^ 3 - 48 * Mx * y ^ 4 + 64 * b * y ^ 6 := by
    simp only [Ny, Mx, L]
    linear_combination (64 * y ^ 6) * hP
  have hl : (3 * x * x - 3) / (2 * y) = L / (2 * y) := by simp only [L]; ring
  have hx3 : L / (2 * y) * (L / (2 * y)) - 2 * x = Mx / (4 * y ^ 2) := by
    simp only [Mx]; field_simp; ring
  have hy3 : L / (2 * y) * (x - Mx / (4 * y ^ 2)) - y = Ny / (8 * y ^ 3) := by
    simp only [Ny, Mx]; field_simp; ring
  rw [hl, hx3, hy3]
  have h64 : (64 : K) ≠ 0 := by
    have : (64 : K) = 8 * 8 := by norm_num
    rw [this]; exact mul_ne_zero h8 h8
  have key : (Ny / (8 * y ^ 3)) ^ 2 - ((Mx / (4 * y ^ 2)) ^ 3 - 3 * (Mx / (4 * y ^ 2)) + b) =
      (Ny ^ 2 - (Mx ^ 3 - 48 * Mx * y ^ 4 + 64 * b * y ^ 6)) / (64 * y ^ 6) := by
    field_simp; ring
  exact sub_eq_zero.mp (by rw [key, hpoly, sub_self, zero_div])

section NoRoot

variable (hnr : ∀ x : K, x ^ 3 - 3 * x + b ≠ 0)
include hnr

/-- No point of the curve has `y = 0`. -/
theorem y_ne_zero {x y : K} (h : y ^ 2 = x ^ 3 - 3 * x + b) : y ≠ 0 := by
  rintro rfl
  exact hnr x (by rw [← h]; ring)

/-- The group law keeps points on the curve. -/
theorem onK_addK [DecidableEq K] (h2 : (2 : K) ≠ 0) {P Q : Point K} (hP : OnK b P) (hQ : OnK b Q) :
    OnK b (addK P Q) := by
  cases P with
  | infinity => exact hQ
  | affine x1 y1 =>
    cases Q with
    | infinity => exact hP
    | affine x2 y2 =>
      simp only [OnK] at hP hQ
      simp only [addK]
      split
      · split
        · trivial
        · exact onK_dbl b hP (y_ne_zero b hnr hP) h2
      · rename_i hx
        exact onK_addDistinct b hP hQ hx

/-- The double of a point on the curve, from `rcbAdd_self`'s coordinates. -/
theorem projOkK_self {x1 y1 : K} (hP : y1 ^ 2 = x1 ^ 3 - 3 * x1 + b) (h2 : (2 : K) ≠ 0) :
    ProjOkT (rcbAdd b x1 y1 1 x1 y1 1) (dblK x1 y1) := by
  obtain ⟨hz, hx, hy⟩ := rcbAdd_self b hP
  have hy1 := y_ne_zero b hnr hP
  simp only [dblK, ProjOkT, ProjOkK]
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]
    have h8 : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [h8]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) (pow_ne_zero 3 hy1)
  · rw [hx, hz]; field_simp; ring
  · rw [hy, hz]; field_simp; ring

/-- Two points with `Z = 1` and different `x`. -/
theorem projOkK_distinct {x1 y1 x2 y2 : K} (hP : y1 ^ 2 = x1 ^ 3 - 3 * x1 + b)
    (hQ : y2 ^ 2 = x2 ^ 3 - 3 * x2 + b) (hx : x1 ≠ x2) :
    ProjOkT (rcbAdd b x1 y1 1 x2 y2 1) (addDistinctK x1 y1 x2 y2) := by
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  set r := rcbAdd b x1 y1 1 x2 y2 1 with hr_def
  set d := x2 - x1 with hd_def
  set Mx := (y2 - y1) ^ 2 - (x1 + x2) * d ^ 2
  set M := (y1 + y2) ^ 2 - (x1 + x2) * d ^ 2
  have h1 : r.1 * d ^ 2 = Mx * r.2.2 := by
    simp only [r, rcbAdd, rcbTail, Mx, d]
    linear_combination (-3*b*y1 + 2*b*y2 - 3*x1^2*x2*y2 - 3*x1*y1*x2^2 + 3*x1*y1 + 3*x1*x2^2*y2 + 3*x1*y2 - y1^2*y2 + 6*y1*x2 + y1*y2^2 + 2*x2^3*y2 - 9*x2*y2 + y2^3) * hP + (3*b*y1 - 2*b*y2 + 3*x1^3*y1 + x1^3*y2 + 3*x1^2*y1*x2 - 3*x1^2*x2*y2 - 3*x1*y1*x2^2 - 12*x1*y1 + 3*x1*y2 + 3*y1*x2 - y1*y2^2 + 3*x2*y2) * hQ
  have h2 : r.2.1 * d ^ 3 = ((y2 - y1) * (x1 * d ^ 2 - Mx) - y1 * d ^ 3) * r.2.2 := by
    simp only [r, rcbAdd, rcbTail, Mx, d]
    linear_combination (-3*b^2 - 12*b*x1*x2^2 + 12*b*x1 - 3*b*y1^2 + 5*b*y1*y2 + 6*b*x2^3 + 6*b*x2 + 2*b*y2^2 - 3*x1^2*y1*x2*y2 - 9*x1^2*x2^4 + 18*x1^2*x2^2 + 15*x1^2*x2*y2^2 - 9*x1^2 - 3*x1*y1^2*x2^2 + 3*x1*y1^2 + 6*x1*y1*x2^2*y2 + 6*x1*x2^5 + 12*x1*x2^3 - 15*x1*x2^2*y2^2 - 18*x1*x2 - 15*x1*y2^2 - y1^3*y2 + 6*y1^2*x2 + 2*y1^2*y2^2 + 2*y1*x2^3*y2 - 15*y1*x2*y2 - 12*x2^4 + 2*x2^3*y2^2 + 9*x2*y2^2 - 2*y2^4) * hP + (3*b^2 - 6*b*x1^3 + 27*b*x1^2*x2 - 15*b*x1*x2^2 - 21*b*x1 - 5*b*y1*y2 + 3*b*x2 + b*y2^2 + 9*x1^5*x2 - 6*x1^4*x2^2 - 3*x1^4 - 2*x1^3*y1*y2 - 42*x1^3*x2 - 2*x1^3*y2^2 - 6*x1^2*y1*x2*y2 + 27*x1^2*x2^2 + 3*x1^2*x2*y2^2 + 45*x1^2 + 3*x1*y1*x2^2*y2 + 15*x1*y1*y2 - 27*x1*x2 + y1*y2^3 + 9*x2^2 - 3*x2*y2^2) * hQ
  have h3 : r.2.2 = (-y2 - y1) * (x1 * d ^ 2 - M) - y1 * d ^ 3 := by
    simp only [r, rcbAdd, rcbTail, M, d]
    linear_combination (-y1 - 2*y2) * hP + (-2*y1 - y2) * hQ
  -- `Z3 = d³ y(P − Q)`, and `P − Q` is on the curve, so `Z3 = 0` would make `x(P − Q)` a root.
  have hz : r.2.2 ≠ 0 := by
    intro h0
    have hQ' : (-y2) ^ 2 = x2 ^ 3 - 3 * x2 + b := by rw [← hQ]; ring
    have hon := onK_addDistinct b hP hQ' hx
    simp only [addDistinctK, OnK] at hon
    have hyD : (-y2 - y1) / d * (x1 - ((-y2 - y1) / d * ((-y2 - y1) / d) - x1 - x2)) - y1 = 0 := by
      have : (-y2 - y1) / d * (x1 - ((-y2 - y1) / d * ((-y2 - y1) / d) - x1 - x2)) - y1 =
          r.2.2 / d ^ 3 := by
        rw [h3]; simp only [M]; field_simp; ring
      rw [this, h0, zero_div]
    rw [hyD] at hon
    exact hnr _ (by rw [← hon]; ring)
  simp only [addDistinctK, ProjOkT, ProjOkK]
  refine ⟨hz, ?_, ?_⟩
  · have : r.1 = Mx * r.2.2 / d ^ 2 := by rw [← h1]; field_simp
    rw [this]; simp only [Mx]; field_simp; ring
  · have : r.2.1 = ((y2 - y1) * (x1 * d ^ 2 - Mx) - y1 * d ^ 3) * r.2.2 / d ^ 3 := by
      rw [← h2]; field_simp
    rw [this]; simp only [Mx]; field_simp; ring

/-- A point with `Z = 1` plus its negative: `(0 : Y3 : 0)` with `Y3 ≠ 0`. -/
theorem projOkK_neg_self {x1 y1 : K} (hP : y1 ^ 2 = x1 ^ 3 - 3 * x1 + b) (h2 : (2 : K) ≠ 0) :
    ProjOkT (rcbAdd b x1 y1 1 x1 (-y1) 1) .infinity := by
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  set r := rcbAdd b x1 y1 1 x1 (-y1) 1 with hr_def
  obtain ⟨hz, -, hy⟩ := rcbAdd_self b hP
  have hy1 := y_ne_zero b hnr hP
  have hx0 : r.1 = 0 := by simp only [r, rcbAdd, rcbTail]; ring
  have hz0 : r.2.2 = 0 := by simp only [r, rcbAdd, rcbTail]; ring
  have hyy : r.2.1 = (rcbAdd b x1 y1 1 x1 y1 1).2.1 := by
    simp only [r, rcbAdd, rcbTail]; ring
  refine ⟨hx0, ?_, hz0⟩
  -- `Y3` is the `Y` of `2P`, which is `y(2P) 8 y³`; `y(2P) = 0` would make `x(2P)` a root.
  rw [hyy, hy]
  intro h0
  have hon := onK_dbl b hP hy1 h2
  simp only [dblK, OnK] at hon
  set L := 3 * x1 ^ 2 - 3
  have hy3 : (3 * x1 * x1 - 3) / (2 * y1) *
      (x1 - ((3 * x1 * x1 - 3) / (2 * y1) * ((3 * x1 * x1 - 3) / (2 * y1)) - 2 * x1)) - y1 =
      (L * (12 * x1 * y1 ^ 2 - L ^ 2) - 8 * y1 ^ 4) / (8 * y1 ^ 3) := by
    simp only [L]; field_simp; ring
  rw [hy3, h0, zero_div] at hon
  exact hnr _ (by rw [← hon]; ring)

/-- The formulas' result for two points with `Z = 1` stands for their sum. -/
theorem projOkK_affine [DecidableEq K] {x1 y1 x2 y2 : K} (hP : y1 ^ 2 = x1 ^ 3 - 3 * x1 + b)
    (hQ : y2 ^ 2 = x2 ^ 3 - 3 * x2 + b) (h2 : (2 : K) ≠ 0) :
    ProjOkT (rcbAdd b x1 y1 1 x2 y2 1) (addK (.affine x1 y1) (.affine x2 y2)) := by
  simp only [addK]
  split
  · rename_i hx
    subst hx
    split
    · rename_i hs
      have : y2 = -y1 := by linear_combination hs
      subst this
      exact projOkK_neg_self b hnr hP h2
    · rename_i hs
      -- `y2² = y1²`, so `y2 = ± y1`, and `y2 = −y1` is the other branch.
      have hsq : (y2 - y1) * (y2 + y1) = 0 := by linear_combination hQ - hP
      have : y2 = y1 := by
        rcases mul_eq_zero.mp hsq with h | h
        · exact sub_eq_zero.mp h
        · exact absurd (by linear_combination h) hs
      subst this
      exact projOkK_self b hnr hP h2
  · rename_i hx
    exact projOkK_distinct b hnr hP hQ hx

/-- **Algorithm 4 is the group law**: for points on the curve, the result stands for the sum. -/
theorem rcbAdd_ok [DecidableEq K] (h2 : (2 : K) ≠ 0) {P Q : Point K} (hP : OnK b P) (hQ : OnK b Q)
    {X1 Y1 Z1 X2 Y2 Z2 : K} (h1 : ProjOkK X1 Y1 Z1 P) (h1' : ProjOkK X2 Y2 Z2 Q) :
    ProjOkT (rcbAdd b X1 Y1 Z1 X2 Y2 Z2) (addK P Q) := by
  cases P with
  | infinity =>
    obtain ⟨hx1, hy1, hz1⟩ := h1
    subst hx1 hz1
    cases Q with
    | infinity =>
      obtain ⟨hx2, hy2, hz2⟩ := h1'
      subst hx2 hz2
      rw [rcbAdd_inf_inf]
      exact ⟨rfl, mul_ne_zero (pow_ne_zero 2 hy1) (pow_ne_zero 2 hy2), rfl⟩
    | affine x2 y2 =>
      obtain ⟨hz2, hx2, hy2⟩ := h1'
      subst hx2 hy2
      simp only [OnK] at hQ
      have hy2' := y_ne_zero b hnr hQ
      rw [rcbAdd_inf_left]
      exact ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy1) (pow_ne_zero 2 hz2)) hy2',
        by ring, by ring⟩
  | affine x1 y1 =>
    obtain ⟨hz1, hx1, hy1⟩ := h1
    subst hx1 hy1
    simp only [OnK] at hP
    cases Q with
    | infinity =>
      obtain ⟨hx2, hy2, hz2⟩ := h1'
      subst hx2 hz2
      have hy1' := y_ne_zero b hnr hP
      rw [rcbAdd_inf_right]
      exact ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy2) (pow_ne_zero 2 hz1)) hy1',
        by ring, by ring⟩
    | affine x2 y2 =>
      obtain ⟨hz2, hx2, hy2⟩ := h1'
      subst hx2 hy2
      simp only [OnK] at hQ
      have hscale := rcbAdd_homog b Z1 Z2 x1 y1 1 x2 y2 1
      simp only [mul_one] at hscale
      rw [mul_comm x1 Z1, mul_comm y1 Z1, mul_comm x2 Z2, mul_comm y2 Z2, hscale]
      exact projOkK_scale (projOkK_affine b hnr hP hQ h2)
        (mul_ne_zero (pow_ne_zero 2 hz1) (pow_ne_zero 2 hz2))

/-- **Algorithm 5 is the group law** for an affine second operand. -/
theorem rcbAddAffine_ok [DecidableEq K] (h2 : (2 : K) ≠ 0) {P : Point K} {x2 y2 : K} (hP : OnK b P)
    (hQ : OnK b (.affine x2 y2)) {X1 Y1 Z1 : K} (h1 : ProjOkK X1 Y1 Z1 P) :
    ProjOkT (rcbAddAffine b X1 Y1 Z1 x2 y2) (addK P (.affine x2 y2)) := by
  rw [rcbAddAffine_eq]
  exact rcbAdd_ok b hnr h2 hP hQ h1 ⟨one_ne_zero, by ring, by ring⟩

/-- **Algorithm 6 is the group law's doubling.** -/
theorem rcbDouble_ok [DecidableEq K] (h2 : (2 : K) ≠ 0) {P : Point K} (hP : OnK b P) {X Y Z : K}
    (h : ProjOkK X Y Z P) : ProjOkT (rcbDouble b X Y Z) (addK P P) := by
  rw [rcbDouble_eq b X Y Z (proj_equation b h hP)]
  exact rcbAdd_ok b hnr h2 hP hP h h

end NoRoot

end Field

end EccP384.Group
