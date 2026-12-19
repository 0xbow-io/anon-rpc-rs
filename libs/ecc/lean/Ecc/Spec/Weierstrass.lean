import Ecc.Spec.PrimeField

/-!
# Short Weierstrass curves over `F_p`: domain parameters and the affine group law

SEC 1 v2.0 §2.2.1 defines `E(F_p)` as the solutions of `y² ≡ x³ + ax + b (mod p)` together with
the point at infinity `O`, and its addition by five rules. SP 800-186 §3.2.1 gives each
Weierstrass curve's domain parameters `D = (p, h, n, Type, a, b, G, {Seed, c})` and SP 800-56A
Rev. 3 and SEC 1 §3 take them as `T = (p, a, b, G, n, h)`.

This is the specification form: affine coordinates and one field inversion per addition.
Projective formulas belong to an implementation and its proof against these definitions.
-/

namespace Ecc.Spec

/-- Elliptic curve domain parameters over `F_p`, SEC 1 v2.0 §3.1.1's `T = (p, a, b, G, n, h)`
(SP 800-186 §3.2.1's `D` without the generation seed). Coefficients and coordinates are the
integers in `[0, p − 1]` that SP 800-186 lists, so `a = −3` is stored as `p − 3`.

`p_mod_four` restricts the specification to `p ≡ 3 (mod 4)`, where `Fp.sqrt?` decides square
roots; P-384, P-256 and secp256k1 all meet it. -/
structure Curve where
  /-- The prime modulus of the base field. -/
  p : Nat
  /-- The coefficient `a`. -/
  a : Nat
  /-- The coefficient `b`. -/
  b : Nat
  /-- The base point's x-coordinate `G_x`. -/
  gx : Nat
  /-- The base point's y-coordinate `G_y`. -/
  gy : Nat
  /-- The order `n` of the base point. -/
  n : Nat
  /-- The cofactor `h = #E(F_p) / n`. -/
  h : Nat
  p_mod_four : p % 4 = 3

/-- A point of `E(F_p)` or a candidate for one: SEC 1 v2.0 §2.2.1's point at infinity `O`, or an
affine pair `(x, y)`. Over `Nat` it is SP 800-56A Rev. 3 §5.6.2.3.3's candidate public key, whose
coordinates are not yet known to lie in `[0, p − 1]`. -/
inductive Point (F : Type) where
  | infinity
  | affine (x y : F)
  deriving DecidableEq, Repr

namespace Curve

variable (C : Curve)

instance : NeZero C.p := ⟨fun h => by have := C.p_mod_four; simp [h] at this⟩

/-- The base field `F_p` of the curve. -/
abbrev F := Fp C.p

/-- The coefficient `a` as a field element. -/
def aF : C.F := Fp.ofNat C.a

/-- The coefficient `b` as a field element. -/
def bF : C.F := Fp.ofNat C.b

/-- The base point `G = (G_x, G_y)` (SP 800-186 §3.2.1). -/
def g : Point C.F := .affine (Fp.ofNat C.gx) (Fp.ofNat C.gy)

/-- SEC 1 v2.0 §2.2.1's defining equation `y² ≡ x³ + ax + b (mod p)` at `(x, y)`. -/
def satisfiesEquation (x y : C.F) : Bool :=
  y * y = x * x * x + C.aF * x + C.bF

/-- Whether `P ∈ E(F_p)`: `O`, or an affine point satisfying the defining equation
(SEC 1 v2.0 §2.2.1). -/
def onCurve : Point C.F → Bool
  | .infinity => true
  | .affine x y => C.satisfiesEquation x y

/-- SEC 1 v2.0 §2.2.1 rule 3: `−(x, y) = (x, −y)`, and `−O = O` by rule 1. -/
def neg : Point C.F → Point C.F
  | .infinity => .infinity
  | .affine x y => .affine x (-y)

/-- SEC 1 v2.0 §2.2.1 rule 5, doubling `(x₁, y₁)` with `y₁ ≠ 0`:
`λ = (3x₁² + a) / (2y₁)`, `x₃ = λ² − 2x₁`, `y₃ = λ(x₁ − x₃) − y₁`. -/
def doubleAffine (x₁ y₁ : C.F) : Point C.F :=
  let l := Fp.div (3 * x₁ * x₁ + C.aF) (2 * y₁)
  let x₃ := l * l - 2 * x₁
  .affine x₃ (l * (x₁ - x₃) - y₁)

/-- SEC 1 v2.0 §2.2.1 rule 4, adding `(x₁, y₁)` and `(x₂, y₂)` with `x₁ ≠ x₂`:
`λ = (y₂ − y₁) / (x₂ − x₁)`, `x₃ = λ² − x₁ − x₂`, `y₃ = λ(x₁ − x₃) − y₁`. -/
def addDistinct (x₁ y₁ x₂ y₂ : C.F) : Point C.F :=
  let l := Fp.div (y₂ - y₁) (x₂ - x₁)
  let x₃ := l * l - x₁ - x₂
  .affine x₃ (l * (x₁ - x₃) - y₁)

/-- The group law of SEC 1 v2.0 §2.2.1:
* rules 1 and 2: `O + O = O` and `P + O = O + P = P`;
* rule 3: `(x, y) + (x, −y) = O`, which covers doubling a point with `y = 0`;
* rule 5: doubling `(x, y)` with `y ≠ 0`;
* rule 4: two points with different x-coordinates.

For points of `E(F_p)` with `x₁ = x₂`, either `y₂ = −y₁` (rule 3) or `y₂ = y₁` (rule 5), so the
cases are exhaustive; operands off the curve are outside SEC 1's domain. -/
def add : Point C.F → Point C.F → Point C.F
  | .infinity, q => q
  | p, .infinity => p
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ + y₂ = 0 then .infinity else C.doubleAffine x₁ y₁
    else C.addDistinct x₁ y₁ x₂ y₂

/-- Scalar multiplication `kP`: SEC 1 v2.0 §2.2.1 defines it as `P` added to itself `k` times
(`0P = O`) and computes it "using the addition rule together with the double-and-add algorithm",
which this is: `kP = 2(⌊k/2⌋P) + (k mod 2)P`. The group is abelian (SEC 1 §2.2.1), so every
addition chain for `k` gives the same point; `smulByAddition` is the `k`-fold sum itself. -/
def smul (k : Nat) (P : Point C.F) : Point C.F :=
  if k = 0 then .infinity
  else
    let half := smul (k / 2) P
    let twice := C.add half half
    if k % 2 = 1 then C.add twice P else twice
termination_by k
decreasing_by omega

/-- SEC 1 v2.0 §2.2.1's definition of `kP` read literally: `P` added to itself `k` times. It takes
`k` additions, so only small `k` evaluate. -/
def smulByAddition : Nat → Point C.F → Point C.F
  | 0, _ => .infinity
  | k + 1, P => C.add (smulByAddition k P) P

end Curve

end Ecc.Spec
