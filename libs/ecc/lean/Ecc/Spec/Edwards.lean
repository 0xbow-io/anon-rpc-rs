import Ecc.Spec.PrimeField

/-!
# Twisted Edwards curves over `F_p`

SP 800-186 §2.1.3: the curve `E_{a,d} : a x² + y² = 1 + d x² y²` over `GF(p)` with `a` a square
and `d` a non-square, whose affine points form a group with identity `(0, 1)` under the complete
addition law of SP 800-186 Appendix A.1.3 (RFC 8032 §3 states the same law). Domain parameters
are SP 800-186 §3.2.3's `D = (p, h, n, Type, a, d, G)`.

This is the specification form: affine coordinates and one field inversion per coordinate.
RFC 8032 §5.1.4's extended coordinates belong to an implementation and its proof.
-/

namespace Ecc.Spec

/-- Twisted Edwards domain parameters (SP 800-186 §3.2.3). Coefficients and coordinates are the
integers in `[0, p − 1]`, so `a = −1` is stored as `p − 1`. `p_mod_eight` restricts point decoding
to `p ≡ 5 (mod 8)`, the square-root case FIPS 186-5 §7.3 step 2b and RFC 8032 §5.1.3 give for
Edwards25519. -/
structure EdwardsCurve where
  /-- The prime modulus of the base field. -/
  p : Nat
  /-- The coefficient `a`. -/
  a : Nat
  /-- The coefficient `d`. -/
  d : Nat
  /-- The base point's x-coordinate `G_x`. -/
  gx : Nat
  /-- The base point's y-coordinate `G_y`. -/
  gy : Nat
  /-- The prime order `n` of `G` (RFC 8032's `L`). -/
  n : Nat
  /-- The cofactor `h = 2^c`. -/
  h : Nat
  p_mod_eight : p % 8 = 5

/-- An affine point `(x, y)` of a twisted Edwards curve. Every point is affine; the identity is
`(0, 1)`. -/
structure EdwardsPoint (F : Type) where
  x : F
  y : F
  deriving DecidableEq, Repr

namespace EdwardsCurve

variable (E : EdwardsCurve)

instance : NeZero E.p := ⟨fun h => by have := E.p_mod_eight; simp [h] at this⟩

/-- The base field `F_p`. -/
abbrev F := Fp E.p

/-- The coefficient `a` as a field element. -/
def aF : E.F := Fp.ofNat E.a

/-- The coefficient `d` as a field element. -/
def dF : E.F := Fp.ofNat E.d

/-- The identity `(0, 1)` (SP 800-186 Appendix A.1.3). -/
def identity : EdwardsPoint E.F := ⟨0, 1⟩

/-- The base point `G`. -/
def g : EdwardsPoint E.F := ⟨Fp.ofNat E.gx, Fp.ofNat E.gy⟩

/-- The defining equation `a x² + y² = 1 + d x² y²` (SP 800-186 §2.1.3). -/
def onCurve (P : EdwardsPoint E.F) : Bool :=
  E.aF * P.x * P.x + P.y * P.y = 1 + E.dF * P.x * P.x * P.y * P.y

/-- SP 800-186 Appendix A.1.3: `−(x, y) = (−x, y)`. -/
def neg (P : EdwardsPoint E.F) : EdwardsPoint E.F := ⟨-P.x, P.y⟩

/-- SP 800-186 Appendix A.1.3's addition law, complete for `a` square and `d` non-square:
`x = (x₁y₂ + x₂y₁) / (1 + d x₁x₂y₁y₂)` and `y = (y₁y₂ − a x₁x₂) / (1 − d x₁x₂y₁y₂)`. Doubling is
the same law with `P₁ = P₂`. -/
def add (P Q : EdwardsPoint E.F) : EdwardsPoint E.F :=
  let t := E.dF * P.x * Q.x * P.y * Q.y
  ⟨Fp.div (P.x * Q.y + Q.x * P.y) (1 + t), Fp.div (P.y * Q.y - E.aF * P.x * Q.x) (1 - t)⟩

/-- Scalar multiplication `[k]P` by double-and-add, `[k]P = 2([⌊k/2⌋]P) + (k mod 2)P`, with
`[0]P = (0, 1)`. RFC 8032 §5.1.4 computes `[k]P` by the same repeated doubling and addition. -/
def smul (k : Nat) (P : EdwardsPoint E.F) : EdwardsPoint E.F :=
  if k = 0 then E.identity
  else
    let half := smul (k / 2) P
    let twice := E.add half half
    if k % 2 = 1 then E.add twice P else twice
termination_by k
decreasing_by omega

/-- `[k]P` read literally as `k` additions of `P`, for small `k`. -/
def smulByAddition : Nat → EdwardsPoint E.F → EdwardsPoint E.F
  | 0, _ => E.identity
  | k + 1, P => E.add (smulByAddition k P) P

/-- A point of small order: `[h]P` is the identity, so `P` lies in the `h`-torsion subgroup
(the points of order dividing the cofactor). -/
def isSmallOrder (P : EdwardsPoint E.F) : Bool := E.smul E.h P = E.identity

end EdwardsCurve

end Ecc.Spec
