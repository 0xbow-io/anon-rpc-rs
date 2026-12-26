import Ecc.Spec.P384

/-!
# The order of P-384's base point

The facts about `G` and `n` that, with `n` prime and Hasse's bound, make `n` the order of the
group `E(F_p)`: `n G = O` and `G ≠ O` by the specification's own scalar multiplication, which
the kernel evaluates, and `2n > p + 1 + 2√p`, so `E(F_p)` has fewer than `2n` points.
-/

namespace EccP384.Order

open Ecc.Spec

/-- `n G = O` on P-384, by the specification's double-and-add `smul`. -/
theorem n_smul_g : P384.curve.smul P384.n P384.curve.g = .infinity := by
  decide +kernel

/-- `G` is not the point at infinity. -/
theorem g_ne_infinity : P384.curve.g ≠ .infinity := by
  simp [Curve.g]

/-- `n > (p + 1 + 2√p) / 2`, in integers: `2n − (p + 1)` is positive and its square exceeds
`4p`. -/
theorem order_exceeds_half_hasse :
    P384.p + 1 < 2 * P384.n ∧ 4 * P384.p < (2 * P384.n - (P384.p + 1)) ^ 2 := by
  decide +kernel

end EccP384.Order
