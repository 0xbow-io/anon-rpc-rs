import Ecc.Spec.P384
import EccP384.BaseTable

/-!
# What the comb table must hold

The named hypothesis the scalar-multiplication proof takes about the opaque table: entry `j` of
row `i` is the specification's `(j + 1) 2^(56 i) G`, with coordinates below `p`. The row modules
`BaseRow0` to `BaseRow6` discharge it in the kernel, one row each.
-/

namespace EccP384.BaseTable

open Ecc.Spec

/-- The entry `basePoints[i][j]` has canonical coordinates and is `(j + 1) 2^(56 i) G` by the
specification's `smul`. -/
def EntryOk (i j : Nat) : Prop :=
  let e := basePoints[i]![j]!
  e.1 < P384.p ∧ e.2 < P384.p ∧
    P384.curve.smul ((j + 1) * 2 ^ (56 * i)) P384.curve.g = .affine (Fp.ofNat e.1) (Fp.ofNat e.2)

instance (i j : Nat) : Decidable (EntryOk i j) := by
  unfold EntryOk; infer_instance

end EccP384.BaseTable
