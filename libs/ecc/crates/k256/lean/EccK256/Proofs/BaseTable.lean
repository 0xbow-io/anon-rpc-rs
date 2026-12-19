import Ecc.Spec.Secp256k1
import EccK256.BaseTable

/-!
# The comb table, every entry

Entry `j` of row `i` of `src/base_table/data.rs` (as `EccK256.BaseTable.basePoints`) must be
`(j + 1) 256^i G`. The kernel checks the table by its own recurrence rather than by 264 scalar
multiplications: the first entry is `G`, each next entry adds the row's first, and each row's
first is the last of the row above doubled five times, since `256 = 2^5 · 8`.
`EccK256.Proofs.Smul` turns the recurrence into the multiples.
-/

namespace EccK256.BaseTable

open Ecc.Spec

/-- Entry `j` of row `i` as a point of the specification's curve. -/
def entryPt (i j : Nat) : Point Secp256k1.curve.F :=
  let e := basePoints[i]![j]!
  .affine (Fp.ofNat e.1) (Fp.ofNat e.2)

/-- `2 P` by the specification's addition. -/
def dbl (P : Point Secp256k1.curve.F) : Point Secp256k1.curve.F := Secp256k1.curve.add P P

/-- Row `i`: canonical coordinates, and each entry after the first adds the first. -/
def RowOk (i : Nat) : Prop :=
  (∀ j < entries, (basePoints[i]![j]!).1 < Secp256k1.p ∧ (basePoints[i]![j]!).2 < Secp256k1.p) ∧
    ∀ j < entries - 1, Secp256k1.curve.add (entryPt i j) (entryPt i 0) = entryPt i (j + 1)

instance (i : Nat) : Decidable (RowOk i) := by unfold RowOk; infer_instance

/-- Every row is the multiples 1 to 8 of its first entry. -/
theorem rows_ok : ∀ i < rows, RowOk i := by decide +kernel

/-- The first entry is `G`. -/
theorem first_ok : entryPt 0 0 = Secp256k1.curve.g := by decide +kernel

/-- Each row's first entry is `256 = 2^5 · 8` times the first of the row above. -/
theorem next_ok : ∀ i < rows - 1,
    dbl (dbl (dbl (dbl (dbl (entryPt i 7))))) = entryPt (i + 1) 0 := by decide +kernel

end EccK256.BaseTable
