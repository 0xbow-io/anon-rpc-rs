/-
Bandwidth-weighted relay selection, written from torspec:

- dir-spec "Consensus formats", item `bandwidth-weights` (`consensus-formats.md`): the table of
  weights `Wxy`, one per position and flag class, and the `Wxb` weights for relays that support
  `BEGIN_DIR`; every value is divided by the consensus' `bwweightscale` parameter.
- dir-spec "Computing Bandwidth Weights" (`computing-consensus.md`): `weight_scale` is 10000 or
  `bwweightscale`, and the four flag classes (Guard-flagged, non-flagged, Exit-flagged and
  Guard+Exit-flagged).
- path-spec "Weighting node selection" (`path-selection-constraints.md`): a node is chosen with
  probability proportional to its bandwidth times the weight for its position and class; a
  missing or malformed weight is 10000.

A relay's weighted bandwidth for a position is `bw * W(position, class) / S`, times
`W(class)b / S` when the relay supports `BEGIN_DIR` (`weighted`, with `W` the consensus
`tableWeight`). The table names no weight for
an Exit-only relay in the guard position, and this module takes 0 there. A relay is drawn with
probability `weighted / Σ weighted` (`drawProbability`).

`shift_keeps_total` is the bound behind the code's shift: with every bandwidth summing below
`2^a`, every weight below `2^b` and products shifted right by `a + b - 64`, the shifted products
sum below `2^64`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor

namespace AnonRpcTor.Spec

/-- The four flag classes of "Computing Bandwidth Weights". -/
inductive FlagClass where
  | plain
  | guard
  | exit
  | both
  deriving DecidableEq, Repr

/-- A relay's class from its Guard and Exit flags. -/
def flagClass (guard exit : Bool) : FlagClass :=
  match guard, exit with
  | false, false => .plain
  | true, false => .guard
  | false, true => .exit
  | true, true => .both

/-- The positions the `bandwidth-weights` table weights. -/
inductive Position where
  | guard
  | middle
  | exit
  | beginDir
  deriving DecidableEq, Repr

/-- The `bandwidth-weights` keyword for a position and class; none for an Exit-only relay in the
guard position, which the table leaves out. -/
def weightName : Position → FlagClass → Option String
  | .guard, .plain => some "Wgm"
  | .guard, .guard => some "Wgg"
  | .guard, .exit => none
  | .guard, .both => some "Wgd"
  | .middle, .plain => some "Wmm"
  | .middle, .guard => some "Wmg"
  | .middle, .exit => some "Wme"
  | .middle, .both => some "Wmd"
  | .exit, .plain => some "Wem"
  | .exit, .guard => some "Weg"
  | .exit, .exit => some "Wee"
  | .exit, .both => some "Wed"
  | .beginDir, .plain => some "Wbm"
  | .beginDir, .guard => some "Wbg"
  | .beginDir, .exit => some "Wbe"
  | .beginDir, .both => some "Wbd"

/-- The `bandwidth-weights` keyword for a `BEGIN_DIR`-supporting relay of a class. -/
def dirWeightName : FlagClass → String
  | .plain => "Wmb"
  | .guard => "Wgb"
  | .exit => "Web"
  | .both => "Wdb"

/-- The default of a missing or malformed weight. -/
def weightDefault : Nat := 10000

/-- A weight from the consensus table: `table name` is the value when the consensus lists one. -/
def tableWeight (table : String → Option Nat) (name : Option String) : Nat :=
  match name with
  | none => 0
  | some n => (table n).getD weightDefault

/-- A relay's weighted bandwidth for a position, with weight scale `S`, under a weight
valuation `wt` (`tableWeight table` for the consensus table). -/
def weighted (wt : Option String → Nat) (S bw : Nat) (pos : Position) (cls : FlagClass)
    (dir : Bool) : ℚ :=
  (bw : ℚ) * wt (weightName pos cls) / S *
    (if dir then (wt (some (dirWeightName cls)) : ℚ) / S else 1)

/-- The probability of drawing relay `i` when relay `j` weighs `w j`. -/
def drawProbability {n : Nat} (w : Fin n → ℚ) (i : Fin n) : ℚ :=
  w i / ∑ j, w j

/-- Scaling every weight by one positive factor changes no draw probability. -/
theorem drawProbability_smul {n : Nat} (w : Fin n → ℚ) (c : ℚ) (hc : c ≠ 0) (i : Fin n) :
    drawProbability (fun j => c * w j) i = drawProbability w i := by
  unfold drawProbability
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Shifting products of bandwidths summing below `2^a` and weights below `2^b` right by
`a + b - 64` keeps their sum below `2^64`. -/
theorem shift_keeps_total {n : Nat} (bw k : Fin n → Nat) (a b : Nat)
    (hbw : ∑ i, bw i < 2 ^ a) (hk : ∀ i, k i < 2 ^ b) :
    ∑ i, bw i * k i / 2 ^ (a + b - 64) < 2 ^ 64 := by
  have hle : ∑ i, bw i * k i / 2 ^ (a + b - 64) ≤ (∑ i, bw i * k i) / 2 ^ (a + b - 64) := by
    rw [Nat.le_div_iff_mul_le (by positivity), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
  have hprod : ∑ i, bw i * k i ≤ (∑ i, bw i) * (2 ^ b - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := hk i; omega)
  have hpb : 0 < 2 ^ b := by positivity
  have htot : ∑ i, bw i * k i < 2 ^ (a + b) := by
    rcases Nat.eq_zero_or_pos (∑ i, bw i) with h0 | hpos
    · rw [h0, Nat.zero_mul] at hprod; have : 0 < 2 ^ (a + b) := by positivity
      omega
    · calc ∑ i, bw i * k i ≤ (∑ i, bw i) * (2 ^ b - 1) := hprod
        _ < 2 ^ a * 2 ^ b := by
          have : (∑ i, bw i) * (2 ^ b - 1) < (∑ i, bw i) * 2 ^ b :=
            Nat.mul_lt_mul_of_pos_left (by omega) hpos
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hbw.le)
        _ = 2 ^ (a + b) := by rw [Nat.pow_add]
  refine lt_of_le_of_lt hle ?_
  rcases Nat.lt_or_ge (a + b) 64 with hab | hab
  · have : a + b - 64 = 0 := by omega
    rw [this, Nat.pow_zero, Nat.div_one]
    exact lt_of_lt_of_le htot (Nat.pow_le_pow_right (by norm_num) hab.le)
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    have : 64 + (a + b - 64) = a + b := by omega
    rw [this]; exact htot

end AnonRpcTor.Spec
