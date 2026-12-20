/-
The weighted draw behind path-spec "Weighting node selection" (`path-selection-constraints.md`):
each relay is chosen with probability proportional to its weight. For weights `w` with total `T`
and `r` drawn uniformly below `T`, relay `i` is the first whose prefix sum `P (i + 1)` exceeds
`r` (`draw`). `draw_iff` characterizes it as the `i` with `P i ≤ r < P (i + 1)`, and
`draw_count` shows exactly `w i` of the `T` values of `r` give `i`, so `i` is drawn with
probability `w i / T`.

A Fenwick tree `t` over `w` holds, at index `p + 2^k` with `p` a multiple of `2^(k+1)`, the sum
of `w` over `[p, p + 2^k)` (`FenwickInv`). Every index `i ≥ 1` is `p + 2^k` for exactly one such
pair, `k` being the number of trailing zeros of `i`, so this is the usual invariant "`t i` sums
`w` over `(i - lowbit i, i]`" in one-based terms. `query_eq_prefix`: the tree's prefix query,
which adds `t i`, `t (i - lowbit i)` and so on down to zero, equals the plain prefix sum.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log

namespace AnonRpcTor.Spec

/-- The sum of the first `k` weights. -/
def prefixSum (w : List Nat) (k : Nat) : Nat := (w.take k).sum

/-- The relay a draw of `r` picks: the first whose prefix sum exceeds `r`. -/
def draw (w : List Nat) (r : Nat) : Option Nat :=
  (List.range w.length).find? (fun i => decide (r < prefixSum w (i + 1)))

/-- The Fenwick invariant: the entry at `p + 2^k`, with `2^(k+1)` dividing `p`, sums the
weights in `[p, p + 2^k)`. -/
def FenwickInv (t w : List Nat) : Prop :=
  t.length = w.length + 1 ∧
    ∀ k p, p % 2 ^ (k + 1) = 0 → p + 2 ^ k ≤ w.length →
      t.getD (p + 2 ^ k) 0 + prefixSum w p = prefixSum w (p + 2 ^ k)

/-- The lowest set bit of a positive number. -/
noncomputable def lowbit (i : Nat) : Nat := 2 ^ multiplicity 2 i

/-- The tree's prefix query: `t i + t (i - lowbit i) + ...` down to zero. -/
noncomputable def query (t : List Nat) (i : Nat) : Nat :=
  if i = 0 then 0 else t.getD i 0 + query t (i - lowbit i)
termination_by i
decreasing_by
  have : 0 < lowbit i := by unfold lowbit; positivity
  omega

theorem prefixSum_succ (w : List Nat) (k : Nat) (h : k < w.length) :
    prefixSum w (k + 1) = prefixSum w k + w.getD k 0 := by
  unfold prefixSum
  rw [List.take_add_one, List.sum_append]
  simp [List.getElem?_eq_getElem h]

theorem prefixSum_mono (w : List Nat) {a b : Nat} (h : a ≤ b) : prefixSum w a ≤ prefixSum w b := by
  unfold prefixSum
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.take_append_drop a (w.take (a + c)), List.sum_append, List.take_take,
    Nat.min_eq_left (by omega)]
  omega

theorem prefixSum_length (w : List Nat) {k : Nat} (h : w.length ≤ k) :
    prefixSum w k = w.sum := by
  unfold prefixSum; rw [List.take_of_length_le h]

theorem find?_range_eq_some (p : Nat → Bool) (n i : Nat) :
    (List.range n).find? p = some i ↔ i < n ∧ p i = true ∧ ∀ j < i, p j = false := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.find?_append, List.find?_singleton]
    cases hf : (List.range n).find? p with
    | some k =>
      have hk := (ih k).mp hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega, hk.2.1, hk.2.2⟩
      · rintro ⟨_, hpi, hj⟩
        rcases Nat.lt_trichotomy k i with h | h | h
        · have := hj k h; rw [hk.2.1] at this; contradiction
        · exact h
        · have := hk.2.2 i h; rw [hpi] at this; contradiction
    | none =>
      simp only [Option.none_or]
      have hnone : ∀ j < n, p j = false := by
        intro j hj
        cases hp : p j
        · rfl
        · have : ((List.range n).find? p).isSome := by
            rw [List.find?_isSome]; exact ⟨j, List.mem_range.mpr hj, hp⟩
          rw [hf] at this; contradiction
      split
      · rename_i hpn
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega, hpn, hnone⟩
        · rintro ⟨hi, hpi, hj⟩
          rcases Nat.lt_or_ge i n with h | h
          · rw [hnone i h] at hpi; contradiction
          · omega
      · rename_i hpn
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hi, hpi, _⟩
        rcases Nat.lt_or_ge i n with h | h
        · rw [hnone i h] at hpi; contradiction
        · have : i = n := by omega
          subst this; exact hpn hpi

/-- A draw picks `i` exactly when `P i ≤ r < P (i + 1)`. -/
theorem draw_iff (w : List Nat) (r i : Nat) :
    draw w r = some i ↔ i < w.length ∧ prefixSum w i ≤ r ∧ r < prefixSum w (i + 1) := by
  unfold draw
  rw [find?_range_eq_some]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨hi, hr, hj⟩
    refine ⟨hi, ?_, hr⟩
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [prefixSum]
    · have := hj (i - 1) (by omega)
      rwa [Nat.sub_add_cancel hpos] at this
  · rintro ⟨hi, hle, hr⟩
    exact ⟨hi, hr, fun j hj => le_trans (prefixSum_mono w (by omega)) hle⟩

/-- Exactly `w i` of the draws below the total pick `i`: `i` is drawn with probability
`w i / T` for `r` uniform below the total `T`. -/
theorem draw_count (w : List Nat) (i : Nat) (hi : i < w.length) :
    ((Finset.range w.sum).filter (fun r => draw w r = some i)).card = w.getD i 0 := by
  have hset : (Finset.range w.sum).filter (fun r => draw w r = some i) =
      Finset.Ico (prefixSum w i) (prefixSum w (i + 1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, draw_iff]
    have htop : prefixSum w (i + 1) ≤ w.sum := by
      rw [← prefixSum_length w (le_refl _)]; exact prefixSum_mono w (by omega)
    constructor
    · rintro ⟨_, _, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, hi, h1, h2⟩
  rw [hset, Nat.card_Ico, prefixSum_succ w i hi]
  omega

/-- `lowbit i` divides `i`, and `i - lowbit i` is a multiple of `2 * lowbit i`. -/
theorem lowbit_split (i : Nat) (hi : 0 < i) :
    lowbit i ≤ i ∧ (i - lowbit i) % 2 ^ (multiplicity 2 i + 1) = 0 := by
  unfold lowbit
  set v := multiplicity 2 i
  have hd : 2 ^ v ∣ i := pow_multiplicity_dvd 2 i
  have hnd : ¬ 2 ^ (v + 1) ∣ i := pow_succ_multiplicity_not_dvd (hp := Nat.fact_prime_two) hi.ne'
  obtain ⟨m, hm⟩ := hd
  have hmodd : m % 2 = 1 := by
    by_contra h
    apply hnd
    have : 2 ∣ m := by omega
    obtain ⟨c, rfl⟩ := this
    exact ⟨c, by rw [hm, Nat.pow_succ]; ring⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨by rw [hm]; exact Nat.le_mul_of_pos_right _ hm1, ?_⟩
  rw [hm, show 2 ^ v * m - 2 ^ v = 2 ^ v * (m - 1) by rw [Nat.mul_sub, Nat.mul_one]]
  apply Nat.mod_eq_zero_of_dvd
  obtain ⟨c, hc⟩ : 2 ∣ m - 1 := by omega
  exact ⟨c, by rw [hc, Nat.pow_succ]; ring⟩

/-- The tree's prefix query equals the plain prefix sum. -/
theorem query_eq_prefix (t w : List Nat) (h : FenwickInv t w) (i : Nat) (hi : i ≤ w.length) :
    query t i = prefixSum w i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    unfold query
    split
    · subst_vars; simp [prefixSum]
    · rename_i h0
      have hpos : 0 < i := Nat.pos_of_ne_zero h0
      obtain ⟨hle, hmod⟩ := lowbit_split i hpos
      have hlb : 0 < lowbit i := by unfold lowbit; positivity
      have hrec := ih (i - lowbit i) (by omega) (by omega)
      have hv : lowbit i = 2 ^ multiplicity 2 i := rfl
      have hblock := h.2 (multiplicity 2 i) (i - lowbit i) hmod (by rw [← hv]; omega)
      rw [← hv, Nat.sub_add_cancel hle] at hblock
      rw [hrec]; exact hblock

end AnonRpcTor.Spec
