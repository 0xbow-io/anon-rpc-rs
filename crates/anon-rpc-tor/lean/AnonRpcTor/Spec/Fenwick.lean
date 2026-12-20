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

Removing a relay from the draw lowers its weight (`lowered`). The entries to lower are those whose
block holds it (`Covers`): starting from its one-based index and adding the lowest set bit each
time visits exactly them (`block_next`, `block_gap`), and lowering them keeps the invariant
(`fenwickInv_lowered`).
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

/-- Index `j` of a Fenwick tree holds a block that contains weight `p`: `j = q + 2^k` with
`2^(k+1)` dividing `q` and `q ≤ p < j`. -/
def Covers (p j : Nat) : Prop := ∃ k q, q % 2 ^ (k + 1) = 0 ∧ j = q + 2 ^ k ∧ q ≤ p ∧ p < j

/-- A multiple of `2^b` is a multiple of `2^a` for `a ≤ b`. -/
theorem mod_pow_of_le {q a b : Nat} (hab : a ≤ b) (h : q % 2 ^ b = 0) : q % 2 ^ a = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hab) (Nat.dvd_of_mod_eq_zero h))

/-- The index of a block over `[q, q + 2^k)` leaves `2^k` modulo `2^(k+1)`. -/
theorem block_mod {q k : Nat} (hq : q % 2 ^ (k + 1) = 0) : (q + 2 ^ k) % 2 ^ (k + 1) = 2 ^ k := by
  rw [Nat.add_mod, hq, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right
    (by norm_num) (Nat.lt_succ_self k))]

/-- A multiple of `2^b` is no block index of a level below `b`. -/
theorem block_mod_low {j a b : Nat} (hab : a + 1 ≤ b) (h : j % 2 ^ b = 0) :
    j % 2 ^ (a + 1) ≠ 2 ^ a := by
  rw [mod_pow_of_le hab h]; positivity

/-- An index names one block: its level and its start are unique. -/
theorem block_unique {q k q' k' : Nat} (hq : q % 2 ^ (k + 1) = 0) (hq' : q' % 2 ^ (k' + 1) = 0)
    (he : q + 2 ^ k = q' + 2 ^ k') : k = k' ∧ q = q' := by
  have h1 := block_mod hq
  have h2 := block_mod hq'
  rw [he] at h1
  have hk : k = k' := by
    rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
    · exfalso
      have : (q' + 2 ^ k') % 2 ^ (k + 1) = 0 := by
        rw [Nat.add_mod, mod_pow_of_le (by omega) hq',
          Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ k')), Nat.add_zero,
          Nat.zero_mod]
      rw [this] at h1; exact absurd h1.symm (by positivity)
    · exact heq
    · exfalso
      have : (q' + 2 ^ k') % 2 ^ (k' + 1) = 0 := by
        rw [← he, Nat.add_mod, mod_pow_of_le (by omega) hq,
          Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : k' + 1 ≤ k)), Nat.add_zero,
          Nat.zero_mod]
      rw [this] at h2; exact absurd h2.symm (by positivity)
  subst hk
  exact ⟨rfl, by omega⟩

/-- The block at `q + 2^k` holds weight `p` exactly when `p` lies in `[q, q + 2^k)`. -/
theorem covers_block {p q k : Nat} (hq : q % 2 ^ (k + 1) = 0) :
    Covers p (q + 2 ^ k) ↔ q ≤ p ∧ p < q + 2 ^ k := by
  constructor
  · rintro ⟨k', q', hq', he, hle, hlt⟩
    obtain ⟨rfl, rfl⟩ := block_unique hq hq' he
    exact ⟨hle, hlt⟩
  · rintro ⟨hle, hlt⟩
    exact ⟨k, q, hq, rfl, hle, hlt⟩

/-- Every positive index names a block. -/
theorem block_decompose (j : Nat) (hj : 0 < j) : ∃ k q, q % 2 ^ (k + 1) = 0 ∧ j = q + 2 ^ k := by
  obtain ⟨hle, hmod⟩ := lowbit_split j hj
  exact ⟨multiplicity 2 j, j - lowbit j, hmod, by unfold lowbit at hle ⊢; omega⟩

/-- Adding the lowest set bit to the index of a block that holds `p` gives the index of a block
one level up or more that holds `p` too. -/
theorem block_next {p q k : Nat} (hq : q % 2 ^ (k + 1) = 0) (hle : q ≤ p) (hlt : p < q + 2 ^ k) :
    ∃ k' q', q' % 2 ^ (k' + 1) = 0 ∧ q + 2 ^ k + 2 ^ k = q' + 2 ^ k' ∧ k + 1 ≤ k' ∧ q' ≤ p ∧
      p < q' + 2 ^ k' := by
  have hpos : 0 < q + 2 ^ k + 2 ^ k := by positivity
  obtain ⟨k', q', hq', he⟩ := block_decompose _ hpos
  have hz : (q + 2 ^ k + 2 ^ k) % 2 ^ (k + 1) = 0 := by
    rw [Nat.add_assoc, ← Nat.two_mul, ← Nat.pow_succ', Nat.add_mod, hq, Nat.mod_self, Nat.add_zero,
      Nat.zero_mod]
  have hk : k + 1 ≤ k' := by
    by_contra hc
    exact block_mod_low (by omega) hz (he ▸ block_mod hq')
  have hp : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.pow_succ] at hp
  exact ⟨k', q', hq', he, hk, by omega, by omega⟩

/-- No index strictly between a block's index and that index plus its lowest set bit names a
block that holds a weight below the first. -/
theorem block_gap {p q k j : Nat} (hq : q % 2 ^ (k + 1) = 0) (hp : p < q + 2 ^ k)
    (hlo : q + 2 ^ k < j) (hhi : j < q + 2 ^ k + 2 ^ k) : ¬ Covers p j := by
  rintro ⟨kj, qj, hqj, he, hle, _⟩
  set d := j - (q + 2 ^ k) with hd
  have hjk : j % 2 ^ k = d := by
    have hq2 : (q + 2 ^ k) % 2 ^ k = 0 := by
      rw [Nat.add_mod, mod_pow_of_le (by omega) hq, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    rw [show j = (q + 2 ^ k) + d by omega, Nat.add_mod, hq2, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  have hkj : kj + 1 ≤ k := by
    by_contra hc
    have : j % 2 ^ k = 0 := by
      rw [he, Nat.add_mod, mod_pow_of_le (by omega) hqj,
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : k ≤ kj)), Nat.add_zero, Nat.zero_mod]
    omega
  have h1 : j % 2 ^ (kj + 1) = 2 ^ kj := he ▸ block_mod hqj
  have h2 : j % 2 ^ (kj + 1) = d % 2 ^ (kj + 1) := by
    rw [← hjk, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hkj)]
  have hdk : 2 ^ kj ≤ d := by
    have := Nat.mod_le d (2 ^ (kj + 1)); omega
  omega

/-- The weights after `wt` is taken off weight `p`. -/
def lowered (w : List Nat) (p wt : Nat) : List Nat := w.set p (w.getD p 0 - wt)

/-- A prefix that includes weight `p` sums to at least that weight. -/
theorem prefixSum_ge_weight (w : List Nat) {p x : Nat} (hp : p < w.length) (hx : p < x) :
    w.getD p 0 ≤ prefixSum w x := by
  have := prefixSum_succ w p hp
  have := prefixSum_mono w (show p + 1 ≤ x by omega)
  omega

/-- Lowering weight `p` by `wt` lowers every prefix that includes it by `wt`. -/
theorem prefixSum_lowered (w : List Nat) {p wt : Nat} (hp : p < w.length) (hwt : wt ≤ w.getD p 0)
    (x : Nat) : prefixSum (lowered w p wt) x = prefixSum w x - (if p < x then wt else 0) := by
  induction x with
  | zero => simp [prefixSum]
  | succ x ih =>
    have hl : (lowered w p wt).length = w.length := by simp [lowered]
    rcases Nat.lt_or_ge x w.length with hx | hx
    · rw [prefixSum_succ _ x (by omega), prefixSum_succ w x hx, ih]
      have hg : (lowered w p wt).getD x 0 = if p = x then w.getD p 0 - wt else w.getD x 0 := by
        simp only [lowered, List.getD_eq_getElem?_getD, List.getElem?_set]
        split
        · subst_vars; simp [List.getElem?_eq_getElem hp]
        · rfl
      rw [hg]
      have hge := prefixSum_ge_weight w hp (x := x)
      by_cases hpx : p = x
      · subst hpx; simp only [lt_irrefl, ite_false, ite_true, Nat.lt_succ_self]; omega
      · by_cases hlt : p < x
        · have := hge hlt
          simp only [hpx, hlt, ite_false, ite_true, show p < x + 1 by omega]; omega
        · simp only [hpx, hlt, ite_false, show ¬ p < x + 1 by omega]; omega
    · rw [prefixSum_length _ (by omega), prefixSum_length _ (by omega : w.length ≤ x + 1)]
      rw [prefixSum_length _ (by omega)] at ih
      rw [prefixSum_length w (by omega)] at ih
      have : p < x := by omega
      simp only [this, ite_true] at ih
      simp only [show p < x + 1 by omega, ite_true]
      exact ih

open Classical in
/-- Taking `wt` off each entry whose block holds weight `p` keeps the Fenwick invariant over the
lowered weights. -/
theorem fenwickInv_lowered {t t' w : List Nat} {p wt : Nat} (h : FenwickInv t w)
    (hp : p < w.length) (hwt : wt ≤ w.getD p 0) (hlen : t'.length = t.length)
    (ht' : ∀ j, t'.getD j 0 = t.getD j 0 - (if Covers p j then wt else 0)) :
    FenwickInv t' (lowered w p wt) := by
  have hl : (lowered w p wt).length = w.length := by simp [lowered]
  refine ⟨by rw [hlen, hl]; exact h.1, ?_⟩
  intro k q hq hle
  rw [hl] at hle
  have hb := h.2 k q hq hle
  rw [ht', prefixSum_lowered w hp hwt, prefixSum_lowered w hp hwt]
  have hc := covers_block (p := p) hq
  have h1 := prefixSum_succ w p hp
  by_cases hpq : p < q
  · have := prefixSum_mono w (show p + 1 ≤ q by omega)
    have hn : ¬ Covers p (q + 2 ^ k) := fun hcov => by have := hc.mp hcov; omega
    simp only [hn, hpq, ite_false, ite_true, show p < q + 2 ^ k by omega]
    omega
  · by_cases hpj : p < q + 2 ^ k
    · have hy : Covers p (q + 2 ^ k) := hc.mpr ⟨by omega, hpj⟩
      have := prefixSum_mono w (show q ≤ p by omega)
      have := prefixSum_mono w (show p + 1 ≤ q + 2 ^ k by omega)
      simp only [hy, hpq, hpj, ite_false, ite_true]
      omega
    · have hn : ¬ Covers p (q + 2 ^ k) := fun hcov => by have := hc.mp hcov; omega
      simp only [hn, hpq, hpj, ite_false]
      omega

end AnonRpcTor.Spec
