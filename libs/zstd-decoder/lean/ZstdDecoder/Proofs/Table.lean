/-
What RFC 8878 section 4.1.1's spread does to a table, proved on the specification in `Spec.Fse`:
from 2^4 cells up the walk is a cycle through every cell, so it visits each cell below `high`
once, and when the counts fill the table each symbol takes as many cells as its count.
-/
module
public import Aeneas
public import ZstdDecoder.Spec.Fse
@[expose] public section

namespace zstd_decoder.spec

/-- From 2^4 cells up the walk's step is odd. -/
theorem step_odd (log : Nat) (h : 4 ≤ log) : fseStep (2 ^ log) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, log = m + 4 := ⟨log - 4, by omega⟩
  have : 2 ^ (m + 4) = 16 * 2 ^ m := by rw [Nat.pow_add]; omega
  simp only [fseStep, this]
  omega

/-- The walk stays inside the table. -/
theorem place_lt (size k : Nat) (h : 0 < size) : fsePlace size k < size := Nat.mod_lt _ h

/-- The walk stands on a different cell at each of its first 2^log steps: an odd step is a unit
modulo a power of two. -/
theorem place_inj (log : Nat) (h : 4 ≤ log) (a b : Nat) (ha : a < 2 ^ log) (hb : b < 2 ^ log)
    (e : fsePlace (2 ^ log) a = fsePlace (2 ^ log) b) : a = b := by
  have hc : Nat.Coprime (fseStep (2 ^ log)) (2 ^ log) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (step_odd log h)
  have hm : a ≡ b [MOD 2 ^ log] := Nat.ModEq.cancel_right_of_coprime (by
    rw [Nat.gcd_comm]; exact hc) e
  exact Nat.ModEq.eq_of_lt_of_lt hm ha hb

/-- The walk stands on every cell in its first 2^log steps. -/
theorem place_surj (log : Nat) (h : 4 ≤ log) (i : Nat) (hi : i < 2 ^ log) :
    ∃ k < 2 ^ log, fsePlace (2 ^ log) k = i := by
  have hpos : 0 < 2 ^ log := Nat.two_pow_pos log
  let g : Fin (2 ^ log) → Fin (2 ^ log) := fun k => ⟨fsePlace (2 ^ log) k, place_lt _ _ hpos⟩
  have hg : Function.Injective g := fun a b e => Fin.ext
      (place_inj log h a b a.2 b.2 (congrArg Fin.val e))
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hg) ⟨i, hi⟩
  exact ⟨k, k.2, congrArg Fin.val hk⟩

/-- How many of the walk's first `K` cells lie below `high`. -/
def below (size high K : Nat) : Nat := ((List.range K).filter fun k =>
    fsePlace size k < high).length

/-- One more step adds 1 to `below` when it lands below `high`. -/
theorem below_succ (size high K : Nat) :
    below size high (K + 1) = below size high K + if fsePlace size K < high then 1 else 0 := by
  simp only [below, List.range_succ, List.filter_append, List.length_append]
  split <;> simp [*]

/-- At most `K` of `K` steps land below `high`. -/
theorem below_le (size high K : Nat) : below size high K ≤ K := by
  simp only [below]
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- `visits` as the cells of the steps that land below `high`. -/
theorem visits_eq (size high : Nat) : visits size high =
    ((List.range size).filter fun k => fsePlace size k < high).map (fsePlace size) := by
  simp only [visits, List.filter_map]
  rfl

/-- A step that lands below `high` stands on the `visits` cell its count of such steps names. -/
theorem visits_getElem (size high K : Nat) (hK : K < size) (hp : fsePlace size K < high) :
    ∃ h, (visits size high)[below size high K]'h = fsePlace size K := by
  have hr : List.range size = List.range K ++ K :: (List.range (size - K - 1)).map (K + 1 + ·) := by
    conv_lhs => rw [show size = (K + 1) + (size - K - 1) by omega, List.range_add, List.range_succ]
    simp
  have hb : below size high K = ((List.range K).filter fun k => fsePlace size k < high).length :=
      rfl
  rw [visits_eq]
  simp only [hr, List.filter_append, List.filter_cons, hp, decide_true, ite_true, List.map_append,
    List.map_cons]
  refine ⟨by simp [hb], ?_⟩
  rw [List.getElem_append_right (by simp [hb])]
  simp [hb]

/-- The walk visits no cell twice. -/
theorem visits_nodup (log : Nat) (h : 4 ≤ log) (high : Nat) : (visits (2 ^ log) high).Nodup := by
  rw [visits_eq]
  apply List.Nodup.map_on
  · intro a ha b hb e
    simp only [List.mem_filter, List.mem_range] at ha hb
    exact place_inj log h a b ha.1 hb.1 e
  · exact List.Nodup.filter _ List.nodup_range

/-- The walk visits every cell below `high`. -/
theorem mem_visits (log : Nat) (h : 4 ≤ log) (high i : Nat) (hh : high ≤ 2 ^ log) :
    i ∈ visits (2 ^ log) high ↔ i < high := by
  simp only [visits, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨-, hi⟩; exact hi
  · intro hi
    obtain ⟨k, hk, e⟩ := place_surj log h i (by omega)
    exact ⟨⟨k, hk, e⟩, hi⟩

/-- The walk visits `high` cells below `high`. -/
theorem visits_length (log : Nat) (h : 4 ≤ log) (high : Nat) (hh : high ≤ 2 ^ log) :
    (visits (2 ^ log) high).length = high := by
  have := List.toFinset_card_of_nodup (visits_nodup log h high)
  rw [← this]
  have : (visits (2 ^ log) high).toFinset = Finset.range high := by
    ext i; simp [mem_visits log h high i hh]
  rw [this, Finset.card_range]

/-- A whole cycle of the walk lands below `high` exactly `high` times. -/
theorem below_size (log : Nat) (h : 4 ≤ log) (high : Nat) (hh : high ≤ 2 ^ log) :
    below (2 ^ log) high (2 ^ log) = high := by
  have : below (2 ^ log) high (2 ^ log) = (visits (2 ^ log) high).length := by
    rw [visits_eq, List.length_map]; rfl
  rw [this, visits_length log h high hh]

/-- Past the end of the counts a symbol's count is 0. -/
theorem getD_out (counts : List Int) (s : Nat) (hs : counts.length ≤ s) : counts.getD s 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hs]

/-- How often `s` occurs in `n` copies of `t`. -/
theorem count_rep (n s t : Nat) : (List.replicate n t).count s = if t = s then n else 0 := by
  rw [List.count_replicate]; simp [beq_iff_eq]

/-- `spreadOrder` holds each symbol as often as its count, none for a count of -1. -/
theorem count_order (counts : List Int) (s : Nat) :
    (spreadOrder counts).count s = (counts.getD s 0).toNat := by
  simp only [spreadOrder, List.count_flatMap]
  by_cases hs : s < counts.length
  · rw [List.sum_map_eq_nsmul_single s]
    · simp [hs]
    · intro t ht _; rw [Function.comp_apply, count_rep, ite_eq_right ht]
  · rw [getD_out counts s (by omega)]
    simp only [Int.toNat_zero]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have : t ≠ s := by omega
    rw [Function.comp_apply, count_rep, ite_eq_right this]

/-- `lows` holds each symbol with a count of -1 once. -/
theorem count_lows (counts : List Int) (s : Nat) :
    (lows counts).count s = if counts.getD s 0 = -1 then 1 else 0 := by
  simp only [lows]
  by_cases hc : counts.getD s 0 = -1
  · have hs : s < counts.length := by
      by_contra h; rw [getD_out _ _ (by omega)] at hc; omega
    rw [List.count_filter (by simpa using hc), List.count_range, ite_eq_left hs, ite_eq_left hc]
  · rw [ite_eq_right hc]
    apply List.count_eq_zero_of_not_mem
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, not_and]
    intro _ h; exact hc h

/-- Reading a list at each of its indices gives the list back. -/
theorem map_getD_range (l : List Nat) : (List.range l.length).map (l.getD · 0) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Each cell below `high` has its own place in `visits`. -/
theorem idxOf_perm (log : Nat) (h : 4 ≤ log) (high : Nat) (hh : high ≤ 2 ^ log) :
    ((List.range high).map (visits (2 ^ log) high).idxOf).Perm (List.range high) := by
  have hlen := visits_length log h high hh
  have hnd := visits_nodup log h high
  have hmem : ∀ i, i < high → i ∈ visits (2 ^ log) high := fun i hi =>
      (mem_visits log h high i hh).mpr hi
  rw [List.perm_ext_iff_of_nodup]
  · intro j
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hmem i hi)) hlen
    · intro hj
      refine ⟨(visits (2 ^ log) high)[j]'(by omega), ?_, hnd.idxOf_getElem _ _⟩
      have := List.getElem_mem (l := visits (2 ^ log) high) (n := j) (by omega)
      exact (mem_visits log h high _ hh).mp this
  · apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb e
    simp only [List.mem_range] at ha hb
    have ha' := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem a ha))
    have hb' := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem b hb))
    rw [← ha', ← hb']
    simp only [e]
  · exact List.nodup_range

/-- The table has 2^log cells. -/
theorem table_length (log : Nat)
    (counts : List Int) : (spreadTable log counts).length = 2 ^ log := by
  simp [spreadTable]

/-- Section 4.1.1: when the counts fill the table, each symbol takes as many cells as its count, and
a symbol with a count of -1 one cell. -/
theorem table_count (log : Nat) (h : 4 ≤ log) (counts : List Int) (hf : Fills log counts)
    (s : Nat) :
    (spreadTable log counts).count s = weight counts s := by
  simp only [Fills] at hf
  generalize hL : (lows counts).length = L at hf
  have hhigh : (spreadOrder counts).length = 2 ^ log - L := by omega
  have hsplit : List.range (2 ^ log) = List.range (2 ^ log - L) ++ (List.range L).map
      (2 ^ log - L + ·) := by
    conv_lhs => rw [show 2 ^ log = (2 ^ log - L) + L by omega]
    rw [List.range_add]
  have hA : (List.range (2 ^ log - L)).map (fun i => if i < 2 ^ log - L then
      (spreadOrder counts).getD ((visits (2 ^ log) (2 ^ log - L)).idxOf i) 0
      else (lows counts).getD (2 ^ log - 1 - i) 0) =
      ((List.range (2 ^ log - L)).map (visits (2 ^ log) (2 ^ log - L)).idxOf).map
          ((spreadOrder counts).getD · 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [hi]
  have hB : ((List.range L).map (2 ^ log - L + ·)).map (fun i => if i < 2 ^ log - L then
      (spreadOrder counts).getD ((visits (2 ^ log) (2 ^ log - L)).idxOf i) 0
      else (lows counts).getD (2 ^ log - 1 - i) 0) = (lows counts).reverse := by
    apply List.ext_getElem (by simp [hL])
    intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    rw [ite_eq_right (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, hL]
    congr 1; omega
  have hperm := (idxOf_perm log h (2 ^ log - L) (by omega)).map ((spreadOrder counts).getD · 0)
  rw [← hhigh, map_getD_range, hhigh] at hperm
  simp only [spreadTable, hL]
  rw [hsplit, List.map_append, hA, hB, List.count_append, hperm.count_eq, List.count_reverse,
    count_order, count_lows, weight]
  split
  · rename_i hc; rw [hc]; rfl
  · simp

/-- The symbol of each cell, as `spreadTable` defines it. -/
theorem table_getElem (log : Nat) (counts : List Int) (i : Nat) (hi : i < 2 ^ log) :
    (spreadTable log counts)[i]'(by simp [table_length]; exact hi) =
      if i < 2 ^ log - (lows counts).length then
        (spreadOrder counts).getD ((visits (2 ^ log) (2 ^ log - (lows counts).length)).idxOf i) 0
      else (lows counts).getD (2 ^ log - 1 - i) 0 := by
  simp [spreadTable]

/-- The walk's `k`-th cell below `high` holds the `k`-th symbol of `spreadOrder`. -/
theorem table_visit (log : Nat) (h : 4 ≤ log) (counts : List Int)
    (hh : (lows counts).length ≤ 2 ^ log)
    (k : Nat) (hk : k < 2 ^ log - (lows counts).length) :
    ∃ hv : k < (visits (2 ^ log) (2 ^ log - (lows counts).length)).length,
      (spreadTable log counts)[(visits (2 ^ log) (2 ^ log - (lows counts).length))[k]]? =
        some ((spreadOrder counts).getD k 0) := by
  have hlen := visits_length log h (2 ^ log - (lows counts).length) (by omega)
  refine ⟨by omega, ?_⟩
  have hmem := List.getElem_mem (l := visits (2 ^ log) (2 ^ log - (lows counts).length)) (n := k)
      (by omega)
  have hlt := (mem_visits log h _ _ (by omega)).mp hmem
  rw [List.getElem?_eq_getElem (by rw [table_length]; omega), table_getElem log counts _ (by omega),
    ite_eq_left hlt, (visits_nodup log h _).idxOf_getElem]

/-- The cells from `high` up hold the symbols with a count of -1, the first at the top. -/
theorem table_low (log : Nat) (counts : List Int) (i : Nat)
    (h1 : 2 ^ log - (lows counts).length ≤ i) (h2 : i < 2 ^ log) :
    (spreadTable log counts)[i]? = some ((lows counts).getD (2 ^ log - 1 - i) 0) := by
  rw [List.getElem?_eq_getElem (by rw [table_length]; omega), table_getElem log counts _ h2,
    ite_eq_right (by omega)]

end zstd_decoder.spec
