/-
`scatter` (src/lib.rs), the second half of the FSE table build, proved on the extracted code: for
every table from 2^4 cells up it returns without a panic, its assertions hold, and it writes the
`k`-th symbol of the order to the `k`-th cell below `high` that the walk of RFC 8878 section 4.1.1
stands on, leaving the cells from `high` up as they were. With every cell below `high` it writes
two cells a round; otherwise it skips the cells at or above `high` one at a time, and the count
of skips it keeps never runs out.
-/
module
public import ZstdDecoder.Proofs.Layout
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder.spec

/-- Steps add up modulo the table size. -/
theorem place_add (size K d : Nat) :
    fsePlace size (K + d) = (fsePlace size K + d * fseStep size) % size := by
  simp only [fsePlace, Nat.add_mul, Nat.add_mod, Nat.mod_mod]

/-- After `size` steps the walk is back at cell 0. -/
theorem place_size (size : Nat) : fsePlace size size = 0 := by
  simp [fsePlace]

/-- `below` does not decrease. -/
theorem below_mono (size high K K' : Nat) (h : K ≤ K') : below size high K ≤ below size high K' :=
    by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, below_succ]
    exact le_trans (ih (by omega)) (by omega)

/-- The count of steps landing at or above `high` does not decrease. -/
theorem skips_mono (size high K K' : Nat) (h : K ≤ K') :
    K - below size high K ≤ K' - below size high K' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have := below_le size high (K + d)
    have := below_le size high K
    rw [← Nat.add_assoc, below_succ]
    have := ih (by omega)
    split <;> omega

/-- With `high` the whole table every step lands below it. -/
theorem below_all (size K : Nat) (h : 0 < size) : below size size K = K := by
  simp only [below]
  rw [List.filter_eq_self.mpr (fun k _ => by simp [place_lt size k h])]
  simp

/-- What holds at every step's cell below `high`, indexed by `below`, holds at the cells of
`visits` by position. -/
theorem visits_of_places (log : Nat) (h4 : 4 ≤ log) (high : Nat) (hh : high ≤ 2 ^ log)
    (P : Nat → Nat → Prop)
    (hP : ∀ K < 2 ^ log, fsePlace (2 ^ log) K < high →
      P (fsePlace (2 ^ log) K) (below (2 ^ log) high K)) :
    ∀ j < high, ∃ hj : j < (visits (2 ^ log) high).length, P (visits (2 ^ log) high)[j] j := by
  intro j hj
  have hlen := visits_length log h4 high hh
  refine ⟨by omega, ?_⟩
  have hm : (visits (2 ^ log) high)[j]'(by omega) ∈ visits (2 ^ log) high := List.getElem_mem _
  have hnd := visits_nodup log h4 high
  generalize hvj : (visits (2 ^ log) high)[j]'(by omega) = v at hm ⊢
  simp only [visits, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hm
  obtain ⟨⟨K, hK, hKe⟩, hlt⟩ := hm
  obtain ⟨hb, hv⟩ := visits_getElem (2 ^ log) high K hK (by omega)
  have hj' : below (2 ^ log) high K = j :=
    (List.Nodup.getElem_inj_iff hnd).mp (by rw [hv, hKe, hvj])
  have := hP K hK (by omega)
  rw [hj', hKe] at this
  exact this

end zstd_decoder.spec

namespace zstd_decoder

/-- Masking with 2^log - 1 is the remainder modulo 2^log. -/
theorem and_mask (x mask : Std.Usize) (log : Nat) (hm : mask.val = 2 ^ log - 1) :
    (x &&& mask).val = x.val % 2 ^ log := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-- The `k`-th run of `n` elements of a list. -/
theorem chunksOf_getElem {T : Type _} (n : Std.Usize) (hn : 0 < n.val) (l : List T) (j : Nat)
    (hj : j < (chunksOf n hn l).length) :
    ((chunksOf n hn l)[j]).val = (l.drop (j * n.val)).take n.val := by
  induction j generalizing l with
  | zero =>
    unfold chunksOf at hj ⊢
    split
    · simp [Array.make]
    · rename_i h; simp [h] at hj
  | succ j ih =>
    unfold chunksOf at hj ⊢
    split
    · rename_i h
      simp only [h, _root_.dite_true, List.length_cons] at hj
      simp only [List.getElem_cons_succ]
      rw [ih _ (by omega), List.drop_drop]
      congr 2
      rw [Nat.succ_mul]; omega
    · rename_i h; simp [h] at hj

/-- `checked_sub(1)` of a positive value is that value less 1. -/
theorem checked_sub_one (x : Std.Usize) (h : 1 ≤ x.val) :
    ∃ z, Usize.checked_sub x 1#usize = some z ∧ z.val = x.val - 1 := by
  have := Usize.checked_sub_bv_spec x 1#usize
  split at this
  · rename_i z hz
    exact ⟨z, hz, by simp [this.2.1]⟩
  · simp at this; omega

/-- The walk's next cell, `(at + step) & mask`, is one step on. -/
theorem next_place (log K : Nat) (a step mask : Std.Usize) (hm : mask.val = 2 ^ log - 1)
    (hat : a.val = fsePlace (2 ^ log) K) (hst : step.val = fseStep (2 ^ log)) (i : Std.Usize)
    (hi : i.val = a.val + step.val) : (i &&& mask).val = fsePlace (2 ^ log) (K + 1) := by
  rw [and_mask i mask log hm, hi, hat, hst, place_add, Nat.one_mul]

/-- The inner walk of `scatter` moves on from cells at or above `high` to the next cell below it,
counting each cell it skips off `skips`, which never runs out. -/
theorem skip_spec (log : Nat) (high mask step : Std.Usize) (hh0 : 0 < high.val)
    (hh : high.val ≤ 2 ^ log) (hm : mask.val = 2 ^ log - 1) (hst : step.val = fseStep (2 ^ log))
    (hsz : 2 ^ log ≤ 512) (a0 skips : Std.Usize) (K1 : Nat) (hK1 : K1 ≤ 2 ^ log)
    (hat : a0.val = fsePlace (2 ^ log) K1) (h4 : 4 ≤ log)
    (hsk : skips.val + (K1 - below (2 ^ log) high.val K1) = 2 ^ log - high.val) :
    scatter_loop1_loop0 high mask step a0 skips ⦃ r => ∃ K2, K1 ≤ K2 ∧ K2 ≤ 2 ^ log ∧
      r.1.val = fsePlace (2 ^ log) K2 ∧ fsePlace (2 ^ log) K2 < high.val ∧
      below (2 ^ log) high.val K2 = below (2 ^ log) high.val K1 ∧
      r.2.val + (K2 - below (2 ^ log) high.val K2) = 2 ^ log - high.val ∧
      ∀ K', K1 ≤ K' → K' < K2 → high.val ≤ fsePlace (2 ^ log) K' ⦄ := by
  unfold scatter_loop1_loop0
  refine loop_run _ (fun x : Std.Usize × Std.Usize => x.2.val)
    (fun x : Std.Usize × Std.Usize => ∃ K, K1 ≤ K ∧ K ≤ 2 ^ log ∧ x.1.val = fsePlace (2 ^ log) K ∧
      below (2 ^ log) high.val K = below (2 ^ log) high.val K1 ∧
      x.2.val + (K - below (2 ^ log) high.val K) = 2 ^ log - high.val ∧
      ∀ K', K1 ≤ K' → K' < K → high.val ≤ fsePlace (2 ^ log) K')
    (fun _ (r : Std.Usize × Std.Usize) => ∃ K2, K1 ≤ K2 ∧ K2 ≤ 2 ^ log ∧
      r.1.val = fsePlace (2 ^ log) K2 ∧ fsePlace (2 ^ log) K2 < high.val ∧
      below (2 ^ log) high.val K2 = below (2 ^ log) high.val K1 ∧
      r.2.val + (K2 - below (2 ^ log) high.val K2) = 2 ^ log - high.val ∧
      ∀ K', K1 ≤ K' → K' < K2 → high.val ≤ fsePlace (2 ^ log) K') ?_ (a0, skips)
    ⟨K1, le_refl _, hK1, hat, rfl, hsk, fun K' h1 h2 => absurd h2 (by omega)⟩
  rintro ⟨a, sk⟩ ⟨K, hK1', hK, ha, hb, hs, hskip⟩
  dsimp only at ha hs ⊢
  unfold scatter_loop1_loop0.body
  split
  · rename_i hge
    have hge' : high.val ≤ fsePlace (2 ^ log) K := by rw [← ha]; scalar_tac
    have hKs : K < 2 ^ log := by
      rcases Nat.lt_or_ge K (2 ^ log) with h | h
      · exact h
      · have : K = 2 ^ log := by omega
        rw [this, place_size] at hge'; omega
    have hbs := below_succ (2 ^ log) high.val K
    rw [ite_eq_right (by omega)] at hbs
    have hmono := skips_mono (2 ^ log) high.val (K + 1) (2 ^ log) (by omega)
    rw [below_size log h4 high.val hh] at hmono
    have hb1 := below_le (2 ^ log) high.val (K + 1)
    have hb0 := below_le (2 ^ log) high.val K
    have hsk1 : 1 ≤ sk.val := by omega
    obtain ⟨z, hz, hzv⟩ := checked_sub_one sk hsk1
    simp only [lift, hz, core.option.Option.expect, Result.ofOption, bind_ok]
    have hast : a.val + step.val < Usize.size := by
      have : a.val < 2 ^ log := by rw [ha]; exact place_lt _ _ (Nat.two_pow_pos log)
      have : 16 ≤ 2 ^ log := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h4)
      have : fseStep (2 ^ log) ≤ 2 ^ log := by simp only [fseStep]; omega
      have : (2 : Nat) ^ 32 ≤ Usize.size := by
        simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
        rcases System.Platform.numBits_eq with h | h <;> simp [h]
      omega
    step*
    simp only [Steps]
    refine ⟨⟨K + 1, by omega, by omega, next_place log K a step mask hm ha hst i i_post, by
      rw [hbs, hb, Nat.add_zero], by omega, fun K' h1 h2 => ?_⟩, by omega, fun _ h => h⟩
    rcases Nat.lt_or_ge K' K with h | h
    · exact hskip K' h1 h
    · rw [show K' = K by omega]; exact hge'
  · rename_i hlt
    simp only [Steps, WP.spec_ok]
    have : a.val < high.val := by scalar_tac
    exact ⟨K, hK1', hK, ha, by omega, hb, hs, hskip⟩

/-- The iterator over a slice gives the next item while any are left. -/
theorem iter_next_some {I : Type} (it : core.slice.iter.Iter I) (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (some (it.slice.val[it.i]), ⟨it.slice,
        it.i + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa using h)]
  rfl

/-- The iterator over a slice gives nothing at the end. -/
theorem iter_next_none {I : Type} (it : core.slice.iter.Iter I) (h : it.slice.val.length ≤ it.i) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simp; omega)]

/-- The size of the table bounds the walk's sums: at least 2^4 cells, the step below the size. -/
theorem step_bounds (log : Nat) (h4 : 4 ≤ log) : 16 ≤ 2 ^ log ∧ fseStep (2 ^ log) < 2 ^ log := by
  have : 16 ≤ 2 ^ log := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h4)
  exact ⟨this, by simp only [fseStep]; omega⟩

/-- A machine word holds at least 32 bits. -/
theorem usize_big : (2 : Nat) ^ 32 ≤ Usize.size := by
  simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- What the cells hold after the walk: each step's cell below `high` the order's symbol at that
step's rank among such steps, and the cells from `high` up as before. -/
def Walked {T : Type} {SLOTS : Std.Usize} (size high : Nat) (f : Std.U8 → T) (order : List Std.U8)
    (symbols0 : List T) (K : Nat) (symbols : Std.Array T SLOTS) : Prop :=
  (∀ K' < K, fsePlace size K' < high →
    symbols.val[fsePlace size K']? = (order[below size high K']?).map f) ∧
  ∀ i, high ≤ i → symbols.val[i]? = symbols0[i]?

/-- The walk over `order[..high]` writes the `j`-th symbol to the `j`-th cell below `high` it
stands on, and ends back at cell 0 with no skips left. -/
theorem walk_spec {T : Type} {SLOTS : Std.Usize} (inst : core.convert.From T Std.U8)
    (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b)) (log : Nat) (h4 : 4 ≤ log)
    (high mask step : Std.Usize) (hh0 : 0 < high.val) (hh : high.val ≤ 2 ^ log)
    (hm : mask.val = 2 ^ log - 1) (hst : step.val = fseStep (2 ^ log)) (hsz : 2 ^ log ≤ 512)
    (hS : 2 ^ log ≤ SLOTS.val) (s : Slice Std.U8) (hs : s.val.length = high.val)
    (symbols0 : Std.Array T SLOTS) (skips : Std.Usize) (hsk : skips.val = 2 ^ log - high.val) :
    scatter_loop1 inst ⟨s, 0⟩ high symbols0 mask step 0#usize skips ⦃ r =>
      r.2.1.val = 0 ∧ r.2.2.val = 0 ∧ Walked (2 ^ log) high.val f s.val symbols0.val
          (2 ^ log) r.1 ⦄ := by
  have hb := step_bounds log h4
  have hU := usize_big
  have hf' : ∀ b, inst.from b ⦃ t => t = f b ⦄ := fun b => by rw [hf]; simp
  unfold scatter_loop1
  refine loop_run _
    (fun x : core.slice.iter.Iter Std.U8 × Std.Array T SLOTS × Std.Usize × Std.Usize =>
      high.val - x.1.i)
    (fun x : core.slice.iter.Iter Std.U8 × Std.Array T SLOTS × Std.Usize × Std.Usize =>
      ∃ K, x.1.slice = s ∧ x.1.i ≤ high.val ∧ K ≤ 2 ^ log ∧ x.2.2.1.val = fsePlace (2 ^ log) K ∧
        fsePlace (2 ^ log) K < high.val ∧ below (2 ^ log) high.val K = x.1.i ∧
        x.2.2.2.val + (K - x.1.i) = 2 ^ log - high.val ∧
        Walked (2 ^ log) high.val f s.val symbols0.val K x.2.1)
    (fun _ (r : Std.Array T SLOTS × Std.Usize × Std.Usize) => r.2.1.val = 0 ∧ r.2.2.val = 0 ∧
      Walked (2 ^ log) high.val f s.val symbols0.val (2 ^ log) r.1) ?_ _
    ⟨0, rfl, by simp, by omega, by simp [fsePlace], by simp [fsePlace]; omega, by simp [below],
      by simp [hsk], fun K' h => absurd h (by omega), fun _ _ => rfl⟩
  rintro ⟨it, symbols, pa, sk⟩ ⟨K, hsl, hj, hK, ha, hlt, hbK, hsk', hw1, hw2⟩
  dsimp only at hsl hj ha hsk' hw1 hw2 hbK ⊢
  unfold scatter_loop1.body
  have hpl : ∀ K', fsePlace (2 ^ log) K' < 2 ^ log := fun K' => place_lt _ _ (by omega)
  rcases Nat.lt_or_ge it.i high.val with hi | hi
  · have hKs : K < 2 ^ log := by
      rcases Nat.lt_or_ge K (2 ^ log) with h | h
      · exact h
      · have : K = 2 ^ log := by omega
        subst this; rw [below_size log h4 _ hh] at hbK; omega
    have hnx : core.slice.iter.IteratorSliceIter.next it ⦃ p =>
        p = (some (s.val[it.i]'(by omega)), ⟨s, it.i + 1⟩) ⦄ := by
      rw [iter_next_some it (by rw [hsl]; omega)]; simp [hsl]
    have hbs := below_succ (2 ^ log) high.val K
    rw [ite_eq_left hlt] at hbs
    have hat : pa.val < SLOTS.val := by rw [ha]; exact lt_of_lt_of_le (hpl K) hS
    have hast : pa.val + step.val < Usize.size := by have := hpl K; omega
    step*
    rename_i hp _ _ _
    rw [o_post, Option.some.injEq] at hp
    subst hp iter1_post
    have hat1 : at1.val = fsePlace (2 ^ log) (K + 1) := by
      rw [at1_post]; exact next_place log K pa step mask hm ha hst i i_post
    have hsp := skip_spec log high mask step hh0 hh hm hst hsz at1 sk (K + 1) (by omega)
      hat1 h4 (by omega)
    step*
    simp only [Steps]
    have hbK2 : below (2 ^ log) high.val K2 = it.i + 1 := by rw [at2_post2, hbs, hbK]
    have hav : a.val = symbols.val.set pa.val (f (s.val[it.i]'(by omega))) := by
      rw [a_post, Array.set_val_eq, t_post]
    have hlen : symbols.val.length = SLOTS.val := by simp
    refine ⟨⟨K2, trivial, by omega, K2_post1, at2_post, at2_post1, hbK2, by omega,
      ⟨fun K' hK' hK'l => ?_, fun i' hi' => ?_⟩⟩, by omega, fun _ h => h⟩
    · rw [hav]
      rcases Nat.lt_or_ge K' K with h | h
      · have hne : fsePlace (2 ^ log) K' ≠ pa.val := by
          rw [ha]; intro e; have := place_inj log h4 K' K (by omega) hKs e; omega
        rw [List.getElem?_set_ne (Ne.symm hne)]
        exact hw1 K' h hK'l
      · rcases Nat.lt_or_ge K K' with h' | h'
        · have := at2_post4 K' (by omega) hK'
          omega
        · have hKK : K' = K := by omega
          subst hKK
          rw [← ha, List.getElem?_set_self (by omega), hbK, List.getElem?_eq_getElem (by omega)]
          rfl
    · rw [hav, List.getElem?_set_ne (by omega)]
      exact hw2 i' hi'
  · have hnx : core.slice.iter.IteratorSliceIter.next it ⦃ p => p = (none, it) ⦄ := by
      rw [iter_next_none it (by rw [hsl]; omega)]; simp
    step*
    simp only [Steps]
    have hje : it.i = high.val := by omega
    have hKe : K = 2 ^ log := by
      rcases Nat.lt_or_ge K (2 ^ log) with h | h
      · have hbs := below_succ (2 ^ log) high.val K
        rw [ite_eq_left hlt] at hbs
        have := below_mono (2 ^ log) high.val (K + 1) (2 ^ log) (by omega)
        rw [below_size log h4 _ hh] at this
        omega
      · omega
    subst hKe
    refine ⟨by rw [ha, place_size], by omega, hw1, hw2⟩

/-- With every cell below `high`, the pair loop writes the `k`-th symbol of `order[..size]` to the
cell the walk stands on after `k` steps, two a round, and ends back at cell 0. -/
theorem pairs_spec {T : Type} {SLOTS : Std.Usize} (inst : core.convert.From T Std.U8)
    (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b)) (log : Nat) (h4 : 4 ≤ log)
    (mask step : Std.Usize) (hm : mask.val = 2 ^ log - 1) (hst : step.val = fseStep (2 ^ log))
    (hsz : 2 ^ log ≤ 512) (hS : 2 ^ log ≤ SLOTS.val) (l : List Std.U8) (hl : l.length = 2 ^ log)
    (s1 : Slice (Std.Array Std.U8 2#usize)) (hs1 : s1.val.length = 2 ^ log / 2)
    (hel : ∀ j (hj : j < s1.val.length), (s1.val[j]).val = (l.drop (j * 2)).take 2)
    (symbols0 : Std.Array T SLOTS) :
    scatter_loop0 inst ⟨s1, 0⟩ symbols0 mask step 0#usize ⦃ r =>
      r.2.val = 0 ∧ Walked (2 ^ log) (2 ^ log) f l symbols0.val (2 ^ log) r.1 ⦄ := by
  have hb := step_bounds log h4
  have hU := usize_big
  have hf' : ∀ b, inst.from b ⦃ t => t = f b ⦄ := fun b => by rw [hf]; simp
  have hpl : ∀ K', fsePlace (2 ^ log) K' < 2 ^ log := fun K' => place_lt _ _ (by omega)
  have hall : ∀ K, below (2 ^ log) (2 ^ log) K = K := fun K => below_all _ K (by omega)
  have heven : 2 * (2 ^ log / 2) = 2 ^ log := by
    obtain ⟨m, rfl⟩ : ∃ m, log = m + 1 := ⟨log - 1, by omega⟩
    rw [Nat.pow_succ]; omega
  unfold scatter_loop0
  refine loop_run _
    (fun x : core.slice.iter.Iter (Std.Array Std.U8 2#usize) × Std.Array T SLOTS × Std.Usize =>
      s1.val.length - x.1.i)
    (fun x : core.slice.iter.Iter (Std.Array Std.U8 2#usize) × Std.Array T SLOTS × Std.Usize =>
      x.1.slice = s1 ∧ x.1.i ≤ s1.val.length ∧ x.2.2.val = fsePlace (2 ^ log) (2 * x.1.i) ∧
        Walked (2 ^ log) (2 ^ log) f l symbols0.val (2 * x.1.i) x.2.1)
    (fun _ (r : Std.Array T SLOTS × Std.Usize) => r.2.val = 0 ∧
      Walked (2 ^ log) (2 ^ log) f l symbols0.val (2 ^ log) r.1) ?_ _
    ⟨rfl, by simp, by simp [fsePlace], fun K' h => by simp at h, fun _ _ => rfl⟩
  rintro ⟨it, symbols, pa⟩ ⟨hsl, hj, ha, hw1, hw2⟩
  dsimp only at hsl hj ha hw1 hw2 ⊢
  unfold scatter_loop0.body
  rcases Nat.lt_or_ge it.i s1.val.length with hi | hi
  · have hnx : core.slice.iter.IteratorSliceIter.next it ⦃ p =>
        p = (some (s1.val[it.i]'hi), ⟨s1, it.i + 1⟩) ⦄ := by
      rw [iter_next_some it (by rw [hsl]; exact hi)]; simp [hsl]
    have hel' := hel it.i hi
    have hat : pa.val < SLOTS.val := by rw [ha]; exact lt_of_lt_of_le (hpl _) hS
    have hast : pa.val + step.val < Usize.size := by have := hpl (2 * it.i); omega
    have hmask : ∀ x : Std.Usize, (x &&& mask).val < 2 ^ log := fun x => by
      rw [and_mask _ _ _ hm]; exact Nat.mod_lt _ (by omega)
    step*
    rename_i hp _ _ _ _ _ _ _ _ _ _
    rw [o_post, Option.some.injEq] at hp
    subst hp iter1_post
    have hj2 : 2 * it.i + 1 < 2 ^ log := by omega
    have hfirst : first = l[2 * it.i]'(by omega) := by
      rw [first_post]; simp only [hel', List.getElem_take, List.getElem_drop]; congr 1; omega
    have hsecond : second = l[2 * it.i + 1]'(by omega) := by
      rw [second_post]; simp only [hel', List.getElem_take, List.getElem_drop]; congr 1; omega
    have hi1 : i1.val = fsePlace (2 ^ log) (2 * it.i + 1) := by
      rw [i1_post, and_mask _ _ _ hm, i_post, ha, hst, place_add, Nat.one_mul]
    have hat1 : at1.val = fsePlace (2 ^ log) (2 * (it.i + 1)) := by
      rw [at1_post, and_mask _ _ _ hm, i3_post, i2_post, ha, hst,
          show 2 * (it.i + 1) = 2 * it.i + 2 by
        ring, place_add]
    have hlen : symbols.val.length = SLOTS.val := by simp
    have hav : a1.val = (symbols.val.set pa.val (f first)).set i1.val (f second) := by
      rw [a1_post, Array.set_val_eq, symbols1_post, Array.set_val_eq, t_post, t1_post]
    have hne : i1.val ≠ pa.val := by
      rw [hi1, ha]; intro e; have := place_inj log h4 _ _ hj2 (by omega) e; omega
    have hpa : pa.val < 2 ^ log := by rw [ha]; exact hpl _
    have hi1l : i1.val < 2 ^ log := by rw [hi1]; exact hpl _
    simp only [Steps]
    refine ⟨⟨trivial, by omega, hat1, fun K' hK' _ => ?_, fun i' hi' => ?_⟩, by omega,
      fun _ h => h⟩
    · rw [hav, hall]
      rcases Nat.lt_or_ge K' (2 * it.i) with h | h
      · have h1 : fsePlace (2 ^ log) K' ≠ pa.val := by
          rw [ha]; intro e; have := place_inj log h4 _ _ (by omega) (by omega) e; omega
        have h2 : fsePlace (2 ^ log) K' ≠ i1.val := by
          rw [hi1]; intro e; have := place_inj log h4 _ _ (by omega) hj2 e; omega
        rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
        have := hw1 K' h (hpl _)
        rw [hall] at this
        exact this
      · rcases Nat.lt_or_ge K' (2 * it.i + 1) with h' | h'
        · have hK : K' = 2 * it.i := by omega
          subst hK
          rw [← ha, List.getElem?_set_ne hne, List.getElem?_set_self (by simp; omega),
            List.getElem?_eq_getElem (by omega), hfirst]
          rfl
        · have hK : K' = 2 * it.i + 1 := by omega
          subst hK
          rw [← hi1, List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem (by omega),
            hsecond]
          rfl
    · rw [hav, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hw2 i' hi'
  · have hnx : core.slice.iter.IteratorSliceIter.next it ⦃ p => p = (none, it) ⦄ := by
      rw [iter_next_none it (by rw [hsl]; omega)]; simp
    step*
    simp only [Steps]
    have hje : 2 * it.i = 2 ^ log := by omega
    rw [hje] at ha hw1
    exact ⟨by rw [ha, place_size], hw1, hw2⟩

/-- Every step's cell below `high` ranks below `high` among such steps. -/
theorem below_lt (log : Nat) (h4 : 4 ≤ log) (high : Nat) (hh : high ≤ 2 ^ log) (K : Nat)
    (hK : K < 2 ^ log) (hp : fsePlace (2 ^ log) K < high) : below (2 ^ log) high K < high := by
  have hbs := below_succ (2 ^ log) high K
  rw [ite_eq_left hp] at hbs
  have := below_mono (2 ^ log) high (K + 1) (2 ^ log) (by omega)
  rw [below_size log h4 high hh] at this
  omega

/-- `Walked` reads only the first `high` symbols of the order. -/
theorem walked_prefix {T : Type} {SLOTS : Std.Usize} (log : Nat) (h4 : 4 ≤ log) (high : Nat)
    (hh : high ≤ 2 ^ log) (f : Std.U8 → T) (l l' : List Std.U8) (symbols0 : List T)
    (r : Std.Array T SLOTS) (hpre : ∀ j < high, l[j]? = l'[j]?)
    (hw : Walked (2 ^ log) high f l symbols0 (2 ^ log) r) :
    Walked (2 ^ log) high f l' symbols0 (2 ^ log) r := by
  refine ⟨fun K hK hp => ?_, hw.2⟩
  rw [hw.1 K hK hp, hpre _ (below_lt log h4 high hh K hK hp)]

/-- `scatter` returns without a panic and leaves what `Walked` says, read from `order`. -/
theorem scatter_spec {T : Type} {SLOTS : Std.Usize} (copy : core.marker.Copy T)
    (inst : core.convert.From T Std.U8) (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b))
    (log : Nat) (h4 : 4 ≤ log) (size high : Std.Usize) (hsize : size.val = 2 ^ log)
    (hsz : 2 ^ log ≤ 512) (hS : 2 ^ log ≤ SLOTS.val) (hh : high.val ≤ size.val)
    (order : Std.Array Std.U8 520#usize) (symbols : Std.Array T SLOTS) :
    scatter copy inst size high order symbols ⦃ symbols' =>
      Walked (2 ^ log) high.val f order.val symbols.val (2 ^ log) symbols' ⦄ := by
  have hb := step_bounds log h4
  have hodd := step_odd log h4
  unfold scatter
  step*
  · have hst : step.val = fseStep (2 ^ log) := by
      simp only [step_post, i2_post, i_post, i1_post, hsize, fseStep]
    rw [b_post]; omega
  · have hst : step.val = fseStep (2 ^ log) := by
      simp only [step_post, i2_post, i_post, i1_post, hsize, fseStep]
    have hm : mask.val = 2 ^ log - 1 := by rw [mask_post, hsize]
    rename_i hhs
    have hl : s.val.length = 2 ^ log := by rw [← hsize, ← s_post1]
    have h2 : 0 < (2#usize).val := by simp
    simp only [core.slice.Slice.as_chunks, dite_eq_left h2, bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    have hp := pairs_spec inst f hf log h4 mask step hm hst hsz hS s.val hl
      (Slice.from (chunksOf 2#usize h2 s.val) (by
        rw [chunksOf_length]; have := s.property; exact le_trans (Nat.div_le_self _ _) this))
      (by simp [chunksOf_length, hl])
      (fun j hj => by
        have := chunksOf_getElem 2#usize h2 s.val j (by simpa using hj); simpa using this) symbols
    step*
    rw [hsize]
    refine walked_prefix log h4 (2 ^ log)
        (le_refl _) f s.val order.val symbols.val _ ?_ symbols1_post1
    intro j hj
    rw [s_post, List.slice_zero_j, List.getElem?_take, ite_eq_left (by rw [hsize]; exact hj),
        Array.val_to_slice]
  · have hst : step.val = fseStep (2 ^ log) := by
      simp only [step_post, i2_post, i_post, i1_post, hsize, fseStep]
    have hm : mask.val = 2 ^ log - 1 := by rw [mask_post, hsize]
    rename_i hpos _ _ hsv
    obtain ⟨sl, i0⟩ := iter
    simp only at s_post iter_post
    subst s_post iter_post
    have hw := walk_spec inst f hf log h4 high mask step (by scalar_tac) (by omega) hm hst hsz hS
      sl (by rw [← s_post1]) symbols skips (by rw [skips_post, hsize])
    step*
    refine walked_prefix log h4 high.val
        (by omega) f sl.val order.val symbols.val _ ?_ symbols1_post2
    intro j hj
    rw [hsv, List.slice_zero_j, List.getElem?_take, ite_eq_left hj, Array.val_to_slice]
  · exact ⟨fun K _ hp => by scalar_tac, fun _ _ => rfl⟩

end zstd_decoder
