/-
`states` (src/lib.rs) against RFC 8878 section 4.1.1: each cell of the FSE decoding table holds
the symbol the spread puts there, its Number_of_Bits and its Baseline.
-/
module
public import ZstdDecoder.Proofs.FseBits
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- Section 4.1.1: a state's count, shifted up by its Number_of_Bits, lands in the table's second
half, so its Baseline and the values its bits add stay inside the table. -/
theorem state_range (log next : Nat) (h1 : 1 ≤ next) (h2 : next < 2 ^ (log + 1)) :
    Nat.log2 next ≤ log ∧ 2 ^ log ≤ next * 2 ^ (log - Nat.log2 next) ∧
      next * 2 ^ (log - Nat.log2 next) - 2 ^ log + 2 ^ (log - Nat.log2 next) ≤ 2 ^ log := by
  have hk : Nat.log2 next ≤ log := Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr h2)
  have ha := Nat.log2_self_le (show next ≠ 0 by omega)
  have hb := @Nat.lt_log2_self next
  have e1 : 2 ^ log = 2 ^ Nat.log2 next * 2 ^ (log - Nat.log2 next) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (Nat.log2 next + 1) * 2 ^ (log - Nat.log2 next) = 2 * 2 ^ log := by
    rw [← Nat.pow_add, show Nat.log2 next + 1 + (log - Nat.log2 next) = log + 1 by omega, Nat.pow_succ]
    ring
  have m1 : 2 ^ Nat.log2 next * 2 ^ (log - Nat.log2 next) ≤ next * 2 ^ (log - Nat.log2 next) :=
    Nat.mul_le_mul_right _ ha
  have m2 : (next + 1) * 2 ^ (log - Nat.log2 next) ≤ 2 ^ (Nat.log2 next + 1) * 2 ^ (log - Nat.log2 next) :=
    Nat.mul_le_mul_right _ hb
  refine ⟨hk, by omega, ?_⟩
  rw [Nat.add_mul, Nat.one_mul] at m2
  omega

/-- A cell's symbol has been seen fewer times before it than its weight. -/
theorem take_count_lt (T : List Nat) (k : Nat) (hk : k < T.length) :
    (T.take k).count (T.getD k 0) < T.count (T.getD k 0) := by
  have h1 : (T.take (k + 1)).count (T.getD k 0) = (T.take k).count (T.getD k 0) + 1 := by
    rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.count_append,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp
  have h2 := (List.take_sublist (k + 1) T).count_le (T.getD k 0)
  omega

theorem take_count_succ (T : List Nat) (k s : Nat) (hk : k < T.length) :
    (T.take (k + 1)).count s = (T.take k).count s + if T.getD k 0 = s then 1 else 0 := by
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.count_append,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  simp only [List.count_singleton, Option.getD_some, beq_iff_eq]

/-- `next_state` gives a state's Number_of_Bits and Baseline from its count (section 4.1.1). -/
theorem next_state_spec (log : Std.U8) (next : Std.U16) (h1 : 1 ≤ next.val)
    (h2 : next.val < 2 ^ (log.val + 1)) (hl : log.val ≤ 6) :
    next_state log next ⦃ r => r.1.1.val = log.val - Nat.log2 next.val ∧
      r.1.2.val = next.val * 2 ^ (log.val - Nat.log2 next.val) - 2 ^ log.val ∧
      r.2.val = next.val + 1 ⦄ := by
  obtain ⟨hk, hlo, hhi⟩ := state_range log.val next.val h1 h2
  have h128 : (2 : Nat) ^ (log.val + 1) ≤ 128 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (show log.val + 1 ≤ 7 by omega)) (by norm_num)
  unfold next_state
  have hn0 : next.val ≠ 0 := by omega
  simp only [core.num.U16.ilog2, hn0, if_false, bind_ok]
  have hlog : (⟨BitVec.ofNat _ (Nat.log2 next.val)⟩ : Std.U32).val = Nat.log2 next.val := by
    simp only [UScalar.val, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hk (lt_of_le_of_lt hl (by simp [UScalarTy.numBits])))
  rw [u8_try_from_u32, if_pos (by rw [hlog]; omega)]
  simp only [core.result.Result.expect, bind_ok]
  have hc : (UScalar.cast .U8 (⟨BitVec.ofNat _ (Nat.log2 next.val)⟩ : Std.U32)).val = Nat.log2 next.val := by
    rw [UScalar.cast_val_eq, hlog]; simp; omega
  step as ⟨bits, hbits⟩
  rw [hc] at hbits
  have hpw : next.val * 2 ^ bits.val < 2 ^ 16 := by
    rw [hbits]
    have : next.val * 2 ^ (log.val - Nat.log2 next.val) ≤ 2 * 2 ^ log.val := by
      have h := hhi
      generalize next.val * 2 ^ (log.val - Nat.log2 next.val) = P at h ⊢
      generalize 2 ^ log.val = Q at h ⊢
      generalize 2 ^ (log.val - Nat.log2 next.val) = B at h ⊢
      omega
    have : 2 * 2 ^ log.val ≤ 128 := by rw [← Nat.pow_succ']; exact h128
    omega
  step as ⟨i2, hi2, _⟩
  have hi2v : i2.val = next.val * 2 ^ bits.val := by
    rw [hi2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa [U16.size, U16.numBits] using hpw)]
  step as ⟨i3, hi3, _⟩
  have hi3v : i3.val = 2 ^ log.val := by
    rw [hi3, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    simp [U16.size, U16.numBits]; omega
  have hle : i3.val ≤ i2.val := by rw [hi3v, hi2v, hbits]; exact hlo
  step as ⟨after, hafter⟩
  have hnm : next.val + 1 ≤ U16.max := by simp [U16.max, U16.numBits]; omega
  step as ⟨n1, hn1⟩
  exact ⟨hbits, by rw [hafter, hi2v, hi3v, hbits], hn1⟩

theorem getElem!_set_eq_at {α : Type _} [Inhabited α] (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  rw [getElem!_pos (l.set i x) i (by simpa using h)]; simp

theorem getElem!_set_ne_at {α : Type _} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos (l.set i x) j (by simpa using hj), getElem!_pos l j hj, List.getElem_set_ne h]
  · rw [getElem!_neg (l.set i x) j (by simpa using hj), getElem!_neg l j hj]

/-- Section 4.1.1: a decoding table cell packs its Number_of_Bits in the low byte, its symbol in
the next and its Baseline in the high half. -/
def stateEntry (log : Nat) (counts : List Int) (i : Nat) : Nat :=
  stateBits log counts i + 256 * stateSym log counts i + 65536 * stateBase log counts i

/-- What a table that fills 2^log cells gives each cell `k`: a symbol below the counts' length,
seen before `k` fewer times than its weight. -/
theorem cell_facts (log : Nat) (h4 : 4 ≤ log) (counts : List Int) (hf : Fills log counts)
    (hv : ∀ c ∈ counts, -1 ≤ c) (k : Nat) (hk : k < 2 ^ log) :
    stateSym log counts k < counts.length ∧ 1 ≤ weight counts (stateSym log counts k) ∧
      ((counts.getD (stateSym log counts k) 0).natAbs = weight counts (stateSym log counts k)) ∧
      ((spreadTable log counts).take k).count (stateSym log counts k) <
        weight counts (stateSym log counts k) ∧
      weight counts (stateSym log counts k) ≤ 2 ^ log := by
  have hT := table_length log counts
  have hc := table_count log h4 counts hf (stateSym log counts k)
  have hlt := take_count_lt (spreadTable log counts) k (by omega)
  have hle := List.count_le_length (a := stateSym log counts k) (l := spreadTable log counts)
  unfold stateSym at *
  rw [hc] at hlt hle
  rw [hT] at hle
  have hw1 : 1 ≤ weight counts ((spreadTable log counts).getD k 0) := by omega
  have hlen : (spreadTable log counts).getD k 0 < counts.length := by
    by_contra hge
    have : counts.getD ((spreadTable log counts).getD k 0) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    unfold weight at hw1; rw [this] at hw1; simp at hw1
  refine ⟨hlen, hw1, ?_, hlt, hle⟩
  have hmem : counts.getD ((spreadTable log counts).getD k 0) 0 ∈ counts := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; simp
  have := hv _ hmem
  unfold weight
  split
  · rename_i h; rw [h]; rfl
  · omega

theorem states_loop_spec (log : Std.U8) (counts : Slice Std.I16) (h4 : 4 ≤ log.val) (h6 : log.val ≤ 6)
    (hf : Fills log.val (ints counts)) (hv : ∀ c ∈ ints counts, -1 ≤ c)
    (symbols : Std.Array Std.U8 64#usize)
    (hsym : ∀ i < 2 ^ log.val, (symbols.val[i]!).val = stateSym log.val (ints counts) i)
    (size : Std.Usize) (hsize : size.val = 2 ^ log.val)
    (next : Std.Array Std.U16 256#usize) (st : Std.Array Std.U32 64#usize) (k : Std.Usize)
    (hk : k.val ≤ size.val)
    (hnext : ∀ s < counts.length, (next.val[s]!).val =
      ((ints counts).getD s 0).natAbs + ((spreadTable log.val (ints counts)).take k.val).count s)
    (hst : ∀ i < k.val, (st.val[i]!).val = stateEntry log.val (ints counts) i) :
    states_loop log next symbols st size k ⦃ r =>
      ∀ i < 2 ^ log.val, (r.val[i]!).val = stateEntry log.val (ints counts) i ⦄ := by
  have h64 : 2 ^ log.val ≤ 64 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) h6) (by norm_num)
  have hcl : counts.length = (ints counts).length := by simp [ints, Slice.length]
  unfold states_loop
  refine loop_run _ (fun x : Std.Array Std.U16 256#usize × Std.Array Std.U32 64#usize × Std.Usize =>
      size.val - x.2.2.val)
    (fun x => x.2.2.val ≤ size.val ∧
      (∀ s < counts.length, (x.1.val[s]!).val =
        ((ints counts).getD s 0).natAbs + ((spreadTable log.val (ints counts)).take x.2.2.val).count s) ∧
      ∀ i < x.2.2.val, (x.2.1.val[i]!).val = stateEntry log.val (ints counts) i)
    (fun _ (r : Std.Array Std.U32 64#usize) => ∀ i < 2 ^ log.val, (r.val[i]!).val = stateEntry log.val (ints counts) i)
    ?_ (next, st, k) ⟨hk, hnext, hst⟩
  rintro ⟨nx, sa, j⟩ ⟨hj, hnx, hsa⟩
  dsimp only at hj hnx hsa ⊢
  unfold states_loop.body
  split
  · rename_i hjs
    have hjl : j.val < 2 ^ log.val := by scalar_tac
    obtain ⟨c1, c2, c3, c4, c5⟩ := cell_facts log.val h4 (ints counts) hf hv j.val hjl
    rw [← hcl] at c1
    step as ⟨sym, hsymv⟩
    have hsv : sym.val = stateSym log.val (ints counts) j.val := by
      rw [hsymv, ← hsym j.val hjl, getElem!_pos symbols.val j.val (by simp; omega)]
    simp only [lift, bind_ok]
    have hiv : (core.convert.num.FromUsizeU8.from sym).val = sym.val := by
      simp [core.convert.num.FromUsizeU8.from_val_eq]
    step as ⟨old, back, hold, hback⟩
    have holdv : old.val = weight (ints counts) (stateSym log.val (ints counts) j.val) +
        ((spreadTable log.val (ints counts)).take j.val).count (stateSym log.val (ints counts) j.val) := by
      have := hnx sym.val (by rw [hsv]; exact c1)
      have hs256 : sym.val < 256 := by scalar_tac
      rw [hold, ← getElem!_pos nx.val _ (by rw [hiv]; simp; omega), hiv, this, hsv, c3]
    have hn1 : 1 ≤ old.val := by omega
    have hn2 : old.val < 2 ^ (log.val + 1) := by rw [holdv, Nat.pow_succ]; omega
    step with next_state_spec log old hn1 hn2 h6 as ⟨bits, after, n2, hbits, hafter, hn2v⟩
    have hnext_eq : old.val = stateNext log.val (ints counts) j.val := by rw [holdv]; rfl
    obtain ⟨-, hlo, hhi⟩ := state_range log.val old.val hn1 hn2
    have hbv : bits.val = stateBits log.val (ints counts) j.val := by
      rw [hbits, hnext_eq]; rfl
    have hav : after.val = stateBase log.val (ints counts) j.val := by
      rw [hafter, hnext_eq]; rfl
    have hb256 : bits.val < 256 := by rw [hbits]; omega
    have ha64 : after.val < 64 := by
      rw [hafter]
      have h := hhi
      have hB : 1 ≤ 2 ^ (log.val - Nat.log2 old.val) := Nat.one_le_two_pow
      generalize old.val * 2 ^ (log.val - Nat.log2 old.val) = P at h ⊢
      generalize 2 ^ (log.val - Nat.log2 old.val) = B at h hB
      omega
    have hs256 : sym.val < 256 := by scalar_tac
    step as ⟨i5, hi5, _⟩
    have hi5v : i5.val = sym.val * 256 := by
      rw [hi5, core.convert.num.FromU32U8.from_val_eq, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
      try norm_num
    step as ⟨i8, hi8, _⟩
    have hi8v : i8.val = after.val * 65536 := by
      rw [hi8, core.convert.num.FromU32U16.from_val_eq, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
      try norm_num
    have hor1 : ((core.convert.num.FromU32U8.from bits) ||| i5).val = bits.val + 256 * sym.val := by
      rw [UScalar.val_or, core.convert.num.FromU32U8.from_val_eq, hi5v, Nat.lor_comm,
        show sym.val * 256 = sym.val <<< 8 by rw [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb256), Nat.shiftLeft_eq]
      simp only [Nat.reducePow]; ring
    have hor2 : (((core.convert.num.FromU32U8.from bits) ||| i5) ||| i8).val =
        bits.val + 256 * sym.val + 65536 * after.val := by
      rw [UScalar.val_or, hor1, hi8v, Nat.lor_comm,
        show after.val * 65536 = after.val <<< 16 by rw [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_add_eq_or_of_lt (by simp; omega), Nat.shiftLeft_eq]
      simp only [Nat.reducePow]; ring
    step as ⟨sa1, hsa1⟩
    step as ⟨j1, hj1⟩
    refine ⟨⟨by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega, fun _ h => h⟩
    · intro s hs
      dsimp only
      rw [hback, Array.set_val_eq, hiv, hj1, take_count_succ _ _ _ (by rw [table_length]; omega)]
      have hT : (spreadTable log.val (ints counts)).getD j.val 0 = sym.val := hsv.symm
      by_cases hss : s = sym.val
      · subst hss
        rw [getElem!_set_eq_at _ _ _ (by simp; omega), hn2v, holdv, if_pos hT, hsv, c3]
        omega
      · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hss), hnx s hs, if_neg (by rw [hT]; exact Ne.symm hss)]
        rfl
    · intro i hi
      dsimp only at hi ⊢
      rw [hsa1, Array.set_val_eq]
      by_cases hij : i = j.val
      · subst hij
        rw [getElem!_set_eq_at _ _ _ (by simp; omega), hor2, hbv, hsv, hav]; rfl
      · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hij)]
        exact hsa i (by rw [hj1] at hi; omega)
  · rename_i hjs
    simp only [Steps, WP.spec_ok]
    intro i hi
    exact hsa i (by scalar_tac)

/-- `states` builds section 4.1.1's decoding table for an Accuracy_Log of 4 to 6: `COUNTS` when
the counts do not fill its 2^log cells, and otherwise cell `i` packs `stateEntry`. -/
theorem states_spec (log : Std.U8) (counts : Slice Std.I16) (h4 : 4 ≤ log.val) (h6 : log.val ≤ 6)
    (hc : counts.length ≤ 256) (hv : ∀ c ∈ ints counts, -1 ≤ c) :
    states log counts ⦃ r => (Fills log.val (ints counts) →
      ∃ t, r = .Ok t ∧ ∀ i < 2 ^ log.val, (t.val[i]!).val = stateEntry log.val (ints counts) i) ∧
      (¬ Fills log.val (ints counts) → r = .Err COUNTS) ⦄ := by
  have h64 : 2 ^ log.val ≤ 64 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) h6) (by norm_num)
  unfold states
  step as ⟨s, back, hs, hback⟩
  have hsl : s.val.length = 256 := by
    rw [hs]; have := (Array.repeat 256#usize 0#u16).property; exact this
  have hf : ∀ b : Std.U8, (core.convert.FromSame Std.U8).from b = ok (id b) := fun _ => rfl
  apply WP.spec_bind (WP.spec_and
    (spread_spec core.marker.CopyU8 (core.convert.FromSame Std.U8) id hf log counts
      (Array.repeat 64#usize 0#u8) s h4 (by decide) (by simpa using h64) hc (by rw [hsl]; exact hc))
    (spread_rfc core.marker.CopyU8 (core.convert.FromSame Std.U8) id hf log counts
      (Array.repeat 64#usize 0#u8) s h4 (by decide) (by simpa using h64) hc (by rw [hsl]; exact hc) hv))
  rintro ⟨r, sy1, s1⟩ ⟨hsp, hok, herr, hcell, hnext⟩
  obtain ⟨hnl, -, -, -⟩ := hsp
  dsimp only at hok herr hcell hnext hnl
  by_cases hF : Fills log.val (ints counts)
  · have hr : r = .Ok () := hok.mpr hF
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> omega
    have hlg : log.val < UScalarTy.Usize.numBits := by simp only [UScalarTy.numBits]; omega
    step as ⟨i, hi, _⟩
    have hiv : i.val = 2 ^ log.val := by
      rw [hi, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      have := usize_ge32; omega
    simp only [WEIGHT_STATES]
    step as ⟨w, hw, _⟩
    have hwv : w.val = 64 := by
      rw [hw, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by have := usize_ge32; simp; omega)]
      try rfl
    simp only [lift, bind_ok]
    have hsize : (core.cmp.impls.OrdUsize.min i w).val = 2 ^ log.val := by
      rw [core.cmp.impls.OrdUsize.min_val, hiv, hwv]; omega
    have hs1 : s1.val.length = 256 := by rw [hnl, hsl]
    have hbs : (back s1).val = s1.val := by
      rw [hback]; exact Array.from_slice_val _ _ hs1
    apply WP.spec_bind (states_loop_spec log counts h4 h6 hF hv sy1 ?_ _ hsize (back s1)
      (Array.repeat 64#usize 0#u32) 0#usize (by simp) ?_ (by simp))
    · intro t ht
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨t, rfl, ht⟩, fun h => absurd hF h⟩
    · intro i hi
      obtain ⟨b, hb1, hb2⟩ := hcell rfl i hi
      rw [getElem!_def, hb1]; exact hb2
    · intro s hs
      have hsl' : s < s1.val.length := by rw [hs1]; omega
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      rw [hbs, getElem!_pos s1.val s hsl', ← List.getD_eq_getElem s1.val 0#u16 hsl', h0,
        List.take_zero, List.count_nil, Nat.add_zero]
      exact hnext s (by simpa [Slice.length] using hs)
  · have hr : r ≠ .Ok () := fun h => hF (hok.mp h)
    have := herr hr
    subst this
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact fun h => absurd h hF

end zstd_decoder
