/-
`lay_out` (src/lib.rs), the first half of the FSE table build, proved on the extracted code: for
every input within `spread`'s assertions it returns without a panic, records each count's
magnitude in `next`, puts the symbols with a count of -1 in the cells from `high` up, the first in
the top cell, lays the other symbols out in `order` in symbol order, each as often as its count,
and refuses with `COUNTS` exactly when those cells and runs do not add up to the table size.
-/
module
public import ZstdDecoder.Proofs.Basic
public import ZstdDecoder.Proofs.Table
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- The symbols the decoder gives a single high cell: those with a negative count. -/
def negs (counts : List Int) : List Nat := (List.range counts.length).filter fun s =>
    counts.getD s 0 < 0

/-- A prefix keeps the counts before its end. -/
theorem getD_take (l : List Int) (a s : Nat) (h : s < a) : (l.take a).getD s 0 = l.getD s 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- One more count appends its run to the order. -/
theorem order_take_succ (l : List Int) (a : Nat) (ha : a < l.length) :
    spreadOrder (l.take (a + 1)) = spreadOrder (l.take a) ++ List.replicate (l[a]).toNat a := by
  simp only [spreadOrder, List.length_take, Nat.min_eq_left (by omega : a + 1 ≤ l.length),
    Nat.min_eq_left (by omega : a ≤ l.length), List.range_succ, List.flatMap_append]
  congr 1
  · apply List.flatMap_congr
    intro s hs
    simp only [List.mem_range] at hs
    rw [getD_take _ _ _ (by omega), getD_take _ _ _ hs]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_eq_getElem ha]

/-- One more count appends its symbol to the negative ones when it is negative. -/
theorem negs_take_succ (l : List Int) (a : Nat) (ha : a < l.length) :
    negs (l.take (a + 1)) = negs (l.take a) ++ if l[a] < 0 then [a] else [] := by
  simp only [negs, List.length_take, Nat.min_eq_left (by omega : a + 1 ≤ l.length),
    Nat.min_eq_left (by omega : a ≤ l.length), List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro s hs
    simp only [List.mem_range] at hs
    rw [getD_take _ _ _ (by omega), getD_take _ _ _ hs]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_eq_getElem ha,
      List.filter_cons]

/-- With every count at least -1, the negative counts are the -1 ones. -/
theorem negs_eq_lows (l : List Int) (h : ∀ c ∈ l, -1 ≤ c) : negs l = lows l := by
  simp only [negs, lows]
  apply List.filter_congr
  intro s hs
  simp only [List.mem_range] at hs
  have := h (l.getD s 0) (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs])
  simp only [decide_eq_decide]
  omega

/-- The counts as integers. -/
abbrev ints (counts : Slice Std.I16) : List Int := counts.val.map (·.val)

/-- What `lay_out`'s loop has done after the first `a` counts. -/
def LayInv {T : Type} {SLOTS : Std.Usize} (size : Nat) (f : Std.U8 → T) (counts : List Int)
    (symbols0 : List T) (next0 : List Std.U16) (a : Nat) (symbols : Std.Array T SLOTS)
    (next : Slice Std.U16) (order : Std.Array Std.U8 520#usize) (high total : Std.Usize) : Prop :=
  let ng := (negs (counts.take a)).length
  next.val.length = next0.length ∧
  (∀ s < a, (next.val.getD s 0#u16).val = (counts.getD s 0).natAbs) ∧
  (∀ s, a ≤ s → next.val[s]? = next0[s]?) ∧
  ((ng ≤ size ∧ high.val + ng = size) ∨ (size < ng ∧ high.val + ng = Usize.size + size)) ∧
  total.val = (spreadOrder (counts.take a)).length ∧ total.val ≤ a * 32768 ∧
  (ng ≤ size → ∀ i < SLOTS.val, (size - ng ≤ i ∧ i < size →
      ∃ b : Std.U8, symbols.val[i]? = some (f b) ∧ b.val = (negs (counts.take a)).getD
          (size - 1 - i) 0) ∧
    (¬ (size - ng ≤ i ∧ i < size) → symbols.val[i]? = symbols0[i]?)) ∧
  (total.val ≤ SLOTS.val → ∀ i < total.val,
    (order.val[i]?).map (·.val) = (spreadOrder (counts.take a))[i]?)

/-- The enumerated iterator over a slice gives the next index and item while any are left. -/
theorem enum_next_some {I : Type} (counts : Slice I) (it : core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.Iter I)) (a : Nat) (hs : it.iter.slice = counts) (hi : it.iter.i = a)
    (hc : it.count.val = a) (ha : a < counts.val.length) :
    ∃ it', core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter I) it = ok (some (it.count, counts.val[a]),
          it') ∧
      it'.iter.slice = counts ∧ it'.iter.i = a + 1 ∧ it'.count.val = a + 1 := by
  obtain ⟨⟨sl, i⟩, c⟩ := it
  simp only at hs hi hc
  subst hs hi
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp only [core.slice.iter.IteratorSliceIter.next]
  rw [dite_eq_left (by simpa [Slice.length] using ha)]
  simp only [bind_ok]
  have : c.val + 1 ≤ Usize.max := by have := sl.property; scalar_tac
  obtain ⟨c', hc', hv⟩ : ∃ c', c + 1#usize = ok c' ∧ c'.val = c.val + 1 := by
    have h := UScalar.add_spec (x := c) (y := 1#usize) (by scalar_tac)
    obtain ⟨c', he, hv⟩ := ok_of_spec h
    exact ⟨c', he, by simpa using hv⟩
  rw [hc']
  simp only [bind_ok]
  refine ⟨_, rfl, rfl, rfl, by simp [hv, hc]⟩

/-- The enumerated iterator over a slice gives nothing at the end. -/
theorem enum_next_none {I : Type} (counts : Slice I) (it : core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.Iter I)) (hs : it.iter.slice = counts) (hi : it.iter.i = counts.val.length) :
    ∃ it', core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter I) it = ok (none, it') := by
  obtain ⟨⟨sl, i⟩, c⟩ := it
  simp only at hs hi
  subst hs hi
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp only [core.slice.iter.IteratorSliceIter.next]
  rw [dite_eq_right (by simp)]
  simp

/-- What the chunk writes leave in `order`, when they stay inside the slots. -/
def Written (SLOTS total count done : Nat) (symbol : Std.U8) (o o' : List Std.U8) : Prop :=
  total + count ≤ SLOTS →
    (∀ i < total + done, o'[i]? = o[i]?) ∧
    (∀ i, total + done ≤ i → i < total + count → o'[i]? = some symbol)

/-- The chunk loop writes `symbol` from `total + done` to `total + count` and keeps the cells
before. -/
theorem write_spec (SLOTS : Std.Usize) (order : Std.Array Std.U8 520#usize) (total : Std.Usize)
    (symbol : Std.U8) (count done : Std.Usize) (hS : 0 < SLOTS.val) (hS' : SLOTS.val ≤ 512)
    (hc : count.val < 2 ^ 15) (ht : total.val ≤ 2 ^ 24) (hdc : done.val ≤ count.val + 7) :
    lay_out_loop0_loop0 SLOTS order total symbol count done ⦃ order' =>
      Written SLOTS total count done symbol order.val order'.val ⦄ := by
  unfold lay_out_loop0_loop0
  refine loop_run _ (fun x : Std.Array Std.U8 520#usize × Std.Usize => count.val + 8 - x.2.val)
    (fun x => x.2.val ≤ count.val + 7)
    (fun x (o' : Std.Array Std.U8 520#usize) =>
        Written SLOTS total count x.2 symbol x.1.val o'.val) ?_
    (order, done) hdc
  rintro ⟨o, d⟩ hd
  dsimp only at hd ⊢
  unfold lay_out_loop0_loop0.body
  split
  · rename_i hlt
    have hat : (total.val + d.val) % SLOTS.val < SLOTS.val := Nat.mod_lt _ hS
    step*
    simp only [Steps]
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    intro y hy hfit
    have hno : (total.val + d.val) % SLOTS.val = total.val + d.val := Nat.mod_eq_of_lt
        (by scalar_tac)
    have hval : (index_mut_back s2).val = o.val.setSlice! (total.val + d.val)
        (List.replicate 8 symbol) := by
      rw [s_post2, s2_post, s1_post]; simp [Array.repeat_val, at_post, i_post, hno]
    obtain ⟨h1, h2⟩ := hy hfit
    simp only [hval, done2_post] at h1 h2
    have hlen : o.val.length = 520 := by simp
    constructor
    · intro j hj
      rw [h1 j (by omega), List.setSlice!_getElem?_prefix _ _ _ _ hj]
    · intro j hj1 hj2
      by_cases hj : j < total.val + d.val + 8
      · rw [h1 j (by omega), List.setSlice!_getElem?_middle _ _ _ _ ⟨hj1, by simp; omega, by omega⟩]
        rw [List.getElem?_replicate, ite_eq_left (by omega)]
      · exact h2 j (by omega) hj2
  · simp only [Steps, WP.spec_ok, Written]
    intro _
    exact ⟨fun _ _ => trivial, fun i h1 h2 => by scalar_tac⟩


/-- An index below 256 fits a `u8`. -/
theorem try_from_small (x : Std.Usize) (h : x.val < 256) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Ok (UScalar.cast .U8 x)) := by
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  rw [ite_eq_left (by scalar_tac)]

/-- An index below 256 keeps its value as a `u8`. -/
theorem cast_small (x : Std.Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)]

/-- `i16::unsigned_abs` is the absolute value. -/
@[step] theorem unsigned_abs_spec (x : Std.I16) :
    core.num.I16.unsigned_abs x ⦃ y => y.val = x.val.natAbs ⦄ := by
  simp only [core.num.I16.unsigned_abs, WP.spec_ok]
  have h1 := x.hmin
  have h2 := x.hmax
  simp only [UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : (2 : Nat) ^ UScalarTy.U16.numBits = 65536 := rfl
  rw [this]
  simp at h1 h2
  omega

/-- The state of `lay_out`'s loop. -/
abbrev LayState (T : Type) (SLOTS : Std.Usize) := core.iter.adapters.enumerate.Enumerate
  (core.slice.iter.Iter Std.I16) × Std.Array T SLOTS × Slice Std.U16 × Std.Array Std.U8 520#usize ×
  Std.Usize × Std.Usize

/-- The result of `lay_out`'s loop. -/
abbrev LayResult (T : Type) (SLOTS : Std.Usize) := Std.Array T SLOTS × Slice Std.U16 ×
  Std.Array Std.U8 520#usize × Std.Usize × Std.Usize

/-- `lay_out`'s loop keeps `LayInv` to the end of the counts. -/
theorem lay_loop_spec {T : Type} {SLOTS : Std.Usize} (inst : core.convert.From T Std.U8)
    (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b)) (counts : Slice Std.I16)
    (hc : counts.val.length ≤ 256) (size : Nat) (hsize : size ≤ SLOTS.val) (hS : SLOTS.val ≤ 512)
    (hS0 : 0 < SLOTS.val) (symbols0 : Std.Array T SLOTS) (next0 : Slice Std.U16)
        (hn : counts.val.length ≤ next0.val.length)
    (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.I16) × Std.Array T SLOTS ×
      Slice Std.U16 × Std.Array Std.U8 520#usize × Std.Usize × Std.Usize)
    (hx : ∃ a,
        x.1.iter.slice = counts ∧ x.1.iter.i = a ∧ x.1.count.val = a ∧ a ≤ counts.val.length ∧
      LayInv size f
          (ints counts) symbols0.val next0.val a x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :
    lay_out_loop0 inst x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 ⦃ r =>
      LayInv size f
          (ints counts) symbols0.val next0.val counts.val.length r.1 r.2.1 r.2.2.1 r.2.2.2.1
        r.2.2.2.2 ⦄ := by
  unfold lay_out_loop0
  refine loop_run _ (fun x : LayState T SLOTS => counts.val.length - x.1.iter.i)
    (fun x : LayState T SLOTS => ∃ a,
        x.1.iter.slice = counts ∧ x.1.iter.i = a ∧ x.1.count.val = a ∧ a ≤ counts.val.length ∧
      LayInv size f
          (ints counts) symbols0.val next0.val a x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (fun (_ : LayState T SLOTS) (r : LayResult T SLOTS) =>
        LayInv size f (ints counts) symbols0.val next0.val counts.val.length r.1 r.2.1 r.2.2.1
      r.2.2.2.1 r.2.2.2.2) ?_ x hx
  clear hx x
  rintro ⟨it, symbols, next, order, high, total⟩ ⟨n, hs, hi, hcount, ha, hinv⟩
  dsimp only at hs hi hcount hinv ⊢
  unfold lay_out_loop0.body
  rcases Nat.lt_or_ge n counts.val.length with hlt | hge
  · obtain ⟨it', he, hs', hi', hc'⟩ := enum_next_some counts it n hs hi hcount hlt
    have hnx : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.I16) it ⦃ p =>
          p = (some (it.count, counts.val[n]), it') ⦄ := by rw [he]; simp
    have hf' : ∀ b, inst.from b ⦃ t => t = f b ⦄ := fun b => by rw [hf]; simp
    obtain ⟨hnl, hn1, hn2, hhigh, htot, htb, hsym, hord⟩ := hinv
    have hlen : n < (ints counts).length := by simp; omega
    have hcnt : (ints counts)[n] = counts.val[n].val := by simp
    have hU : 2 ^ 32 ≤ Usize.size := by
      simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have hgetD : ∀ s < n + 1, ((ints counts).take (n + 1)).getD s 0 = (ints counts).getD s 0 :=
      fun s hs => getD_take _ _ _ hs
    have htf : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from it.count ⦃ r =>
        r = .Ok (UScalar.cast .U8 it.count) ⦄ := by rw [try_from_small _ (by omega)]; simp
    have hb : (UScalar.cast .U8 it.count).val = n := by rw [cast_small _ (by omega), hcount]
    generalize UScalar.cast .U8 it.count = b at hb htf
    have hng_le : (negs ((ints counts).take n)).length ≤ n := by
      simp only [negs]; refine le_trans (List.length_filter_le _ _) (by simp)
    step*
    rename_i hp
    rw [o_post, Option.some.injEq] at hp
    subst hp iter1_post
    step*
    all_goals clear hnx htf hf'
    · -- a negative count: one cell at the top
      rename_i hneg0
      have hneg : (ints counts)[n] < 0 := by rw [hcnt]; scalar_tac
      have hsymb : symbol = b := by rw [symbol_post, r_post]; rfl
      have hng : negs ((ints counts).take (n + 1)) = negs ((ints counts).take n) ++ [n] := by
        rw [negs_take_succ _ _ hlen, ite_eq_left hneg]
      have hordn : spreadOrder ((ints counts).take (n + 1)) = spreadOrder
          ((ints counts).take n) := by
        rw [order_take_succ _ _ hlen, Int.toNat_of_nonpos (by omega)]; simp
      have hnext : (index_mut_back i).val = next.val.set n i := by
        rw [index_mut_back_post, Slice.set_val_eq, hcount]
      simp only [Steps]
      refine ⟨⟨n + 1, hs', hi', hc', by omega, ?_⟩, by rw [hi, hi']; omega, fun _ h => h⟩
      simp only [LayInv, hng, hordn, List.length_append, List.length_singleton]
      refine ⟨by rw [hnext, List.length_set]; exact hnl, ?_, ?_, ?_, htot,
        le_trans htb (Nat.mul_le_mul_right _ (Nat.le_succ n)), ?_, hord⟩
      · intro s hs
        rw [hnext]
        rcases Nat.lt_or_ge s n with hsn | hsn
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hn1 s hsn
        · have : s = n := by omega
          subst this
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
          simp [i_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      · intro s hs
        rw [hnext, List.getElem?_set_ne (by omega)]
        exact hn2 s (by omega)
      · have hw : high1.val = (high.val + (Usize.size - 1)) % Usize.size := by
          rw [high1_post, core.num.Usize.wrapping_sub_val_eq]; simp
        have hhb : high.val < Usize.size := by scalar_tac
        generalize Usize.size = U at hw hhb hU hhigh ⊢
        rcases hhigh with ⟨hle, heq⟩ | ⟨hgt, heq⟩
        · rcases Nat.lt_or_ge (negs ((ints counts).take n)).length size with hl | hl
          · left
            have : high1.val = high.val - 1 := by
              rw [hw, show high.val + (U - 1) = (high.val - 1) + U by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · right
            have : high1.val = U - 1 := by
              rw [hw, show high.val = 0 by omega, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        · right
          have : high1.val = high.val - 1 := by
            rw [hw, show high.val + (U - 1) = (high.val - 1) + U by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      · intro hle i' hi'
        have hle0 : (negs ((ints counts).take n)).length < size := by omega
        have hhigh' : high.val + (negs ((ints counts).take n)).length = size := by omega
        have hw : high1.val = high.val - 1 := by
          rw [high1_post, core.num.Usize.wrapping_sub_val_eq]
          simp only [UScalar.size_UScalarTyUsize]
          have hhb : high.val < Usize.size := by scalar_tac
          have h1v : (1#usize).val = 1 := by simp
          rw [h1v]
          generalize Usize.size = U at hhb hU ⊢
          rw [show high.val + (U - 1) = (high.val - 1) + U by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hi1 : i1.val = high.val - 1 := by rw [i1_post, hw, Nat.mod_eq_of_lt (by omega)]
        have hav : a.val = symbols.val.set (high.val - 1) (f b) := by
          rw [a_post, Array.set_val_eq, hi1, t_post, hsymb]
        have hng' : (negs ((ints counts).take n)).length ≤ size := Nat.le_of_lt hle0
        have hsl : symbols.val.length = SLOTS.val := by simp
        have hhs : high.val - 1 < symbols.val.length := by rw [hsl]; omega
        obtain ⟨hs1, hs2⟩ := hsym hng' i' hi'
        clear hsym
        rw [hav]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hc : i' = high.val - 1
          · subst hc
            refine ⟨b, List.getElem?_set_self hhs, ?_⟩
            rw [hb, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by clear hs1 hs2; omega)]
            rw [show size - 1 - (high.val - 1) - (negs ((ints counts).take n)).length = 0 by
              clear hs1 hs2; omega]
            rfl
          · rw [List.getElem?_set_ne (by clear hs1 hs2; omega)]
            obtain ⟨b', hb1, hb2⟩ := hs1 ⟨by clear hs1 hs2; omega, h2⟩
            refine ⟨b', hb1, ?_⟩
            rw [hb2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by clear hs1 hs2; omega)]
        · intro hn
          rw [List.getElem?_set_ne (by clear hs1 hs2; omega)]
          exact hs2 (by clear hs1 hs2; omega)
    · -- a count of zero or more: a run in the order
      rename_i hnn0
      have hnn : 0 ≤ (ints counts)[n] := by rw [hcnt]; scalar_tac
      have hsymb : symbol = b := by rw [symbol_post, r_post]; rfl
      have hiv : (i.val : Int) = (ints counts)[n] := by rw [i_post, hcnt]; scalar_tac
      have hi15 : i.val < 2 ^ 15 := by rw [i_post]; scalar_tac
      have hng : negs ((ints counts).take (n + 1)) = negs ((ints counts).take n) := by
        rw [negs_take_succ _ _ hlen, ite_eq_right (by omega)]; simp
      have hordn := order_take_succ _ _ hlen
      have hnext : (index_mut_back i).val = next.val.set n i := by
        rw [index_mut_back_post, Slice.set_val_eq, hcount]
      have hc1 : (core.convert.num.FromUsizeU16.from i).val = i.val :=
          core.convert.num.FromUsizeU16.from_val_eq i
      generalize core.convert.num.FromUsizeU16.from i = count1 at hc1
      have hw := write_spec SLOTS order total symbol count1 0#usize hS0 hS (by omega) (by omega)
        (by simp)
      simp only [lift, bind_ok]
      step*
      simp only [Steps]
      refine ⟨⟨n + 1, hs', hi', hc', by omega, ?_⟩, by rw [hi, hi']; omega, fun _ h => h⟩
      simp only [LayInv, hng, hordn, List.length_append, List.length_replicate]
      refine ⟨by rw [hnext, List.length_set]; exact hnl, ?_, ?_, hhigh,
        by rw [total1_post, htot, hc1]; omega, by rw [total1_post, hc1]; omega, hsym, ?_⟩
      · intro s hs
        rw [hnext]
        rcases Nat.lt_or_ge s n with hsn | hsn
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hn1 s hsn
        · have : s = n := by omega
          subst this
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
          simp [i_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      · intro s hs
        rw [hnext, List.getElem?_set_ne (by omega)]
        exact hn2 s (by omega)
      · intro hle j hj
        rw [total1_post] at hle hj
        obtain ⟨hw1, hw2⟩ := order1_post (by omega)
        rcases Nat.lt_or_ge j total.val with hj1 | hj1
        · rw [hw1 j (by omega), hord (by omega) j hj1, List.getElem?_append_left (by omega)]
        · rw [hw2 j (by omega) (by omega), List.getElem?_append_right (by omega),
            List.getElem?_replicate, ite_eq_left (by omega)]
          simp [hsymb, hb]
  · obtain ⟨it', he⟩ := enum_next_none counts it hs (by omega)
    have hnx : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.I16) it ⦃ o it'' =>
          o = none ∧ it'' = it' ⦄ := by rw [he]; simp
    step*
    simp only [Steps]
    have : n = counts.val.length := by omega
    subst this
    exact hinv


/-- What `lay_out` leaves: each count's magnitude in `next`, and either `Ok high`, with the
low-probability symbols in the cells from `high` up to `size` and the other symbols' order in
`order`, or `COUNTS` when the counts do not add up to `size`. -/
def LayOut {T : Type} {SLOTS : Std.Usize} (size : Nat) (f : Std.U8 → T) (counts : List Int)
    (symbols0 : List T) (next0 : List Std.U16) (r : core.result.Result Std.Usize Error)
    (symbols : Std.Array T SLOTS) (next : Slice Std.U16) (order : Std.Array Std.U8 520#usize) :
    Prop :=
  next.val.length = next0.length ∧
  (∀ s < counts.length, (next.val.getD s 0#u16).val = (counts.getD s 0).natAbs) ∧
  (∀ s, counts.length ≤ s → next.val[s]? = next0[s]?) ∧
  match r with
  | .Ok high => high.val = (spreadOrder counts).length ∧ high.val + (negs counts).length = size ∧
    (∀ i < SLOTS.val, (high.val ≤ i ∧ i < size →
        ∃ b : Std.U8, symbols.val[i]? = some (f b) ∧ b.val = (negs counts).getD (size - 1 - i) 0) ∧
      (¬ (high.val ≤ i ∧ i < size) → symbols.val[i]? = symbols0[i]?)) ∧
    ∀ i < high.val, (order.val[i]?).map (·.val) = (spreadOrder counts)[i]?
  | .Err e => e = COUNTS ∧ (spreadOrder counts).length + (negs counts).length ≠ size

/-- `lay_out` returns for every input within `spread`'s assertions, with what `LayOut` says. -/
theorem lay_out_spec {T : Type} {SLOTS : Std.Usize} (copy : core.marker.Copy T)
    (inst : core.convert.From T Std.U8) (f : Std.U8 → T) (hf : ∀ b, inst.from b = ok (f b))
    (size : Std.Usize) (counts : Slice Std.I16) (symbols : Std.Array T SLOTS)
    (next : Slice Std.U16) (order : Std.Array Std.U8 520#usize) (hc : counts.val.length ≤ 256)
    (hsize : size.val ≤ SLOTS.val) (hS : SLOTS.val ≤ 512) (hS0 : 0 < SLOTS.val)
    (hn : counts.val.length ≤ next.val.length) :
    lay_out copy inst size counts symbols next order ⦃ r =>
      LayOut size.val f (ints counts) symbols.val next.val r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  unfold lay_out
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have h0 : LayInv size.val f (ints counts) symbols.val next.val 0 symbols next order size
      0#usize := by
    refine ⟨rfl, fun s hs => absurd hs (by omega), fun s _ => rfl, Or.inl ⟨by simp [negs], by
      simp [negs]⟩, by simp [spreadOrder], by simp, fun _ i _ => ⟨fun h => ?_, fun _ => rfl⟩,
      fun _ i hi => by simp at hi⟩
    simp [negs] at h
    omega
  have hl := lay_loop_spec inst f hf counts hc size.val hsize hS hS0 symbols next hn
    (⟨⟨counts, 0⟩, 0#usize⟩, symbols, next, order, size, 0#usize) ⟨0, rfl, rfl, rfl, by omega, h0⟩
  simp only at hl
  step*
  all_goals
    rename_i hne
    have htake : (ints counts).take counts.val.length = ints counts :=
      List.take_of_length_le (by simp)
    simp only [LayInv, htake] at symbols1_post
    obtain ⟨hnl, hn1, hn2, hhigh, htot, htb, hsym, hord⟩ := symbols1_post
    have hlen : (ints counts).length = counts.val.length := by simp
    have hU : 2 ^ 32 ≤ Usize.size := by
      simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have hng : (negs (ints counts)).length ≤ counts.val.length := by
      simp only [negs]; refine le_trans (List.length_filter_le _ _) (by simp)
    have hhb : high.val < Usize.size := by scalar_tac
  · refine ⟨hnl, fun s hs => hn1 s (by omega), fun s hs => hn2 s (by omega), rfl, ?_⟩
    have : total.val ≠ high.val := fun h => by simp [UScalar.eq_of_val_eq h] at hne
    rcases hhigh with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · have he : total = high := UScalar.eq_of_val_eq (by simpa using hne)
    subst he
    have hle : (negs (ints counts)).length ≤ size.val := by
      rcases hhigh with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · omega
    have hh : total.val + (negs (ints counts)).length = size.val := by omega
    refine ⟨hnl, fun s hs => hn1 s (by omega), fun s hs => hn2 s (by omega), htot, hh, ?_, ?_⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := hsym hle i hi
      refine ⟨fun h => h1 ⟨by omega, h.2⟩, fun h => h2 (fun h' => h ⟨by omega, h'.2⟩)⟩
    · intro i hi
      exact hord (by omega) i hi

end zstd_decoder
