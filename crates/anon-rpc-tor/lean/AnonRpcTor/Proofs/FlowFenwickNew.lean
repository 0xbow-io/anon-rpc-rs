/-
`Fenwick::new` (`src/path/select.rs`) against the Fenwick invariant of `Spec.Fenwick`.

`new` takes the leaves vector, whose slot 0 is unused and whose slot `p + 1` holds weight `p`. It
sums the leaves into the total (saturating), asserts the total is below `u64::MAX`, then for each
index `i` from 1 adds entry `i` into its parent `i + lowbit i` when the parent is in the tree.

`new_spec`: for leaves `w` (the vector's tail) of at most `RELAYS_MAX` (65536) weights whose sum is
below `u64::MAX`, `new` returns a tree that holds `Spec.FenwickInv` over `w` and a total equal to
the sum: what `find_spec` and `remove_spec` (`Proofs/Fenwick.lean`) take.

The loop invariant counts, for each entry `j`, the weights `p` whose contribution has reached it
(`Reached i p j`): `j`'s block holds `p` and every block holding `p` below `j` has been pushed
already (an index below `i`). Weight `p` starts at index `p + 1` (`reached_one`), each pass moves
the contributions at `i` to `i + lowbit i` (`reached_step`), and once every index below the tree's
length has been pushed, entry `j` holds exactly the weights its block holds (`reached_final`), whose
sum is the block sum (`blockSum_eq`).
-/
import AnonRpcTor.Funs
import AnonRpcTor.Spec.Fenwick
import AnonRpcTor.Proofs.Fenwick
import AnonRpcTor.Proofs.FlowWeighted

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FenwickNew

open AnonRpcTor.Spec
open AnonRpcTor.Proofs.FlowWeighted
open Classical

/-- The contribution of weight `p` has reached entry `j` once indices below `i` are pushed. -/
def Reached (i p j : Nat) : Prop := Covers p j ∧ ∀ j', Covers p j' → j' < j → j' < i

theorem covers_lt {p j : Nat} (h : Covers p j) : p < j := by
  obtain ⟨_, _, _, _, _, h⟩ := h; exact h

/-- The block at `i` is `[i - lowbit i, i)`. -/
theorem lowbit_block (i : Nat) (hi : 0 < i) :
    (i - lowbit i) % 2 ^ (multiplicity 2 i + 1) = 0 ∧ i = (i - lowbit i) + 2 ^ multiplicity 2 i ∧
      lowbit i = 2 ^ multiplicity 2 i := by
  obtain ⟨hle, hmod⟩ := lowbit_split i hi
  exact ⟨hmod, by unfold lowbit at hle ⊢; omega, rfl⟩

theorem covers_succ (p : Nat) : Covers p (p + 1) := by
  obtain ⟨hmod, he, hl⟩ := lowbit_block (p + 1) (by omega)
  have : 0 < lowbit (p + 1) := by rw [hl]; positivity
  exact ⟨_, _, hmod, he, by omega, by omega⟩

theorem reached_one (p j : Nat) : Reached 1 p j ↔ j = p + 1 := by
  constructor
  · rintro ⟨hc, hall⟩
    have hpj := covers_lt hc
    by_contra hne
    have := hall (p + 1) (covers_succ p) (by omega)
    omega
  · rintro rfl
    exact ⟨covers_succ p, fun j' hc hlt => absurd (covers_lt hc) (by omega)⟩

theorem reached_self (i p : Nat) : Reached i p i ↔ Covers p i :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ hlt => hlt⟩⟩

/-- The covering blocks of `p` past a covering index `i` start at `i + lowbit i`. -/
theorem covers_next {p i : Nat} (hi : 0 < i) (hc : Covers p i) :
    Covers p (i + lowbit i) ∧ ∀ j, i < j → j < i + lowbit i → ¬ Covers p j := by
  obtain ⟨hmod, he, hl⟩ := lowbit_block i hi
  obtain ⟨k', q', hq', he', hqp, hpi⟩ := hc
  obtain ⟨rfl, rfl⟩ := block_unique hmod hq' (he.symm.trans he')
  rw [hl]
  refine ⟨?_, fun j h1 h2 => block_gap hmod (by omega) (by omega) (by omega)⟩
  obtain ⟨k'', q'', hq'', he'', _, hq''p, hpi''⟩ := block_next hmod hqp (by omega)
  exact ⟨k'', q'', hq'', by omega, hq''p, by omega⟩

/-- Pushing index `i` moves the contributions at `i` to its parent and nowhere else. -/
theorem reached_step (i p j : Nat) (hi : 0 < i) :
    Reached (i + 1) p j ↔ Reached i p j ∨ (j = i + lowbit i ∧ Covers p i) := by
  constructor
  · rintro ⟨hc, hall⟩
    by_cases h : ∀ j', Covers p j' → j' < j → j' < i
    · exact Or.inl ⟨hc, h⟩
    · right
      push Not at h
      obtain ⟨j', hc', hlt, hge⟩ := h
      have := hall j' hc' hlt
      have hj' : j' = i := by omega
      subst hj'
      obtain ⟨hnext, hgap⟩ := covers_next hi hc'
      refine ⟨?_, hc'⟩
      rcases Nat.lt_trichotomy j (j' + lowbit j') with h1 | h1 | h1
      · exact absurd hc (hgap j hlt h1)
      · exact h1
      · have := hall _ hnext h1
        have : 0 < lowbit j' := by unfold lowbit; positivity
        omega
  · rintro (⟨hc, hall⟩ | ⟨rfl, hc⟩)
    · exact ⟨hc, fun j' h1 h2 => by have := hall j' h1 h2; omega⟩
    · obtain ⟨hnext, hgap⟩ := covers_next hi hc
      refine ⟨hnext, fun j' h1 h2 => ?_⟩
      by_contra hc'
      exact hgap j' (by omega) h2 h1

theorem reached_disjoint (i p : Nat) (hc : Covers p i) (hi : 0 < i) :
    ¬ Reached i p (i + lowbit i) := by
  rintro ⟨_, hall⟩
  have : 0 < lowbit i := by unfold lowbit; positivity
  have := hall i hc (by omega)
  omega

theorem reached_final {i j : Nat} (p : Nat) (hj : j < i) : Reached i p j ↔ Covers p j :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ hlt => by omega⟩⟩

/-- The sum of the weights whose contribution has reached entry `j`. -/
noncomputable def reachedSum (w : List Nat) (i j : Nat) : Nat :=
  ∑ p ∈ (Finset.range w.length).filter (fun p => Reached i p j), w.getD p 0

theorem prefixSum_eq_sum (w : List Nat) (k : Nat) (hk : k ≤ w.length) :
    prefixSum w k = ∑ p ∈ Finset.range k, w.getD p 0 := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih => rw [prefixSum_succ w k (by omega), ih (by omega), Finset.sum_range_succ]

theorem reachedSum_le (w : List Nat) (i j : Nat) : reachedSum w i j ≤ w.sum := by
  unfold reachedSum
  rw [← prefixSum_length w (le_refl _), prefixSum_eq_sum w _ (le_refl _)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem reachedSum_one (w : List Nat) (j : Nat) (hj : 1 ≤ j) (hjn : j ≤ w.length) :
    reachedSum w 1 j = w.getD (j - 1) 0 := by
  unfold reachedSum
  have : (Finset.range w.length).filter (fun p => Reached 1 p j) = {j - 1} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, reached_one]
    omega
  rw [this, Finset.sum_singleton]

theorem reachedSum_step (w : List Nat) (i j : Nat) (hi : 0 < i) :
    reachedSum w (i + 1) j =
      reachedSum w i j + (if j = i + lowbit i then reachedSum w i i else 0) := by
  unfold reachedSum
  have hsplit : (Finset.range w.length).filter (fun p => Reached (i + 1) p j) =
      (Finset.range w.length).filter (fun p => Reached i p j) ∪
        (Finset.range w.length).filter (fun p => j = i + lowbit i ∧ Covers p i) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr (fun p _ => reached_step i p j hi)
  have hdisj : Disjoint ((Finset.range w.length).filter (fun p => Reached i p j))
      ((Finset.range w.length).filter (fun p => j = i + lowbit i ∧ Covers p i)) := by
    rw [Finset.disjoint_filter]
    rintro p _ hr ⟨rfl, hc⟩
    exact reached_disjoint i p hc hi hr
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  split_ifs with h
  · exact Finset.sum_congr (Finset.filter_congr (fun p _ => by
      rw [reached_self]; exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩)) (fun _ _ => rfl)
  · rw [Finset.sum_eq_zero]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact absurd hp.2.1 h

/-- A block's entry, once every index below it is pushed, sums the block's weights. -/
theorem blockSum_eq (w : List Nat) (i k q : Nat) (hq : q % 2 ^ (k + 1) = 0)
    (hle : q + 2 ^ k ≤ w.length) (hi : q + 2 ^ k < i) :
    reachedSum w i (q + 2 ^ k) + prefixSum w q = prefixSum w (q + 2 ^ k) := by
  unfold reachedSum
  have hset : (Finset.range w.length).filter (fun p => Reached i p (q + 2 ^ k)) =
      Finset.Ico q (q + 2 ^ k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, reached_final p hi,
      covers_block hq]
    omega
  rw [hset, prefixSum_eq_sum w q (by omega), prefixSum_eq_sum w _ hle,
    ← Finset.sum_range_add_sum_Ico _ (show q ≤ q + 2 ^ k by omega), Nat.add_comm]

theorem u64_saturating_add_val (x y : Std.U64) :
    (core.num.U64.saturating_add x y).val = min (x.val + y.val) Std.U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have h1 : UScalar.max UScalarTy.U64 = U64.max := by simp [U64.max]
  have : U64.max < 2 ^ 64 := by scalar_tac
  rw [h1, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  omega

theorem vals_getD (v : alloc.vec.Vec Std.U64) (i : Nat) (h : i < v.val.length) :
    (vals v).getD i 0 = (v.val[i]).val := by
  simp [vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem new_loop0_spec (tree : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
    (total : Std.U64) (hend : iter.end.val = (vals tree).length) (h1 : 1 ≤ iter.start.val)
    (hs : iter.start.val ≤ iter.end.val)
    (ht : total.val = min (prefixSum (vals tree).tail (iter.start.val - 1)) Std.U64.max) :
    path.select.Fenwick.new_loop0 iter tree total ⦃ r =>
      r.val = min (vals tree).tail.sum Std.U64.max ⦄ := by
  unfold path.select.Fenwick.new_loop0
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.Usize × Std.U64) => x.1.end.val - x.1.start.val)
    (fun x => x.1.end = iter.end ∧ 1 ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      x.2.val = min (prefixSum (vals tree).tail (x.1.start.val - 1)) Std.U64.max)
  · rintro ⟨it, tot⟩ ⟨he, h1, hs, ht⟩
    unfold path.select.Fenwick.new_loop0.body
    dsimp only at he h1 hs ht
    have hlen : (vals tree).tail.length = (vals tree).length - 1 := by simp
    step*
    · rename_i hnone
      rw [hnone] at o_post
      have hge : ¬ it.start.val < it.end.val := by
        intro h; simp only [h, ite_true] at o_post; simp at o_post
      have : it.end.val = (vals tree).length := by rw [he]; exact hend
      rw [ht, prefixSum_length _ (by omega)]
    · rename_i hsome
      rw [hsome] at o_post
      have hlt : it.start.val < it.end.val := by
        by_contra h; simp only [h, ite_false] at o_post; simp at o_post
      simp only [hlt, ite_true, Option.some.injEq] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hvl : (vals tree).length = tree.val.length := by simp [vals]
      have hend' : it.end.val = (vals tree).length := by rw [he]; exact hend
      have hil : it.start.val < tree.val.length := by omega
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref, Slice.getElem?_Usize_eq,
        core.option.OptionShared0T.copied, bind_ok, lift, Slice.from_val,
        List.getElem?_eq_getElem hil, core.option.Option.unwrap_or, WP.spec_ok]
      have he1 : iter1.end.val = it.end.val := by rw [o_post1]
      refine ⟨by rw [o_post1, he], by omega, by omega, ?_, by omega⟩
      rw [u64_saturating_add_val, ht, hst, Nat.add_sub_cancel]
      have hstep : prefixSum (vals tree).tail it.start.val =
          prefixSum (vals tree).tail (it.start.val - 1) + (tree.val[it.start.val]).val := by
        have h := prefixSum_succ (vals tree).tail (it.start.val - 1) (by rw [hlen]; omega)
        rw [Nat.sub_add_cancel h1] at h
        rw [h]
        congr 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_tail, Nat.sub_add_cancel h1,
          ← List.getD_eq_getElem?_getD, vals_getD tree _ hil]
      rw [hstep]
      omega
  · exact ⟨rfl, h1, hs, ht⟩

/-- What holds before pass `i` of `new`'s parent loop: each entry from 1 holds the weights whose
contribution has reached it. -/
def NewInv (w : List Nat) (i : Nat) (t : List Nat) : Prop :=
  t.length = w.length + 1 ∧ ∀ j, 1 ≤ j → j ≤ w.length → t.getD j 0 = reachedSum w i j

theorem new_loop1_spec (w : List Nat) (hn : w.length ≤ 65536) (hs : w.sum < Std.U64.max)
    (iter : core.ops.range.Range Std.Usize) (tree : alloc.vec.Vec Std.U64)
    (hend : iter.end.val = w.length + 1) (h1 : 1 ≤ iter.start.val)
    (hse : iter.start.val ≤ iter.end.val) (h : NewInv w iter.start.val (vals tree)) :
    path.select.Fenwick.new_loop1 iter tree ⦃ t => NewInv w (w.length + 1) (vals t) ⦄ := by
  unfold path.select.Fenwick.new_loop1
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.Usize × alloc.vec.Vec Std.U64) =>
      x.1.end.val - x.1.start.val)
    (fun x => x.1.end = iter.end ∧ 1 ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      NewInv w x.1.start.val (vals x.2))
  · rintro ⟨it, t⟩ ⟨he, h1, hse, hinv⟩
    unfold path.select.Fenwick.new_loop1.body
    dsimp only at he h1 hse hinv
    have hend' : it.end.val = w.length + 1 := by rw [he]; exact hend
    have hbits := System.Platform.numBits_eq
    step*
    · rename_i hnone
      rw [hnone] at o_post
      have hge : ¬ it.start.val < it.end.val := by
        intro h; simp only [h, ite_true] at o_post; simp at o_post
      have : it.start.val = w.length + 1 := by omega
      rw [← this]; exact hinv
    · rename_i hsome
      rw [hsome] at o_post
      have hlt : it.start.val < it.end.val := by
        by_contra h; simp only [h, ite_false] at o_post; simp at o_post
      simp only [hlt, ite_true, Option.some.injEq] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have he1 : iter1.end.val = it.end.val := by rw [o_post1]
      obtain ⟨hlen, hget⟩ := hinv
      set i := it.start with hi_def
      obtain ⟨hmod, hie, hlb⟩ := lowbit_block i.val (by omega)
      set m := multiplicity 2 i.val with hm
      have hpm : 2 ^ m ≤ i.val := by have := lowbit_split i.val (by omega); omega
      have hm16 : m < 17 := by
        by_contra hc
        have : 2 ^ 17 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hlbs := lowest_bit_spec i m (by cases hbits <;> omega)
        (by rw [hie]; exact block_mod hmod)
      step with hlbs as ⟨i1, hi1⟩
      step as ⟨parent, hpar⟩
      have hvl : (vals t).length = t.val.length := by simp [vals]
      have hil : i.val < t.val.length := by omega
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref,
        Slice.getElem?_Usize_eq, core.option.OptionShared0T.copied, bind_ok, lift,
        Slice.from_val, List.getElem?_eq_getElem hil, core.option.Option.unwrap_or,
        alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut]
      have hval : (t.val[i.val]).val = reachedSum w i.val i.val := by
        rw [← vals_getD t _ hil]; exact hget i.val (by omega) (by omega)
      have hpv : parent.val = i.val + lowbit i.val := by rw [hpar, hi1, hlb]
      have hsv : t.slice.val.length = w.length + 1 := by
        have : (vals t).length = t.slice.val.length := by simp [vals, alloc.vec.Vec.val]
        omega
      have hcont : ∀ t' : alloc.vec.Vec Std.U64, NewInv w (i.val + 1) (vals t') →
          (ok (ControlFlow.cont (iter1, t')) : Result _) ⦃ r =>
            match r with
            | ControlFlow.done y => NewInv w (w.length + 1) (vals y)
            | ControlFlow.cont x' =>
              x'.1.end = iter.end ∧ 1 ≤ x'.1.start.val ∧ x'.1.start.val ≤ x'.1.end.val ∧
                NewInv w x'.1.start.val (vals x'.2) ∧
                x'.1.end.val - x'.1.start.val < it.end.val - i.val ⦄ := by
        intro t' ht'
        simp only [WP.spec_ok]
        refine ⟨by rw [o_post1, he], by omega, by omega, ?_, by omega⟩
        rw [hst]; exact ht'
      have hstep : ∀ j, reachedSum w (i.val + 1) j =
          reachedSum w i.val j + (if j = parent.val then reachedSum w i.val i.val else 0) := by
        intro j; rw [reachedSum_step w i.val j (by omega), hpv]
      rcases Nat.lt_or_ge parent.val (w.length + 1) with hin | hin
      · have hg : t.slice.val[parent.val]? = some t.slice.val[parent.val] :=
          List.getElem?_eq_getElem (by omega)
        simp [hg]
        have hpl : parent.val < t.val.length := by
          have : t.val.length = t.slice.val.length := rfl
          omega
        have hpval : (t.slice.val[parent.val]).val = reachedSum w i.val parent.val := by
          have := vals_getD t _ hpl
          rw [← hget parent.val (by omega) (by omega)]
          exact this.symm
        have hsum := reachedSum_le w (i.val + 1) parent.val
        rw [hstep, if_pos rfl] at hsum
        refine WP.spec_bind (U64.add_spec ?_) ?_
        · have hmax : w.sum ≤ U64.max := by omega
          have := hpval; have := hval
          omega
        intro slot1 hslot1
        have hv : vals { slice := t.slice.set_opt parent (some slot1) : alloc.vec.Vec Std.U64 } =
            (vals t).set parent.val slot1.val := by
          simp [vals, alloc.vec.Vec.val, Slice.set_opt_val_eq, set_opt_some, List.map_set]
        have hnew : NewInv w (i.val + 1)
            (vals { slice := t.slice.set_opt parent (some slot1) : alloc.vec.Vec Std.U64 }) := by
          rw [hv]
          refine ⟨by rw [List.length_set]; exact hlen, fun j hj1 hjn => ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_set, hstep j]
          by_cases hjp : parent.val = j
          · subst hjp
            simp only [ite_true, show parent.val < (vals t).length by omega, Option.getD_some,
              hslot1, hval]
            have := hpval
            omega
          · simp only [hjp, ite_false, ← List.getD_eq_getElem?_getD, hget j hj1 hjn,
              show ¬ j = parent.val from fun e => hjp e.symm, Nat.add_zero]
        have hc := hcont _ hnew
        simp only [WP.spec_ok] at hc ⊢
        exact hc
      · have hg : t.slice.val[parent.val]? = none := List.getElem?_eq_none (by omega)
        have hv : vals { slice := t.slice.set_opt parent none : alloc.vec.Vec Std.U64 } =
            vals t := by
          simp [vals, alloc.vec.Vec.val, Slice.set_opt_val_eq, set_opt_none]
        have hnew : NewInv w (i.val + 1)
            (vals { slice := t.slice.set_opt parent none : alloc.vec.Vec Std.U64 }) := by
          rw [hv]
          refine ⟨hlen, fun j hj1 hjn => ?_⟩
          rw [hget j hj1 hjn, hstep j, if_neg (by omega), Nat.add_zero]
        simp [hg]
        have he2 : iter1.end = iter.end := by rw [o_post1, he]
        refine ⟨he2, by omega, by omega, ?_, by omega⟩
        rw [hst]
        rw [hv] at hnew ⊢
        exact hnew
  · exact ⟨rfl, h1, hse, h⟩

/-- `Fenwick::new` builds the tree `find` and `remove` take: for leaves `w` (the vector's tail) of
at most `RELAYS_MAX` weights whose sum is below `u64::MAX`, the result holds `Spec.FenwickInv`
over `w`, and its total is `w`'s sum. -/
theorem new_spec (tree : alloc.vec.Vec Std.U64) (w : List Nat) (hw : (vals tree).tail = w)
    (hne : tree.val ≠ []) (hn : w.length ≤ 65536) (hs : w.sum < Std.U64.max) :
    path.select.Fenwick.new tree ⦃ f => FenwickInv (vals f.tree) w ∧ f.total.val = w.sum ⦄ := by
  unfold path.select.Fenwick.new
  have hvl : (vals tree).length = tree.val.length := by simp [vals]
  have hlen : (vals tree).length = w.length + 1 := by
    rw [← hw, List.length_tail]
    have : 0 < (vals tree).length := by
      rw [hvl]; exact List.length_pos_iff.mpr hne
    omega
  have hl : (alloc.vec.Vec.len tree).val = w.length + 1 := by
    rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
  step with new_loop0_spec tree { start := 1#usize, «end» := alloc.vec.Vec.len tree } 0#u64
    (show (alloc.vec.Vec.len tree).val = _ by omega) (by simp)
    (show (1#usize).val ≤ (alloc.vec.Vec.len tree).val by simp; omega) (by simp [prefixSum])
    as ⟨total, htot⟩
  have htv : total.val = w.sum := by rw [htot, hw]; omega
  step*
  · have : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    scalar_tac
  have hinit : NewInv w 1 (vals tree) := by
    refine ⟨hlen, fun j hj1 hjn => ?_⟩
    rw [reachedSum_one w j hj1 hjn, ← hw]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_tail, Nat.sub_add_cancel hj1]
  step with new_loop1_spec w hn hs { start := 1#usize, «end» := alloc.vec.Vec.len tree } tree
    (show (alloc.vec.Vec.len tree).val = _ by omega) (by simp)
    (show (1#usize).val ≤ (alloc.vec.Vec.len tree).val by simp; omega) hinit as ⟨t, ht⟩
  obtain ⟨htl, hget⟩ := ht
  refine ⟨⟨htl, fun k q hq hle => ?_⟩, htv⟩
  have hpos : 1 ≤ q + 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  rw [hget _ hpos hle]
  exact blockSum_eq w (w.length + 1) k q hq hle (by omega)

/-- Leaves `[0, 3, 5]` (weights 3 and 5) build the tree `[0, 3, 8]` with total 8: `new` reaches
`Ok`. -/
example : path.select.Fenwick.new { slice := Slice.from [0#u64, 3#u64, 5#u64] (by simp; scalar_tac) } ⦃ f =>
    FenwickInv (vals f.tree) [3, 5] ∧ f.total.val = 8 ⦄ :=
  new_spec _ [3, 5] (by simp [vals, alloc.vec.Vec.val]) (by simp [alloc.vec.Vec.val])
    (by simp) (by simp; scalar_tac)

end AnonRpcTor.Proofs.FenwickNew
