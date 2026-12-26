/-
The `Value` decoder's pools, forward: closing an array or an object and attaching a value to the
frame below succeed where the pools have room and the object repeats no name.
-/
module
public import Json.Proofs.ValueFwd
public import Json.Proofs.StringComplete
public import Json.Proofs.NumberComplete
public import Json.Proofs.MapComplete
import all Aeneas.Data.List.List
import all Init.Data.List.Control
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str


/-! ## Helpers: each step of the pools' operations answers -/

theorem po_mbind_ok {α β : Type} (a : α) (f : α → Result β) : (Bind.bind (ok a) f : Result β) = f a :=
  bind_ok a f

theorem po_massert {p : Prop} [Decidable p] (h : p) : massert p = ok () := if_pos h

theorem po_takes_stack_ok (o : Bool) (s l c : Std.Usize) :
    ∃ b, value.decode.takes_stack o s l c = ok b := by
  unfold value.decode.takes_stack
  split
  · split
    · simp only [core.num.Usize.saturating_mul, lift, bind_ok]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem po_capacity_ok {T : Type} (v : alloc.vec.Vec T) :
    ∃ c, alloc.vec.Vec.capacity alloc.alloc.Global v = ok c := ⟨_, rfl⟩

theorem po_sub_ok {x y : Std.Usize} (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv⟩ := scan.ok_of_spec (Usize.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv.1⟩

theorem po_split_off_ok {T : Type} (v : alloc.vec.Vec T) (at_ : Std.Usize) (h : at_.val ≤ v.val.length) :
    ∃ a b, alloc.vec.Vec.split_off core.clone.CloneGlobal v at_ = ok (a, b) ∧
      a.val = v.val.drop at_.val ∧ b.val = v.val.take at_.val := by
  unfold alloc.vec.Vec.split_off
  rw [if_pos h]
  exact ⟨_, _, rfl, by simp, by simp⟩

theorem po_le_len {T : Type} {start : Std.Usize} {v : alloc.vec.Vec T} (h : start.val ≤ v.val.length) :
    start ≤ alloc.vec.Vec.len v := by
  show start.val ≤ (alloc.vec.Vec.len v).val
  rw [len_val]; exact h

theorem po_close_array_in_ok (pools : value.decode.Pools) (start : Std.Usize) (outer : Bool)
    (h : start.val ≤ pools.values.val.length) :
    ∃ v P', value.decode.close_array_in pools start outer = ok (v, P') := by
  unfold value.decode.close_array_in
  try simp only []
  rw [po_massert (po_le_len h), bind_ok]
  obtain ⟨z, hz, -⟩ := po_sub_ok (x := alloc.vec.Vec.len pools.values) (y := start) (by rw [len_val]; exact h)
  rw [hz, bind_ok]
  obtain ⟨c, hc⟩ := po_capacity_ok pools.values
  rw [hc, bind_ok]
  obtain ⟨b, hb⟩ := po_takes_stack_ok outer start z c
  rw [hb, bind_ok]
  cases b with
  | true =>
    rw [if_pos rfl]
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok, uncurry_apply_pair]
    exact ⟨_, _, rfl⟩
  | false =>
    rw [if_neg Bool.false_ne_true]
    obtain ⟨a, b, hs, -, -⟩ := po_split_off_ok pools.values start h
    rw [hs, bind_ok]
    exact ⟨_, _, rfl⟩

theorem po_close_object_in_ok (pools : value.decode.Pools) (start : Std.Usize)
    (large : Option (map.Map String value.Value)) (outer : Bool)
    (hn : large = none → start.val ≤ pools.entries.val.length ∧ Sorted (pools.entries.val.drop start.val) ∧
      Fit (pools.entries.val.drop start.val)) :
    ∃ v P', value.decode.close_object_in pools start large outer = ok (v, P') := by
  cases large with
  | some m => exact ⟨_, _, rfl⟩
  | none =>
    obtain ⟨h, hs, hf⟩ := hn rfl
    unfold value.decode.close_object_in
    try simp only []
    rw [po_massert (po_le_len h), bind_ok]
    obtain ⟨z, hz, -⟩ := po_sub_ok (x := alloc.vec.Vec.len pools.entries) (y := start) (by rw [len_val]; exact h)
    rw [hz, bind_ok]
    obtain ⟨c, hc⟩ := po_capacity_ok pools.entries
    rw [hc, bind_ok]
    obtain ⟨b, hb⟩ := po_takes_stack_ok outer start z c
    rw [hb, bind_ok]
    cases b with
    | true =>
      have h0 := takes_stack_start hb
      subst h0
      rw [if_pos rfl]
      simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok, uncurry_apply_pair]
      have e0 : (0#usize : Std.Usize).val = 0 := rfl
      rw [e0, List.drop_zero] at hs hf
      obtain ⟨m, hm⟩ := from_sorted_ok hf hs
      rw [hm, bind_ok]
      exact ⟨_, _, rfl⟩
    | false =>
      rw [if_neg Bool.false_ne_true]
      obtain ⟨a, b, hso, ha, -⟩ := po_split_off_ok pools.entries start h
      rw [hso, bind_ok]
      try simp only [uncurry_apply_pair]
      obtain ⟨m, hm⟩ := from_sorted_ok (v := a) (by rw [ha]; exact hf) (by rw [ha]; exact hs)
      rw [hm, bind_ok]
      exact ⟨_, _, rfl⟩

/-! ## Searches for an absent key -/

theorem po_search_absent (s : Slice Entry) (key : Str) (ha : Absent key.val s.val) (hf : Fit s.val) :
    ∃ i : Std.Usize, map.search alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd s key =
      ok (.Err i) ∧ i.val ≤ s.val.length := by
  cases hl : s.val.getLast? with
  | none =>
    refine ⟨0#usize, ?_, by simp⟩
    unfold map.search; simp only [core.slice.Slice.last, hl, bind_ok]
  | some l =>
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    have hlm : l ∈ s.val := by rw [hys]; simp
    obtain ⟨last, v⟩ := l
    rw [search_last hl]
    obtain ⟨t, ht, htv⟩ := deref_fit (hf _ hlm)
    simp only [ht, bind_ok, Str.Insts.CoreCmpOrd.cmp, htv]
    rcases hc : bytesCmp (utf8 last) key.val
    · exact ⟨_, rfl, by simp [Slice.len]⟩
    · exact absurd (bytesCmp_eq_iff.mp hc) (ha _ hlm)
    · have hcl : ∀ x ∈ s.val,
          (map.search.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering
            alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd).call_mut key x =
            ok (bytesCmp (utf8 x.1) key.val, key) := by
        intro ⟨probe, w⟩ hx
        obtain ⟨t', ht', ht'v⟩ := deref_fit (hf _ hx)
        show map.search.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueOrdering.call_mut
          alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd key (probe, w) = _
        rw [search_call]
        simp only [ht', bind_ok, Str.Insts.CoreCmpOrd.cmp, ht'v]
      obtain ⟨n, hn, hb⟩ := binary_search_spec _ (fun x => bytesCmp (utf8 x.1) key.val) key s hcl
      have hnf : ((s.val.dropWhile (fun x => bytesCmp (utf8 x.1) key.val == .lt)).head?.map
          (fun x => bytesCmp (utf8 x.1) key.val) == some .eq) = false := by
        rcases hd : (s.val.dropWhile (fun x => bytesCmp (utf8 x.1) key.val == .lt)).head? with _ | x
        · simp [hd]
        · have hx : x ∈ s.val := (List.dropWhile_sublist _).subset (List.mem_of_mem_head? hd)
          have hne : bytesCmp (utf8 x.1) key.val ≠ .eq := fun e => ha x hx (bytesCmp_eq_iff.mp e)
          rw [hd]
          simp only [Option.map_some]
          cases hq : bytesCmp (utf8 x.1) key.val <;> simp_all
      refine ⟨n, ?_, ?_⟩
      · rw [hb, hnf]; rfl
      · rw [hn]; exact (List.takeWhile_sublist _).length_le

theorem po_positionFrom_none {T P : Type} (p : core.ops.function.FnMut P T Bool) (g : P) :
    ∀ (l : List T) (n : Nat), (∀ x ∈ l, p.call_mut g x = ok (false, g)) → positionFrom p l g n = ok (none, g)
  | [], _, _ => rfl
  | x :: l, n, h => by
    simp only [positionFrom, h x (List.mem_cons_self ..), bind_ok, uncurry_apply_pair]
    exact po_positionFrom_none p g l (n + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem po_find_absent (s : Slice Entry) (key : Str) (ha : Absent key.val s.val) (hf : Fit s.val) :
    map.find alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd s key = ok none := by
  unfold map.find
  dsimp only
  split
  · simp only [core.slice.Slice.iter, bind_ok]
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    rw [po_positionFrom_none _ _ _ _ ?_, bind_ok]
    · simp [po_mbind_ok]
    · intro ⟨probe, w⟩ hx
      simp only [List.drop_zero] at hx
      obtain ⟨t, ht, htv⟩ := deref_fit (k := probe) (hf _ hx)
      have hne : t ≠ key := fun e => ha _ hx (by rw [← htv, e])
      show map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool.call_mut
        alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd key (probe, w) = _
      unfold map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool.call_mut
      simp only [alloc.string.String.Insts.CoreBorrowBorrowStr,
        alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, ht, bind_ok,
        core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpOrd, Str.Insts.CoreCmpEq,
        Str.Insts.CoreCmpPartialEqStr, Str.Insts.CoreCmpPartialEqStr.eq, hne, decide_false]
      simp [ht, hne, po_mbind_ok]
  · obtain ⟨i, hs, -⟩ := po_search_absent s key ha hf
    rw [hs, bind_ok]
    rfl

theorem po_anyM_false {α : Type} (f : α → Result Bool) :
    ∀ l : List α, (∀ x ∈ l, f x = ok false) → l.anyM f = ok false
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.anyM, h x (List.mem_cons_self ..), po_mbind_ok]
    exact po_anyM_false f l (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem po_contains_false {m : map.Map String value.Value} {key : Str}
    (ha : Absent key.val (mapEntries m)) (hf : Fit (mapEntries m)) :
    map.MapStringValue.contains_key alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd
      m key = ok false := by
  obtain ⟨repr⟩ := m
  cases repr with
  | Small entries =>
    change Absent key.val entries.val at ha
    change Fit entries.val at hf
    have hdv : (alloc.vec.Vec.deref entries).val = entries.val := by simp [alloc.vec.Vec.deref]
    unfold map.MapStringValue.contains_key
    try simp only []
    rw [po_find_absent (alloc.vec.Vec.deref entries) key (by rw [hdv]; exact ha) (by rw [hdv]; exact hf),
      bind_ok]
    rfl
  | Large b =>
    change Absent key.val b.entries at ha
    change Fit b.entries at hf
    unfold map.MapStringValue.contains_key
    try simp only []
    unfold alloc.collections.btree.map.BTreeMap.contains_key
    apply po_anyM_false
    intro ⟨k, w⟩ hx
    obtain ⟨t, ht, htv⟩ := deref_fit (k := k) (hf _ hx)
    have hne : bytesCmp (utf8 k) key.val ≠ .eq := fun e => ha _ hx (bytesCmp_eq_iff.mp e)
    simp only [alloc.string.String.Insts.CoreBorrowBorrowStr,
      alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, ht, bind_ok, Str.Insts.CoreCmpOrd,
      Str.Insts.CoreCmpOrd.cmp, htv]
    cases hq : bytesCmp (utf8 k) key.val <;> simp_all

theorem po_slot_ok (P : value.decode.Pools) {start : Std.Usize}
    {large : Option (map.Map String value.Value)} {key : Str}
    (hn : large = none → start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val) ∧ Absent key.val (P.entries.val.drop start.val))
    (hm : ∀ m, large = some m → Absent key.val (mapEntries m) ∧ Fit (mapEntries m)) :
    ∃ slot, value.decode.Pools.slot P start large key = ok (some slot) ∧
      (large = none → slot.val = ((P.entries.val.drop start.val).takeWhile (ltB key.val)).length) := by
  cases large with
  | none =>
    obtain ⟨hle, hs, hf, ha⟩ := hn rfl
    unfold value.decode.Pools.slot
    try simp only []
    obtain ⟨sl, hsl, hslv⟩ := region_get P.entries start hle
    rw [hsl, bind_ok]
    simp only [core.option.Option.unwrap_or_default, bind_ok]
    obtain ⟨r, hr, hrs⟩ := search_key_spec (s := sl) (key := key) (by rw [hslv]; exact hs)
      (by rw [hslv]; exact hf)
    rw [hr, bind_ok]
    cases r with
    | Ok _ =>
      obtain ⟨e, he, he2⟩ := hrs
      exact absurd he2 (ha e (by rw [← hslv]; exact he))
    | Err i => exact ⟨i, rfl, fun _ => by rw [hrs.2, hslv]⟩
  | some m =>
    obtain ⟨ha, hf⟩ := hm _ rfl
    unfold value.decode.Pools.slot
    try simp only []
    rw [po_contains_false ha hf, bind_ok]
    exact ⟨0#usize, rfl, fun h => by cases h⟩

/-- `slot_of_complete` with the map's keys fitting a `usize` (see the report: without it the
statement fails). -/
theorem po_slot_of_complete_fit {p : Parser} {sc P} (hst : p.store = .Text sc P) {start : Std.Usize}
    {large : Option (map.Map String value.Value)} {key : Str}
    (hn : large = none → start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val) ∧ Absent key.val (P.entries.val.drop start.val))
    (hm : ∀ m, large = some m → Absent key.val (mapEntries m))
    (hfm : ∀ m, large = some m → Fit (mapEntries m)) :
    ∃ slot, value.decode.slot_of p start large key = ok (.Ok (some slot), p) ∧
      (large = none → slot.val = ((P.entries.val.drop start.val).takeWhile (ltB key.val)).length) := by
  obtain ⟨slot, hs, hv⟩ := po_slot_ok P hn (fun m h => ⟨hm m h, hfm m h⟩)
  refine ⟨slot, ?_, hv⟩
  unfold value.decode.slot_of
  rw [pools_eq hst, bind_ok]
  try simp only [uncurry_apply_pair]
  rw [hs, bind_ok]
  simp only [with_store_self hst]


/-! ## Inserting a fresh key -/

theorem po_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) : ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := scan.ok_of_spec (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem po_insert_at_ok {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T)
    (hi : i.val ≤ v.val.length) (hl : v.val.length < Usize.max) :
    ∃ w, bounded.insert_at v i x = ok w ∧ w.val = v.val.insertIdx i.val x := by
  unfold bounded.insert_at
  rw [if_pos hi, dif_pos hl]
  exact ⟨_, rfl, by simp⟩

theorem po_push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 ≤ Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w := by
  unfold alloc.vec.Vec.push
  rw [dif_pos (by simp [h])]
  exact ⟨_, rfl⟩

theorem po_insertAll_ok (xs : List Entry) :
    ∀ (b : alloc.collections.btree.map.BTreeMap String value.Value alloc.alloc.Global),
      ∃ b', btreeInsertAll alloc.string.String.Insts.CoreCmpOrd b xs = ok b' := by
  induction xs with
  | nil => intro b; exact ⟨_, rfl⟩
  | cons x rest ih =>
    intro b
    obtain ⟨k, v⟩ := x
    unfold btreeInsertAll
    rw [btreeSplit_eq, bind_ok]
    exact ih _

theorem po_from_iter_ok (entries : alloc.vec.Vec Entry) :
    ∃ b, alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
      alloc.string.String.Insts.CoreCmpOrd
      (core.iter.traits.collect.IntoIteratorVec (String × value.Value)) entries = ok b := by
  unfold alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
  have hl : entries.val.length < Usize.max + 1 := by have := entries.property; omega
  obtain ⟨ii, hii, hiv⟩ : ∃ ii, (core.iter.traits.collect.IntoIteratorVec (String × value.Value)).into_iter entries = ok ii ∧
      ii.val = entries.val := ⟨_, rfl, rfl⟩
  rw [hii, bind_ok]
  have e : (core.iter.traits.collect.IntoIteratorVec (String × value.Value)).iteratorInst =
      core.iter.traits.iterator.IteratorVecIntoIter Entry := rfl
  rw [e, drain_vec (Usize.max + 1) ii (by rw [hiv]; exact hl), bind_ok]
  try simp only [↓reduceIte]
  exact po_insertAll_ok _ _

theorem po_small_max_val : map.SMALL_MAX.val = 64 := by
  unfold map.SMALL_MAX; rfl

theorem po_insert_new_ok (entries : alloc.vec.Vec Entry) (index : Std.Usize) (key : String) (item : value.Value)
    (hi : index.val ≤ entries.val.length) :
    ∃ r, map.insert_new (.Small entries) index key item = ok r := by
  unfold map.insert_new
  try simp only [uncurry_apply_pair, ↓reduceIte]
  by_cases hc : alloc.vec.Vec.len entries >= map.SMALL_MAX
  · rw [if_pos hc]
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok, uncurry_apply_pair]
    obtain ⟨b, hb⟩ := po_from_iter_ok entries
    rw [hb, bind_ok, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    unfold alloc.collections.btree.map.BTreeMap.entry
    rw [btreeSplit_eq, bind_ok]
    rcases hsp : splitL (utf8 key) b.entries with ⟨A, F, B⟩
    cases F with
    | none =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, alloc.collections.btree.map.entry.Entry.or_insert]
      exact ⟨_, rfl⟩
    | some kv =>
      obtain ⟨k0, v0⟩ := kv
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, alloc.collections.btree.map.entry.Entry.or_insert]
      exact ⟨_, rfl⟩
  · rw [if_neg hc, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    have hlt : entries.val.length < 64 := by
      have h1 : ¬ (alloc.vec.Vec.len entries).val ≥ map.SMALL_MAX.val := hc
      rw [len_val, po_small_max_val] at h1
      omega
    rw [po_massert (po_le_len hi), bind_ok]
    obtain ⟨w, hw, hwv⟩ := po_insert_at_ok entries index (key, item) hi (by scalar_tac)
    rw [hw, bind_ok]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry_apply_pair, ↓reduceIte]
    have hlt2 : index.val < w.slice.length := by
      have : w.slice.length = w.val.length := rfl
      rw [this, hwv, List.length_insertIdx_of_le_length hi]; omega
    obtain ⟨r, hr, -⟩ := stack.spec_exists (Slice.index_mut_usize_spec w.slice index hlt2)
    unfold map.at_mut
    rw [hr, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    exact ⟨_, rfl⟩

theorem po_map_insert_ok {m : map.Map String value.Value} {key : String} (item : value.Value)
    (ha : Absent (utf8 key) (mapEntries m)) (hf : Fit (mapEntries m)) (hk : (utf8 key).length ≤ Usize.max) :
    ∃ m', map.MapStringValue.insert m key item = ok (none, m') := by
  obtain ⟨repr⟩ := m
  cases repr with
  | Small entries =>
    change Absent (utf8 key) entries.val at ha
    change Fit entries.val at hf
    have hdv : (alloc.vec.Vec.deref entries).val = entries.val := by simp [alloc.vec.Vec.deref]
    unfold map.MapStringValue.insert
    try simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨t, ht, htv⟩ := deref_fit hk
    have has : alloc.string.String.as_str key = ok t := ht
    rw [has, bind_ok]
    obtain ⟨i, hs, hi⟩ := po_search_absent (alloc.vec.Vec.deref entries) t (by rw [hdv, htv]; exact ha)
      (by rw [hdv]; exact hf)
    rw [hs, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨⟨v, back⟩, hin⟩ := po_insert_new_ok entries i key item (by rw [← hdv]; exact hi)
    rw [hin, bind_ok]
    exact ⟨_, rfl⟩
  | Large b =>
    change Absent (utf8 key) b.entries at ha
    unfold map.MapStringValue.insert
    try simp only [uncurry_apply_pair, ↓reduceIte]
    have hnone := splitL_absent (key := utf8 key) ha
    rcases hsp : splitL (utf8 key) b.entries with ⟨A, F, B⟩
    rw [hsp] at hnone
    simp only at hnone
    subst hnone
    have e : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        alloc.string.String.Insts.CoreCmpOrd b key item = ok (none, ⟨A ++ (key, item) :: B⟩) := by
      unfold alloc.collections.btree.map.BTreeMap.insert
      rw [btreeSplit_eq, hsp, bind_ok]
      rfl
    rw [e, bind_ok]
    exact ⟨_, rfl⟩

theorem po_pools_insert_ok (P : value.decode.Pools) (start slot : Std.Usize)
    (large : Option (map.Map String value.Value)) (k : String) (item : value.Value)
    (hle : start.val ≤ P.entries.val.length) (hcap : P.entries.val.length + 1 ≤ Usize.max)
    (hk : (utf8 k).length ≤ Usize.max)
    (hn : large = none → Sorted (P.entries.val.drop start.val) ∧ Fit (P.entries.val.drop start.val) ∧
      Absent (utf8 k) (P.entries.val.drop start.val) ∧
      slot.val = ((P.entries.val.drop start.val).takeWhile (ltB (utf8 k))).length)
    (hm : ∀ m, large = some m → Absent (utf8 k) (mapEntries m) ∧ Fit (mapEntries m)) :
    ∃ P' l', value.decode.Pools.insert P (start, slot) large k item = ok (P', l') := by
  unfold value.decode.Pools.insert
  try simp only [uncurry_apply_pair, ↓reduceIte]
  rw [po_massert (po_le_len hle), bind_ok]
  cases large with
  | some m =>
    obtain ⟨ha, hf⟩ := hm m rfl
    have e : core.option.Option.is_none (some m) = false := rfl
    rw [e, if_neg Bool.false_ne_true, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨m', hins⟩ := po_map_insert_ok item ha hf hk
    rw [hins, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    rw [po_massert (by rfl), bind_ok]
    exact ⟨_, _, rfl⟩
  | none =>
    obtain ⟨hs, hf, ha, hslot⟩ := hn rfl
    rw [if_pos (show core.option.Option.is_none (none : Option (map.Map String value.Value)) = true from rfl)]
    obtain ⟨i2, hi2, hi2v⟩ := po_sub_ok (x := alloc.vec.Vec.len P.entries) (y := start)
      (by rw [len_val]; exact hle)
    rw [hi2, bind_ok]
    by_cases hc : i2 = map.SMALL_MAX
    · rw [if_pos hc]
      obtain ⟨a, b, hso, ha', -⟩ := po_split_off_ok P.entries start hle
      rw [hso, bind_ok]
      try simp only [uncurry_apply_pair, ↓reduceIte]
      have hfa : Fit a.val := by rw [ha']; exact hf
      obtain ⟨m, hm⟩ := from_sorted_ok (v := a) hfa (by rw [ha']; exact hs)
      have hme := (from_sorted_sound hfa hm).2
      rw [hm, bind_ok, bind_ok]
      try simp only [uncurry_apply_pair, ↓reduceIte]
      obtain ⟨m', hins⟩ := po_map_insert_ok (m := m) item (by rw [hme, ha']; exact ha)
        (by rw [hme, ha']; exact hf) hk
      rw [hins, bind_ok]
      try simp only [uncurry_apply_pair, ↓reduceIte]
      rw [po_massert (by rfl), bind_ok]
      exact ⟨_, _, rfl⟩
    · rw [if_neg hc, bind_ok]
      try simp only [uncurry_apply_pair, ↓reduceIte]
      obtain ⟨sl, hsl, hslv⟩ := region_get P.entries start hle
      rw [hsl, bind_ok]
      simp only [core.option.Option.unwrap_or_default, bind_ok]
      have hsle : slot.val ≤ sl.val.length := by
        rw [hslot, hslv]; exact (List.takeWhile_sublist _).length_le
      have hsl2 : slot ≤ Slice.len sl := by
        show slot.val ≤ (Slice.len sl).val
        simpa [Slice.len, Slice.length] using hsle
      rw [po_massert hsl2, bind_ok]
      have hdl : sl.val.length = P.entries.val.length - start.val := by rw [hslv]; simp
      obtain ⟨z, hz, hzv⟩ := po_add_ok (x := start) (y := slot) (by omega)
      rw [hz, bind_ok]
      obtain ⟨w, hw, -⟩ := po_insert_at_ok P.entries z (k, item) (by omega) (by omega)
      rw [hw, bind_ok]
      exact ⟨_, _, rfl⟩

theorem po_attach_to_ok {frames : Frames} (P : value.decode.Pools) (hinv : stack.Inv frames)
    {F : value.decode.Building} (hlast : (stack.toList frames).getLast? = some F) (item : value.Value)
    (hF : match F with
      | .Array _ _ => P.values.val.length + 1 ≤ Usize.max
      | .Object _ _ _ key slot start large => ∃ k, key = some k ∧ (utf8 k).length ≤ Usize.max ∧
          start.val ≤ P.entries.val.length ∧ P.entries.val.length + 1 ≤ Usize.max ∧
          (large = none → Sorted (P.entries.val.drop start.val) ∧ Fit (P.entries.val.drop start.val) ∧
            Absent (utf8 k) (P.entries.val.drop start.val) ∧
            slot.val = ((P.entries.val.drop start.val).takeWhile (ltB (utf8 k))).length) ∧
          (∀ m, large = some m → Absent (utf8 k) (mapEntries m) ∧ Fit (mapEntries m))) :
    ∃ frames' P', value.decode.attach_to frames P item = ok (frames', P') ∧
      stack.Inv frames' ∧ frames'.depth = frames.depth := by
  obtain ⟨⟨o, back⟩, hlm, hspec⟩ := stack.spec_exists (stack.last_mut_spec frames hinv)
  obtain ⟨ho, hback⟩ := hspec
  rw [hlast] at ho
  simp only at ho
  subst ho
  unfold value.decode.attach_to
  rw [hlm, bind_ok]
  try simp only [uncurry_apply_pair, ↓reduceIte]
  cases F with
  | Array f st =>
    try simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨w, hw⟩ := po_push_ok P.values item hF
    rw [hw, bind_ok]
    obtain ⟨i1, -, i3⟩ := hback (.Array f st)
    exact ⟨_, _, rfl, i1, i3⟩
  | Object b1 b2 b3 key slot st large =>
    obtain ⟨k, rfl, hk, hle, hcap, hn, hm⟩ := hF
    try simp only [core.option.Option.take, uncurry_apply_pair]
    rw [po_massert (by rfl), bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨P', l', hins⟩ := po_pools_insert_ok P st slot large k item hle hcap hk hn hm
    rw [hins, bind_ok]
    try simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨i1, -, i3⟩ := hback (.Object b1 b2 b3 none slot st l')
    exact ⟨_, _, rfl, i1, i3⟩


/-! ## `slot_of_complete` without `Fit` of the map: a counterexample

A key `s` of `usize::MAX + 1` octets (say `"a"` repeated `2^64` times) and a probe `key` of its
first `usize::MAX` octets: `key` is absent from the one-entry map `{s ↦ x}`, yet `deref s`, which
truncates to `usize::MAX` octets, equals `key`, so `contains_key` answers `true` and `slot_of`
answers `None`. -/

theorem po_slot_of_counterexample {p : Parser} {sc P} (hst : p.store = .Text sc P) (start : Std.Usize)
    (key : Str) (s : String) (x : value.Value) (v : alloc.vec.Vec Entry) (hv : v.val = [(s, x)])
    (hne : utf8 s ≠ key.val) (htake : (utf8 s).take Usize.max = key.val) :
    Absent key.val (mapEntries ⟨.Small v⟩) ∧
      value.decode.slot_of p start (some ⟨.Small v⟩) key = ok (.Ok none, p) := by
  refine ⟨?_, ?_⟩
  · intro e he
    change e ∈ v.val at he
    rw [hv] at he
    simp only [List.mem_singleton] at he
    subst he
    exact hne
  have hd : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok key := by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    congr 1
    apply Slice.ext
    simpa using htake
  have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hfind : map.find alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd
      (alloc.vec.Vec.deref v) key = ok (some 0#usize) := by
    unfold map.find
    dsimp only
    have hlen : Slice.len (alloc.vec.Vec.deref v) ≤ map.SCAN_MAX := by
      show (Slice.len (alloc.vec.Vec.deref v)).val ≤ map.SCAN_MAX.val
      have : map.SCAN_MAX.val = 16 := by unfold map.SCAN_MAX; rfl
      rw [this]
      simp [Slice.len, hdv, hv]
    rw [if_pos hlen]
    simp only [core.slice.Slice.iter, bind_ok]
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    have hpos : positionFrom (map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool
        alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd)
        ((alloc.vec.Vec.deref v).val.drop 0) key 0 = ok (some 0, key) := by
      rw [List.drop_zero, hdv, hv]
      have hc : map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool.call_mut
          alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd key (s, x) = ok (true, key) := by
        unfold map.find.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStringValueBool.call_mut
        simp [alloc.string.String.Insts.CoreBorrowBorrowStr,
          alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, hd, po_mbind_ok,
          core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpOrd, Str.Insts.CoreCmpEq,
          Str.Insts.CoreCmpPartialEqStr, Str.Insts.CoreCmpPartialEqStr.eq]
      simp only [positionFrom]
      rw [hc, bind_ok]
      rfl
    rw [hpos, bind_ok]
    simp [po_mbind_ok]
    rfl
  have hslot : value.decode.Pools.slot P start (some ⟨.Small v⟩) key = ok none := by
    unfold value.decode.Pools.slot
    try simp only []
    have hc : map.MapStringValue.contains_key alloc.string.String.Insts.CoreBorrowBorrowStr
        Str.Insts.CoreCmpOrd ⟨.Small v⟩ key = ok true := by
      unfold map.MapStringValue.contains_key
      try simp only []
      rw [hfind, bind_ok]
      rfl
    rw [hc, bind_ok]
    rfl
  unfold value.decode.slot_of
  rw [pools_eq hst, bind_ok]
  try simp only [uncurry_apply_pair]
  rw [hslot, bind_ok]
  simp only [with_store_self hst]

/-- Hence the conclusion of `slot_of_complete` fails there, with its hypotheses holding. -/
theorem po_slot_of_complete_fails {p : Parser} {sc P} (hst : p.store = .Text sc P) (start : Std.Usize)
    (key : Str) (s : String) (x : value.Value) (v : alloc.vec.Vec Entry) (hv : v.val = [(s, x)])
    (hne : utf8 s ≠ key.val) (htake : (utf8 s).take Usize.max = key.val) :
    ((some ⟨.Small v⟩ : Option (map.Map String value.Value)) = none →
      start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val) ∧ Absent key.val (P.entries.val.drop start.val)) ∧
    (∀ m, (some ⟨.Small v⟩ : Option (map.Map String value.Value)) = some m → Absent key.val (mapEntries m)) ∧
    ¬ ∃ slot, value.decode.slot_of p start (some ⟨.Small v⟩) key = ok (.Ok (some slot), p) := by
  obtain ⟨ha, he⟩ := po_slot_of_counterexample hst start key s x v hv hne htake
  refine ⟨fun h => absurd h (by simp), fun m h => by rw [← Option.some.inj h]; exact ha, ?_⟩
  rintro ⟨slot, h⟩
  rw [he] at h
  simp at h


theorem po_utf8_replicate_a (n : Nat) :
    utf8 (String.ofList (List.replicate n 'a')) = List.replicate n 97#u8 := by
  simp only [utf8, String.toByteArray_ofList, List.utf8Encode, List.toList_data_toByteArray]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.map_append, ih, List.replicate_succ]
    rfl

/-- The witnesses: a key of `usize::MAX + 1` octets `a`, and a probe of `usize::MAX` of them. -/
theorem po_slot_of_complete_refuted {p : Parser} {sc P} (hst : p.store = .Text sc P) (start : Std.Usize)
    (x : value.Value) :
    ∃ (key : Str) (large : Option (map.Map String value.Value)),
    (large = none → start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val) ∧ Absent key.val (P.entries.val.drop start.val)) ∧
    (∀ m, large = some m → Absent key.val (mapEntries m)) ∧
    ¬ ∃ slot, value.decode.slot_of p start large key = ok (.Ok (some slot), p) := by
  let s := String.ofList (List.replicate (Usize.max + 1) 'a')
  let key : Str := Slice.from (List.replicate Usize.max 97#u8) (by simp)
  let v : alloc.vec.Vec Entry := alloc.vec.Vec.from [(s, x)] (by simp; scalar_tac)
  have hs : utf8 s = List.replicate (Usize.max + 1) 97#u8 := po_utf8_replicate_a _
  have hk : key.val = List.replicate Usize.max 97#u8 := Slice.from_val _ _
  have hv : v.val = [(s, x)] := alloc.vec.Vec.from_val _ _
  have hne : utf8 s ≠ key.val := by
    intro h
    have := congrArg List.length h
    rw [hs, hk] at this
    simp at this
  have htake : (utf8 s).take Usize.max = key.val := by
    rw [hs, hk, List.take_replicate]
    congr 1
    omega
  exact ⟨key, _, po_slot_of_complete_fails hst start key s x v hv hne htake⟩


-- H2
theorem close_array_complete {p : Parser} {sc P} (hst : p.store = .Text sc P) {start : Std.Usize}
    {outer : Bool} (hle : start.val ≤ P.values.val.length) :
    ∃ v P', value.decode.close_array p start outer = ok (.Ok v, { p with store := .Text sc P' }) := by
  obtain ⟨v, P', h⟩ := po_close_array_in_ok P start outer hle
  refine ⟨v, P', ?_⟩
  unfold value.decode.close_array
  rw [pools_eq hst, bind_ok]
  try simp only [uncurry_apply_pair, ↓reduceIte]
  rw [h, bind_ok]
  rfl

theorem close_object_complete {p : Parser} {sc P} (hst : p.store = .Text sc P) {start : Std.Usize}
    {large : Option (map.Map String value.Value)} {outer : Bool}
    (hn : large = none → start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val)) :
    ∃ v P', value.decode.close_object p start large outer = ok (.Ok v, { p with store := .Text sc P' }) := by
  obtain ⟨v, P', h⟩ := po_close_object_in_ok P start large outer hn
  refine ⟨v, P', ?_⟩
  unfold value.decode.close_object
  rw [pools_eq hst, bind_ok]
  try simp only [uncurry_apply_pair, ↓reduceIte]
  rw [h, bind_ok]
  rfl

theorem slot_of_complete {p : Parser} {sc P} (hst : p.store = .Text sc P) {start : Std.Usize}
    {large : Option (map.Map String value.Value)} {key : Str}
    (hn : large = none → start.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop start.val) ∧
      Fit (P.entries.val.drop start.val) ∧ Absent key.val (P.entries.val.drop start.val))
    (hm : ∀ m, large = some m → Absent key.val (mapEntries m))
    (hfm : ∀ m, large = some m → Fit (mapEntries m)) :
    ∃ slot, value.decode.slot_of p start large key = ok (.Ok (some slot), p) ∧
      (large = none → slot.val = ((P.entries.val.drop start.val).takeWhile (ltB key.val)).length) :=
  po_slot_of_complete_fit hst hn hm hfm

theorem attach_complete {frames : Frames} {p : Parser} {sc P} (hst : p.store = .Text sc P)
    (hinv : stack.Inv frames) {F : value.decode.Building}
    (hlast : (stack.toList frames).getLast? = some F) (item : value.Value)
    (hF : match F with
      | .Array _ _ => P.values.val.length + 1 ≤ Usize.max
      | .Object _ _ _ key slot start large => ∃ k, key = some k ∧ (utf8 k).length ≤ Usize.max ∧
          start.val ≤ P.entries.val.length ∧ P.entries.val.length + 1 ≤ Usize.max ∧
          (large = none → Sorted (P.entries.val.drop start.val) ∧ Fit (P.entries.val.drop start.val) ∧
            Absent (utf8 k) (P.entries.val.drop start.val) ∧
            slot.val = ((P.entries.val.drop start.val).takeWhile (ltB (utf8 k))).length) ∧
          (∀ m, large = some m → Absent (utf8 k) (mapEntries m) ∧ Fit (mapEntries m))) :
    ∃ frames' P', value.decode.attach frames p item = ok (.Ok (), frames', { p with store := .Text sc P' }) ∧
      stack.Inv frames' ∧ frames'.depth = frames.depth := by
  obtain ⟨frames', P', h, hi, hd⟩ := po_attach_to_ok P hinv hlast item hF
  refine ⟨frames', P', ?_, hi, hd⟩
  unfold value.decode.attach
  rw [pools_eq hst, bind_ok]
  try simp only [uncurry_apply_pair, ↓reduceIte]
  rw [h, bind_ok]
  rfl

end json.read
