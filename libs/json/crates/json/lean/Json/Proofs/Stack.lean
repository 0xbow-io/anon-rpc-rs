/-
The frame stack of `src/stack.rs`, proven on the extracted code for every frame type, every
`INLINE` and the production bound `DEPTH_MAX` = 127: the stack holds exactly the frames pushed
and not yet popped, in order, and refuses the push past its bound.
-/
module
public import Aeneas
public import Json.Funs
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result

namespace json.stack

variable {T : Type} {INLINE : Std.Usize}

/-- The open frames, bottom first: the occupied inline slots, then the spilled frames. -/
def toList (s : Stack T INLINE) : List T :=
  (s.inline.val.take s.depth.val).filterMap id ++ s.spill.val

/-- What every reachable stack satisfies: at most 127 open frames, inline slot `i` occupied
exactly below the depth, and the spill holding the frames past the inline ones. -/
def Inv (s : Stack T INLINE) : Prop :=
  s.depth.val ≤ 127 ∧
  (∀ i (h : i < s.inline.val.length), (s.inline.val[i]).isSome ↔ i < s.depth.val) ∧
  s.spill.val.length = s.depth.val - INLINE.val

theorem depth_max_eq : stack.DEPTH_MAX = ok 127#u16 := by
  unfold stack.DEPTH_MAX stack.RECURSION_LIMIT; rfl

/-- `is_full` holds exactly at the bound. -/
theorem is_full_spec (s : Stack T INLINE) :
    Stack.is_full s ⦃ b => b = decide (s.depth.val = 127) ⦄ := by
  unfold Stack.is_full; rw [depth_max_eq]; simp [UScalar.eq_equiv]


theorem take_set_filterMap (l : List (Option T)) (d : Nat) (x : T) (hd : d < l.length) :
    ((l.set d (some x)).take (d + 1)).filterMap id = (l.take d).filterMap id ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl d)]
  simp [List.getElem?_set_self hd]

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih => cases i <;> simp_all [List.set_opt]

theorem set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih => cases i <;> simp_all [List.set_opt]

/-- Below the bound, `push` appends the frame. -/
theorem push_spec (s : Stack T INLINE) (x : T) (h : Inv s) (hd : s.depth.val < 127) :
    Stack.push s x ⦃ s' => Inv s' ∧ toList s' = toList s ++ [x] ∧ s'.depth.val = s.depth.val + 1 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Stack.push
  rw [depth_max_eq]
  have hlen : s.inline.val.length = INLINE.val := by simp
  simp only [massert, lift, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut]
  generalize hix : core.convert.num.FromUsizeU16.from s.depth = ix
  have hixv : ix.val = s.depth.val := by rw [← hix]; exact core.convert.num.FromUsizeU16.from_val_eq _
  by_cases hi : s.depth.val < INLINE.val
  · have hsome : (s.inline.val[s.depth.val]'(by omega)) = none := by
      have := (h2 s.depth.val (by omega)).not.mpr (by omega)
      simpa using this
    have hsp : s.spill.val = [] := by
      apply List.eq_nil_of_length_eq_zero; omega
    simp [Array.to_slice, hixv, hd]
    rw [List.getElem?_eq_getElem (by omega : s.depth.val < s.inline.val.length), hsome]
    simp only [ite_true]
    step as ⟨b1, hb1⟩
    have hb : b1 = true := by simp [hsp] at hb1; simpa using hb1
    simp only [hb, ite_true]
    step as ⟨i1, hi1⟩
    simp [Inv, toList, Slice.set_opt_val_eq, set_opt_some, hixv, hi1, hsp]
    refine ⟨hd, ?_, by omega, take_set_filterMap _ _ _ (by omega)⟩
    intro i hi'
    rw [List.getElem_set]
    split
    · simp; omega
    · rw [h2 i (by omega)]; omega
  · simp [Array.to_slice, hixv, hd]
    rw [List.getElem?_eq_none (by omega : s.inline.val.length ≤ s.depth.val)]
    step as ⟨lv, hlv⟩
    have hle : lv = ix := by
      apply UScalar.eq_of_val_eq; simp at hlv; omega
    simp only [hle, ite_true]
    step as ⟨v, hv⟩
    step as ⟨i2, hi2⟩
    simp [Inv, toList, Slice.set_opt_val_eq, set_opt_none, hi2, hv]
    have htk : ∀ n, INLINE.val ≤ n → s.inline.val.take n = s.inline.val :=
      fun n hn => List.take_of_length_le (by omega)
    refine ⟨by omega, ?_, by omega, ?_⟩
    · intro i hi'
      rw [h2 i (by omega)]; omega
    · rw [htk _ (by omega), htk _ (by omega)]

/-- At the bound, `push` fails its assertion: the Rust code panics. -/
theorem push_full (s : Stack T INLINE) (x : T) (hd : 127 ≤ s.depth.val) :
    Stack.push s x = fail .assertionFailure := by
  unfold Stack.push
  rw [depth_max_eq]
  have : ¬ s.depth.val < 127 := by omega
  simp [massert, this]

/-- A new stack is empty. -/
theorem default_spec :
    Stack.Insts.CoreDefaultDefault.default T INLINE ⦃ s => Inv s ∧ toList s = [] ∧ s.depth.val = 0 ⦄ := by
  unfold Stack.Insts.CoreDefaultDefault.default
  step with core.array.from_fn.spec_stateless (post := fun _ r => r.1 = none ∧ r.2 = ()) as ⟨a, ha⟩
  · intro i _; simp [stack.DefaultStack.default.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut]
  refine ⟨⟨by simp, ?_, by simp⟩, by simp [toList], by simp⟩
  intro i hi
  simp [ha i hi]

theorem take_set_none_filterMap (l : List (Option T)) (d : Nat) :
    ((l.set d none).take d).filterMap id = (l.take d).filterMap id := by
  rw [List.take_set_of_le (Nat.le_refl d)]

/-- `pop` returns the last frame (`None` when empty) and removes it. -/
theorem pop_spec (s : Stack T INLINE) (h : Inv s) :
    Stack.pop s ⦃ r => Inv r.2 ∧ r.1 = (toList s).getLast? ∧ toList r.2 = (toList s).dropLast ∧
      r.2.depth.val = s.depth.val - 1 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen : s.inline.val.length = INLINE.val := by simp
  unfold Stack.pop
  by_cases h0 : s.depth = 0#u16
  · have h0v : s.depth.val = 0 := by simp [h0]
    have hsp : s.spill.val = [] := by apply List.eq_nil_of_length_eq_zero; omega
    simp [h0, toList, Inv, hsp]
    intro i hi; have := h2 i (by omega); simp_all
  · have hpos : 0 < s.depth.val := by
      rcases Nat.eq_zero_or_pos s.depth.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simp [h])) h0
      · exact h
    simp only [h0, ite_false]
    step as ⟨top, htop⟩
    simp only [massert, lift, Array.to_slice_mut, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut]
    generalize hix : core.convert.num.FromUsizeU16.from top = ix
    have hixv : ix.val = top.val := by rw [← hix]; exact core.convert.num.FromUsizeU16.from_val_eq _
    by_cases hi : top.val < INLINE.val
    · obtain ⟨f, hf⟩ : ∃ f, s.inline.val[top.val]'(by omega) = some f := by
        have := (h2 top.val (by omega)).mpr (by omega)
        exact Option.isSome_iff_exists.mp this
      have hsp : s.spill.val = [] := by
        apply List.eq_nil_of_length_eq_zero; omega
      simp [Array.to_slice, hixv]
      rw [List.getElem?_eq_getElem (by omega : top.val < s.inline.val.length), hf]
      simp
      step as ⟨b, hb⟩
      have hbt : b = true := by simp [hsp] at hb; simpa using hb
      simp only [hbt, ite_true]
      have htake : s.inline.val.take s.depth.val = s.inline.val.take top.val ++ [some f] := by
        have : s.depth.val = top.val + 1 := by omega
        rw [this, List.take_add_one, List.getElem?_eq_getElem (by omega), hf]; rfl
      simp [Inv, toList, Slice.set_opt_val_eq, set_opt_some, hixv, hsp, htake]
      refine ⟨by omega, ?_, by omega, take_set_none_filterMap _ _, by omega⟩
      intro i hi'
      rw [List.getElem_set]
      split
      · simp; omega
      · rw [h2 i (by omega)]; omega
    · simp [Array.to_slice, hixv]
      rw [List.getElem?_eq_none (by omega : s.inline.val.length ≤ top.val)]
      step as ⟨lv, hlv⟩
      step as ⟨rv, hrv⟩
      have hle : lv = rv := by
        apply UScalar.eq_of_val_eq; simp at hlv; omega
      simp only [hle, ite_true]
      obtain ⟨pre, g, hpre⟩ : ∃ pre g, s.spill.val = pre ++ [g] := by
        have hne : s.spill.val ≠ [] := by intro h; simp [h] at h3; omega
        exact ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
      simp [alloc.vec.Vec.pop, hpre]
      have htk : ∀ n, INLINE.val ≤ n → s.inline.val.take n = s.inline.val :=
        fun n hn => List.take_of_length_le (by omega)
      have h3' : pre.length + 1 = s.depth.val - INLINE.val := by rw [← h3, hpre]; simp
      simp [Inv, toList, Slice.set_opt_val_eq, set_opt_none, hpre, htk _ (by omega : INLINE.val ≤ top.val),
        htk _ (by omega : INLINE.val ≤ s.depth.val)]
      refine ⟨by omega, ?_, by omega, by omega⟩
      intro i hi'
      rw [h2 i (by omega)]; omega

/-- `last_mut` lends the last frame (`None` when empty); writing `y` back replaces that frame
and nothing else. -/
theorem last_mut_spec (s : Stack T INLINE) (h : Inv s) :
    Stack.last_mut s ⦃ r => r.1 = (toList s).getLast? ∧
      ∀ y : T, Inv (r.2 (some y)) ∧
        toList (r.2 (some y)) = (toList s).dropLast ++ (r.1.map (fun _ => y)).toList ∧
        (r.2 (some y)).depth = s.depth ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen : s.inline.val.length = INLINE.val := by simp
  unfold Stack.last_mut
  by_cases h0 : s.depth = 0#u16
  · have h0v : s.depth.val = 0 := by simp [h0]
    have hsp : s.spill.val = [] := by apply List.eq_nil_of_length_eq_zero; omega
    simp [h0, toList, Inv, hsp]
    intro _ i hi; have := h2 i (by omega); simp_all
  · have hpos : 0 < s.depth.val := by
      rcases Nat.eq_zero_or_pos s.depth.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simp [h])) h0
      · exact h
    simp only [h0, ite_false]
    step as ⟨top, htop⟩
    simp only [lift, Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut]
    generalize hix : core.convert.num.FromUsizeU16.from top = ix
    have hixv : ix.val = top.val := by rw [← hix]; exact core.convert.num.FromUsizeU16.from_val_eq _
    have htk : ∀ n, INLINE.val ≤ n → s.inline.val.take n = s.inline.val :=
      fun n hn => List.take_of_length_le (by omega)
    by_cases hi : top.val < INLINE.val
    · obtain ⟨f, hf⟩ : ∃ f, s.inline.val[top.val]'(by omega) = some f := by
        have := (h2 top.val (by omega)).mpr (by omega)
        exact Option.isSome_iff_exists.mp this
      have hsp : s.spill.val = [] := by
        apply List.eq_nil_of_length_eq_zero; omega
      have htake : s.inline.val.take s.depth.val = s.inline.val.take top.val ++ [some f] := by
        have : s.depth.val = top.val + 1 := by omega
        rw [this, List.take_add_one, List.getElem?_eq_getElem (by omega), hf]; rfl
      simp [Array.to_slice, hixv]
      rw [List.getElem?_eq_getElem (by omega : top.val < s.inline.val.length), hf]
      simp [Inv, toList, Slice.set_opt_val_eq, set_opt_some, hixv, hsp, htake]
      intro y
      have hd1 : s.depth.val = top.val + 1 := by omega
      refine ⟨h1, ?_, by omega, ?_⟩
      · intro i hi'
        rw [List.getElem_set]
        split
        · simp; omega
        · rw [h2 i (by omega)]
      · rw [hd1]; exact take_set_filterMap _ _ _ (by omega)
    · simp [Array.to_slice, hixv]
      rw [List.getElem?_eq_none (by omega : s.inline.val.length ≤ top.val)]
      dsimp only [alloc.vec.Vec.deref_mut]
      step as ⟨k, hk⟩
      obtain ⟨pre, g, hpre⟩ : ∃ pre g, s.spill.val = pre ++ [g] := by
        have hne : s.spill.val ≠ [] := by intro h; simp [h] at h3; omega
        exact ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
      have h3' : pre.length + 1 = s.depth.val - INLINE.val := by rw [← h3, hpre]; simp
      have hkv : k.val = pre.length := by omega
      have hsl : s.spill.slice.val = pre ++ [g] := by rw [← hpre]; rfl
      have hvs : ∀ sl : Slice T, (({ slice := sl } : alloc.vec.Vec T)).val = sl.val := fun _ => rfl
      simp [hsl, hvs, hkv, Inv, toList, Slice.set_opt_val_eq, set_opt_some, set_opt_none,
        htk _ (by omega : INLINE.val ≤ s.depth.val)]
      intro _
      exact ⟨h1, fun i hi' => h2 i (by omega), h3'⟩

theorem depth_getter (s : Stack T INLINE) : Stack.impl.depth s = ok s.depth := rfl

/-- `depth` counts the open frames. -/
theorem depth_spec (s : Stack T INLINE) (h : Inv s) : (toList s).length = s.depth.val := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen : s.inline.val.length = INLINE.val := by simp
  have hall : ∀ a ∈ s.inline.val.take s.depth.val, (id a).isSome := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_take, id]
    simp only [List.length_take] at hi
    exact (h2 i (by omega)).mpr (by omega)
  have := (List.filterMap_length_eq_length (f := id)).mpr hall
  simp only [toList, List.length_append, this, List.length_take, h3]
  omega

theorem spec_exists {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- One call on the stack. -/
inductive Op (T : Type) where
  | push (x : T)
  | pop

/-- The list a stack stands for under a sequence of calls: each pop's result and the final
list, or `none` when a push would pass the bound. -/
def model : List T → List (Op T) → Option (List (Option T) × List T)
  | l, [] => some ([], l)
  | l, .push x :: ops => if l.length < 127 then model (l ++ [x]) ops else none
  | l, .pop :: ops => (model l.dropLast ops).map (fun r => (l.getLast? :: r.1, r.2))

/-- The extracted `push` and `pop` applied in order, collecting each pop's result. -/
def run : Stack T INLINE → List (Op T) → Result (List (Option T) × Stack T INLINE)
  | s, [] => ok ([], s)
  | s, .push x :: ops => do
    let s ← Stack.push s x
    run s ops
  | s, .pop :: ops => do
    let (r, s) ← Stack.pop s
    let (outs, s) ← run s ops
    ok (r :: outs, s)

/-- Last in, first out: for every call sequence from every reachable stack, the stack returns
what the list model returns, or panics exactly when a push passes the bound. -/
theorem run_spec (ops : List (Op T)) : ∀ (s : Stack T INLINE), Inv s →
    match model (toList s) ops with
    | some (outs, l) => run s ops ⦃ r => r.1 = outs ∧ toList r.2 = l ∧ Inv r.2 ⦄
    | none => run s ops = fail .assertionFailure := by
  induction ops with
  | nil => intro s h; simp [model, run, h]
  | cons op ops ih =>
    intro s h
    cases op with
    | push x =>
      have hd := depth_spec s h
      by_cases hl : (toList s).length < 127
      · simp only [model, hl, ite_true]
        obtain ⟨s', hs', h1, h2, _⟩ := spec_exists (push_spec s x h (by omega))
        have := ih s' h1
        rw [h2] at this
        simpa [run, hs'] using this
      · simp only [model, hl, ite_false, run]
        rw [push_full s x (by omega)]; simp
    | pop =>
      obtain ⟨⟨r, s'⟩, hs', h1, h2, h3, _⟩ := spec_exists (pop_spec s h)
      have := ih s' h1
      rw [h3] at this
      simp only [model, run, hs']
      cases hm : model (toList s).dropLast ops with
      | none => simp only [hm] at this ⊢; simp [this]
      | some p =>
        obtain ⟨outs, l⟩ := p
        simp only [hm] at this ⊢
        obtain ⟨⟨o, s''⟩, hrun, h4, h5, h6⟩ := spec_exists this
        simp [hrun]
        exact ⟨h2, h4, h5, h6⟩

theorem model_pushes (xs : List T) : ∀ l : List T, l.length ≤ 127 →
    model l (xs.map .push) = if l.length + xs.length ≤ 127 then some ([], l ++ xs) else none := by
  induction xs with
  | nil => intro l hl; simp [model]; omega
  | cons x xs ih =>
    intro l hl
    simp only [List.map_cons, model]
    by_cases h1 : l.length < 127
    · simp only [h1, ↓reduceIte]
      rw [ih _ (by simp; omega)]
      simp only [List.length_append, List.length_cons, List.append_assoc, List.singleton_append]
      congr 1; simp; omega
    · have h2 : ¬ l.length + (x :: xs).length ≤ 127 := by simp; omega
      simp only [h1, h2, ↓reduceIte]

/-- From a new stack, up to 127 pushes succeed and the stack is full exactly after the 127th. -/
theorem fills_at_exactly_its_bound (xs : List T) (hx : xs.length ≤ 127) :
    (do let s ← Stack.Insts.CoreDefaultDefault.default T INLINE; run s (xs.map .push)) ⦃ r =>
      Inv r.2 ∧ toList r.2 = xs ∧ r.2.depth.val = xs.length ∧
      Stack.is_full r.2 = ok (decide (xs.length = 127)) ⦄ := by
  obtain ⟨s, hs, h1, h2, h3⟩ := spec_exists (default_spec (T := T) (INLINE := INLINE))
  have := run_spec (xs.map .push) s h1
  rw [h2, model_pushes _ _ (by simp)] at this
  simp only [List.length_nil, Nat.zero_add, hx, ite_true, List.nil_append] at this
  obtain ⟨⟨o, s'⟩, hr, -, h4, h5⟩ := spec_exists this
  have hd := depth_spec s' h5
  simp only [hs, hr, WP.spec_ok, Std.bind_ok]
  refine ⟨h5, h4, by rw [← hd, h4], ?_⟩
  obtain ⟨b, hb, hb'⟩ := spec_exists (is_full_spec s')
  rw [hb, hb']; simp only [← hd, h4]

/-- From a new stack, a 128th push panics. -/
theorem refuses_the_push_past_its_bound (xs : List T) (hx : 127 < xs.length) :
    (do let s ← Stack.Insts.CoreDefaultDefault.default T INLINE; run s (xs.map .push)) =
      fail .assertionFailure := by
  obtain ⟨s, hs, h1, h2, h3⟩ := spec_exists (default_spec (T := T) (INLINE := INLINE))
  have := run_spec (xs.map .push) s h1
  rw [h2, model_pushes _ _ (by simp)] at this
  have hn : ¬ ([] : List T).length + xs.length ≤ 127 := by simp; omega
  simp only [hn, ite_false] at this
  simp [hs, this]

end json.stack
