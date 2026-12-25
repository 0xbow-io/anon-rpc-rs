/-
`framing` on the extracted code. `framing_spec`: for every response head whose minor version is
0 or 1 (the head parser gives no other), `framing` is `Http1.Framing.framing` (RFC 9112 6.3 and
9.3) over the head's status, minor version and field lines (`fieldList`), and whether the
request was HEAD. It never fails, and its refusal is the specification's.
-/
import Http1.Proofs.Chunked
import Http1.Proofs.Fields
import Http1.Spec.Framing
open Aeneas Aeneas.Std Result

namespace http1

open Http1.Framing

/-- A head's field lines as octet values. -/
def head.ResponseHead.fieldNats (h : head.ResponseHead) : FieldLine :=
  h.fieldList.map fun f => (vals f.1, vals f.2)

namespace frame

/-! ## Lists -/

theorem vals_length (l : List Std.U8) : (vals l).length = l.length := by simp [vals]

theorem vals_getElem? (l : List Std.U8) (i : Nat) : (vals l)[i]? = l[i]?.map (·.val) := by
  simp [vals]

theorem dropWhile_of_all {p : Nat → Bool} {a : List Nat} (l : List Nat) (h : ∀ x ∈ a, p x) :
    (a ++ l).dropWhile p = l.dropWhile p := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, List.dropWhile_cons, h x (by simp), ite_true]
    exact ih (fun y hy => h y (by simp [hy]))

theorem dropWhile_of_head {p : Nat → Bool} {x : Nat} (l : List Nat) (h : p x = false) :
    (x :: l).dropWhile p = x :: l := by
  simp [List.dropWhile_cons, h]

theorem drop_vals {l : List Std.U8} {i : Nat} {x : Std.U8} (h : l[i]? = some x) :
    (vals l).drop i = x.val :: (vals l).drop (i + 1) := by
  have hi : i < (vals l).length := by
    rw [vals_length]; exact (List.getElem?_eq_some_iff.mp h).1
  rw [List.drop_eq_getElem_cons hi]
  simp [vals, (List.getElem?_eq_some_iff.mp h).2]

theorem get_some {α : Type} {l : List α} {i : Nat} (h : i < l.length) : ∃ x, l[i]? = some x :=
  ⟨l[i], by simp [h]⟩

/-! ## Loops over the octets of a slice -/

/-- A loop that checks each octet from `i` on with `P`: whether all pass. -/
theorem all_loop {body : Std.Usize → Result (ControlFlow Std.Usize Bool)} (s : Slice Std.U8)
    (P : Nat → Bool)
    (hb : ∀ i : Std.Usize, i.val ≤ s.length → body i ⦃ r => match r with
      | .done b => (b = true ∧ i.val = s.length) ∨
          (b = false ∧ ∃ x, s.val[i.val]? = some x ∧ P x.val = false)
      | .cont j => j.val = i.val + 1 ∧ ∃ x, s.val[i.val]? = some x ∧ P x.val = true ⦄)
    (i : Std.Usize) (hi : i.val ≤ s.length) :
    loop body i ⦃ r => r = ((vals s.val).drop i.val).all P ⦄ := by
  apply loop.spec_decr_nat (fun j : Std.Usize => s.length - j.val)
    (fun j => j.val ≤ s.length ∧ ((vals s.val).drop i.val).all P = ((vals s.val).drop j.val).all P)
  · rintro j ⟨hj, he⟩
    apply WP.spec_mono (hb j hj)
    rintro (k | b) h
    · obtain ⟨hk, x, hx, hp⟩ := h
      have hlt : j.val < s.length := (List.getElem?_eq_some_iff.mp hx).1
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [he, drop_vals hx, hk]; simp [hp]
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, x, hx, hp⟩
      · rw [he, h]; simp [vals, Slice.length]
      · rw [he, drop_vals hx]; simp [hp]
  · exact ⟨hi, rfl⟩

/-- An element of the list is the octets between OWS runs whose ends are no OWS. -/
theorem trim_eq (a m c : List Nat) (ha : ∀ x ∈ a, isOws x) (hc : ∀ x ∈ c, isOws x)
    (hm : m = [] ∨ (∃ x t, m = x :: t ∧ isOws x = false) ∧
      (∃ y t, m = t ++ [y] ∧ isOws y = false)) :
    trim (a ++ m ++ c) = m := by
  unfold trim
  rcases hm with rfl | ⟨⟨x, t, rfl, hx⟩, ⟨y, s, hy, hy'⟩⟩
  · rw [List.append_nil, dropWhile_of_all _ ha, ← List.append_nil c, dropWhile_of_all _ hc]
    rfl
  · rw [List.append_assoc, dropWhile_of_all _ ha, List.cons_append, dropWhile_of_head _ hx,
      ← List.cons_append, hy, List.reverse_append, List.reverse_append,
      dropWhile_of_all _ (by simpa using hc)]
    simp [hy']

/-- The elements of a list whose first element ends at a comma or at the list's end. -/
theorem items_append (s rest : List Nat) (hs : ∀ x ∈ s, x ≠ 44) :
    items (s ++ rest) = match rest with
      | [] => [s]
      | b :: r => if b = 44 then s :: items r else items (s ++ rest) := by
  induction s with
  | nil =>
    cases rest with
    | nil => rfl
    | cons b r => by_cases hb : b = 44 <;> simp [items, hb]
  | cons x s ih =>
    have hx : x ≠ 44 := hs x (by simp)
    have ih := ih (fun y hy => hs y (by simp [hy]))
    cases rest with
    | nil => simp only [List.append_nil] at ih ⊢; simp [items, hx, ih]
    | cons b r =>
      by_cases hb : b = 44
      · simp only [hb, ite_true] at ih ⊢
        simp [items, hx, ih]
      · simp [hb]

theorem items_comma (s r : List Nat) (hs : ∀ x ∈ s, x ≠ 44) :
    items (s ++ 44 :: r) = s :: items r := by
  simpa using items_append s (44 :: r) hs

theorem items_last (s : List Nat) (hs : ∀ x ∈ s, x ≠ 44) : items s = [s] := by
  simpa using items_append s [] hs

theorem items_ne_nil (l : List Nat) : items l ≠ [] := by
  cases l with
  | nil => simp [items]
  | cons b bs => unfold items; split_ifs <;> simp; split <;> simp


/-- The octets from `i` to `j`. -/
def sl (l : List Nat) (i j : Nat) : List Nat := (l.drop i).take (j - i)

theorem sl_append (l : List Nat) {i k j : Nat} (h1 : i ≤ k) (h2 : k ≤ j) :
    sl l i j = sl l i k ++ sl l k j := by
  unfold sl
  obtain ⟨a, rfl⟩ : ∃ a, k = i + a := ⟨k - i, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = i + a + b := ⟨j - (i + a), by omega⟩
  simp only [show i + a + b - i = a + b by omega, show i + a - i = a by omega,
    show i + a + b - (i + a) = b by omega, List.take_add, List.drop_drop]

theorem drop_sl (l : List Nat) {i j : Nat} (h1 : i ≤ j) :
    l.drop i = sl l i j ++ l.drop j := by
  unfold sl
  conv_lhs => rw [← List.take_append_drop (j - i) (l.drop i)]
  rw [List.drop_drop]; congr 2; omega

theorem sl_one (l : List Nat) {k x : Nat} (h : l[k]? = some x) : sl l k (k + 1) = [x] := by
  unfold sl
  rw [show k + 1 - k = 1 by omega, List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
  simp [(List.getElem?_eq_some_iff.mp h).2]

theorem sl_empty (l : List Nat) (i : Nat) : sl l i i = [] := by simp [sl]

theorem mem_sl {l : List Nat} {i j x : Nat} (h : x ∈ sl l i j) :
    ∃ k, i ≤ k ∧ k < j ∧ l[k]? = some x := by
  unfold sl at h
  obtain ⟨n, hn, hx⟩ := List.getElem_of_mem h
  simp only [List.getElem_take, List.getElem_drop] at hx
  simp only [List.length_take, List.length_drop] at hn
  exact ⟨i + n, by omega, by omega, by simp [← hx]⟩

theorem all_sl {l : List Nat} {i j : Nat} {p : Nat → Prop}
    (h : ∀ k, i ≤ k → k < j → ∀ x, l[k]? = some x → p x) : ∀ x ∈ sl l i j, p x := by
  intro x hx
  obtain ⟨k, h1, h2, h3⟩ := mem_sl hx
  exact h k h1 h2 x h3

theorem sl_cons (l : List Nat) {i j x : Nat} (hij : i < j) (h : l[i]? = some x) :
    sl l i j = x :: sl l (i + 1) j := by
  rw [sl_append l (Nat.le_succ i) hij, sl_one l h]; rfl

theorem sl_snoc (l : List Nat) {i j x : Nat} (hij : i < j) (h : l[j - 1]? = some x) :
    sl l i j = sl l i (j - 1) ++ [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [sl_append l (show i ≤ m by omega) (Nat.le_succ m), sl_one l h]

theorem slice_vals (l : List Std.U8) (i j : Nat) : vals (l.slice i j) = sl (vals l) i j := by
  simp [List.slice, sl, vals, List.map_take, List.map_drop]

theorem drop_vals_len (l : List Std.U8) : (vals l).drop l.length = [] := by simp [vals]


theorem vals_get {l : List Std.U8} {i : Nat} {b : Std.U8} (h : some b = l[i]?) :
    (vals l)[i]? = some b.val := by rw [vals_getElem?, ← h]; rfl

theorem u8_ne {b : Std.U8} {n : Nat} {m : Std.U8} (hm : m.val = n) (h : ¬ b = m) : b.val ≠ n :=
  fun e => h (UScalar.eq_of_val_eq (by rw [e, hm]))

theorem item_end_spec (value : Slice Std.U8) (start : Std.Usize) (h : start.val ≤ value.length) :
    framing.item_end value start ⦃ e => start.val ≤ e.val ∧ e.val ≤ value.length ∧
      (∀ k, start.val ≤ k → k < e.val → ∀ x, (vals value.val)[k]? = some x → x ≠ 44) ∧
      (e.val = value.length ∨ (vals value.val)[e.val]? = some 44) ⦄ := by
  unfold framing.item_end framing.item_end_loop
  apply loop.spec_decr_nat (fun j : Std.Usize => value.length - j.val)
    (fun j => start.val ≤ j.val ∧ j.val ≤ value.length ∧
      ∀ k, start.val ≤ k → k < j.val → ∀ x, (vals value.val)[k]? = some x → x ≠ 44)
  · rintro j ⟨h1, h2, h3⟩
    unfold framing.item_end_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro o ho
    rcases o with _ | b
    · simp only [WP.spec_ok]
      have := List.getElem?_eq_none_iff.mp ho.symm
      exact ⟨h1, h2, h3, Or.inl (by simp only [Slice.length] at h2 ⊢; omega)⟩
    · have hlt : j.val < value.length := (List.getElem?_eq_some_iff.mp ho.symm).1
      have hv := vals_get ho
      simp only
      split_ifs with hb
      · simp only [WP.spec_ok]
        exact ⟨h1, h2, h3, Or.inr (by rw [hv, hb]; rfl)⟩
      · step as ⟨at1, hat1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro k hk1 hk2 x hx
        rcases Nat.lt_or_ge k j.val with hk | hk
        · exact h3 k hk1 hk x hx
        · have : k = j.val := by omega
          subst this; rw [hv] at hx; cases hx
          exact u8_ne rfl hb
  · exact ⟨le_refl _, h, fun k h1 h2 => by omega⟩

@[step] theorem is_ows_spec (b : Std.U8) : framing.is_ows b ⦃ r => r = isOws b.val ⦄ := by
  unfold framing.is_ows isOws
  split_ifs with h
  · simp [WP.spec_ok, h]
  · have := u8_ne rfl h
    simp only [WP.spec_ok]
    by_cases h9 : b = 9#u8
    · simp [h9]
    · have := u8_ne rfl h9
      simp_all

@[step] theorem ows_at_spec (value : Slice Std.U8) (i : Std.Usize) :
    framing.ows_at value i ⦃ b => b = ((vals value.val)[i.val]?.map isOws).getD false ⦄ := by
  unfold framing.ows_at
  apply WP.spec_bind (get_at_spec _ _)
  intro o ho
  rcases o with _ | b
  · simp [WP.spec_ok, vals_getElem?, ← ho]
  · simp only
    apply WP.spec_mono (is_ows_spec b)
    intro r hr; rw [vals_get ho, hr]; rfl

/-- Every octet from `i` to `j` (exclusive) passes `p`. -/
def AllIn (V : List Nat) (i j : Nat) (p : Nat → Bool) : Prop :=
  ∀ k, i ≤ k → k < j → ∀ x, V[k]? = some x → p x

theorem allIn_sl {V : List Nat} {i j : Nat} {p : Nat → Bool} (h : AllIn V i j p) :
    ∀ x ∈ sl V i j, p x := all_sl h

theorem trim0_spec (value : Slice Std.U8) (start stop : Std.Usize) (h1 : start.val ≤ stop.val)
    (h2 : stop.val ≤ value.length) :
    framing.trim_ows_loop0 value stop start ⦃ first => start.val ≤ first.val ∧
      first.val ≤ stop.val ∧ AllIn (vals value.val) start.val first.val isOws ∧
      (first.val = stop.val ∨ ∃ x, (vals value.val)[first.val]? = some x ∧ isOws x = false) ⦄ := by
  unfold framing.trim_ows_loop0
  apply loop.spec_decr_nat (fun j : Std.Usize => stop.val - j.val)
    (fun j => start.val ≤ j.val ∧ j.val ≤ stop.val ∧ AllIn (vals value.val) start.val j.val isOws)
  · rintro j ⟨g1, g2, g3⟩
    unfold framing.trim_ows_loop0.body
    split_ifs with hlt
    · have hlt' : j.val < stop.val := by scalar_tac
      obtain ⟨x, hx⟩ := get_some (show j.val < (vals value.val).length by
        rw [vals_length]; simp only [Slice.length] at h2; omega)
      apply WP.spec_bind (ows_at_spec _ _)
      intro b hb
      rw [hx] at hb
      simp only [Option.map_some, Option.getD_some] at hb
      subst hb
      split_ifs with hw
      · step as ⟨at1, hat1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro k k1 k2 y hy
        rcases Nat.lt_or_ge k j.val with hk | hk
        · exact g3 k k1 hk y hy
        · have : k = j.val := by omega
          subst this; rw [hx] at hy; cases hy; exact hw
      · simp only [WP.spec_ok]
        exact ⟨g1, g2, g3, Or.inr ⟨x, hx, by simpa using hw⟩⟩
    · simp only [WP.spec_ok]
      exact ⟨g1, g2, g3, Or.inl (by scalar_tac)⟩
  · exact ⟨le_refl _, h1, fun k a b => by omega⟩

theorem trim1_spec (value : Slice Std.U8) (first stop : Std.Usize) (h1 : first.val ≤ stop.val)
    (h2 : stop.val ≤ value.length) :
    framing.trim_ows_loop1 value first stop ⦃ last => first.val ≤ last.val ∧
      last.val ≤ stop.val ∧ AllIn (vals value.val) last.val stop.val isOws ∧
      (last.val = first.val ∨ ∃ x, (vals value.val)[last.val - 1]? = some x ∧
        isOws x = false) ⦄ := by
  unfold framing.trim_ows_loop1
  apply loop.spec_decr_nat (fun j : Std.Usize => j.val)
    (fun j => first.val ≤ j.val ∧ j.val ≤ stop.val ∧ AllIn (vals value.val) j.val stop.val isOws)
  · rintro j ⟨g1, g2, g3⟩
    unfold framing.trim_ows_loop1.body
    split_ifs with hlt
    · have hlt' : first.val < j.val := by scalar_tac
      step as ⟨i, hi⟩
      obtain ⟨x, hx⟩ := get_some (show i.val < (vals value.val).length by
        rw [vals_length]; simp only [Slice.length] at h2; omega)
      apply WP.spec_bind (ows_at_spec _ _)
      intro b hb
      rw [hx] at hb
      simp only [Option.map_some, Option.getD_some] at hb
      subst hb
      split_ifs with hw
      · simp only [WP.spec_ok]
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro k k1 k2 y hy
        rcases Nat.lt_or_ge k j.val with hk | hk
        · have : k = i.val := by omega
          subst this; rw [hx] at hy; cases hy; exact hw
        · exact g3 k hk k2 y hy
      · simp only [WP.spec_ok]
        exact ⟨g1, g2, g3, Or.inr ⟨x, by rw [← hi]; exact hx, by simpa using hw⟩⟩
    · simp only [WP.spec_ok]
      exact ⟨g1, g2, g3, Or.inl (by scalar_tac)⟩
  · exact ⟨h1, le_refl _, fun k a b => by omega⟩

/-- `s.get(a..b)` is the octets from `a` to `b`, where they lie in `s`. -/
theorem get_range_spec (s : Slice Std.U8) (a b : Std.Usize) (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := a, «end» := b } ⦃ o => ∃ t : Slice Std.U8, o = some t ∧
        vals t.val = sl (vals s.val) a.val b.val ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  have : a ≤ b ∧ b.val ≤ s.length := ⟨by scalar_tac, h2⟩
  simp only [this, and_self, ite_true, WP.spec_ok]
  exact ⟨_, rfl, by rw [Slice.from_val, slice_vals]⟩

theorem unwrap_some {T : Type} (inst : core.default.Default T) (x : T) :
    core.option.Option.unwrap_or_default inst (some x) = ok x := rfl

/-- `trim_ows` is the element between `start` and `stop` without its OWS. -/
theorem trim_ows_spec (value : Slice Std.U8) (start stop : Std.Usize) (h1 : start.val ≤ stop.val)
    (h2 : stop.val ≤ value.length) :
    framing.trim_ows value start stop ⦃ t =>
      vals t.val = trim (sl (vals value.val) start.val stop.val) ⦄ := by
  unfold framing.trim_ows
  apply WP.spec_bind (trim0_spec value start stop h1 h2)
  rintro first ⟨f1, f2, f3, f4⟩
  apply WP.spec_bind (trim1_spec value first stop f2 h2)
  rintro last ⟨l1, l2, l3, l4⟩
  apply WP.spec_bind (get_range_spec value first last l1 (by omega))
  rintro o ⟨t, rfl, ht⟩
  rw [unwrap_some]
  simp only [WP.spec_ok]
  rw [ht, sl_append _ f1 (show first.val ≤ stop.val by omega), sl_append _ l1 l2,
    ← List.append_assoc]
  symm
  apply trim_eq _ _ _ (allIn_sl f3) (allIn_sl l3)
  rcases Nat.eq_or_lt_of_le l1 with he | hlt
  · left; rw [he]; exact sl_empty _ _
  · right
    have hfs : first.val ≠ stop.val := by omega
    obtain ⟨x, hx, hx'⟩ := f4.resolve_left hfs
    obtain ⟨y, hy, hy'⟩ := l4.resolve_left (by omega)
    exact ⟨⟨x, _, sl_cons _ hlt hx, hx'⟩, ⟨y, _, sl_snoc _ hlt hy, hy'⟩⟩


@[step] theorem is_text_spec (value : Slice Std.U8) :
    framing.is_text value ⦃ b => b = readableValue (vals value.val) ⦄ := by
  unfold framing.is_text framing.is_text_loop
  apply WP.spec_mono (all_loop value isText _ 0#usize (by simp))
  · intro r hr; simpa [readableValue] using hr
  · intro i hi
    unfold framing.is_text_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro o ho
    rcases o with _ | byte
    · simp only [WP.spec_ok]
      refine Or.inl ⟨by simp, ?_⟩
      have := List.getElem?_eq_none_iff.mp ho.symm
      simp only [Slice.length] at hi ⊢; omega
    simp only
    have hlt : i.val < value.length := (List.getElem?_eq_some_iff.mp ho.symm).1
    split
    · simp only [bind_ok, ite_true]
      step*
      exact ⟨at1_post, _, ho.symm, by simp only [isText]; decide⟩
    · rename_i hn
      have hn' : byte.val ≠ 9 := fun e => hn (UScalar.eq_of_val_eq (by rw [e]; rfl))
      split_ifs with h1 h2 <;> simp only [bind_ok, ite_true, Bool.false_eq_true, ite_false]
      · step*
        exact ⟨at1_post, _, ho.symm, by simp [isText]; scalar_tac⟩
      all_goals
        simp only [WP.spec_ok]
        refine Or.inr ⟨by simp, byte, ho.symm, ?_⟩
        simp [isText, hn']
        scalar_tac

@[step] theorem lower_spec (x : Std.U8) :
    core.num.U8.to_ascii_lowercase x ⦃ y => y.val = lower x.val ⦄ := by
  unfold core.num.U8.to_ascii_lowercase lower
  split_ifs with h
  · have : x.val + 32 ≤ U8.max := by scalar_tac
    step*
  · simp [WP.spec_ok]

theorem eq_loop_spec (item lowercase : Slice Std.U8) (hlen : item.length = lowercase.length) :
    framing.eq_ignore_case_loop 0#usize item lowercase ⦃ b =>
      b = decide ((vals item.val).map lower = vals lowercase.val) ⦄ := by
  unfold framing.eq_ignore_case_loop
  have hl' : (vals item.val).length = (vals lowercase.val).length := by
    simp [vals_length]; exact hlen
  apply loop.spec_decr_nat (fun j : Std.Usize => item.length - j.val)
    (fun j => j.val ≤ item.length ∧ ∀ k, k < j.val → ∀ x y, (vals item.val)[k]? = some x →
      (vals lowercase.val)[k]? = some y → lower x = y)
  · rintro j ⟨g1, g2⟩
    unfold framing.eq_ignore_case_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro o ho
    rcases o with _ | b
    · simp only [WP.spec_ok]
      have hj : j.val = item.length := by
        have := List.getElem?_eq_none_iff.mp ho.symm
        simp only [Slice.length] at g1 ⊢; omega
      symm; rw [decide_eq_true_iff]
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_map]
      rcases Nat.lt_or_ge k j.val with hk | hk
      · obtain ⟨x, hx⟩ := get_some (show k < (vals item.val).length by
          rw [vals_length]; simp only [Slice.length] at hj; omega)
        obtain ⟨y, hy⟩ := get_some (show k < (vals lowercase.val).length by
          rw [← hl', vals_length]; simp only [Slice.length] at hj; omega)
        rw [hx, hy]; simp [g2 k hk x y hx hy]
      · have h1 : (vals item.val)[k]? = none := List.getElem?_eq_none_iff.mpr (by
          rw [vals_length]; simp only [Slice.length] at hj; omega)
        have h2 : (vals lowercase.val)[k]? = none := List.getElem?_eq_none_iff.mpr (by
          rw [← hl', vals_length]; simp only [Slice.length] at hj; omega)
        rw [h1, h2]; rfl
    · simp only
      have hlt : j.val < item.length := (List.getElem?_eq_some_iff.mp ho.symm).1
      obtain ⟨w, hw⟩ := get_some (show j.val < lowercase.val.length by
        simp only [Slice.length] at hlen hlt; omega)
      apply WP.spec_bind (get_at_spec _ _)
      intro o' ho'
      rw [hw] at ho'
      subst ho'
      simp only
      apply WP.spec_bind (lower_spec b)
      intro c hc
      split_ifs with he
      · step as ⟨at1, hat1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk x y hx hy
        rcases Nat.lt_or_ge k j.val with hk' | hk'
        · exact g2 k hk' x y hx hy
        · have : k = j.val := by omega
          subst this
          rw [vals_get ho] at hx; rw [vals_get hw.symm] at hy
          cases hx; cases hy; rw [← hc, he]
      · simp only [WP.spec_ok]
        symm; rw [decide_eq_false_iff_not]
        intro heq
        apply he
        apply UScalar.eq_of_val_eq
        have := congrArg (·[j.val]?) heq
        simp only [List.getElem?_map, vals_get ho, vals_get hw.symm, Option.map_some] at this
        rw [hc]; exact (Option.some.inj this).symm
  · exact ⟨by simp, fun k hk => by simp at hk⟩

@[step] theorem eq_ignore_case_spec (item lowercase : Slice Std.U8) :
    framing.eq_ignore_case item lowercase ⦃ b =>
      b = decide ((vals item.val).map lower = vals lowercase.val) ⦄ := by
  unfold framing.eq_ignore_case
  by_cases h : item.len = lowercase.len
  · have hlen : item.length = lowercase.length := by
      have := congrArg UScalar.val h; simpa using this
    simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact eq_loop_spec item lowercase hlen
  · simp only [bne_iff_ne.mpr h, ite_true, WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro heq
    apply h
    apply UScalar.eq_of_val_eq
    have := congrArg List.length heq
    simp only [List.length_map, vals_length] at this
    simpa [Slice.length] using this

theorem lit_val {n : Std.Usize} (l : List Std.U8) (h : l.length = n.val) :
    (Array.to_slice (Array.make n l h)).val = l := by
  simp only [Array.to_slice, Slice.from_val, Array.make_val]

theorem takeWhile_all {p : Nat → Bool} {a : List Nat} (b : List Nat) (h : ∀ x ∈ a, p x) :
    (a ++ b).takeWhile p = a ++ b.takeWhile p := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- The elements of the octets from `j` on: the one up to the comma at `e` (or the end), then the
rest. -/
theorem items_drop (V : List Nat) {j e : Nat} (hje : j ≤ e) (he : e ≤ V.length)
    (hnc : ∀ k, j ≤ k → k < e → ∀ x, V[k]? = some x → x ≠ 44) (hend : e = V.length ∨ V[e]? = some 44) :
    items (V.drop j) = sl V j e :: (if e < V.length then items (V.drop (e + 1)) else []) := by
  rw [drop_sl V hje]
  have hn : ∀ x ∈ sl V j e, x ≠ 44 := all_sl hnc
  rcases hend with rfl | h44
  · simp [items_last _ hn]
  · have hlt : e < V.length := (List.getElem?_eq_some_iff.mp h44).1
    rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp h44).2, items_comma _ _ hn]
    simp [hlt]

theorem lists_loop_spec (value token : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ value.length) :
    framing.lists_loop value token start ⦃ b => b = (items ((vals value.val).drop start.val)).any
      (fun i => (trim i).map lower = vals token.val) ⦄ := by
  unfold framing.lists_loop
  have hvl : (vals value.val).length = value.length := vals_length _
  apply loop.spec_decr_nat (fun j : Std.Usize => value.length - j.val)
    (fun j => j.val ≤ value.length ∧
      (items ((vals value.val).drop start.val)).any (fun i => (trim i).map lower = vals token.val) =
      (items ((vals value.val).drop j.val)).any (fun i => (trim i).map lower = vals token.val))
  · rintro j ⟨g1, g2⟩
    unfold framing.lists_loop.body
    apply WP.spec_bind (item_end_spec value j g1)
    rintro e ⟨e1, e2, e3, e4⟩
    apply WP.spec_bind (trim_ows_spec value j e e1 e2)
    intro s hs
    apply WP.spec_bind (eq_ignore_case_spec s token)
    intro b hb
    have hd := items_drop (vals value.val) e1 (by omega) e3 (by rw [hvl]; exact e4)
    rw [hvl] at hd
    rcases b with _ | _
    · simp only [Bool.false_eq_true, ite_false]
      split_ifs with hge
      · simp only [WP.spec_ok]
        have : ¬ e.val < value.length := by scalar_tac
        rw [g2, hd]
        simp only [this, ite_false, List.any_cons, List.any_nil, Bool.or_false, ← hs]
        rw [← hb]
      · have hlt : e.val < value.length := by scalar_tac
        step as ⟨s1, hs1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [g2, hd]
        simp only [hlt, ite_true, List.any_cons, ← hs, ← hb, hs1, Bool.false_or]
    · simp only [ite_true, WP.spec_ok]
      rw [g2, hd, List.any_cons, ← hs, ← hb]; rfl
  · exact ⟨h, rfl⟩

@[step] theorem lists_spec (value token : Slice Std.U8) :
    framing.lists value token ⦃ b => b = listsOption (vals value.val) (vals token.val) ⦄ := by
  unfold framing.lists listsOption
  apply WP.spec_bind (is_text_spec value)
  intro t ht
  split_ifs with h
  · apply WP.spec_mono (lists_loop_spec value token 0#usize (by simp))
    intro r hr; rw [hr, ← ht, h]; simp
  · simp only [WP.spec_ok]; rw [← ht]; simp [h]

theorem ends_loop_spec (value : Slice Std.U8) :
    framing.ends_chunked_loop 0#usize value 0#usize ⦃ st => st.val ≤ value.length ∧
      (st.val = 0 ∨ (vals value.val)[st.val - 1]? = some 44) ∧
      ∀ k, st.val ≤ k → k < value.length → ∀ x, (vals value.val)[k]? = some x → x ≠ 44 ⦄ := by
  unfold framing.ends_chunked_loop
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize => value.length - p.1.val)
    (fun p => p.2.val ≤ p.1.val ∧ p.1.val ≤ value.length ∧
      (p.2.val = 0 ∨ (vals value.val)[p.2.val - 1]? = some 44) ∧
      ∀ k, p.2.val ≤ k → k < p.1.val → ∀ x, (vals value.val)[k]? = some x → x ≠ 44)
  · rintro ⟨a, st⟩ ⟨g1, g2, g3, g4⟩
    simp only at g1 g2 g3 g4
    unfold framing.ends_chunked_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro o ho
    rcases o with _ | b
    · simp only [WP.spec_ok]
      have ha : a.val = value.length := by
        have := List.getElem?_eq_none_iff.mp ho.symm
        simp only [Slice.length] at g2 ⊢; omega
      rw [← ha]; exact ⟨g1.trans g2 |>.trans (le_of_eq ha.symm) |> fun _ => by omega, g3, g4⟩
    · simp only
      have hlt : a.val < value.length := (List.getElem?_eq_some_iff.mp ho.symm).1
      have hv := vals_get ho
      step as ⟨a1, ha1⟩
      split_ifs with hb
      · simp only [WP.spec_ok]
        refine ⟨by omega, by omega, Or.inr ?_, fun k k1 k2 => by omega, by omega⟩
        rw [ha1, Nat.add_sub_cancel, hv, hb]; rfl
      · simp only [WP.spec_ok]
        refine ⟨by omega, by omega, g3, ?_, by omega⟩
        intro k k1 k2 x hx
        rcases Nat.lt_or_ge k a.val with hk | hk
        · exact g4 k k1 hk x hx
        · have : k = a.val := by omega
          subst this; rw [hv] at hx; cases hx
          exact u8_ne rfl hb
  · exact ⟨le_refl _, by simp, Or.inl rfl, fun k a b => by simp at a b⟩

theorem last_seg (V : List Nat) (st : Nat) (h1 : st ≤ V.length)
    (h2 : st = 0 ∨ V[st - 1]? = some 44)
    (h3 : ∀ k, st ≤ k → k < V.length → ∀ x, V[k]? = some x → x ≠ 44) :
    (V.reverse.takeWhile (· ≠ 44)).reverse = V.drop st := by
  have hn : ∀ x ∈ V.drop st, x ≠ 44 := by
    have := all_sl h3
    rwa [show sl V st V.length = V.drop st by simp [sl]] at this
  conv_lhs => rw [← List.take_append_drop st V]
  rw [List.reverse_append, takeWhile_all _ (by simpa using hn)]
  rcases Nat.eq_zero_or_pos st with rfl | hpos
  · simp only [List.take_zero, List.reverse_nil, List.takeWhile_nil, List.append_nil,
      List.reverse_reverse]
  · have h44 := h2.resolve_left (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, st = m + 1 := ⟨st - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h44
    have hm : m < V.length := (List.getElem?_eq_some_iff.mp h44).1
    rw [List.take_add_one, h44]
    simp

theorem chunked_lit : vals [99#u8, 104#u8, 117#u8, 110#u8, 107#u8, 101#u8, 100#u8] =
    ascii "chunked" := by decide

@[step] theorem ends_chunked_spec (value : Slice Std.U8) :
    framing.ends_chunked value ⦃ b => b = endsChunked (vals value.val) ⦄ := by
  unfold framing.ends_chunked endsChunked
  apply WP.spec_bind (is_text_spec value)
  intro t ht
  split_ifs with h
  · apply WP.spec_bind (ends_loop_spec value)
    rintro st ⟨s1, s2, s3⟩
    have hlen : (Slice.len value).val = value.length := Slice.len_val value
    apply WP.spec_bind (trim_ows_spec value st (Slice.len value) (by omega) (by omega))
    intro s hs
    simp only [lift, bind_ok]
    apply WP.spec_mono (eq_ignore_case_spec _ _)
    intro r hr
    rw [hr, lit_val, chunked_lit, hs, ← ht, h, hlen]
    have hvl : (vals value.val).length = value.length := vals_length _
    have := last_seg (vals value.val) st.val (by omega) s2 (by rw [hvl]; exact s3)
    simp only [finalCoding, this, Bool.true_and]
    rw [show sl (vals value.val) st.val value.length = (vals value.val).drop st.val by
      simp [sl, hvl]]
  · simp only [WP.spec_ok]; rw [← ht]; simp [h]

theorem digits_le (a : Nat) (m : List Nat) :
    a ≤ m.foldl (fun v b => 10 * v + (b - 48)) a := by
  induction m generalizing a with
  | nil => simp
  | cons b m ih => simp only [List.foldl_cons]; exact le_trans (by omega) (ih _)

theorem digitsValue_take_succ {D : List Nat} {k x : Nat} (h : D[k]? = some x) :
    digitsValue (D.take (k + 1)) = 10 * digitsValue (D.take k) + (x - 48) := by
  rw [List.take_succ, h]; simp [digitsValue, List.foldl_append]

theorem digitsValue_mono (D : List Nat) (k : Nat) :
    digitsValue (D.take k) ≤ digitsValue D := by
  conv_rhs => rw [← List.take_append_drop k D]
  simp only [digitsValue, List.foldl_append]
  exact digits_le _ _

/-- What the spec gives for a numeral. -/
def decimalSpec (D : List Nat) : Option Nat :=
  if isDigits D && fitsU64 (digitsValue D) then some (digitsValue D) else none

theorem digit_val (b : Std.U8) :
    (core.num.U8.wrapping_sub b 48#u8).val = if 48 ≤ b.val then b.val - 48 else b.val + 208 := by
  rw [core.num.U8.wrapping_sub_val_eq]
  have hb : b.val < 256 := by scalar_tac
  have hs : UScalar.size .U8 = 256 := by simp [UScalar.size, UScalarTy.numBits, U8.size, U8.numBits]
  simp only [hs]
  split_ifs with h <;> simp <;> omega

theorem decimal_loop_spec (digits : Slice Std.U8) (hne : 0 < digits.length) :
    framing.decimal_loop 0#usize digits 0#u64 ⦃ r =>
      r.map (·.val) = decimalSpec (vals digits.val) ⦄ := by
  unfold framing.decimal_loop
  have hvl : (vals digits.val).length = digits.length := vals_length _
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.U64 => digits.length - p.1.val)
    (fun p => p.1.val ≤ digits.length ∧
      (∀ k, k < p.1.val → ∀ x, (vals digits.val)[k]? = some x → 48 ≤ x ∧ x ≤ 57) ∧
      p.2.val = digitsValue ((vals digits.val).take p.1.val))
  · rintro ⟨a, v⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 g3
    unfold framing.decimal_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro o ho
    rcases o with _ | b
    · simp only [WP.spec_ok, Option.map_some]
      have ha : a.val = digits.length := by
        have := List.getElem?_eq_none_iff.mp ho.symm
        simp only [Slice.length] at g1 ⊢; omega
      have htake : (vals digits.val).take a.val = vals digits.val := by
        rw [ha, ← hvl, List.take_length]
      rw [htake] at g3
      have hd : isDigits (vals digits.val) = true := by
        simp only [isDigits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true]
        refine ⟨fun h => by
          have h0 : (vals digits.val).length = 0 := by rw [h]; rfl
          omega, fun x hx => ?_⟩
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
        have := g2 k (by rw [ha, ← hvl]; exact hk) x (by simp [← hkx])
        simpa using this
      have hf : fitsU64 (digitsValue (vals digits.val)) = true := by
        simp only [fitsU64, decide_eq_true_eq]; rw [← g3]; scalar_tac
      simp [decimalSpec, hd, hf, g3]
    · simp only
      have hlt : a.val < digits.length := (List.getElem?_eq_some_iff.mp ho.symm).1
      have hv := vals_get ho
      have hdv := digit_val b
      simp only [lift, bind_ok]
      split_ifs with h9
      · simp only [WP.spec_ok, Option.map_none]
        have hnd : ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
          intro ⟨h1, h2⟩; have : (core.num.U8.wrapping_sub b 48#u8).val ≤ 9 := by
            rw [hdv]; simp [h1]; omega
          scalar_tac
        have : isDigits (vals digits.val) = false := by
          simp only [isDigits, Bool.and_eq_false_iff, Bool.not_eq_false', List.all_eq_false]
          right
          exact ⟨b.val, List.mem_of_getElem? hv, by simpa using hnd⟩
        simp [decimalSpec, this]
      · have hd : 48 ≤ b.val ∧ b.val ≤ 57 := by
          have : (core.num.U8.wrapping_sub b 48#u8).val ≤ 9 := by scalar_tac
          rw [hdv] at this; split_ifs at this <;> omega
        have hdig : (core.num.U8.wrapping_sub b 48#u8).val = b.val - 48 := by
          rw [hdv]; simp [hd.1]
        have hstep := digitsValue_take_succ hv
        have hmono := digitsValue_mono (vals digits.val) (a.val + 1)
        have hm := U64.checked_mul_bv_spec v 10#u64
        rcases hcm : U64.checked_mul v 10#u64 with _ | val
        · rw [hcm] at hm
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            WP.spec_ok, Option.map_none]
          have : ¬ fitsU64 (digitsValue (vals digits.val)) := by
            simp only [fitsU64, decide_eq_true_eq, not_lt]
            have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
            have h10 : (10#u64 : Std.U64).val = 10 := rfl
            rw [h10] at hm; omega
          simp [decimalSpec, this]
        · rw [hcm] at hm
          obtain ⟨_, hval, -⟩ := hm
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
          have ha := U64.checked_add_bv_spec val (core.convert.num.FromU64U8.from
            (core.num.U8.wrapping_sub b 48#u8))
          have hfrom : (core.convert.num.FromU64U8.from
            (core.num.U8.wrapping_sub b 48#u8)).val = b.val - 48 := by
            rw [core.convert.num.FromU64U8.from_val_eq, hdig]
          rcases hca : U64.checked_add val (core.convert.num.FromU64U8.from
            (core.num.U8.wrapping_sub b 48#u8)) with _ | val1
          · rw [hca] at ha
            simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              bind_ok, WP.spec_ok, Option.map_none]
            have : ¬ fitsU64 (digitsValue (vals digits.val)) := by
              simp only [fitsU64, decide_eq_true_eq, not_lt]
              have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
              have h10 : (10#u64 : Std.U64).val = 10 := rfl
              rw [hfrom, hval, h10] at ha; omega
            simp [decimalSpec, this]
          · rw [hca] at ha
            obtain ⟨_, hval1, -⟩ := ha
            step as ⟨a1, ha1⟩
            refine ⟨by omega, ?_, ?_, by omega⟩
            · intro k hk x hx
              rcases Nat.lt_or_ge k a.val with hk' | hk'
              · exact g2 k hk' x hx
              · have : k = a.val := by omega
                subst this; rw [hv] at hx; cases hx; exact hd
            · have h10 : (10#u64 : Std.U64).val = 10 := rfl
              rw [ha1, hstep, hval1, hfrom, hval, h10, g3]; ring
  · exact ⟨by simp, fun k hk => by simp at hk, by simp [digitsValue]⟩

@[step] theorem decimal_spec (digits : Slice Std.U8) :
    framing.decimal digits ⦃ r => r.map (·.val) = decimalSpec (vals digits.val) ⦄ := by
  unfold framing.decimal
  simp only [core.slice.Slice.is_empty, bind_ok]
  split_ifs with h
  · have : vals digits.val = [] := by
      have := vals_length digits.val; simp only [Slice.length] at h; simp_all
    simp [WP.spec_ok, decimalSpec, this, isDigits]
  · exact decimal_loop_spec digits (by simp only [decide_eq_true_eq] at h; omega)

/-! ## A head's fields -/

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

@[step] theorem index_spec (x : Std.U32) : head.index x ⦃ i => i.val = x.val ⦄ := by
  unfold head.index Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from
    core.num.tryFromUScalar
  have hx : x.val ≤ U32.max := by scalar_tac
  have hle : x.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    rcases Usize.bounds_eq with h | h <;> rw [h]
    · exact hx
    · have : U32.max ≤ U64.max := by simp [U32.max, U64.max, U32.numBits, U64.numBits]
      omega
  simp only [hle, ite_true, bind_ok, WP.spec_ok, core.result.Result.unwrap_or]
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rw [UScalar.max_USize_eq] at hle
  simp only [Usize.max, Usize.numBits] at hle
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

theorem fieldNats_get (h : head.ResponseHead) (k : Nat) :
    h.fieldNats[k]? = (h.fields.val[k]?).map fun f =>
      (vals (fieldOctets h.bytes.val f).1, vals (fieldOctets h.bytes.val f).2) := by
  simp [head.ResponseHead.fieldNats, head.ResponseHead.fieldList, List.getElem?_map,
    Function.comp_def]

theorem fieldNats_length (h : head.ResponseHead) : h.fieldNats.length = h.fields.length := by
  simp [head.ResponseHead.fieldNats, head.ResponseHead.fieldList, alloc.vec.Vec.length]

theorem vals_inj {a b : List Std.U8} (h : vals a = vals b) : a = b := by
  apply List.map_injective_iff.mpr _ h
  intro x y hxy; exact UScalar.eq_of_val_eq hxy

theorem vals_octets (bytes : List Std.U8) (a b : Nat) (h : a ≤ b ∧ b ≤ bytes.length) :
    (octetsIn bytes a b).getD [] = List.slice a b bytes := by
  simp [octetsIn, h, List.slice]

theorem vals_octets_none (bytes : List Std.U8) (a b : Nat) (h : ¬ (a ≤ b ∧ b ≤ bytes.length)) :
    (octetsIn bytes a b).getD [] = [] := by
  simp [octetsIn, h]

theorem field_name_spec (f : head.Field) :
    f.name ⦃ r => r.start.val = f.name_start.val ∧ r.end.val = f.name_end.val ⦄ := by
  unfold head.Field.name
  step*

theorem field_value_spec (f : head.Field) :
    f.value ⦃ r => r.start.val = f.value_start.val ∧ r.end.val = f.value_end.val ⦄ := by
  unfold head.Field.value
  step*

theorem name_is_spec (h : head.ResponseHead) (k : Std.Usize) (nm : Slice Std.U8)
    (hn : nm.val ≠ []) :
    h.name_is k nm ⦃ b => b = decide ((h.fieldNats[k.val]?).map (·.1) = some (vals nm.val)) ⦄ := by
  unfold head.ResponseHead.name_is
  apply WP.spec_bind (get_at_spec _ _)
  intro o ho
  rw [deref_val] at ho
  rw [fieldNats_get, ← ho]
  rcases o with _ | f
  · simp [WP.spec_ok]
  · apply WP.spec_bind (field_name_spec f)
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    simp only at hi hj
    simp only [bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    simp only [Slice.length, deref_val]
    by_cases hr : f.name_start.val ≤ f.name_end.val ∧ f.name_end.val ≤ h.bytes.val.length
    · have hr' : i ≤ j ∧ j.val ≤ h.bytes.val.length := ⟨by scalar_tac, by omega⟩
      simp only [hr', and_self, ite_true, bind_ok]
      apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by
        simp [liftFun2, WP.spec_ok, core.cmp.impls.PartialEqU8.ne]))
      intro b hb
      simp only [Option.map_some, Option.some.injEq, fieldOctets, vals_octets _ _ _ hr]
      rw [Slice.eq_iff, Slice.from_val] at hb
      simp only [hi, hj] at hb
      cases b
      · simp only [Bool.false_eq_true, false_iff] at hb
        simp only [decide_eq_false_iff_not, Bool.false_eq]
        intro he; exact hb (vals_inj he)
      · simp only [true_iff] at hb
        simp [hb]
    · have hr' : ¬ (i ≤ j ∧ j.val ≤ h.bytes.val.length) := by
        intro ⟨a, b⟩; apply hr; exact ⟨by scalar_tac, by omega⟩
      simp only [hr', ite_false, bind_ok, WP.spec_ok, Option.map_some, Option.some.injEq,
        fieldOctets, vals_octets_none _ _ _ hr]
      symm; rw [decide_eq_false_iff_not]
      intro he
      apply hn
      have := congrArg List.length he
      simp [vals] at this
      first | exact this.symm | exact this | exact List.eq_nil_of_length_eq_zero this.symm

theorem value_at_spec (h : head.ResponseHead) (k : Std.Usize) :
    h.value_at k ⦃ s => vals s.val = ((h.fieldNats[k.val]?).map (·.2)).getD [] ⦄ := by
  unfold head.ResponseHead.value_at
  apply WP.spec_bind (get_at_spec _ _)
  intro o ho
  rw [deref_val] at ho
  rw [fieldNats_get, ← ho]
  rcases o with _ | f
  · simp [WP.spec_ok, Array.to_slice, Array.empty, Slice.from_val, Array.from, vals]
    rfl
  · apply WP.spec_bind (field_value_spec f)
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    simp only at hi hj
    simp only [bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    simp only [Slice.length, deref_val]
    by_cases hr : f.value_start.val ≤ f.value_end.val ∧ f.value_end.val ≤ h.bytes.val.length
    · have hr' : i ≤ j ∧ j.val ≤ h.bytes.val.length := ⟨by scalar_tac, by omega⟩
      rw [if_pos hr']
      simp [unwrap_some, WP.spec_ok, Slice.from_val, fieldOctets, vals_octets _ _ _ hr, hi, hj]
    · have hr' : ¬ (i ≤ j ∧ j.val ≤ h.bytes.val.length) := by
        intro ⟨a, b⟩; apply hr; exact ⟨by scalar_tac, by omega⟩
      simp only [hr', ite_false, bind_ok, Option.map_some, Option.getD_some, fieldOctets,
        vals_octets_none _ _ _ hr]
      simp [core.option.Option.unwrap_or_default, Shared0Slice.Insts.CoreDefaultDefault,
        Shared0Slice.Insts.CoreDefaultDefault.default, WP.spec_ok, Slice.new, vals]
      rfl

/-! ## Content-Length -/

/-- The crate's error for a refusal. -/
def refusalErr : Refusal → head.HeadError
  | .transferEncoding => .TransferEncoding
  | .contentLength => .ContentLength
  | .tooLarge => .TooLarge

/-- A crate result as an `Except`. -/
def ofRes {T U : Type} (f : T → U) : core.result.Result T head.HeadError → Except head.HeadError U
  | .Ok x => .ok (f x)
  | .Err e => .error e

/-- The elements of Content-Length values, read after `acc`. -/
def foldLen : Option Nat → List (List Nat) → Except Refusal (Option Nat)
  | acc, [] => .ok acc
  | acc, i :: is => match decimalSpec i with
    | none => .error .contentLength
    | some n => if acc = none ∨ acc = some n then foldLen (some n) is else .error .contentLength

/-- One Content-Length value read after `acc`. -/
def valueLen (acc : Option Nat) (v : List Nat) : Except Refusal (Option Nat) :=
  if readableValue v then foldLen acc ((items v).map trim) else .error .contentLength

/-- The Content-Length field lines read in order, as the crate's loop does. -/
def clFold : Option Nat → FieldLine → Except Refusal (Option Nat)
  | acc, [] => .ok acc
  | acc, f :: fs =>
    if f.1 = ascii "content-length" then
      match valueLen acc f.2 with
      | .error e => .error e
      | .ok a => clFold a fs
    else clFold acc fs

theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E) =
      ok (.Continue x) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem value_loop_spec (value : Slice Std.U8) (seen : Option Std.U64) :
    framing.value_length_loop value seen 0#usize ⦃ r => ofRes (·.map (·.val)) r =
      (foldLen (seen.map (·.val)) ((items (vals value.val)).map trim)).mapError refusalErr ⦄ := by
  unfold framing.value_length_loop
  have hvl : (vals value.val).length = value.length := vals_length _
  apply loop.spec_decr_nat (fun p : Option Std.U64 × Std.Usize => value.length - p.2.val)
    (fun p => p.2.val ≤ value.length ∧
      (foldLen (seen.map (·.val)) ((items (vals value.val)).map trim)).mapError refusalErr =
      (foldLen (p.1.map (·.val)) ((items ((vals value.val).drop p.2.val)).map trim)).mapError
        refusalErr)
  · rintro ⟨len, j⟩ ⟨g1, g2⟩
    simp only at g1 g2
    unfold framing.value_length_loop.body
    apply WP.spec_bind (item_end_spec value j g1)
    rintro e ⟨e1, e2, e3, e4⟩
    apply WP.spec_bind (trim_ows_spec value j e e1 e2)
    intro s hs
    apply WP.spec_bind (decimal_spec s)
    intro o ho
    have hd := items_drop (vals value.val) e1 (by omega) e3 (by rw [hvl]; exact e4)
    rw [hvl] at hd
    rw [hs] at ho
    rw [hd, List.map_cons] at g2
    rcases o with _ | val
    · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        bind_tc_ok, residual_eq, WP.spec_ok]
      rw [g2]
      simp only [Option.map_none] at ho
      simp [foldLen, ← ho, ofRes, refusalErr, Except.mapError]
    · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        bind_tc_ok]
      simp only [Option.map_some] at ho
      have hrest : ∀ (acc : Option Nat), acc = none ∨ acc = some val.val →
          foldLen acc (trim (sl (vals value.val) j.val e.val) ::
            List.map trim (if e.val < value.length then items ((vals value.val).drop (e.val + 1))
              else [])) =
          foldLen (some val.val) (List.map trim (if e.val < value.length then
            items ((vals value.val).drop (e.val + 1)) else [])) := by
        intro acc hacc
        simp [foldLen, ← ho, hacc]
      rcases len with _ | seen'
      · simp only
        have hg : (foldLen (seen.map (·.val)) ((items (vals value.val)).map trim)).mapError
            refusalErr = (foldLen (some val.val) (List.map trim (if e.val < value.length then
            items ((vals value.val).drop (e.val + 1)) else []))).mapError refusalErr := by
          rw [g2]; simp only [Option.map_none]; rw [hrest none (Or.inl rfl)]
        split_ifs with hge
        · have : ¬ e.val < value.length := by scalar_tac
          simp only [WP.spec_ok]
          rw [hg]
          simp [this, foldLen, ofRes, Except.mapError]
        · have hlt : e.val < value.length := by scalar_tac
          step as ⟨s1, hs1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hg, hs1]
          simp [hlt]

      · simp only
        by_cases hsv : seen' = val
        · subst hsv
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
          have hg : (foldLen (seen.map (·.val)) ((items (vals value.val)).map trim)).mapError
              refusalErr = (foldLen (some seen'.val) (List.map trim (if e.val < value.length then
              items ((vals value.val).drop (e.val + 1)) else []))).mapError refusalErr := by
            rw [g2]; simp only [Option.map_some]; rw [hrest _ (Or.inr rfl)]
          split_ifs with hge
          · have : ¬ e.val < value.length := by scalar_tac
            simp only [WP.spec_ok]
            rw [hg]
            simp [this, foldLen, ofRes, Except.mapError]
          · have hlt : e.val < value.length := by scalar_tac
            step as ⟨s1, hs1⟩
            refine ⟨by omega, ?_, by omega⟩
            rw [hg, hs1]
            simp [hlt]

        · simp only [bne_iff_ne.mpr hsv, ite_true, WP.spec_ok]
          rw [g2]
          have hne : ¬ (some seen'.val = none ∨ some seen'.val = some val.val) := by
            intro h; rcases h with h | h
            · cases h
            · exact hsv (UScalar.eq_of_val_eq (Option.some.inj h))
          have hsv' : seen'.val ≠ val.val := fun h => hsv (UScalar.eq_of_val_eq h)
          simp [foldLen, ← ho, hne, hsv', ofRes, refusalErr, Except.mapError]
  · exact ⟨by simp, rfl⟩

theorem value_length_spec (value : Slice Std.U8) (seen : Option Std.U64) :
    framing.value_length value seen ⦃ r => ofRes (·.map (·.val)) r =
      (valueLen (seen.map (·.val)) (vals value.val)).mapError refusalErr ⦄ := by
  unfold framing.value_length valueLen
  apply WP.spec_bind (is_text_spec value)
  intro t ht
  subst ht
  split_ifs with h
  · exact value_loop_spec value seen
  · simp [WP.spec_ok, ofRes, refusalErr, Except.mapError]

theorem cl_lit : vals [99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 45#u8, 108#u8,
    101#u8, 110#u8, 103#u8, 116#u8, 104#u8] = ascii "content-length" := by decide

theorem fieldNats_drop (h : head.ResponseHead) {k : Nat} (hk : k < h.fields.length) :
    ∃ f, h.fieldNats[k]? = some f ∧ h.fieldNats.drop k = f :: h.fieldNats.drop (k + 1) := by
  have hk' : k < h.fieldNats.length := by rw [fieldNats_length]; exact hk
  exact ⟨_, List.getElem?_eq_getElem hk', List.drop_eq_getElem_cons hk'⟩

theorem content_loop_spec (parsed : head.ResponseHead) :
    framing.content_length_loop parsed none 0#usize ⦃ r => ofRes (·.map (·.val)) r =
      (clFold none parsed.fieldNats).mapError refusalErr ⦄ := by
  unfold framing.content_length_loop
  apply loop.spec_decr_nat (fun p : Option Std.U64 × Std.Usize => parsed.fields.length - p.2.val)
    (fun p => p.2.val ≤ parsed.fields.length ∧
      (clFold none parsed.fieldNats).mapError refusalErr =
      (clFold (p.1.map (·.val)) (parsed.fieldNats.drop p.2.val)).mapError refusalErr)
  · rintro ⟨len, k⟩ ⟨g1, g2⟩
    simp only at g1 g2
    unfold framing.content_length_loop.body
    simp only [head.ResponseHead.header_count, bind_tc_ok, lift, bind_ok]
    have hn : (alloc.vec.Vec.len parsed.fields).val = parsed.fields.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
    split_ifs with hlt
    · have hlt' : k.val < parsed.fields.length := by scalar_tac
      obtain ⟨f, hf, hdrop⟩ := fieldNats_drop parsed hlt'
      rw [hdrop] at g2
      apply WP.spec_bind (name_is_spec parsed k _ (by rw [lit_val]; simp))
      intro b hb
      rw [hf, lit_val, cl_lit] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      split_ifs with hb'
      · have hname : f.1 = ascii "content-length" := by simpa [hb'] using hb.symm
        apply WP.spec_bind (value_at_spec parsed k)
        intro s hs
        rw [hf] at hs
        simp only [Option.map_some, Option.getD_some] at hs
        apply WP.spec_bind (value_length_spec s len)
        intro r hr
        rw [hs] at hr
        simp only [clFold, hname, ite_true] at g2
        rcases r with v | e
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [g2, hk1]
          simp only [ofRes] at hr
          cases hv : valueLen (Option.map (fun x => x.val) len) f.2 with
          | error e => rw [hv] at hr; simp [Except.mapError] at hr
          | ok a =>
            rw [hv] at hr
            simp only [Except.mapError, Except.ok.injEq] at hr
            rw [hr]
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, residual_eq,
            WP.spec_ok]
          rw [g2]
          simp only [ofRes] at hr ⊢
          cases hv : valueLen (Option.map (fun x => x.val) len) f.2 with
          | error e' => rw [hv] at hr; simp only [Except.mapError] at hr ⊢; exact hr
          | ok a => rw [hv] at hr; simp [Except.mapError] at hr
      · have hname : f.1 ≠ ascii "content-length" := by
          intro he; apply hb'; simp [hb, he]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [g2, hk1]
        simp [clFold, hname]
    · simp only [WP.spec_ok]
      have hk : k.val = parsed.fields.length := by scalar_tac
      rw [g2, hk, ← fieldNats_length, List.drop_length]
      simp [clFold, ofRes, Except.mapError]
  · exact ⟨by simp, by simp⟩

/-! ## Content-Length: the loop's reading is the specification's -/

theorem foldLen_append (acc : Option Nat) (a b : List (List Nat)) :
    foldLen acc (a ++ b) = match foldLen acc a with
      | .error e => .error e
      | .ok x => foldLen x b := by
  induction a generalizing acc with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, foldLen]
    cases decimalSpec i with
    | none => rfl
    | some n => dsimp only; split_ifs <;> simp [ih]

theorem foldLen_bad (acc : Option Nat) (is : List (List Nat))
    (h : ∃ i ∈ is, decimalSpec i = none) : foldLen acc is = .error .contentLength := by
  induction is generalizing acc with
  | nil => simp at h
  | cons i is ih =>
    simp only [foldLen]
    cases hi : decimalSpec i with
    | none => rfl
    | some n =>
      dsimp only
      split_ifs
      · apply ih
        obtain ⟨j, hj, hj'⟩ := h
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hi] at hj'; cases hj'
        · exact ⟨j, hj, hj'⟩
      · rfl

theorem mem_dropWhile {p : Nat → Bool} {x : Nat} {l : List Nat} (hx : x ∈ l) (hp : p x = false) :
    x ∈ l.dropWhile p := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.dropWhile_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hp]
    · split_ifs
      · exact ih hx
      · exact List.mem_cons_of_mem _ hx

theorem mem_trim {x : Nat} {l : List Nat} (hx : x ∈ l) (hp : isOws x = false) : x ∈ trim l := by
  unfold trim
  rw [List.mem_reverse]
  apply mem_dropWhile _ hp
  rw [List.mem_reverse]
  exact mem_dropWhile hx hp

theorem mem_items {x : Nat} {l : List Nat} (hx : x ∈ l) (hc : x ≠ 44) : ∃ i ∈ items l, x ∈ i := by
  induction l with
  | nil => simp at hx
  | cons b l ih =>
    unfold items
    split_ifs with hb
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hb hc
      · obtain ⟨i, hi, hxi⟩ := ih hx
        exact ⟨i, List.mem_cons_of_mem _ hi, hxi⟩
    · have hne := items_ne_nil l
      cases hl : items l with
      | nil => exact absurd hl hne
      | cons i is =>
        simp only
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x :: i, by simp, by simp⟩
        · obtain ⟨j, hj, hxj⟩ := ih hx
          rw [hl] at hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨b :: j, by simp, List.mem_cons_of_mem _ hxj⟩
          · exact ⟨j, List.mem_cons_of_mem _ hj, hxj⟩

theorem unreadable_bad (v : List Nat) (h : readableValue v = false) :
    ∃ i ∈ (items v).map trim, decimalSpec i = none := by
  simp only [readableValue, List.all_eq_false] at h
  obtain ⟨x, hx, hxt⟩ := h
  have hc : x ≠ 44 := by rintro rfl; simp [isText] at hxt
  have hxt2 : ¬ (x = 9 ∨ (32 ≤ x ∧ x ≤ 126)) := by simpa [isText] using hxt
  have ho : isOws x = false := by
    simp only [isOws, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  obtain ⟨i, hi, hxi⟩ := mem_items hx hc
  refine ⟨trim i, List.mem_map_of_mem hi, ?_⟩
  have hxt' := mem_trim hxi ho
  simp only [decimalSpec, isDigits]
  have : (trim i).all (fun b => 48 ≤ b && b ≤ 57) = false := by
    rw [List.all_eq_false]
    refine ⟨x, hxt', ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp [this]

theorem lengthItems_cons (f : List Nat × List Nat) (fs : FieldLine) :
    lengthItems (f :: fs) = (if f.1 = ascii "content-length" then (items f.2).map trim else []) ++
      lengthItems fs := by
  unfold lengthItems valuesOf
  by_cases h : f.1 = ascii "content-length" <;> simp [h, List.filter_cons]

theorem clFold_eq (acc : Option Nat) (F : FieldLine) :
    clFold acc F = foldLen acc (lengthItems F) := by
  induction F generalizing acc with
  | nil => simp [clFold, lengthItems, valuesOf, foldLen]
  | cons f fs ih =>
    rw [lengthItems_cons]
    simp only [clFold]
    split_ifs with h
    · simp only [valueLen]
      split_ifs with hr
      · rw [foldLen_append]
        cases foldLen acc ((items f.2).map trim) with
        | error e => rfl
        | ok a => exact ih a
      · rw [foldLen_bad]
        obtain ⟨i, hi, hi'⟩ := unreadable_bad f.2 (by simpa using hr)
        exact ⟨i, List.mem_append_left _ hi, hi'⟩
    · simpa using ih acc

theorem decimalSpec_some (i : List Nat) (n : Nat) :
    decimalSpec i = some n ↔ (isDigits i && fitsU64 (digitsValue i) && digitsValue i = n) := by
  unfold decimalSpec
  split_ifs with h <;> simp_all

theorem foldLen_some (n : Nat) (is : List (List Nat)) :
    foldLen (some n) is =
      if is.all (fun i => decimalSpec i = some n) then .ok (some n) else .error .contentLength := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [foldLen, List.all_cons]
    split
    · rename_i h; simp [h]
    · rename_i m h
      by_cases hm : m = n
      · subst hm; simp [h, ih]
      · simp [h, hm, Ne.symm hm]

theorem contentLength_eq (F : FieldLine) : contentLength F = clFold none F := by
  rw [clFold_eq]
  unfold contentLength
  cases hl : lengthItems F with
  | nil => rfl
  | cons i is =>
    simp only [foldLen, sameNumber, List.all_cons, List.headD_cons]
    cases hi : decimalSpec i with
    | none =>
      have : (isDigits i && fitsU64 (digitsValue i)) = false := by
        unfold decimalSpec at hi; split_ifs at hi with h; simpa using h
      simp [this]
    | some n =>
      have hn := (decimalSpec_some i n).mp hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      simp only [h1, h2, h3, Bool.true_and, decide_true, true_or, ite_true, foldLen_some]
      have : (is.all fun j => decide (decimalSpec j = some n)) =
          is.all fun j => isDigits j && fitsU64 (digitsValue j) && decide (digitsValue j = n) := by
        congr 1; funext j
        rw [Bool.eq_iff_iff]; simp [decimalSpec_some]
      rw [this]
      split_ifs <;> simp_all

/-! ## The last field line of a name, and Connection -/

theorem valuesOf_snoc (l : FieldLine) (f : List Nat × List Nat) (key : List Nat) :
    valuesOf (l ++ [f]) key = valuesOf l key ++ (if f.1 = key then [f.2] else []) := by
  unfold valuesOf
  by_cases h : f.1 = key <;> simp [List.filter_append, h]

theorem take_succ_of {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, h]; rfl

theorem last_index_spec (parsed : head.ResponseHead) (nm : Slice Std.U8) (hn : nm.val ≠ []) :
    framing.last_index parsed nm ⦃ r => match r with
      | none => (valuesOf parsed.fieldNats (vals nm.val)).getLast? = none
      | some i => ∃ f, parsed.fieldNats[i.val]? = some f ∧
          (valuesOf parsed.fieldNats (vals nm.val)).getLast? = some f.2 ⦄ := by
  unfold framing.last_index framing.last_index_loop
  have hlen := fieldNats_length parsed
  apply loop.spec_decr_nat (fun p : Option Std.Usize × Std.Usize => parsed.fields.length - p.2.val)
    (fun p => p.2.val ≤ parsed.fields.length ∧ match p.1 with
      | none => (valuesOf (parsed.fieldNats.take p.2.val) (vals nm.val)).getLast? = none
      | some i => ∃ f, parsed.fieldNats[i.val]? = some f ∧
          (valuesOf (parsed.fieldNats.take p.2.val) (vals nm.val)).getLast? = some f.2)
  · rintro ⟨last, k⟩ ⟨g1, g2⟩
    simp only at g1 g2
    unfold framing.last_index_loop.body
    simp only [head.ResponseHead.header_count, bind_ok, bind_tc_ok]
    split_ifs with hlt
    · have hlt' : k.val < parsed.fields.length := by scalar_tac
      obtain ⟨f, hf, -⟩ := fieldNats_drop parsed hlt'
      apply WP.spec_bind (name_is_spec parsed k nm hn)
      intro b hb
      rw [hf] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      have ht := take_succ_of hf
      rcases b with _ | _
      · simp only [Bool.false_eq_true, ite_false, bind_tc_ok]
        have hne : f.1 ≠ vals nm.val := by simpa using hb
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1, ht, valuesOf_snoc]
        rcases last with _ | i
        · simpa [hne] using g2
        · simpa [hne] using g2
      · simp only [ite_true, bind_tc_ok]
        have he : f.1 = vals nm.val := by simpa using hb.symm
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1, ht, valuesOf_snoc]
        exact ⟨f, hf, by simp [he]⟩
    · simp only [WP.spec_ok]
      have hk : k.val = parsed.fields.length := by scalar_tac
      rw [hk, ← hlen, List.take_length] at g2
      exact g2
  · exact ⟨by simp, by simp [valuesOf]⟩

/-- Whether a Connection line among the first `a` lists the option. -/
def connIn (F : FieldLine) (a : Nat) (o : List Nat) : Bool :=
  (valuesOf (F.take a) (ascii "connection")).any fun v => listsOption v o

theorem connIn_succ {F : FieldLine} {a : Nat} {f : List Nat × List Nat} (h : F[a]? = some f)
    (o : List Nat) :
    connIn F (a + 1) o = (connIn F a o || (f.1 = ascii "connection" && listsOption f.2 o)) := by
  unfold connIn
  rw [take_succ_of h, valuesOf_snoc]
  by_cases hc : f.1 = ascii "connection" <;> simp [hc]

theorem conn_lit : vals [99#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8,
    110#u8] = ascii "connection" := by decide

theorem close_lit : vals [99#u8, 108#u8, 111#u8, 115#u8, 101#u8] = ascii "close" := by decide

theorem ka_lit : vals [107#u8, 101#u8, 101#u8, 112#u8, 45#u8, 97#u8, 108#u8, 105#u8, 118#u8,
    101#u8] = ascii "keep-alive" := by decide

theorem keeps_alive_spec (parsed : head.ResponseHead) :
    framing.keeps_alive parsed ⦃ r => r =
      (!connectionHas parsed.fieldNats (ascii "close") &&
        (decide (parsed.minor_version.val = 1) ||
          connectionHas parsed.fieldNats (ascii "keep-alive"))) ⦄ := by
  unfold framing.keeps_alive framing.keeps_alive_loop
  have hlen := fieldNats_length parsed
  have heta : head.ResponseHead.mk parsed.minor_version parsed.status parsed.bytes
      parsed.fields = parsed := rfl
  have hm1 : (parsed.minor_version = 1#u8) = (parsed.minor_version.val = 1) := by
    apply propext; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  apply loop.spec_decr_nat (fun p : Bool × Bool × Std.Usize => parsed.fields.length - p.2.2.val)
    (fun p => p.2.2.val ≤ parsed.fields.length ∧
      p.2.1 = connIn parsed.fieldNats p.2.2.val (ascii "close") ∧
      p.1 = (!connIn parsed.fieldNats p.2.2.val (ascii "close") &&
        (decide (parsed.minor_version.val = 1) ||
          connIn parsed.fieldNats p.2.2.val (ascii "keep-alive"))))
  · rintro ⟨ka, cl, k⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 g3
    unfold framing.keeps_alive_loop.body
    simp only [heta, head.ResponseHead.header_count, bind_ok, bind_tc_ok, lift]
    by_cases hlt : k < parsed.fields.len
    · rw [if_pos hlt]
      have hlt' : k.val < parsed.fields.length := by scalar_tac
      obtain ⟨f, hf, -⟩ := fieldNats_drop parsed hlt'
      have hc := connIn_succ hf (ascii "close")
      have hk := connIn_succ hf (ascii "keep-alive")
      apply WP.spec_bind (name_is_spec parsed k _ (by rw [lit_val]; simp))
      intro b hb
      rw [hf, lit_val, conn_lit] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      rcases b with _ | _
      · have hne : f.1 ≠ ascii "connection" := by simpa using hb
        simp only [Bool.false_eq_true, ite_false, bind_tc_ok, bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hk1, hc]; simp [hne, g2]
        · rw [hk1, hc, hk]; simp [hne, g3]
      · have he : f.1 = ascii "connection" := by simpa using hb.symm
        simp only [ite_true]
        refine WP.spec_bind (Pₘ := fun p : Bool × Bool =>
          p.2 = connIn parsed.fieldNats (k.val + 1) (ascii "close") ∧
          p.1 = (!p.2 && (decide (parsed.minor_version.val = 1) ||
            connIn parsed.fieldNats (k.val + 1) (ascii "keep-alive")))) ?_ ?_
        · rw [hc, hk]
          simp only [he, decide_true, Bool.true_and]
          rcases cl with _ | _
          · simp only [Bool.false_eq_true, ite_false]
            apply WP.spec_bind (value_at_spec parsed k)
            intro s hs
            rw [hf] at hs
            simp only [Option.map_some, Option.getD_some] at hs
            apply WP.spec_bind (lists_spec _ _)
            intro b1 hb1
            rw [lit_val, close_lit, hs] at hb1
            rcases b1 with _ | _
            · simp only [Bool.false_eq_true, ite_false]
              rcases ka with _ | _
              · simp only [Bool.false_eq_true, ite_false]
                apply WP.spec_bind (lists_spec _ _)
                intro b2 hb2
                rw [lit_val, ka_lit, hs] at hb2
                simp only [WP.spec_ok]
                rw [← g2, ← hb1, ← hb2]
                simp only [← g2, Bool.not_false, Bool.true_and] at g3
                simp only [Bool.false_or, Bool.not_false, Bool.true_and, ← Bool.or_assoc, ← g3]
                simp
              · simp only [ite_true, bind_tc_ok, bind_ok, WP.spec_ok]
                rw [← g2, ← hb1]
                simp only [← g2, Bool.not_false, Bool.true_and] at g3
                simp only [Bool.false_or, Bool.not_false, Bool.true_and, ← Bool.or_assoc, ← g3]
                simp
            · simp only [ite_true, WP.spec_ok]
              rw [← g2, ← hb1]; simp
          · simp only [ite_true, WP.spec_ok]
            rw [← g2]; simp
        · rintro ⟨ka1, cl1⟩ ⟨h1, h2⟩
          simp only at h1 h2 ⊢
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hk1]; exact h1
          · rw [hk1, ← h1]; exact h2
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hk : k.val = parsed.fields.length := by scalar_tac
      rw [hk, ← hlen] at g2 g3
      rw [g3]
      simp [connIn, connectionHas, List.take_length]
  · refine ⟨by simp, by simp [connIn, valuesOf], ?_⟩
    simp [connIn, valuesOf, hm1]

/-! ## The body's framing -/

/-- The specification's body of a crate framing. -/
def absBody : framing.BodyFraming → Body
  | .Empty => .empty
  | .Length n => .length n.val
  | .Chunked => .chunked
  | .UntilClose => .untilClose

theorem absBody_inj {x y : framing.BodyFraming} (h : absBody x = absBody y) : x = y := by
  cases x <;> cases y <;> simp_all [absBody]
  exact UScalar.eq_of_val_eq h

theorem bf_ne_spec (x y : framing.BodyFraming) :
    core.cmp.PartialEq.ne.trait_default framing.BodyFraming.Insts.CoreCmpPartialEqBodyFraming x y
      ⦃ b => b = !decide (absBody x = absBody y) ⦄ := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    framing.BodyFraming.Insts.CoreCmpPartialEqBodyFraming,
    framing.BodyFraming.Insts.CoreCmpPartialEqBodyFraming.eq]
  cases x <;> cases y <;>
    simp [framing.BodyFraming.read_discriminant, absBody, WP.spec_ok, lift,
      core.cmp.impls.PartialEqU64.eq]
  exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem content_max_spec : framing.CONTENT_LENGTH_MAX ⦃ x => x.val = lengthMax ⦄ := by
  unfold framing.CONTENT_LENGTH_MAX lengthMax
  step*
  all_goals first | scalar_tac | simp_all [U64.rMax, U64.numBits]

theorem te_lit : vals [116#u8, 114#u8, 97#u8, 110#u8, 115#u8, 102#u8, 101#u8, 114#u8, 45#u8,
    101#u8, 110#u8, 99#u8, 111#u8, 100#u8, 105#u8, 110#u8, 103#u8] = ascii "transfer-encoding" := by
  decide

theorem body_framing_spec (parsed : head.ResponseHead) :
    framing.body_framing parsed ⦃ r => ofRes absBody r =
      (bodyLength parsed.minor_version.val parsed.fieldNats).mapError refusalErr ⦄ := by
  unfold framing.body_framing
  simp only [lift, bind_tc_ok, bind_ok]
  apply WP.spec_bind (last_index_spec parsed _ (by rw [lit_val]; simp))
  intro o ho
  rw [lit_val, te_lit] at ho
  unfold bodyLength
  rcases o with _ | last
  · simp only at ho
    rw [ho, contentLength_eq]
    simp only
    unfold framing.content_length
    apply WP.spec_bind (content_loop_spec parsed)
    intro r hr
    rcases r with v | e
    · simp only [ofRes] at hr
      cases hcl : clFold none parsed.fieldNats with
      | error e => rw [hcl] at hr; simp [Except.mapError] at hr
      | ok a =>
        rw [hcl] at hr
        simp only [Except.mapError, Except.ok.injEq] at hr
        subst hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok]
        rcases v with _ | len
        · simp [WP.spec_ok, ofRes, absBody, Except.mapError]
        · simp only
          apply WP.spec_bind content_max_spec
          intro m hm
          split_ifs with h1
          · have : lengthMax < len.val := by scalar_tac
            simp [this, WP.spec_ok, ofRes, refusalErr, Except.mapError]
          · have : ¬ lengthMax < len.val := by scalar_tac
            simp [this, WP.spec_ok, ofRes, absBody, Except.mapError]
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok, residual_eq,
        WP.spec_ok]
      simp only [ofRes] at hr ⊢
      cases hcl : clFold none parsed.fieldNats with
      | error e' =>
        rw [hcl] at hr; simp only [Except.mapError, Except.error.injEq] at hr ⊢; exact hr
      | ok a => rw [hcl] at hr; simp [Except.mapError] at hr
  · obtain ⟨f, hf, hl⟩ := ho
    rw [hl]
    simp only [transferEncodingOn10]
    by_cases h0 : parsed.minor_version = 0#u8
    · have : parsed.minor_version.val = 0 := by rw [h0]; rfl
      simp [h0, this, WP.spec_ok, ofRes, refusalErr, Except.mapError]
    · have : parsed.minor_version.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
      simp only [h0, this, ite_false, decide_false]
      apply WP.spec_bind (value_at_spec parsed last)
      intro s hs
      rw [hf] at hs
      simp only [Option.map_some, Option.getD_some] at hs
      apply WP.spec_bind (ends_chunked_spec s)
      intro b hb
      rw [hs] at hb
      subst hb
      split_ifs with h <;> first | contradiction | simp [h, WP.spec_ok, ofRes, absBody, Except.mapError]


theorem spec_empty {status minor : Nat} {F : FieldLine} {isHead : Bool} (h : status ≠ 101)
    (hc : connectFramedByFields isHead status = true) :
    Http1.Framing.framing status minor F isHead = .ok (.empty, persists minor F) := by
  simp [Http1.Framing.framing, h, hc]

theorem spec_body {status minor : Nat} {F : FieldLine} {isHead : Bool} (h : status ≠ 101)
    (hc : connectFramedByFields isHead status = false) :
    Http1.Framing.framing status minor F isHead = match bodyLength minor F with
      | .error e => .error e
      | .ok b => .ok (b, b ≠ .untilClose && persists minor F) := by
  unfold Http1.Framing.framing; rw [if_neg h, if_neg (by simp [hc])]
  cases bodyLength minor F <;> simp

set_option hygiene false in
/-- A head framed with no body: the crate asks `keeps_alive`, the specification `persists`. -/
macro "empty_case" h:term : tactic => `(tactic| (
  have hcf : connectFramedByFields isHead parsed.status.val = true := $h
  simp only [spec_empty h101 hcf]
  apply WP.spec_bind (bf_ne_spec _ _); intro b hb'; subst hb'
  rw [if_pos (by decide)]
  apply WP.spec_bind (keeps_alive_spec parsed); intro k hk
  simp [hk, hp, WP.spec_ok, ofRes, absBody, Except.mapError]))

set_option hygiene false in
/-- A head framed by its fields. -/
macro "body_case" h:term : tactic => `(tactic| (
  have hcf : connectFramedByFields isHead parsed.status.val = false := $h
  simp only [spec_body h101 hcf]
  apply WP.spec_bind (body_framing_spec parsed)
  intro r hr
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok]
    cases hbl : bodyLength parsed.minor_version.val parsed.fieldNats with
    | error e => rw [hbl] at hr; simp [ofRes, Except.mapError] at hr
    | ok a =>
      rw [hbl] at hr
      simp only [ofRes, Except.mapError, Except.ok.injEq] at hr
      subst hr
      apply WP.spec_bind (bf_ne_spec _ _); intro b hb'; subst hb'
      cases v <;>
        simp only [absBody, reduceCtorEq, decide_false, decide_true, Bool.not_false,
          Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      all_goals first
        | (simp [WP.spec_ok, ofRes, absBody, Except.mapError]; done)
        | (apply WP.spec_bind (keeps_alive_spec parsed); intro k hk
           simp [hk, hp, WP.spec_ok, ofRes, absBody, Except.mapError])
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok, residual_eq,
      WP.spec_ok]
    cases hbl : bodyLength parsed.minor_version.val parsed.fieldNats with
    | error e' =>
      rw [hbl] at hr
      simp only [ofRes, Except.mapError, Except.error.injEq] at hr ⊢; exact hr
    | ok a => rw [hbl] at hr; simp [ofRes, Except.mapError] at hr))

/-- **`framing` is RFC 9112 6.3 and 9.3.** For every head whose minor version is 0 or 1, and
whether the request was HEAD, `framing` returns the specification's framing and persistence over
the head's status, minor version and field lines, or the crate's error for the specification's
refusal. -/
theorem framing_spec (parsed : head.ResponseHead) (isHead : Bool)
    (hv : parsed.minor_version.val ≤ 1) :
    framing.framing parsed isHead ⦃ r => ofRes (fun p => (absBody p.1, p.2)) r =
      (Http1.Framing.framing parsed.status.val parsed.minor_version.val parsed.fieldNats
        isHead).mapError refusalErr ⦄ := by
  have hp : (!connectionHas parsed.fieldNats (ascii "close") &&
      (decide (parsed.minor_version.val = 1) ||
        connectionHas parsed.fieldNats (ascii "keep-alive"))) =
      persists parsed.minor_version.val parsed.fieldNats := by
    have : decide (parsed.minor_version.val = 1) = decide (1 ≤ parsed.minor_version.val) := by
      by_cases h : parsed.minor_version.val = 1 <;> simp [h] <;> omega
    simp [persists, this]
  unfold framing.framing
  split
  · rename_i heq
    have : parsed.status.val = 101 := by rw [heq]; rfl
    simp [Http1.Framing.framing, this, WP.spec_ok, ofRes, absBody, Except.mapError]
  · rename_i hn
    have h101 : parsed.status.val ≠ 101 := fun e => hn (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases ha : 100#u16 ≤ parsed.status
    · rw [if_pos ha]
      by_cases hb : parsed.status ≤ 199#u16
      · rw [if_pos hb]
        empty_case (by simp only [connectFramedByFields, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]; scalar_tac)
      rw [if_neg hb]
      have hb' : ¬ parsed.status.val ≤ 199 := by scalar_tac
      split
      · rename_i heq
        have : parsed.status.val = 204 := by rw [heq]; rfl
        empty_case (by simp [connectFramedByFields, this])
      · rename_i heq
        have : parsed.status.val = 304 := by rw [heq]; rfl
        empty_case (by simp [connectFramedByFields, this])
      · rename_i h4 h3
        have h4' : parsed.status.val ≠ 204 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have h3' : parsed.status.val ≠ 304 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        by_cases hh : isHead
        · rw [if_pos hh]; empty_case (by simp [connectFramedByFields, hh])
        · rw [if_neg hh]; body_case (by simp [connectFramedByFields, hh, h4', h3', hb'])
    · rw [if_neg ha]
      have ha' : ¬ 100 ≤ parsed.status.val := by scalar_tac
      split
      · rename_i heq
        have : parsed.status.val = 204 := by rw [heq]; rfl
        empty_case (by simp [connectFramedByFields, this])
      · rename_i heq
        have : parsed.status.val = 304 := by rw [heq]; rfl
        empty_case (by simp [connectFramedByFields, this])
      · rename_i h4 h3
        have h4' : parsed.status.val ≠ 204 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have h3' : parsed.status.val ≠ 304 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        by_cases hh : isHead
        · rw [if_pos hh]; empty_case (by simp [connectFramedByFields, hh])
        · rw [if_neg hh]; body_case (by simp [connectFramedByFields, hh, h4', h3', ha'])

end frame

end http1
