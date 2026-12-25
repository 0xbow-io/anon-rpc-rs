/-
Forward lemmas for the `Value` decoder's reading primitives: each element and member reader,
the depth and close calls, and the front-to-back plans `ArrFwd` and `ObjFwd` of an array's and an
object's text.
-/
module
public import Json.Proofs.ValueAccept
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- Closes a goal left by `split` on a match over octet literals whose case can't hold. -/
macro "lit_case" : tactic => `(tactic| first
  | (rename_i heq; exact absurd heq (by decide))
  | (exfalso; first | (rename_i h1; exact h1 rfl) | (rename_i h1 _; exact h1 rfl) |
      (rename_i h1 _ _; exact h1 rfl) | (rename_i h1 _ _ _; exact h1 rfl)))

/-! ## Space, as the parser passes over it -/

theorem ws_cancel {x : Std.U8} {r R : Text} (hx : ¬ isWs x) (hR : Stopped isWs R) :
    ∀ {w w' : Text}, Ws w → Ws w' → w ++ x :: r = w' ++ R → w = w' ∧ R = x :: r
  | [], [], _, _, h => ⟨rfl, by simpa using h.symm⟩
  | [], b :: w', _, hw', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ hw' b List.mem_cons_self) hx
  | a :: w, [], hw, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    exact absurd (hw a List.mem_cons_self) (hR a (by rw [← h]; rfl))
  | a :: w, b :: w', hw, hw', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h2⟩ := ws_cancel hx hR (fun c hc => hw c (List.mem_cons_of_mem _ hc))
      (fun c hc => hw' c (List.mem_cons_of_mem _ hc)) h
    exact ⟨rfl, h2⟩

/-- `text_peek` before space `w` and the octet `x` answers `x` after the space. -/
theorem peek_at {p : Parser} {w r : Text} {x : Std.U8} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = w ++ x :: r) (hw : Ws w) (hx : ¬ isWs x) :
    ∃ j, Parser.text_peek p = ok (some x, { p with pos := j }) ∧ Span p.src p.pos w j ∧
      scan.rest p.src j = x :: r := by
  obtain ⟨w', j, hpk, hs, hw', hst⟩ := text_peek_spec (p := p) fits
  have e : w ++ x :: r = w' ++ scan.rest p.src j := by rw [← h, hs.1]
  obtain ⟨rfl, hr⟩ := ws_cancel hx hst hw hw' e
  exact ⟨j, by rw [hpk, hr]; rfl, hs, hr⟩

theorem not_ws_close_bracket : ¬ isWs 0x5D#u8 := by decide
theorem not_ws_close_brace : ¬ isWs 0x7D#u8 := by decide
theorem not_ws_comma : ¬ isWs 0x2C#u8 := by decide
theorem not_ws_colon : ¬ isWs 0x3A#u8 := by decide
theorem not_ws_quote : ¬ isWs 0x22#u8 := by decide

/-! ## Separators -/

/-- Before space and `]`, `text_next_element` answers that the array ends. -/
theorem next_element_close {p : Parser} {w r : Text} {first : Bool} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = w ++ 0x5D#u8 :: r) (hw : Ws w) :
    ∃ j, Parser.text_next_element p first = ok (.Ok false, { p with pos := j }, first) ∧
      Span p.src p.pos w j ∧ scan.rest p.src j = 0x5D#u8 :: r := by
  obtain ⟨j, hpk, hs, hr⟩ := peek_at fits h hw not_ws_close_bracket
  refine ⟨j, ?_, hs, hr⟩
  unfold Parser.text_next_element
  rw [hpk, bind_ok]
  rfl

/-- Before the first element, `text_next_element` answers that one follows. -/
theorem next_element_first {p : Parser} {w r : Text} {x : Std.U8} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = w ++ x :: r) (hw : Ws w) (hx : ¬ isWs x) (hx' : x ≠ 0x5D#u8) :
    ∃ j, Parser.text_next_element p true = ok (.Ok true, { p with pos := j }, false) ∧
      Span p.src p.pos w j ∧ scan.rest p.src j = x :: r := by
  obtain ⟨j, hpk, hs, hr⟩ := peek_at fits h hw hx
  refine ⟨j, ?_, hs, hr⟩
  unfold Parser.text_next_element
  rw [hpk, bind_ok]
  simp only [uncurry_apply_pair, ↓reduceIte]
  split
  · exact absurd rfl hx'
  · rfl

/-- Before space, a comma, space and an element, `text_next_element` answers that one follows. -/
theorem next_element_more {p : Parser} {w u r : Text} {x : Std.U8} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = (w ++ 0x2C#u8 :: u) ++ x :: r) (hw : Ws w) (hu : Ws u)
    (hx : ¬ isWs x) (hx' : x ≠ 0x5D#u8) :
    ∃ j, Parser.text_next_element p false = ok (.Ok true, { p with pos := j }, false) ∧
      Span p.src p.pos (w ++ 0x2C#u8 :: u) j ∧ scan.rest p.src j = x :: r := by
  rw [List.append_assoc, List.cons_append] at h
  obtain ⟨j1, hpk, hs1, hr1⟩ := peek_at fits h hw not_ws_comma
  obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr1
  obtain ⟨j, hpk2, hs3, hr3⟩ := peek_at (p := { p with pos := k }) fits hr2 hu hx
  refine ⟨j, ?_, ?_, hr3⟩
  · unfold Parser.text_next_element
    simp only [hpk, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hk, hpk2]
    repeat' split
    all_goals first | rfl | exact absurd rfl hx' | (exfalso; contradiction) | simp_all
  · have := hs1.trans (hs2.trans hs3)
    simpa using this

/-! ## The text still to read, front to back -/

/-- The rest of an array, from where the parser stands: each element after its separator, then
space and `]`. `first` says no element has been read. -/
inductive ArrFwd : Bool → Text → List JVal → Prop
  | close {first w} : Ws w → ArrFwd first (w ++ [0x5D#u8]) []
  | item {first sep v j t js} : KeySep first sep → Den v j → ArrFwd false t js →
      ArrFwd first (sep ++ (v ++ t)) (j :: js)

/-- The rest of an object, from where the parser stands: each member after its separator, then
space and `}`. -/
inductive ObjFwd : Bool → Text → List (Text × JVal) → Prop
  | close {first w} : Ws w → ObjFwd first (w ++ [0x7D#u8]) []
  | item {first sep cs u w v j t ms} : KeySep first sep → Chars cs → Ws u → Ws w → Den v j →
      ObjFwd false t ms →
      ObjFwd first ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ (v ++ t)))) ((cs, j) :: ms)

theorem keySep_ws {first sep u} (hu : Ws u) (h : KeySep first sep) : KeySep first (u ++ sep) := by
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, w, u', rfl, hw, hu'⟩
  · refine .inl ⟨rfl, ?_⟩
    intro b hb; rcases List.mem_append.mp hb with hb | hb; exacts [hu b hb, hs b hb]
  · refine .inr ⟨rfl, u ++ w, u', by simp, ?_, hu'⟩
    intro b hb; rcases List.mem_append.mp hb with hb | hb; exacts [hu b hb, hw b hb]

theorem ws_append {u w : Text} (hu : Ws u) (hw : Ws w) : Ws (u ++ w) := by
  intro b hb; rcases List.mem_append.mp hb with hb | hb; exacts [hu b hb, hw b hb]

theorem ArrFwd.ws {first t js u} (hu : Ws u) : ArrFwd first t js → ArrFwd first (u ++ t) js
  | .close hw => by rw [← List.append_assoc]; exact .close (ws_append hu hw)
  | .item hs hv ht => by rw [← List.append_assoc]; exact .item (keySep_ws hu hs) hv ht

theorem ObjFwd.ws {first t ms u} (hu : Ws u) : ObjFwd first t ms → ObjFwd first (u ++ t) ms
  | .close hw => by rw [← List.append_assoc]; exact .close (ws_append hu hw)
  | .item hs hc hu' hw hv ht => by
    have := ObjFwd.item (keySep_ws hu hs) hc hu' hw hv ht
    simpa only [List.append_assoc] using this

theorem ws_nil : Ws [] := fun _ h => by cases h

theorem elements_fwd : ∀ {t es}, DenElements t es →
    ∀ {tail js}, ArrFwd false tail js → ArrFwd true (t ++ tail) (es ++ js)
  | _, _, .one hw hv hu, tail, js, ht => by
    simpa using ArrFwd.item (.inl ⟨rfl, hw⟩) hv (ht.ws hu)
  | _, _, .more he hw hv hu, tail, js, ht => by
    have := elements_fwd he
      (ArrFwd.item (sep := 0x2C#u8 :: _) (.inr ⟨rfl, [], _, rfl, ws_nil, hw⟩) hv (ht.ws hu))
    simpa using this

theorem members_fwd : ∀ {t ms}, DenMembers t ms →
    ∀ {tail ns}, ObjFwd false tail ns → ObjFwd true (t ++ tail) (ms ++ ns)
  | _, _, .one hn hw hv hu, tail, ns, ht => by
    obtain ⟨w0, u, rfl, hw0, hc, hu'⟩ := hn
    simpa using ObjFwd.item (.inl ⟨rfl, hw0⟩) hc hu' hw hv (ht.ws hu)
  | _, _, .more hm hn hw hv hu, tail, ns, ht => by
    obtain ⟨w0, u, rfl, hw0, hc, hu'⟩ := hn
    have := members_fwd hm (ObjFwd.item (sep := 0x2C#u8 :: w0) (.inr ⟨rfl, [], w0, rfl, ws_nil, hw0⟩)
      hc hu' hw hv (ht.ws hu))
    simpa using this

/-- An array's text past its `[`, front to back. -/
theorem arr_fwd {v es} (h : Den v (.arr es)) : ∃ t, v = 0x5B#u8 :: t ∧ ArrFwd true t es := by
  cases h with
  | noElements hw => exact ⟨_, rfl, .close hw⟩
  | array he =>
    refine ⟨_, rfl, ?_⟩
    simpa using elements_fwd he (ArrFwd.close (first := false) ws_nil)

/-- An object's text past its `{`, front to back. -/
theorem obj_fwd {v ms} (h : Den v (.obj ms)) : ∃ t, v = 0x7B#u8 :: t ∧ ObjFwd true t ms := by
  cases h with
  | noMembers hw => exact ⟨_, rfl, .close hw⟩
  | object hm =>
    refine ⟨_, rfl, ?_⟩
    simpa using members_fwd hm (ObjFwd.close (first := false) ws_nil)

/-! ## Depth -/

theorem rl_val : stack.RECURSION_LIMIT.val = 128 := by unfold stack.RECURSION_LIMIT; rfl

theorem leave_ok {p : Parser} (hd : p.remaining_depth.val < 128) :
    ∃ rd : Std.U16, rd.val = p.remaining_depth.val + 1 ∧
      Parser.leave p = ok { p with remaining_depth := rd } := by
  unfold Parser.leave
  have hd' : p.remaining_depth < stack.RECURSION_LIMIT := by
    show p.remaining_depth.val < stack.RECURSION_LIMIT.val; rw [rl_val]; exact hd
  simp only [massert, hd', ite_true, bind_ok]
  obtain ⟨i, hi, hv⟩ := ok_of_spec (U16.add_spec (x := p.remaining_depth) (y := 1#u16) (by
    scalar_tac))
  exact ⟨i, by rw [hv]; rfl, by rw [hi, bind_ok]⟩

theorem enter_ok {p : Parser} {r : Text} {b : Std.U8} (fits : Fits p.src)
    (hr : scan.rest p.src p.pos = b :: r) (hd : 2 ≤ p.remaining_depth.val) :
    ∃ j rd, Parser.text_enter p = ok (.Ok (), { p with pos := j, remaining_depth := rd }) ∧
      rd.val + 1 = p.remaining_depth.val ∧ Span p.src p.pos [b] j ∧ scan.rest p.src j = r := by
  unfold Parser.text_enter
  have hd' : p.remaining_depth > 0#u16 := by
    show (0#u16).val < p.remaining_depth.val; simp; omega
  simp only [massert, hd', ite_true, bind_ok]
  obtain ⟨i, hi, hv⟩ := ok_of_spec (U16.sub_spec (x := p.remaining_depth) (y := 1#u16) (by
    scalar_tac))
  rw [hi, bind_ok]
  have hi0 : ¬ i = 0#u16 := by
    intro e; have := congrArg UScalar.val e; simp at this; scalar_tac
  rw [if_neg hi0]
  obtain ⟨k, hk, hs, hr'⟩ := advance_one fits hr
  refine ⟨k, i, by rw [hk, bind_ok], by scalar_tac, hs, hr'⟩

/-- Before space and `]`, `text_end_array` reads them and goes one level up. -/
theorem end_array_ok {p : Parser} {w r : Text} (fits : Fits p.src) (hd : p.remaining_depth.val < 128)
    (h : scan.rest p.src p.pos = w ++ 0x5D#u8 :: r) (hw : Ws w) :
    ∃ j rd, Parser.text_end_array p = ok (.Ok (), { p with pos := j, remaining_depth := rd }) ∧
      rd.val = p.remaining_depth.val + 1 ∧ Span p.src p.pos (w ++ [0x5D#u8]) j ∧
      scan.rest p.src j = r := by
  obtain ⟨rd, hrd, hl⟩ := leave_ok hd
  obtain ⟨j1, hpk, hs1, hr1⟩ := peek_at (p := { p with remaining_depth := rd }) fits h hw
    not_ws_close_bracket
  obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr1
  refine ⟨k, rd, ?_, hrd, by simpa using hs1.trans hs2, hr2⟩
  unfold Parser.text_end_array
  rw [hl, bind_ok, hpk, bind_ok]
  simp only [uncurry_apply_pair]
  split
  all_goals first | (rw [hk, bind_ok]; done) | (rename_i heq; exact absurd heq (by decide)) |
    (exfalso; first | (rename_i h1; exact h1 rfl) | (rename_i h1 _; exact h1 rfl) |
      (rename_i h1 _ _; exact h1 rfl))

/-- Before space and `}`, `text_end_object` reads them and goes one level up. -/
theorem end_object_ok {p : Parser} {w r : Text} (fits : Fits p.src) (hd : p.remaining_depth.val < 128)
    (h : scan.rest p.src p.pos = w ++ 0x7D#u8 :: r) (hw : Ws w) :
    ∃ j rd, Parser.text_end_object p = ok (.Ok (), { p with pos := j, remaining_depth := rd }) ∧
      rd.val = p.remaining_depth.val + 1 ∧ Span p.src p.pos (w ++ [0x7D#u8]) j ∧
      scan.rest p.src j = r := by
  obtain ⟨rd, hrd, hl⟩ := leave_ok hd
  obtain ⟨j1, hpk, hs1, hr1⟩ := peek_at (p := { p with remaining_depth := rd }) fits h hw
    not_ws_close_brace
  obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr1
  refine ⟨k, rd, ?_, hrd, by simpa using hs1.trans hs2, hr2⟩
  unfold Parser.text_end_object
  rw [hl, bind_ok, hpk, bind_ok]
  simp only [uncurry_apply_pair]
  split
  all_goals first | (rw [hk, bind_ok]; done) | (rename_i heq; exact absurd heq (by decide)) |
    (exfalso; first | (rename_i h1; exact h1 rfl) | (rename_i h1 _; exact h1 rfl) |
      (rename_i h1 _ _; exact h1 rfl))

/-- Before space and `:`, `text_colon` reads them. -/
theorem colon_ok {p : Parser} {u r : Text} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = u ++ 0x3A#u8 :: r) (hu : Ws u) :
    ∃ j, Parser.text_colon p = ok (.Ok (), { p with pos := j }) ∧
      Span p.src p.pos (u ++ [0x3A#u8]) j ∧ scan.rest p.src j = r := by
  obtain ⟨j1, hpk, hs1, hr1⟩ := peek_at fits h hu not_ws_colon
  obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr1
  refine ⟨k, ?_, by simpa using hs1.trans hs2, hr2⟩
  unfold Parser.text_colon
  rw [hpk, bind_ok]
  simp only [uncurry_apply_pair]
  split
  all_goals first | (rw [hk, bind_ok]; done) | (rename_i heq; exact absurd heq (by decide)) |
    (exfalso; first | (rename_i h1; exact h1 rfl) | (rename_i h1 _; exact h1 rfl) |
      (rename_i h1 _ _; exact h1 rfl))

/-! ## Names -/

theorem next_key_close {p : Parser} {w r : Text} {first : Bool} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = w ++ 0x7D#u8 :: r) (hw : Ws w) :
    ∃ j, Parser.text_next_key p first = ok (.Ok none, { p with pos := j }, first) ∧
      Span p.src p.pos w j ∧ scan.rest p.src j = 0x7D#u8 :: r := by
  obtain ⟨j, hpk, hs, hr⟩ := peek_at fits h hw not_ws_close_brace
  refine ⟨j, ?_, hs, hr⟩
  unfold Parser.text_next_key
  rw [hpk, bind_ok]
  rfl

theorem next_key_first {p : Parser} {w r : Text} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = w ++ 0x22#u8 :: r) (hw : Ws w) :
    ∃ j, Span p.src p.pos w j ∧ scan.rest p.src j = 0x22#u8 :: r ∧ ∀ cow q,
      Parser.text_string { p with pos := j } = ok (.Ok cow, q) →
      Parser.text_next_key p true = ok (.Ok (some cow), q, false) := by
  obtain ⟨j, hpk, hs, hr⟩ := peek_at fits h hw not_ws_quote
  refine ⟨j, hs, hr, fun cow q hts => ?_⟩
  unfold Parser.text_next_key
  rw [hpk, bind_ok]
  simp only [uncurry_apply_pair]
  split
  · lit_case
  · simp only [massert, Bool.not_true, Bool.false_or, bne_self_eq_false, decide_true,
      Bool.or_true, ite_true, bind_ok, ↓reduceIte, Bool.false_eq_true]
    rw [hts, bind_ok]
    simp only [uncurry_apply_pair]
    rw [branch_ok, bind_ok]

theorem next_key_more {p : Parser} {w u r : Text} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = (w ++ 0x2C#u8 :: u) ++ 0x22#u8 :: r) (hw : Ws w) (hu : Ws u) :
    ∃ j, Span p.src p.pos (w ++ 0x2C#u8 :: u) j ∧ scan.rest p.src j = 0x22#u8 :: r ∧ ∀ cow q,
      Parser.text_string { p with pos := j } = ok (.Ok cow, q) →
      Parser.text_next_key p false = ok (.Ok (some cow), q, false) := by
  rw [List.append_assoc, List.cons_append] at h
  obtain ⟨j1, hpk, hs1, hr1⟩ := peek_at fits h hw not_ws_comma
  obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr1
  obtain ⟨j, hpk2, hs3, hr3⟩ := peek_at (p := { p with pos := k }) fits hr2 hu not_ws_quote
  refine ⟨j, by simpa using hs1.trans (hs2.trans hs3), hr3, fun cow q hts => ?_⟩
  unfold Parser.text_next_key
  rw [hpk, bind_ok]
  simp only [uncurry_apply_pair]
  split
  · lit_case
  · simp only [massert, Bool.not_false, Bool.true_or, ite_true, bind_ok, Bool.false_eq_true,
      ↓reduceIte]
    split
    · rw [hk, bind_ok]
      simp only [hpk2, bind_ok, uncurry_apply_pair]
      split
      · split
        · rw [hts, bind_ok]
          simp only [uncurry_apply_pair]
          rw [branch_ok, bind_ok]
        all_goals lit_case
      all_goals lit_case
    all_goals lit_case

end json.read
