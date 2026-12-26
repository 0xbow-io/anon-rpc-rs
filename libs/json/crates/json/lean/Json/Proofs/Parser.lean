/-
The text parser's steps (`src/read.rs`), proved on the extracted code: each reads the grammar's
next piece of the source at the parser's position and moves past it, or refuses.
-/
module
public import Aeneas
public import Json.Funs
public import Json.Proofs.Grammar
public import Json.Proofs.Scan
public import Json.Proofs.Value
public import Json.Proofs.Text
public import Json.Proofs.Utf8
public import Json.Proofs.Denote
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

-- A `str` is its bytes, and the scans take the one as the other. Reducibility only steers how
-- `simp` and `rw` match terms here; the kernel checks every proof as before.
set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- The parser reads text, not a parsed value. -/
def Parser.Text (p : Parser) : Prop := ∃ s q, p.store = .Text s q

theorem is_value_text {p : Parser} (h : p.Text) : Parser.is_value p = ok false := by
  obtain ⟨s, q, h⟩ := h
  simp [Parser.is_value, h]

/-- A `str` is its bytes, though `Str` unfolds only at default transparency. -/
theorem as_bytes_bind {α : Type} (s : Str) (f : Slice Std.U8 → Result α) :
    Std.bind (core.str.Str.as_bytes s) f = f s := bind_ok (α := Slice Std.U8) _ _

theorem byte_eq (p : Parser) : Parser.byte p = ok (scan.rest p.src p.pos).head? := by
  unfold Parser.byte
  rw [as_bytes_bind, get_eq]
  cases (scan.rest p.src p.pos).head? <;> simp [core.option.OptionShared0T.copied]

theorem text_peek_eq (p : Parser) : Parser.text_peek p = (match (scan.rest p.src p.pos).head? with
    | none => ok (none, p)
    | some b => if isWs b then (do
        let i1 ← p.pos + 1#usize
        let i2 ← blank_end p.src i1
        ok ((scan.rest p.src i2).head?, { p with pos := i2 }))
      else ok (some b, p)) := by
  unfold Parser.text_peek
  rw [byte_eq, bind_ok]
  cases (scan.rest p.src p.pos).head? with
  | none => rfl
  | some b =>
    simp only
    split
    · rw [ite_eq_left (show isWs _ from .inl rfl), as_bytes_bind]; simp only [bind_ok, byte_eq]
    · rw [ite_eq_left (show isWs _ from .inr (.inr (.inl rfl))), as_bytes_bind]; simp only [bind_ok, byte_eq]
    · rw [ite_eq_left (show isWs _ from .inr (.inl rfl)), as_bytes_bind]; simp only [bind_ok, byte_eq]
    · rw [ite_eq_left (show isWs _ from .inr (.inr (.inr rfl))), as_bytes_bind]; simp only [bind_ok, byte_eq]
    · rename_i h1 h2 h3 h4
      have h : ¬ isWs b := by
        rintro (h | h | h | h)
        · exact h1 (UScalar.eq_of_val_eq h)
        · exact h3 (UScalar.eq_of_val_eq h)
        · exact h2 (UScalar.eq_of_val_eq h)
        · exact h4 (UScalar.eq_of_val_eq h)
      rw [ite_eq_right h]

/-- `text_peek` passes over all the space at the position and answers the octet after it. -/
theorem text_peek_spec {p : Parser} (fits : Fits p.src) :
    ∃ w j, Parser.text_peek p = ok ((scan.rest p.src j).head?, { p with pos := j }) ∧
      Span p.src p.pos w j ∧ Ws w ∧ Stopped isWs (scan.rest p.src j) := by
  rw [text_peek_eq]
  cases h : (scan.rest p.src p.pos).head? with
  | none =>
    refine ⟨[], p.pos, by simp [← h], Span.nil, by simp [Ws], ?_⟩
    intro b hb; rw [h] at hb; cases hb
  | some b =>
    simp only
    by_cases hb : isWs b
    · rw [ite_eq_left hb]
      obtain ⟨r, hr⟩ : ∃ r, scan.rest p.src p.pos = b :: r := by
        cases e : scan.rest p.src p.pos with
        | nil => simp [e] at h
        | cons c r => simp [e] at h; exact ⟨r, by rw [h]⟩
      obtain ⟨i1, hi1, hs1, hr1⟩ := advance_one fits hr
      obtain ⟨w, j, hj, hs, hw, hst⟩ := blank_total fits i1
      refine ⟨b :: w, j, by simp [hi1, hj], hs1.trans hs, ?_, hst⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      exacts [hb, hw c hc]
    · rw [ite_eq_right hb]
      refine ⟨[], p.pos, by simp [← h], Span.nil, by simp [Ws], ?_⟩
      intro c hc; rw [h] at hc; cases hc; exact hb

/-! ## The parser's state -/

/-- The state the text decoders keep: the text store, and none of the enum decoders' modes. -/
def Parser.Plain (p : Parser) : Prop :=
  p.Text ∧ p.content = false ∧ p.strict = false ∧ p.skip_key = .None

/-- The `Value` decoder's pools, which a text store holds beside its scratch string. -/
def Parser.poolsOf (p : Parser) : Option value.decode.Pools :=
  match p.store with
  | .Text _ pools => some pools
  | .Tree _ => none

/-- `m`, run on `p`, answers `Ok` only after reading a text of `R` from `p`'s position, and leaves
the parser plain on the same source. -/
def Sound {α : Type} (p : Parser) (m : Result (core.result.Result α error.Error × Parser))
    (R : Text → α → Prop) : Prop :=
  ∀ x q, m = ok (.Ok x, q) → q.src = p.src ∧ q.Plain ∧ ∃ t, Span p.src p.pos t q.pos ∧ R t x

/-- The parser at `j` on the same source. -/
theorem plain_at {p : Parser} (hp : p.Plain) (j : Std.Usize) : ({ p with pos := j } : Parser).Plain :=
  hp

theorem text_eat_eq {p : Parser} {b r} (fits : Fits p.src) (h : scan.rest p.src p.pos = b :: r) :
    ∃ j, Parser.text_eat p = ok { p with pos := j } ∧ Span p.src p.pos [b] j ∧ scan.rest p.src j = r := by
  obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
  exact ⟨j, by simp [Parser.text_eat, hj], hs, hr⟩

theorem leave_eq {p q : Parser} (h : Parser.leave p = ok q) :
    q.src = p.src ∧ q.pos = p.pos ∧ q.store = p.store ∧ q.content = p.content ∧
      q.strict = p.strict ∧ q.skip_key = p.skip_key := by
  unfold Parser.leave at h
  by_cases hd : p.remaining_depth < stack.RECURSION_LIMIT
  · simp only [massert, hd, ite_true, bind_ok] at h
    obtain ⟨i, hi, -⟩ := ok_of_spec (U16.add_spec (x := p.remaining_depth) (y := 1#u16) (by
      have := hd; scalar_tac))
    rw [hi, bind_ok, Result.ok.injEq] at h
    subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [massert, hd] at h

theorem leave_plain {p q : Parser} (hp : p.Plain) (h : Parser.leave p = ok q) :
    q.Plain ∧ q.src = p.src ∧ q.pos = p.pos := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leave_eq h
  obtain ⟨⟨s, c, hs⟩, hc, ht, hk⟩ := hp
  exact ⟨⟨⟨s, c, h3.trans hs⟩, h4.trans hc, h5.trans ht, h6.trans hk⟩, h1, h2⟩

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => rw [bind_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_div] at h; exact absurd h div_not_ok

/-- A step that ends in an error answers no `Ok`. -/
theorem err_ne {α β : Type} {m : Result error.Error} {q : β} {x : α} {f : error.Error → β} :
    Std.bind m (fun e => ok (core.result.Result.Err e, f e)) ≠ ok (.Ok x, q) := by
  intro h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  simp [Result.ok.injEq] at h

/-- `text_colon` reads space and a colon. -/
theorem text_colon_ok {p q : Parser} (fits : Fits p.src)
    (h : Parser.text_colon p = ok (.Ok (), q)) :
    ∃ w, Span p.src p.pos (w ++ [0x3A#u8]) q.pos ∧ Ws w ∧ q = { p with pos := q.pos } := by
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  unfold Parser.text_colon at h
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨k, hk, hs2, -⟩ := advance_one fits hr
      rw [hk, bind_ok, Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨w, hs.trans hs2, hw, rfl⟩
    · exact absurd h err_ne

/-- `text_enter` steps over the octet at the position, one level deeper. -/
theorem text_enter_ok {p q : Parser} {b r} (fits : Fits p.src) (hr : scan.rest p.src p.pos = b :: r)
    (h : Parser.text_enter p = ok (.Ok (), q)) :
    Span p.src p.pos [b] q.pos ∧ scan.rest p.src q.pos = r ∧
      q = { p with pos := q.pos, remaining_depth := q.remaining_depth } := by
  unfold Parser.text_enter at h
  by_cases hd : p.remaining_depth > 0#u16
  · simp only [massert, hd, ite_true, bind_ok] at h
    obtain ⟨i, hi, -⟩ := ok_of_spec (U16.sub_spec (x := p.remaining_depth) (y := 1#u16) (by
      have := hd; scalar_tac))
    rw [hi, bind_ok] at h
    split at h
    · exact absurd h err_ne
    · obtain ⟨k, hk, hs, hr'⟩ := advance_one fits hr
      rw [hk, bind_ok, Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hs, hr', rfl⟩
  · simp [massert, hd] at h

/-- `text_next_element` reads the space and comma before an array's next element, or the space
before its end, and leaves the parser before the element or the closing bracket. -/
theorem text_next_element_ok {p q : Parser} {first more f'} (fits : Fits p.src)
    (h : Parser.text_next_element p first = ok (.Ok more, q, f')) :
    q = { p with pos := q.pos } ∧ ∃ w, Ws w ∧
      ((more = false ∧ f' = first ∧ Span p.src p.pos w q.pos ∧
          (scan.rest p.src q.pos).head? = some 0x5D#u8) ∨
        (more = true ∧ f' = false ∧ first = true ∧ Span p.src p.pos w q.pos ∧
          ∃ b, (scan.rest p.src q.pos).head? = some b ∧ b ≠ 0x5D#u8) ∨
        (more = true ∧ f' = false ∧ first = false ∧ ∃ u, Ws u ∧
          Span p.src p.pos (w ++ 0x2C#u8 :: u) q.pos ∧
          ∃ b, (scan.rest p.src q.pos).head? = some b ∧ b ≠ 0x5D#u8)) := by
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  unfold Parser.text_next_element at h
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · rw [Result.ok.injEq] at h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, w, hw, .inl ⟨rfl, rfl, hs, by rw [hr]; rfl⟩⟩
    · rename_i hb
      split at h
      · rename_i hf
        rw [Result.ok.injEq] at h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, w, hw, .inr (.inl ⟨rfl, rfl, hf, hs, b, by rw [hr]; rfl, hb⟩)⟩
      · rename_i hf
        split at h
        · obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr
          obtain ⟨u, l, hpk2, hs3, hu, -⟩ := text_peek_spec (p := { p with pos := k }) fits
          rw [hk, bind_ok] at h
          simp only [hpk2, bind_ok, uncurry_apply_pair] at h
          cases hr3 : scan.rest p.src l with
          | nil => simp only [hr3] at h; exact absurd h err_ne
          | cons c r3 =>
            simp only [hr3, List.head?_cons] at h
            split at h
            · exact absurd h err_ne
            · rename_i hc
              rw [Result.ok.injEq] at h
              simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨rfl, w, hw, .inr (.inr ⟨rfl, by simpa using hf, by simpa using hf, u, hu, ?_, c,
                by rw [hr3]; rfl, hc⟩)⟩
              have := hs.trans (hs2.trans hs3)
              rw [List.singleton_append] at this
              exact this
        · exact absurd h err_ne

theorem tree_text {p : Parser} (h : p.Text) : Parser.tree p = ok (none, fun _ => p) := by
  obtain ⟨s, q, h⟩ := h
  simp [Parser.tree, h]

theorem refused_err {α β : Type} {p : Parser} {e : scan.Refusal} {x : α} {q : Parser}
    {f : error.Error → Parser → β} :
    Std.bind (Parser.refused p e) (fun r => ok (core.result.Result.Err r.1, r.2)) ≠
      ok ((core.result.Result.Ok x : core.result.Result α error.Error), q) := by
  intro h
  obtain ⟨⟨e, p'⟩, -, h⟩ := bind_eq_ok h
  simp [Result.ok.injEq] at h

/-- `skip_value` passes over space and one RFC 8259 value, at any depth. -/
theorem skip_value_ok {p q : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (hp : p.Text) (h : Parser.skip_value p = ok (.Ok (), q)) :
    q = { p with pos := q.pos } ∧ ∃ w v, Span p.src p.pos (w ++ v) q.pos ∧ Ws w ∧ Value v := by
  unfold Parser.skip_value at h
  simp only [tree_text hp, bind_ok, uncurry_apply_pair, as_bytes_bind] at h
  obtain ⟨r, hr, hs⟩ := value_sound fits hi
  rw [hr, bind_ok] at h
  unfold Parser.scanned at h
  cases r with
  | Ok k =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨t, hst, w, v, rfl, hw, hv⟩ := hs k rfl
    exact ⟨rfl, w, v, hst, hw, hv⟩
  | Err e =>
    simp only at h
    obtain ⟨⟨e', p'⟩, -, h⟩ := bind_eq_ok h
    simp [Result.ok.injEq] at h

/-- `finish` accepts only space after the value. -/
theorem finish_ok {p q : Parser} (fits : Fits p.src) (hp : p.Text)
    (h : Parser.finish p = ok (.Ok (), q)) : Ws (scan.rest p.src p.pos) := by
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  unfold Parser.finish at h
  simp only [is_value_text hp, bind_ok, Bool.false_eq_true, ite_false, hpk,
    uncurry_apply_pair] at h
  cases hr : scan.rest p.src j with
  | nil => rw [hs.1, hr, List.append_nil]; exact hw
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    exact absurd h err_ne

/-- `text_end_array` reads space and the closing bracket, one level up. -/
theorem text_end_array_ok {p q : Parser} (fits : Fits p.src) (hp : p.Plain)
    (h : Parser.text_end_array p = ok (.Ok (), q)) :
    q.Plain ∧ q.src = p.src ∧ ∃ w, Ws w ∧ Span p.src p.pos (w ++ [0x5D#u8]) q.pos := by
  unfold Parser.text_end_array at h
  obtain ⟨p1, hl, h⟩ := bind_eq_ok h
  obtain ⟨hp1, hsrc, hpos⟩ := leave_plain hp hl
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p1) (hsrc ▸ fits)
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p1.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨k, hk, hs2, -⟩ := advance_one (hsrc ▸ fits) hr
      rw [hk, bind_ok, Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨hp1, hsrc, w, hw, ?_⟩
      rw [← hsrc, ← hpos]; exact hs.trans hs2
    · obtain ⟨k, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o1, p3⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      rcases o1 with _ | c
      · exact absurd h err_ne
      · simp only at h
        split at h <;> exact absurd h err_ne
    · exact absurd h err_ne

/-- `text_end_object` reads space and the closing brace, one level up. -/
theorem text_end_object_ok {p q : Parser} (fits : Fits p.src) (hp : p.Plain)
    (h : Parser.text_end_object p = ok (.Ok (), q)) :
    q.Plain ∧ q.src = p.src ∧ ∃ w, Ws w ∧ Span p.src p.pos (w ++ [0x7D#u8]) q.pos := by
  unfold Parser.text_end_object at h
  obtain ⟨p1, hl, h⟩ := bind_eq_ok h
  obtain ⟨hp1, hsrc, hpos⟩ := leave_plain hp hl
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p1) (hsrc ▸ fits)
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p1.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨k, hk, hs2, -⟩ := advance_one (hsrc ▸ fits) hr
      rw [hk, bind_ok, Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨hp1, hsrc, w, hw, ?_⟩
      rw [← hsrc, ← hpos]; exact hs.trans hs2
    · exact absurd h err_ne
    · exact absurd h err_ne

/-! ## Strings -/

theorem rest_getElem {src : Slice Std.U8} {i : Std.Usize} {b r} (h : scan.rest src i = b :: r) :
    ∃ hl : i.val < src.val.length, src.val[i.val] = b := by
  refine ⟨lt_of_rest h, ?_⟩
  have := congrArg List.head? h
  simp only [scan.rest, List.head?_drop, List.head?_cons] at this
  simpa [List.getElem?_eq_getElem (lt_of_rest h)] using this

/-- `slice` between the octet after one quotation mark and another cuts out exactly the octets
between them, on a UTF-8 source. -/
theorem slice_quoted {p : Parser} (hv : utf8.Valid p.src.val) {i a e : Std.Usize} {r r'}
    (hq : scan.rest p.src i = 0x22#u8 :: r) (ha : a.val = i.val + 1)
    (he : scan.rest p.src e = 0x22#u8 :: r') (hae : a.val ≤ e.val) :
    ∃ t, Parser.slice p a e = ok t ∧ t.val = p.src.val.extract a.val e.val ∧ utf8.Valid t.val := by
  obtain ⟨hil, hib⟩ := rest_getElem hq
  obtain ⟨hel, heb⟩ := rest_getElem he
  have hva : (⟨a.val⟩ : String.Pos.Raw).IsValid (utf8.str hv) := by
    rw [ha]; exact utf8.valid_after_ascii hv hil (by rw [hib]; decide)
  have hve : (⟨e.val⟩ : String.Pos.Raw).IsValid (utf8.str hv) :=
    utf8.valid_ascii hv hel (by rw [heb]; decide)
  have hba := utf8.boundary_of_valid hv hva
  have hbe := utf8.boundary_of_valid hv hve
  unfold Parser.slice
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, bind_ok, strRange]
  rw [if_pos ⟨hae, by omega, hba, hbe⟩]
  have hx : (Slice.from ((p.src.val.drop a.val).take (e.val - a.val)) (by
      have := p.src.property; simp only [List.length_take, List.length_drop]; omega) :
      Slice Std.U8).val = p.src.val.extract a.val e.val := by
    simp [Slice.from_val, List.extract]
  refine ⟨_, by simp only [core.option.Option.unwrap_or_default], hx, ?_⟩
  rw [hx]; exact utf8.valid_between hv hae (by omega) hva hve

theorem residual_error {α : Type} (e : error.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame error.Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `text_string` on a quotation mark reads the octets up to the first one that stops a string. At a
closing quotation mark it lends them; anywhere else the escaped read takes over from there. -/
theorem text_string_ok {p q : Parser} {cow} (fits : Fits p.src) (hv : utf8.Valid p.src.val) {r}
    (hq : scan.rest p.src p.pos = 0x22#u8 :: r) (h : Parser.text_string p = ok (.Ok cow, q)) :
    ∃ start s j, Span p.src start s j ∧ start.val = p.pos.val + 1 ∧ Clean s ∧
      Stopped (fun b => ¬ Stops b = true) (scan.rest p.src j) ∧
      ((∃ t, cow = .Borrowed t ∧ t.val = s ∧ utf8.Valid s ∧
          Span p.src p.pos (0x22#u8 :: (s ++ [0x22#u8])) q.pos ∧ q = { p with pos := q.pos }) ∨
        ((scan.rest p.src j).head? ≠ some 0x22#u8 ∧ ∃ val, cow = .Owned val ∧
          Parser.escaped_string { p with pos := j } start = ok (.Ok val, q))) := by
  obtain ⟨start, hst, hs1, hr1⟩ := advance_one fits hq
  have hst' : start.val = p.pos.val + 1 := by simpa using hs1.2
  have hi : start.val ≤ p.src.val.length := by have := lt_of_rest hq; omega
  obtain ⟨s, j, hj, hsj, hc, hstop⟩ := escape_at_total fits hi
  unfold Parser.text_string at h
  rw [hst, bind_ok] at h
  unfold Parser.skip_to_escape at h
  simp only [as_bytes_bind, hj, bind_ok, byte_eq] at h
  cases hrj : scan.rest p.src j with
  | nil =>
    rw [hrj] at h
    simp only [List.head?_nil] at h
    obtain ⟨⟨r0, p2⟩, he, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r0 with
    | Ok val =>
      rw [branch_ok, bind_ok] at h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨start, s, j, hsj, hst', hc, hstop, .inr ⟨by rw [hrj]; simp, val, rfl, he⟩⟩
    | Err e =>
      rw [branch_err, bind_ok] at h
      simp only [residual_error, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
      exact absurd h.1 (by simp)
  | cons b r' =>
    rw [hrj] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨t, ht, htv, htu⟩ := slice_quoted (p := { p with pos := j }) hv hq hst' hrj (by
        have := hsj.2; omega)
      obtain ⟨k, hk, hs2, -⟩ := advance_one fits hrj
      simp only [ht, hk, bind_ok, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hts : t.val = s := by
        rw [htv]
        have h1 := hsj.1
        have h2 := hsj.2
        simp only [List.extract, scan.rest] at h1 ⊢
        rw [h1, List.take_left' (by omega)]
      refine ⟨start, s, j, hsj, hst', hc, hstop, .inl ⟨t, rfl, hts, hts ▸ htu, ?_, rfl⟩⟩
      · have := hs1.trans (hsj.trans hs2)
        simp only [List.singleton_append, List.cons_append] at this ⊢
        exact this
    · rename_i hb
      obtain ⟨⟨r0, p2⟩, he, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Ok val =>
        rw [branch_ok, bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨start, s, j, hsj, hst', hc, hstop, .inr ⟨by
        rw [hrj]; simp only [List.head?_cons, Option.some.injEq]; intro hh; exact hb (Option.some.inj hh),
        val, rfl, he⟩⟩
      | Err e =>
        rw [branch_err, bind_ok] at h
        simp only [residual_error, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
        exact absurd h.1 (by simp)

/-- Octets that don't stop a string are characters of one, each standing for itself. -/
theorem clean_unescapes {s : Text} (hs : Clean s) : Chars s ∧ Unescapes s s := by
  induction s with
  | nil => exact ⟨.nil, .nil⟩
  | cons b s ih =>
    have hb := hs b (by simp)
    rw [stops_iff] at hb
    obtain ⟨h1, h2⟩ := ih fun x hx => hs x (by simp [hx])
    exact ⟨.unescaped (by omega) (by omega) (by omega) h1,
      .plain (by omega) (by omega) (by omega) h2⟩

end json.read
