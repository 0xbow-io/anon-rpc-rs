/-
Totality of the text reader, on any text: the scan, the separators, the number and string
readers and `start` answer without a panic and say how far they read. A float is finite only
where `FloatsFinite` holds, which binary64 does but Lean's opaque `Float` can't show.
-/
module
public import Json.Proofs.ValueExample
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- `q` is `p` read on: only the position moved, forward, and within the text. -/
def Adv (p q : Parser) : Prop :=
  q = { p with pos := q.pos } ∧ p.pos.val ≤ q.pos.val ∧ q.pos.val ≤ p.src.val.length

theorem Adv.refl {p : Parser} (hi : p.pos.val ≤ p.src.val.length) : Adv p p := ⟨rfl, le_rfl, hi⟩

theorem Adv.trans {p q r : Parser} (h1 : Adv p q) (h2 : Adv q r) : Adv p r := by
  obtain ⟨e1, a1, b1⟩ := h1
  obtain ⟨e2, a2, b2⟩ := h2
  refine ⟨?_, by omega, ?_⟩
  · rw [e2, e1]
  · have : q.src = p.src := by rw [e1]
    rw [this] at b2; exact b2

theorem Adv.src {p q : Parser} (h : Adv p q) : q.src = p.src := by rw [h.1]

theorem adv_at {p : Parser} {j : Std.Usize} (h1 : p.pos.val ≤ j.val) (h2 : j.val ≤ p.src.val.length) :
    Adv p { p with pos := j } := ⟨rfl, h1, h2⟩

theorem adv_span {p : Parser} {t : Text} {j : Std.Usize} (hs : Span p.src p.pos t j)
    (hi : p.pos.val ≤ p.src.val.length) : Adv p { p with pos := j } :=
  adv_at (by have := hs.2; omega) (hs.le hi)

theorem category_ok (c : error.Syntax) : ∃ k, error.Syntax.category c = ok k := by
  cases c <;> exact ⟨_, rfl⟩

theorem syntax_ok (c : error.Syntax) (i : Std.Usize) : ∃ e, error.Error.syntax c i = ok e := by
  obtain ⟨k, hk⟩ := category_ok c
  unfold error.Error.syntax error.Error.new
  simp [error.Syntax.message, hk]

theorem error_ok (p : Parser) (c : error.Syntax) : ∃ e, Parser.error p c = ok e :=
  syntax_ok c p.pos

theorem peek_error_ok {p : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (c : error.Syntax) : ∃ e, Parser.peek_error p c = ok e := by
  unfold Parser.peek_error
  obtain ⟨i, hi1, -⟩ := ok_of_spec (Usize.add_spec (x := p.pos) (y := 1#usize) (by
    unfold Fits at fits; scalar_tac))
  rw [hi1, bind_ok]
  simp only [core.str.Str.len, bind_ok, lift]
  exact syntax_ok _ _

/-- `text_peek` from a position within the text reads on within it. -/
theorem peek_adv {p : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length) :
    ∃ j, Parser.text_peek p = ok ((scan.rest p.src j).head?, { p with pos := j }) ∧
      Adv p { p with pos := j } := by
  obtain ⟨w, j, hpk, hs, -, -⟩ := text_peek_spec (p := p) fits
  exact ⟨j, hpk, adv_span hs hi⟩

theorem lt_of_head {src : Slice Std.U8} {j : Std.Usize} {b : Std.U8} (h : (scan.rest src j).head? = some b) :
    j.val < src.val.length := by
  unfold scan.rest at h
  by_contra hc
  rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h

theorem adv_one {p : Parser} (fits : Fits p.src) {b : Std.U8} (h : (scan.rest p.src p.pos).head? = some b) :
    ∃ j, p.pos + 1#usize = ok j ∧ Adv p { p with pos := j } := by
  have hl := lt_of_head h
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := p.pos) (y := 1#usize) (by
    unfold Fits at fits; scalar_tac))
  exact ⟨j, hj, adv_at (by scalar_tac) (by scalar_tac)⟩

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem with_pos_pos (p : Parser) (j k : Std.Usize) :
    ({ ({ p with pos := j } : Parser) with pos := k } : Parser) = { p with pos := k } := rfl

/-- `peek_error` past `text_peek`, from a position within the text. -/
theorem peek_err_at {p : Parser} (fits : Fits p.src) {j : Std.Usize} (h : Adv p { p with pos := j })
    (c : error.Syntax) : ∃ e, Parser.peek_error { p with pos := j } c = ok e :=
  peek_error_ok (p := { p with pos := j }) fits h.2.2 c

/-- `text_next_element` answers, from a position within the text, and reads on within it. -/
theorem next_element_total {p : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (first : Bool) : ∃ r q f', Parser.text_next_element p first = ok (r, q, f') ∧ Adv p q := by
  obtain ⟨j, hpk, hadv⟩ := peek_adv fits hi
  unfold Parser.text_next_element
  simp only [hpk, bind_ok, uncurry_apply_pair]
  cases hh : (scan.rest p.src j).head? with
  | none =>
    obtain ⟨e, he⟩ := peek_err_at fits hadv .EofWhileParsingList
    simp only [he, bind_ok]
    exact ⟨_, _, _, rfl, hadv⟩
  | some b =>
    try simp only
    split
    · exact ⟨_, _, _, rfl, hadv⟩
    · split
      · exact ⟨_, _, _, rfl, hadv⟩
      · split
        · obtain ⟨k, hk, hadv1⟩ := adv_one (p := { p with pos := j }) fits hh
          simp only [hk, bind_ok]
          obtain ⟨m, hpk2, hadv2⟩ := peek_adv (p := { p with pos := k }) fits hadv1.2.2
          simp only [hpk2, bind_ok, uncurry_apply_pair]
          simp only [with_pos_pos] at hadv2 ⊢
          have hA := hadv.trans (hadv1.trans hadv2)
          cases hh2 : (scan.rest p.src m).head? with
          | none =>
            obtain ⟨e, he⟩ := peek_err_at fits hA .EofWhileParsingValue
            simp only [he, bind_ok]
            exact ⟨_, _, _, rfl, hA⟩
          | some b2 =>
            try simp only
            split
            · obtain ⟨e, he⟩ := peek_err_at fits hA .TrailingComma
              simp only [he, bind_ok]
              exact ⟨_, _, _, rfl, hA⟩
            · exact ⟨_, _, _, rfl, hA⟩
        · obtain ⟨e, he⟩ := peek_err_at fits hadv .ExpectedListCommaOrEnd
          simp only [he, bind_ok]
          exact ⟨_, _, _, rfl, hadv⟩

/-- `q` is `p` read on within the text, with its depth `d`. -/
def AdvD (p q : Parser) : Prop :=
  q = { p with pos := q.pos, remaining_depth := q.remaining_depth } ∧ p.pos.val ≤ q.pos.val ∧
    q.pos.val ≤ p.src.val.length

theorem Adv.advD {p q : Parser} (h : Adv p q) : AdvD p q := by
  obtain ⟨e, a, b⟩ := h
  refine ⟨?_, a, b⟩
  rw [e]

theorem leave_total {p : Parser} (hrd : p.remaining_depth.val < 128) :
    ∃ q, Parser.leave p = ok q ∧ q = { p with remaining_depth := q.remaining_depth } ∧
      q.remaining_depth.val = p.remaining_depth.val + 1 := by
  unfold Parser.leave
  rw [fb_massert (show p.remaining_depth < stack.RECURSION_LIMIT by
    rw [fb_rl]; scalar_tac), bind_ok]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U16.add_spec (x := p.remaining_depth) (y := 1#u16) (by scalar_tac))
  rw [hi, bind_ok]
  exact ⟨_, rfl, rfl, by scalar_tac⟩

/-- `text_end_array` answers from within the text, one level up. -/
theorem end_array_total {p : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (hrd : p.remaining_depth.val < 128) :
    ∃ r q, Parser.text_end_array p = ok (r, q) ∧ AdvD p q ∧
      q.remaining_depth.val = p.remaining_depth.val + 1 ∧ (r = .Ok () → p.pos.val < q.pos.val) := by
  obtain ⟨p1, hl, hp1, hrd1⟩ := leave_total hrd
  unfold Parser.text_end_array
  rw [hl, bind_ok]
  have fits1 : Fits p1.src := by rw [hp1]; exact fits
  have hi1 : p1.pos.val ≤ p1.src.val.length := by rw [hp1]; exact hi
  obtain ⟨j, hpk, hadv⟩ := peek_adv fits1 hi1
  simp only [hpk, bind_ok, uncurry_apply_pair]
  have key : ∀ k, Adv p1 { p1 with pos := k } → AdvD p { p1 with pos := k } := by
    rintro k ⟨-, a, b⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1]
    · rw [hp1] at a; exact a
    · rw [hp1] at b; exact b
  cases hh : (scan.rest p1.src j).head? with
  | none =>
    obtain ⟨e, he⟩ := peek_err_at fits1 hadv .EofWhileParsingList
    simp only [he, bind_ok]
    exact ⟨_, _, rfl, key _ hadv, hrd1, by intro h; cases h⟩
  | some b =>
    try simp only
    split
    · obtain ⟨k, hk, hadv1⟩ := adv_one (p := { p1 with pos := j }) fits1 hh
      simp only [hk, bind_ok]
      simp only [with_pos_pos] at hadv1
      refine ⟨_, _, rfl, key _ (hadv.trans hadv1), hrd1, fun _ => ?_⟩
      have h1 := uadd_ok_val hk
      have h2 := hadv.2.1
      have h3 : p1.pos = p.pos := by rw [hp1]
      simp only at h1 h2 ⊢
      rw [h3] at h2
      have h4 : (1#usize : Std.Usize).val = 1 := rfl
      omega
    · obtain ⟨k, hk, hadv1⟩ := adv_one (p := { p1 with pos := j }) fits1 hh
      simp only [hk, bind_ok]
      obtain ⟨m, hpk2, hadv2⟩ := peek_adv (p := { p1 with pos := k }) fits1 hadv1.2.2
      simp only [hpk2, bind_ok, uncurry_apply_pair]
      simp only [with_pos_pos] at hadv1 hadv2 ⊢
      have hA := hadv.trans (hadv1.trans hadv2)
      cases hh2 : (scan.rest p1.src m).head? with
      | none =>
        obtain ⟨e, he⟩ := peek_err_at fits1 hA .TrailingCharacters
        simp only [he, bind_ok]
        exact ⟨_, _, rfl, key _ hA, hrd1, by intro h; cases h⟩
      | some b2 =>
        try simp only
        split
        · obtain ⟨e, he⟩ := peek_err_at fits1 hA .TrailingComma
          simp only [he, bind_ok]
          exact ⟨_, _, rfl, key _ hA, hrd1, by intro h; cases h⟩
        · obtain ⟨e, he⟩ := peek_err_at fits1 hA .TrailingCharacters
          simp only [he, bind_ok]
          exact ⟨_, _, rfl, key _ hA, hrd1, by intro h; cases h⟩
    · obtain ⟨e, he⟩ := peek_err_at fits1 hadv .TrailingCharacters
      simp only [he, bind_ok]
      exact ⟨_, _, rfl, key _ hadv, hrd1, by intro h; cases h⟩

/-- `text_end_object` answers from within the text, one level up. -/
theorem end_object_total {p : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (hrd : p.remaining_depth.val < 128) :
    ∃ r q, Parser.text_end_object p = ok (r, q) ∧ AdvD p q ∧
      q.remaining_depth.val = p.remaining_depth.val + 1 ∧ (r = .Ok () → p.pos.val < q.pos.val) := by
  obtain ⟨p1, hl, hp1, hrd1⟩ := leave_total hrd
  unfold Parser.text_end_object
  rw [hl, bind_ok]
  have fits1 : Fits p1.src := by rw [hp1]; exact fits
  have hi1 : p1.pos.val ≤ p1.src.val.length := by rw [hp1]; exact hi
  obtain ⟨j, hpk, hadv⟩ := peek_adv fits1 hi1
  simp only [hpk, bind_ok, uncurry_apply_pair]
  have key : ∀ k, Adv p1 { p1 with pos := k } → AdvD p { p1 with pos := k } := by
    rintro k ⟨-, a, b⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1]
    · rw [hp1] at a; exact a
    · rw [hp1] at b; exact b
  cases hh : (scan.rest p1.src j).head? with
  | none =>
    obtain ⟨e, he⟩ := peek_err_at fits1 hadv .EofWhileParsingObject
    simp only [he, bind_ok]
    exact ⟨_, _, rfl, key _ hadv, hrd1, by intro h; cases h⟩
  | some b =>
    try simp only
    split
    · obtain ⟨k, hk, hadv1⟩ := adv_one (p := { p1 with pos := j }) fits1 hh
      simp only [hk, bind_ok]
      simp only [with_pos_pos] at hadv1
      refine ⟨_, _, rfl, key _ (hadv.trans hadv1), hrd1, fun _ => ?_⟩
      have h1 := uadd_ok_val hk
      have h2 := hadv.2.1
      have h3 : p1.pos = p.pos := by rw [hp1]
      simp only at h1 h2 ⊢
      rw [h3] at h2
      have h4 : (1#usize : Std.Usize).val = 1 := rfl
      omega
    · obtain ⟨e, he⟩ := peek_err_at fits1 hadv .TrailingComma
      simp only [he, bind_ok]
      exact ⟨_, _, rfl, key _ hadv, hrd1, by intro h; cases h⟩
    · obtain ⟨e, he⟩ := peek_err_at fits1 hadv .TrailingCharacters
      simp only [he, bind_ok]
      exact ⟨_, _, rfl, key _ hadv, hrd1, by intro h; cases h⟩

/-- `text_colon` answers from within the text. -/
theorem colon_total {p : Parser} (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length) :
    ∃ r q, Parser.text_colon p = ok (r, q) ∧ Adv p q := by
  obtain ⟨j, hpk, hadv⟩ := peek_adv fits hi
  unfold Parser.text_colon
  simp only [hpk, bind_ok, uncurry_apply_pair]
  cases hh : (scan.rest p.src j).head? with
  | none =>
    obtain ⟨e, he⟩ := peek_err_at fits hadv .EofWhileParsingObject
    simp only [he, bind_ok]
    exact ⟨_, _, rfl, hadv⟩
  | some b =>
    try simp only
    split
    · obtain ⟨k, hk, hadv1⟩ := adv_one (p := { p with pos := j }) fits hh
      simp only [hk, bind_ok]
      simp only [with_pos_pos] at hadv1
      exact ⟨_, _, rfl, hadv.trans hadv1⟩
    · obtain ⟨e, he⟩ := peek_err_at fits hadv .ExpectedColon
      simp only [he, bind_ok]
      exact ⟨_, _, rfl, hadv⟩

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## Totality combinators -/

theorem tot_of {α β : Type} {m : Result α} {f : α → Result β} (hm : ∃ a, m = ok a)
    (hf : ∀ a, ∃ r, f a = ok r) : ∃ r, Std.bind m f = ok r := by
  obtain ⟨a, ha⟩ := hm
  rw [ha, bind_ok]; exact hf a

theorem tbind {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ r, f a = ok r) : ∃ r, Std.bind m f = ok r := by
  obtain ⟨a, ha, hp⟩ := hm
  rw [ha, bind_ok]; exact hf a hp

theorem tbindP {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ r, f a = ok r ∧ Q r) :
    ∃ r, Std.bind m f = ok r ∧ Q r := by
  obtain ⟨a, ha, hp⟩ := hm
  rw [ha, bind_ok]; exact hf a hp

theorem tot_ok {α : Type} (a : α) : ∃ r, (ok a : Result α) = ok r := ⟨a, rfl⟩

theorem tpost {α β : Type} {m : Result α} {f : α → Result β} {Q : β → Prop} (hm : ∃ a, m = ok a)
    (hf : ∀ a, ∃ r, f a = ok r ∧ Q r) : ∃ r, Std.bind m f = ok r ∧ Q r := by
  obtain ⟨a, ha⟩ := hm
  rw [ha, bind_ok]; exact hf a

theorem succ_ok {src : Slice Std.U8} (fits : Fits src) {a : Std.Usize}
    (ha : a.val ≤ src.val.length + 4) : ∃ j, a + 1#usize = ok j ∧ j.val = a.val + 1 := by
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by
    unfold Fits at fits; scalar_tac))
  exact ⟨j, hj, by scalar_tac⟩

/-! ## The number reader answers on any text -/

/-- Every float the reader computes is finite. It holds of binary64, which Lean's `Float` leaves
opaque, so the totality theorems take it as a premise. -/
def FloatsFinite : Prop := ∀ (positive : Bool) (s : Std.U64) (e : Std.I32) (f : F64),
  number.f64_from_parts positive s e = ok (some f) → f.isNaN = false ∧ f.isInf = false

theorem float_value_total (p : Parser) (positive : Bool) (s : Std.U64) (e : Std.I32) :
    ∃ r, Parser.float_value p positive s e = ok r := by
  unfold Parser.float_value
  simp only [number.f64_from_parts, bind_ok]
  split
  · exact tot_of (error_ok p .NumberOutOfRange) (fun _ => tot_ok _)
  · exact tot_ok _

theorem digits_end_total {src : Slice Std.U8} (fits : Fits src) (i : Std.Usize)
    (hi : i.val ≤ src.val.length) : ∃ j, digits_end src i = ok j ∧ j.val ≤ src.val.length := by
  obtain ⟨w, r, h, hw, hr⟩ := split isDigit (rest src i)
  obtain ⟨j, hj, hs, -⟩ := digits_complete fits w i h hw hr
  exact ⟨j, hj, hs.le hi⟩

theorem dec_loop_total (p : Parser) (fits : Fits p.src) (a : Std.Usize) (S : Std.U64) (x : Std.I32)
    (ha : a.val ≤ p.src.val.length) (hx : x.val ≤ 0) :
    ∃ b S' y over, Parser.decimal_loop p.src a p.remaining_depth p.content p.skip_key p.strict
      p.store p.ignored S x = ok (b, S', y, over) ∧ b.val ≤ p.src.val.length ∧ y.val ≤ 0 := by
  obtain ⟨ds, w, h, hds, stop⟩ := split isDigit (rest p.src a)
  obtain ⟨b, S', y, over, hl, -, hy, hs, -⟩ := num_dec_loop p fits ds a S x h hds stop
  have hmin := i32_min
  exact ⟨b, S', y, over, hl, hs.le ha, by rw [hy]; omega⟩

theorem exp_loop_total (p : Parser) (fits : Fits p.src) (a : Std.Usize) (x : Std.I32)
    (ha : a.val ≤ p.src.val.length) (hx : 0 ≤ x.val) :
    ∃ b y over, Parser.exponent_loop p.src a p.remaining_depth p.content p.skip_key p.strict
      p.store p.ignored x = ok (b, y, over) ∧ b.val ≤ p.src.val.length := by
  obtain ⟨ds, w, h, hds, stop⟩ := split isDigit (rest p.src a)
  obtain ⟨b, y, over, hl, hc⟩ := num_exp_loop p fits ds a x x.val.toNat (by omega) h hds stop
  refine ⟨b, y, over, hl, ?_⟩
  split_ifs at hc
  · exact hc.2.2.le ha
  · obtain ⟨-, d1, d2, -, hs⟩ := hc; exact hs.le ha

theorem long_loop_total (p : Parser) (fits : Fits p.src) (a : Std.Usize) (x : Std.I32)
    (ha : a.val ≤ p.src.val.length) (hx : 0 ≤ x.val) :
    ∃ b y, Parser.long_integer_loop p.src a p.remaining_depth p.content p.skip_key p.strict
      p.store p.ignored x = ok (b, y) ∧ b.val ≤ p.src.val.length ∧ 0 ≤ y.val := by
  obtain ⟨ds, w, h, hds, stop⟩ := split isDigit (rest p.src a)
  obtain ⟨b, y, hl, hs, hy⟩ := num_long_loop p fits ds a x h hds stop hx
  have hmax := i32_max
  exact ⟨b, y, hl, hs.le ha, by rw [hy]; omega⟩

theorem exponent_overflow_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (positive z pe : Bool) : ∃ r, Parser.exponent_overflow p positive z pe = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.exponent_overflow
  obtain ⟨j, hj, -⟩ := digits_end_total fits p.pos hi
  split
  · simp only [as_bytes_bind, hj, bind_ok]
    exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)
  · split
    · exact tpost (error_ok p .NumberOutOfRange) (fun _ => ⟨_, rfl, rfl⟩)
    · simp only [as_bytes_bind, hj, bind_ok]
      exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)

theorem exponent_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val < p.src.val.length)
    (positive : Bool) (sig : Std.U64) (start : Std.I32) :
    ∃ r, Parser.exponent p positive sig start = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.exponent
  obtain ⟨i, hi1, hiv⟩ := succ_ok fits (a := p.pos) (by omega)
  rw [hi1, bind_ok, byte_eq, bind_ok]
  refine tbindP (P := fun x : Std.Usize × Bool => x.1.val ≤ p.src.val.length) ?_ ?_
  · try simp only [uncurry_apply_pair]
    cases hh : (scan.rest p.src i).head? with
    | none => exact ⟨_, rfl, by simp only; omega⟩
    | some b =>
      try simp only [uncurry_apply_pair]
      have hl := lt_of_head hh
      split
      · obtain ⟨i3, h3, h3v⟩ := succ_ok fits (a := i) (by omega)
        rw [h3, bind_ok]; exact ⟨_, rfl, by simp only; omega⟩
      · obtain ⟨i3, h3, h3v⟩ := succ_ok fits (a := i) (by omega)
        rw [h3, bind_ok]; exact ⟨_, rfl, by simp only; omega⟩
      · exact ⟨_, rfl, by simp only; omega⟩
  · rintro ⟨i1, pe⟩ hle
    simp only [uncurry_apply_pair] at hle ⊢
    simp only [byte_eq, bind_ok]
    try simp only [uncurry_apply_pair]
    cases hh : (scan.rest p.src i1).head? with
    | none => exact tpost (error_ok _ _) (fun _ => ⟨_, rfl, rfl⟩)
    | some first =>
      try simp only [uncurry_apply_pair]
      have hl := lt_of_head hh
      obtain ⟨i2, h2, h2v⟩ := succ_ok fits (a := i1) (by omega)
      rw [h2, bind_ok]
      split
      · split
        · rename_i c1 c2
          obtain ⟨i3, h3, h3v, -⟩ := ok_of_spec (U8.sub_spec (x := first) (y := 48#u8) (by scalar_tac))
          rw [h3, bind_ok, i32_from, bind_ok]
          obtain ⟨i4, e1, over, hl4, hb4⟩ := exp_loop_total p fits i2 (UScalar.hcast .I32 i3)
            (by omega) (by rw [i32_from_val]; omega)
          rw [hl4, bind_ok]
          try simp only [uncurry_apply_pair]
          split
          · exact exponent_overflow_total { p with pos := i4 } fits hb4 _ _ _
          · split
            · simp only [bind_ok]
              exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)
            · simp only [bind_ok]
              exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)
        · exact tpost (error_ok _ _) (fun _ => ⟨_, rfl, rfl⟩)
      · exact tpost (error_ok _ _) (fun _ => ⟨_, rfl, rfl⟩)

theorem decimal_overflow_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (positive : Bool) (sig : Std.U64) (e : Std.I32) :
    ∃ r, Parser.decimal_overflow p positive sig e = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.decimal_overflow
  obtain ⟨j, hj, hjl⟩ := digits_end_total fits p.pos hi
  simp only [as_bytes_bind, hj, bind_ok, byte_eq]
  cases hh : (scan.rest p.src j).head? with
  | none => exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)
  | some b =>
    have hl := lt_of_head hh
    try simp only [uncurry_apply_pair]
    split
    · exact exponent_total { p with pos := j } fits hl _ _ _
    · exact exponent_total { p with pos := j } fits hl _ _ _
    · exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)

theorem decimal_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val < p.src.val.length)
    (positive : Bool) (sig : Std.U64) (before : Std.I32) (hb : 0 ≤ before.val) :
    ∃ r, Parser.decimal p positive sig before = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.decimal
  obtain ⟨i, hi1, hiv⟩ := succ_ok fits (a := p.pos) (by omega)
  rw [hi1, bind_ok]
  obtain ⟨i1, S', y, over, hl, hb1, hy⟩ := dec_loop_total p fits i sig 0#i32 (by omega) (by decide)
  rw [hl, bind_ok]
  try simp only [uncurry_apply_pair]
  have hmax := i32_max
  have hmin := i32_min
  have hbm : before.val ≤ (I32.max : ℤ) := by scalar_tac
  have hym : (I32.min : ℤ) ≤ y.val := by scalar_tac
  split
  · obtain ⟨i2, h2, -⟩ := ok_of_spec (I32.add_spec (x := before) (y := y) (by omega) (by omega))
    rw [h2, bind_ok]
    exact decimal_overflow_total { p with pos := i1 } fits hb1 _ _ _
  · split
    · rw [byte_eq, bind_ok]
      try simp only [uncurry_apply_pair]
      split
      · exact tpost (peek_error_ok (p := { p with pos := i1 }) fits hb1 _) (fun _ => ⟨_, rfl, rfl⟩)
      · exact tpost (peek_error_ok (p := { p with pos := i1 }) fits hb1 _) (fun _ => ⟨_, rfl, rfl⟩)
    · obtain ⟨i2, h2, -⟩ := ok_of_spec (I32.add_spec (x := before) (y := y) (by omega) (by omega))
      rw [h2, bind_ok, byte_eq, bind_ok]
      try simp only [uncurry_apply_pair]
      cases hh : (scan.rest p.src i1).head? with
      | none => exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)
      | some b =>
        have hl := lt_of_head hh
        try simp only [uncurry_apply_pair]
        split
        · exact exponent_total { p with pos := i1 } fits hl _ _ _
        · exact exponent_total { p with pos := i1 } fits hl _ _ _
        · exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)

theorem long_integer_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (positive : Bool) (sig : Std.U64) : ∃ r, Parser.long_integer p positive sig = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.long_integer
  obtain ⟨i, y, hl, hb, hy⟩ := long_loop_total p fits p.pos 0#i32 hi (by decide)
  rw [hl, bind_ok]
  simp only [byte_eq, bind_ok, uncurry_apply_pair]
  cases hh : (scan.rest p.src i).head? with
  | none => exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)
  | some b =>
    have hlt := lt_of_head hh
    try simp only [uncurry_apply_pair]
    split
    · exact decimal_total { p with pos := i } fits hlt _ _ _ hy
    · exact exponent_total { p with pos := i } fits hlt _ _ _
    · exact exponent_total { p with pos := i } fits hlt _ _ _
    · exact tpost (float_value_total _ _ _ _) (fun _ => ⟨_, rfl, rfl⟩)

theorem negative_integer_total (p : Parser) (sig : Std.U64) :
    ∃ r, Parser.negative_integer p sig = ok r := by
  unfold Parser.negative_integer
  have flt : ∃ r, (do
      let r ← Parser.float_value p false sig 0#i32
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (number.Num.F64 val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          number.Num (core.convert.FromSame error.Error) residual) = ok r := by
    obtain ⟨r, hr⟩ := float_value_total p false sig 0#i32
    rw [hr, bind_ok]
    cases r with
    | Ok v => rw [branch_ok, bind_ok]; exact tot_ok _
    | Err e => simp only [branch_err, bind_ok, residual_error]; exact tot_ok _
  split
  · exact flt
  · rename_i h0
    split
    · exact flt
    · rename_i hle
      rw [negative_magnitude] at hle
      have h0' : sig.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hle' : sig.val ≤ 9223372036854775808 := by scalar_tac
      obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (U64.sub_spec (x := sig) (y := 1#u64) (by scalar_tac))
      rw [hi1, bind_ok]
      simp only [lift, bind_ok]
      have h1 : (1#u64 : Std.U64).val = 1 := rfl
      rw [h1] at hi1v
      have hc : (UScalar.hcast .I64 i1).val = i1.val := by
        rw [UScalar.hcast_val_eq]
        simp only [IScalarTy.numBits]
        rw [_root_.Int.bmod_eq_of_le] <;> omega
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (HNeg.hNeg.step (UScalar.hcast .I64 i1) (by
        intro e; rw [hc] at e
        have : IScalar.min IScalarTy.I64 = -9223372036854775808 := by scalar_tac
        rw [this] at e; omega))
      rw [hz, bind_ok]
      have hmin : IScalar.min IScalarTy.I64 = -9223372036854775808 := by scalar_tac
      obtain ⟨w, hw, -⟩ := ok_of_spec (I64.sub_spec (x := z) (y := 1#i64) (by
        rw [hzv, hc]; scalar_tac) (by rw [hzv, hc]; scalar_tac))
      rw [hw, bind_ok]
      exact tot_ok _

theorem after_integer_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (positive : Bool) (sig : Std.U64) : ∃ r, Parser.after_integer p positive sig = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.after_integer
  have plain : ∃ r, (if positive = true then ok (core.result.Result.Ok (number.Num.U64 sig), p)
      else do
        let r ← Parser.negative_integer p sig
        ok (r, p)) = ok r ∧ r.2 = { p with pos := r.2.pos } := by
    split
    · exact ⟨_, rfl, rfl⟩
    · exact tpost (negative_integer_total p sig) (fun _ => ⟨_, rfl, rfl⟩)
  rw [byte_eq, bind_ok]
  cases hh : (scan.rest p.src p.pos).head? with
  | none => exact plain
  | some b =>
    have hlt := lt_of_head hh
    try simp only [uncurry_apply_pair]
    have tryk : ∀ {m : Result ((core.result.Result F64 error.Error) × Parser)},
        (∃ r, m = ok r ∧ r.2 = { p with pos := r.2.pos }) →
        ∃ r, (do
          let (r, self1) ← m
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok (number.Num.F64 val), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                number.Num (core.convert.FromSame error.Error) residual
            ok (r1, self1)) = ok r ∧ r.2 = { p with pos := r.2.pos } := by
      intro m hm
      obtain ⟨⟨r, q⟩, hr, hq⟩ := hm
      rw [hr, bind_ok]
      try simp only [uncurry_apply_pair]
      cases r with
      | Ok v => rw [branch_ok, bind_ok]; exact ⟨_, rfl, hq⟩
      | Err e => rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]; exact ⟨_, rfl, hq⟩
    split
    · exact tryk (decimal_total p fits hlt _ _ _ (by decide))
    · exact tryk (exponent_total p fits hlt _ _ _)
    · exact tryk (exponent_total p fits hlt _ _ _)
    · exact plain

theorem integer_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (positive : Bool) : ∃ r, Parser.integer p positive = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.integer
  rw [byte_eq, bind_ok]
  cases hh : (scan.rest p.src p.pos).head? with
  | none => exact tpost (error_ok _ _) (fun _ => ⟨_, rfl, rfl⟩)
  | some first =>
    have hlt := lt_of_head hh
    try simp only [uncurry_apply_pair]
    obtain ⟨i, h1, h1v⟩ := succ_ok fits (a := p.pos) (by omega)
    rw [h1, bind_ok]
    have hil : i.val ≤ p.src.val.length := by omega
    split
    · rw [byte_eq, bind_ok]
      try simp only [uncurry_apply_pair]
      cases hh2 : (scan.rest p.src i).head? with
      | none => exact after_integer_total { p with pos := i } fits hil _ _
      | some b =>
        try simp only [uncurry_apply_pair]
        split
        · split
          · exact tpost (peek_error_ok (p := { p with pos := i }) fits hil _) (fun _ => ⟨_, rfl, rfl⟩)
          · exact after_integer_total { p with pos := i } fits hil _ _
        · exact after_integer_total { p with pos := i } fits hil _ _
    · split
      · split
        · rename_i c1 c2
          obtain ⟨i1, h2, -, -⟩ := ok_of_spec (U8.sub_spec (x := first) (y := 48#u8) (by scalar_tac))
          rw [h2, bind_ok]
          simp only [lift, bind_ok, as_bytes_bind]
          obtain ⟨x, j, over, hdg, hc⟩ := digits_spec fits i (core.convert.num.FromU64U8.from i1)
          rw [hdg, bind_ok]
          try simp only [uncurry_apply_pair]
          obtain ⟨s, hs, -⟩ := hc
          have hjl : j.val ≤ p.src.val.length := hs.le hil
          split
          · obtain ⟨⟨r, q⟩, hr, hq⟩ := long_integer_total { p with pos := j } fits hjl positive x
            rw [hr, bind_ok]
            try simp only [uncurry_apply_pair]
            cases r with
            | Ok v => rw [branch_ok, bind_ok]; exact ⟨_, rfl, hq⟩
            | Err e => rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]; exact ⟨_, rfl, hq⟩
          · exact after_integer_total { p with pos := j } fits hjl _ _
        · exact tpost (error_ok _ _) (fun _ => ⟨_, rfl, rfl⟩)
      · exact tpost (error_ok _ _) (fun _ => ⟨_, rfl, rfl⟩)

theorem text_number_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length) :
    ∃ r, Parser.text_number p = ok r ∧
      r.2 = { p with pos := r.2.pos } := by
  unfold Parser.text_number
  rw [byte_eq, bind_ok]
  cases hh : (scan.rest p.src p.pos).head? with
  | none =>
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok, reduceCtorEq,
      decide_false, Bool.false_eq_true, ite_false]
    exact integer_total { p with pos := p.pos } fits hi _
  | some b =>
    have hlt := lt_of_head hh
    obtain ⟨i, h1, h1v⟩ := succ_ok fits (a := p.pos) (by omega)
    by_cases hb : b = 0x2D#u8
    · subst hb
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.impls.PartialEqU8.eq, bind_ok, decide_true, ite_true, h1]
      exact integer_total { p with pos := i } fits (by simp only; omega) _
    · simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.impls.PartialEqU8.eq, bind_ok, hb, decide_false, Bool.false_eq_true, ite_false]
      exact integer_total { p with pos := p.pos } fits hi _

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- A loop whose every pass is `ok`, and whose passes that go on lower a measure, is `ok`. -/
theorem loop_total {α β : Type} (body : α → Result (ControlFlow α β)) (μ : α → Nat)
    (Inv : α → Prop) (Q : β → Prop)
    (h : ∀ x, Inv x → ∃ r, body x = ok r ∧ (∀ y, r = cont y → Inv y ∧ μ y < μ x) ∧
      (∀ z, r = done z → Q z)) :
    ∀ x, Inv x → ∃ z, loop body x = ok z ∧ Q z := by
  suffices H : ∀ n x, μ x < n → Inv x → ∃ z, loop body x = ok z ∧ Q z from
    fun x hx => H _ x (Nat.lt_succ_self _) hx
  intro n
  induction n with
  | zero => intro x h0; omega
  | succ n ih =>
    intro x hx hi
    rw [loop_unfold]
    obtain ⟨r, hb, hc, hd⟩ := h x hi
    rw [hb, bind_ok]
    cases r with
    | cont y => obtain ⟨hy, hμ⟩ := hc y rfl; exact ih y (by omega) hy
    | done z => exact ⟨z, rfl, hd z rfl⟩

theorem refused_total (p : Parser) (fits : Fits p.src) (e : scan.Refusal)
    (he : e.peeked = true → e.at.val ≤ p.src.val.length) :
    ∃ r, Parser.refused p e = ok r ∧ r.2 = { p with pos := e.at } := by
  unfold Parser.refused
  split
  · rename_i hp
    obtain ⟨x, hx⟩ := peek_error_ok (p := { p with pos := e.at }) fits (he hp) e.code
    rw [hx, bind_ok]; exact ⟨_, rfl, rfl⟩
  · obtain ⟨x, hx⟩ := error_ok { p with pos := e.at } e.code
    rw [hx, bind_ok]; exact ⟨_, rfl, rfl⟩

theorem slice_total (p : Parser) (a e : Std.Usize) : ∃ t, Parser.slice p a e = ok t := by
  unfold Parser.slice
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    bind_ok]
  cases strRange { start := a, «end» := e } p.src <;> exact ⟨_, rfl⟩

/-! ## Escapes refuse without peeking -/

theorem hex_nopeek {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) {e : Refusal}
    (h : hex_escape src i = ok (.Err e)) : e.peeked = false := by
  have hb : i.val + 4 ≤ Usize.max := by unfold Fits at fits; omega
  obtain ⟨i1, h1, v1⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain ⟨i2, h2, v2⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 2#usize) (by scalar_tac))
  obtain ⟨i3, h3, v3⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 3#usize) (by scalar_tac))
  obtain ⟨i4, h4, v4⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 4#usize) (by scalar_tac))
  unfold hex_escape at h
  simp only [h1, h2, h3, h4, bind_ok, get_after 0 (i := i) rfl, get_after 1 v1, get_after 2 v2,
    get_after 3 v3] at h
  revert h
  match rest src i with
  | [] => intro h; simp [stopped] at h; subst h; rfl
  | [_] => intro h; simp [stopped] at h; subst h; rfl
  | [_, _] => intro h; simp [stopped] at h; subst h; rfl
  | [_, _, _] => intro h; simp [stopped] at h; subst h; rfl
  | a :: b :: c :: d :: r =>
    intro h
    obtain ⟨oa, ha, -⟩ := nibble_spec a
    obtain ⟨ob, hb, -⟩ := nibble_spec b
    obtain ⟨oc, hc, -⟩ := nibble_spec c
    obtain ⟨od, hd, -⟩ := nibble_spec d
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ha, hb, hc, hd, bind_ok] at h
    rcases oa with _ | oa
    · simp [stopped] at h; subst h; rfl
    rcases ob with _ | ob
    · simp [stopped] at h; subst h; rfl
    rcases oc with _ | oc
    · simp [stopped] at h; subst h; rfl
    rcases od with _ | od
    · simp [stopped] at h; subst h; rfl
    simp only [lift, bind_ok] at h
    repeat (first | (simp at h; done) | (obtain ⟨_, _, h⟩ := bind_eq_ok h))

theorem unicode_nopeek {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) {e : Refusal}
    (h : unicode_escape src i = ok (.Err e)) : e.peeked = false := by
  obtain ⟨res, hres, hsound, -⟩ := hex_escape_spec fits hi
  unfold unicode_escape at h
  cases res with
  | Err e0 =>
    have h0 := hex_nopeek fits hi hres
    simp only [hres, bind_ok, branch_err, residual_err, Result.ok.injEq,
      core.result.Result.Err.injEq] at h
    subst h; exact h0
  | Ok v =>
    simp only [hres, bind_ok, branch_ok] at h
    obtain ⟨g, r, hr, hg⟩ := hsound v rfl
    obtain ⟨j, hj, hs, hrj⟩ := advance 4#usize fits hr (by simp [rfc8259.hex4_length hg])
      (by rintro rfl; simpa using rfc8259.hex4_length hg)
    have hjl : j.val ≤ src.val.length := hs.le hi
    have hjv : j.val = i.val + 4 := by have := hs.2; rw [rfc8259.hex4_length hg] at this; exact this
    obtain ⟨k, hk, hkv⟩ := succ_ok fits (a := j) (by omega)
    obtain ⟨l, hl, hlv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 2#usize) (by
      unfold Fits at fits; scalar_tac))
    obtain ⟨z, hz, -⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 6#usize) (by
      unfold Fits at fits; scalar_tac))
    simp only [hj, bind_ok] at h
    split at h
    · split at h
      · simp only [get_eq, bind_ok] at h
        cases hb0 : (rest src j).head? with
        | none => simp [hb0, stopped] at h; subst h; rfl
        | some b =>
          have hbl := lt_of_head hb0
          simp only [hb0] at h
          split at h
          · simp only [hk, bind_ok, get_eq] at h
            cases hb1 : (rest src k).head? with
            | none => simp [hb1, stopped] at h; subst h; rfl
            | some b2 =>
              have hb1l := lt_of_head hb1
              simp only [hb1] at h
              split at h
              · simp only [hl, bind_ok] at h
                obtain ⟨res2, hres2, -, -⟩ := hex_escape_spec fits (i := l) (by scalar_tac)
                cases res2 with
                | Err e2 =>
                  have h2 := hex_nopeek fits (i := l) (by scalar_tac) hres2
                  simp only [hres2, bind_ok, branch_err, residual_err, Result.ok.injEq,
                    core.result.Result.Err.injEq] at h
                  subst h; exact h2
                | Ok w =>
                  simp only [hres2, bind_ok, branch_ok] at h
                  split at h
                  · split at h
                    · repeat (first | (simp at h; done) | (obtain ⟨_, _, h⟩ := bind_eq_ok h))
                    · simp [hz, stopped] at h; subst h; rfl
                  · simp [hz, stopped] at h; subst h; rfl
              · simp [hl, stopped] at h; subst h; rfl
          · simp [hk, stopped] at h; subst h; rfl
      · split at h
        · split at h
          · simp [stopped] at h; subst h; rfl
          · simp at h
        · simp at h
    · split at h
      · split at h
        · simp [stopped] at h; subst h; rfl
        · simp at h
      · simp at h

theorem escape_nopeek {src i} (fits : Fits src) {e : Refusal} (h : escape src i = ok (.Err e)) :
    e.peeked = false := by
  unfold escape at h
  rw [get_eq] at h
  simp only [bind_ok] at h
  cases hr : (rest src i).head? with
  | none => simp [hr, stopped] at h; subst h; rfl
  | some b =>
    have hl := lt_of_head hr
    obtain ⟨j, hj, hjv⟩ := succ_ok fits (a := i) (by omega)
    simp only [hr] at h
    split at h
    all_goals (simp only [hj, lift, bind_ok, stopped] at h)
    all_goals first
      | (simp at h; done)
      | (exact unicode_nopeek fits (by omega) h)
      | (simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h; subst h; rfl)

/-! ## Literals -/

theorem literal_total {src word : Slice Std.U8} (fits : Fits src) : ∀ (n : Nat) (read i : Std.Usize),
    word.val.length - read.val < n → i.val ≤ src.val.length →
    ∃ r, literal_end_loop read src i word = ok r ∧ ∀ e, r = .Err e → e.peeked = false := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
  intro read i hn hi
  unfold literal_end_loop
  rw [loop_unfold]
  simp only [literal_end_loop.body, get_eq, bind_ok]
  cases hw : (rest word read).head? with
  | none => simp only [bind_ok]; refine ⟨_, rfl, ?_⟩; intro e he; cases he
  | some b =>
    try simp only [uncurry_apply_pair]
    cases hs : (rest src i).head? with
    | none =>
      simp only [stopped, bind_ok]
      refine ⟨_, rfl, ?_⟩; intro e he; cases he; rfl
    | some c =>
      try simp only [uncurry_apply_pair]
      have hl := lt_of_head hs
      have hlw := lt_of_head hw
      obtain ⟨j, hj, hjv⟩ := succ_ok fits (a := i) (by omega)
      rw [hj, bind_ok]
      split
      · simp only [stopped, bind_ok]
        refine ⟨_, rfl, ?_⟩; intro e he; cases he; rfl
      · obtain ⟨read1, h1, h1v⟩ := ok_of_spec (Usize.add_spec (x := read) (y := 1#usize) (by
          have := word.property; scalar_tac))
        simp only [h1, bind_ok]
        simpa only [literal_end_loop, literal_end_loop.body, get_eq, bind_ok] using
          ih read1 j (by scalar_tac) (by omega)

theorem text_ident_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val ≤ p.src.val.length)
    (word : Slice Std.U8) :
    ∃ r, Parser.text_ident p word = ok r ∧ r.2 = { p with pos := r.2.pos } := by
  unfold Parser.text_ident literal_end
  simp only [as_bytes_bind]
  obtain ⟨r, hr, hb⟩ := literal_total (word := word) fits (word.val.length + 1) 0#usize p.pos
    (by simp) hi
  rw [hr, bind_ok]
  unfold Parser.scanned
  cases r with
  | Ok j => exact ⟨_, rfl, rfl⟩
  | Err e =>
    try simp only [uncurry_apply_pair]
    obtain ⟨⟨e', q⟩, hq, hq2⟩ := refused_total p fits e (fun hp => by rw [hb e rfl] at hp; cases hp)
    rw [hq, bind_ok]
    simp only at hq2
    exact ⟨_, rfl, by rw [hq2]⟩

/-! ## Strings -/

theorem try_from_ok (x : Std.U32) :
    ∃ r, U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from x = ok r := by
  simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
  split <;> exact ⟨_, rfl⟩

theorem unescape_body_total (src : Str) (fits : Fits src) (hv : utf8.Valid src.val) (i : Std.Usize)
    (rd : Std.U16) (c : Bool) (sk : read.SkipKey) (st : Bool) (sto : read.Store)
    (ig : Option read.Ignored) (out : String) (hi : i.val ≤ src.val.length) :
    ∃ r, Parser.unescape_loop.body src i rd c sk st sto ig out = ok r ∧
      (∀ y, r = cont y → ∃ j o, y = (src, j, rd, c, sk, st, sto, ig, o) ∧ i.val < j.val ∧
        j.val ≤ src.val.length) ∧
      (∀ z, r = done z → z.2.1 = Parser.mk src z.2.1.pos rd c sk st sto ig) := by
  unfold Parser.unescape_loop.body
  simp only [byte_eq, bind_ok]
  cases hr : (scan.rest src i).head? with
  | none =>
    try simp only [uncurry_apply_pair]
    obtain ⟨e, he⟩ := error_ok (Parser.mk src i rd c sk st sto ig) .EofWhileParsingString
    rw [he, bind_ok]
    exact ⟨_, rfl, (fun y hy => by cases hy), fun z hz => by cases hz; rfl⟩
  | some b =>
    try simp only [uncurry_apply_pair]
    have hl := lt_of_head hr
    obtain ⟨j, hj, hjv⟩ := succ_ok fits (a := i) (by omega)
    split
    · rw [hj, bind_ok]
      exact ⟨_, rfl, (fun y hy => by cases hy), fun z hz => by cases hz; rfl⟩
    · simp only [as_bytes_bind, hj, bind_ok]
      obtain ⟨res, hres, hsound⟩ := escape_sound (src := src) (i := j) fits
      rw [hres, bind_ok]
      cases res with
      | Err e =>
        try simp only [uncurry_apply_pair]
        obtain ⟨⟨e', q⟩, hq, hq2⟩ := refused_total (Parser.mk src i rd c sk st sto ig) fits e
          (fun hp => by rw [escape_nopeek fits hres] at hp; cases hp)
        rw [hq, bind_ok]
        simp only at hq2
        exact ⟨_, rfl, (fun y hy => by cases hy),
          fun z hz => by cases hz; rw [hq2]⟩
      | Ok pe =>
        obtain ⟨point, fin⟩ := pe
        obtain ⟨t, hst, hdec⟩ := hsound point fin rfl
        try simp only [uncurry_apply_pair]
        have hjl : j.val ≤ src.val.length := by omega
        have hle : fin.val ≤ src.val.length := hst.le hjl
        have hlt : i.val < fin.val := by
          have h2 := hst.2
          have := List.length_pos_iff.mpr (decodes_ne_nil hdec)
          omega
        have hpast := valid_past hv hst (decodes_ne_nil hdec) (decodes_ascii hdec)
        obtain ⟨r1, hr1⟩ := try_from_ok point
        rw [hr1, bind_ok]
        refine tbindP (P := fun _ => True) ?_ (fun out1 _ => ?_)
        · cases r1 with
          | Ok byte =>
            simp only [core.num.U8.is_ascii, bind_ok]
            split
            · simp only [lift, bind_ok, Char.Insts.CoreConvertFromU8.from, alloc.string.String.push]
              exact ⟨_, rfl, trivial⟩
            · simp only [lift, bind_ok, core.char.methods.Char.from_u32,
                core.char.methods.Char.REPLACEMENT_CHARACTER, alloc.string.String.push]
              exact ⟨_, rfl, trivial⟩
          | Err _ =>
            simp only [lift, bind_ok, core.char.methods.Char.from_u32,
              core.char.methods.Char.REPLACEMENT_CHARACTER, alloc.string.String.push]
            exact ⟨_, rfl, trivial⟩
        · try simp only [uncurry_apply_pair]
          by_cases hnext : (scan.rest src fin).head? = some 0x5C#u8
          · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
                (scan.rest src fin).head? (some (⟨92#8⟩ : Std.U8)) = ok true := by
              rw [hnext]; rfl
            simp only [he, bind_ok, ite_true]
            exact ⟨_, rfl, fun y hy => by cases hy; exact ⟨_, _, rfl, hlt, hle⟩,
              fun z hz => by cases hz⟩
          · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
                (scan.rest src fin).head? (some (⟨92#8⟩ : Std.U8)) = ok false := by
              cases hh : (scan.rest src fin).head? with
              | none => rfl
              | some x =>
                rw [hh] at hnext
                simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
                simp only [Option.some.injEq] at hnext
                simp only [core.cmp.PartialEqU8, Result.ok.injEq]
                simp only [core.cmp.impls.PartialEqU8.eq, decide_eq_false_iff_not]
                exact hnext
            simp only [he, bind_ok, Bool.false_eq_true, ite_false]
            obtain ⟨s, k, hk, hsk, hclean, hstop⟩ := escape_at_total fits hle
            have hlek : k.val ≤ src.val.length := hsk.le hle
            have hfk : fin.val ≤ k.val := by have := hsk.2; omega
            obtain ⟨sl, hsl, -, hslu⟩ := slice_valid (p := (Parser.mk src k rd c sk st sto ig)) hv hfk hlek hpast
              (valid_at hv hlek (by
                intro x hx
                exact stops_ascii (by have := hstop x hx; simpa using this)))
            refine tbindP (P := fun q : Parser => q = (Parser.mk src k rd c sk st sto ig))
              ⟨_, by simp only [Parser.skip_to_escape, as_bytes_bind, hk, bind_ok], rfl⟩
              (fun q hq => ?_)
            subst hq
            refine tbindP (P := fun t : Str => utf8.Valid t.val) ⟨_, hsl, hslu⟩ (fun t ht => ?_)
            obtain ⟨out2, hout2, -⟩ := push_str_valid out1 ht
            rw [hout2, bind_ok]
            exact ⟨_, rfl, fun y hy => by
              cases hy; exact ⟨_, _, rfl, show i.val < k.val by omega, hlek⟩,
              fun z hz => by cases hz⟩
    · rw [hj, bind_ok]
      obtain ⟨e, he⟩ := error_ok (Parser.mk src j rd c sk st sto ig)
        .ControlCharacterWhileParsingString
      rw [he, bind_ok]
      exact ⟨_, rfl, (fun y hy => by cases hy), fun z hz => by cases hz; rfl⟩

theorem unescape_total (src : Str) (fits : Fits src) (hv : utf8.Valid src.val) (i : Std.Usize)
    (rd : Std.U16) (c : Bool) (sk : read.SkipKey) (st : Bool) (sto : read.Store)
    (ig : Option read.Ignored) (out : String) (hi : i.val ≤ src.val.length) :
    ∃ z, Parser.unescape_loop src i rd c sk st sto ig out = ok z ∧
      z.2.1 = Parser.mk src z.2.1.pos rd c sk st sto ig := by
  unfold Parser.unescape_loop
  refine loop_total (α := Str × Std.Usize × Std.U16 × Bool × read.SkipKey × Bool × read.Store ×
      Option read.Ignored × String) (β := (core.result.Result Unit error.Error) × Parser × String)
    _ (fun x => src.val.length - x.2.1.val)
    (fun x => ∃ j o, x = (src, j, rd, c, sk, st, sto, ig, o) ∧ j.val ≤ src.val.length)
    (fun z => z.2.1 = Parser.mk src z.2.1.pos rd c sk st sto ig) ?_ _ ⟨_, _, rfl, hi⟩
  rintro x ⟨j, o, rfl, hj⟩
  obtain ⟨r, hb, hc, hd⟩ := unescape_body_total src fits hv j rd c sk st sto ig o hj
  refine ⟨r, hb, fun y hy => ?_, hd⟩
  obtain ⟨j2, o2, rfl, h2, h3⟩ := hc y hy
  exact ⟨⟨j2, o2, rfl, h3⟩, by simp only; omega⟩

theorem keep_scratch_empty (q : Parser) (P : value.decode.Pools) (out : String)
    (hq : q.store = .Text "" P) : Parser.keep_scratch q out = ok { q with store := .Text out P } := by
  unfold Parser.keep_scratch
  rw [hq]
  simp only [alloc.string.String.capacity, alloc.string.String.len,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, utf8_empty, bind_ok]
  simp only [massert, List.take_nil]
  rw [if_pos (by rfl), bind_ok]

theorem escaped_string_total (p : Parser) (fits : Fits p.src) (hv : utf8.Valid p.src.val) {sc P}
    (hsto : p.store = .Text sc P) (start : Std.Usize) (hle : start.val ≤ p.pos.val)
    (hi : p.pos.val ≤ p.src.val.length) (hst : (⟨start.val⟩ : String.Pos.Raw).IsValid (utf8.str hv))
    (hpos : (⟨p.pos.val⟩ : String.Pos.Raw).IsValid (utf8.str hv)) :
    ∃ r, Parser.escaped_string p start = ok r ∧ ∃ sc', r.2 = { p with pos := r.2.pos, store := .Text sc' P } := by
  unfold Parser.escaped_string
  simp only [hsto, take_default, bind_ok, uncurry_apply_pair, alloc.string.String.clear]
  obtain ⟨t, htk, -, htu⟩ := slice_valid (p := { p with store := .Text "" P }) hv hle hi hst hpos
  obtain ⟨u, hu, -⟩ := push_str_valid "" htu
  rw [htk, bind_ok, hu, bind_ok]
  obtain ⟨⟨r, q, out3⟩, hun, hq0⟩ := unescape_total p.src fits hv p.pos
    p.remaining_depth p.content p.skip_key p.strict (.Text "" P) p.ignored u hi
  refine tbindP (P := fun z => z.2.1 = Parser.mk p.src z.2.1.pos p.remaining_depth p.content
    p.skip_key p.strict (.Text "" P) p.ignored) ⟨_, hun, hq0⟩ ?_
  rintro ⟨r, q, out3⟩ hq1
  simp only at hq1 ⊢
  have hs1 : q.store = .Text "" P := by rw [hq1]
  cases r with
  | Err e =>
    try simp only [uncurry_apply_pair]
    rw [keep_scratch_empty q P out3 hs1, bind_ok]
    exact ⟨_, rfl, out3, by rw [hq1]⟩
  | Ok x =>
    try simp only [uncurry_apply_pair]
    obtain ⟨i, hi'⟩ : ∃ i, alloc.string.String.len out3 = ok i := by
      simp [alloc.string.String.len, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref]
    rw [hi', bind_ok]
    split
    · simp only [alloc.string.String.shrink_to_fit, bind_ok]
      exact ⟨_, rfl, "", by rw [hq1]⟩
    · rename_i hsmall
      have hlen : (utf8 out3).length ≤ Usize.max := by
        simp only [alloc.string.String.len, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
          bind_ok, Result.ok.injEq] at hi'
        have e1 : read.SCRATCH_HANDOFF.val = 4096 := by unfold read.SCRATCH_HANDOFF; rfl
        have hi4 : i.val < 4096 := by
          have : ¬ (read.SCRATCH_HANDOFF.val ≤ i.val) := hsmall
          omega
        have hiv : i.val = (List.take Usize.max (utf8 out3)).length := by
          rw [← hi']; simp [Slice.len]
        have : 4096 ≤ Usize.max := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
        rw [List.length_take] at hiv
        omega
      obtain ⟨t', ht', ht'v⟩ := len_of_utf8 out3 hlen
      simp only [alloc.string.String.as_str, ht', bind_ok,
        Str.Insts.AllocBorrowToOwnedString.to_owned, stringOf_of_utf8 out3 ht'v]
      rw [keep_scratch_empty q P out3 hs1, bind_ok]
      exact ⟨_, rfl, out3, by rw [hq1]⟩

theorem text_string_total (p : Parser) (fits : Fits p.src) (hv : utf8.Valid p.src.val) {sc P}
    (hsto : p.store = .Text sc P) {r : Text} (hq : scan.rest p.src p.pos = 0x22#u8 :: r) :
    ∃ x, Parser.text_string p = ok x ∧ ∃ sc', x.2 = { p with pos := x.2.pos, store := .Text sc' P } := by
  obtain ⟨start, hst, hs1, hr1⟩ := advance_one fits hq
  have hst' : start.val = p.pos.val + 1 := by simpa using hs1.2
  have hil := lt_of_rest hq
  have hi : start.val ≤ p.src.val.length := by omega
  obtain ⟨s, j, hj, hsj, hc, hstop⟩ := escape_at_total fits hi
  have hjl := hsj.le hi
  have hsjv : start.val ≤ j.val := by have := hsj.2; omega
  have hvs : (⟨start.val⟩ : String.Pos.Raw).IsValid (utf8.str hv) := by
    obtain ⟨hl0, hb0⟩ := rest_getElem hq
    rw [hst']; exact utf8.valid_after_ascii hv hl0 (by rw [hb0]; decide)
  have hvj := valid_at hv hjl (by
    intro x hx; exact stops_ascii (by have := hstop x hx; simpa using this))
  have esc : ∃ x, (do
      let (r, self2) ← Parser.escaped_string { p with pos := j } start
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (alloc.borrow.Cow.Owned val), self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.borrow.Cow Str String) (core.convert.FromSame error.Error)
            residual
        ok (r1, self2)) = ok x ∧ ∃ sc', x.2 = { p with pos := x.2.pos, store := .Text sc' P } := by
    obtain ⟨⟨r0, q⟩, he, hrd⟩ := escaped_string_total { p with pos := j } fits hv hsto start hsjv hjl
      hvs hvj
    rw [he, bind_ok]
    try simp only [uncurry_apply_pair]
    cases r0 with
    | Ok v => rw [branch_ok, bind_ok]; exact ⟨_, rfl, hrd⟩
    | Err e => rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]; exact ⟨_, rfl, hrd⟩
  unfold Parser.text_string
  rw [hst, bind_ok]
  unfold Parser.skip_to_escape
  simp only [as_bytes_bind, hj, bind_ok, byte_eq]
  cases hrj : (scan.rest p.src j).head? with
  | none => exact esc
  | some b =>
    try simp only [uncurry_apply_pair]
    split
    · obtain ⟨t, ht⟩ := slice_total { p with pos := j } start j
      rw [ht, bind_ok]
      obtain ⟨k, hk, -⟩ := succ_ok fits (a := j) (by have := lt_of_head hrj; omega)
      rw [hk, bind_ok]
      exact ⟨_, rfl, sc, by rw [← hsto]⟩
    · exact esc

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem into_owned_ok {cow : alloc.borrow.Cow Str String}
    (hv : ∀ t, cow = .Borrowed t → utf8.Valid t.val) :
    ∃ s, alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString cow = ok s := by
  cases cow with
  | Borrowed t =>
    obtain ⟨u, hu, -⟩ := utf8.stringOf_valid (hv t rfl)
    exact ⟨u, by simp only [alloc.borrow.Cow.into_owned, Str.Insts.AllocBorrowToOwnedString,
      Str.Insts.AllocBorrowToOwnedString.to_owned, hu]⟩
  | Owned s => exact ⟨s, rfl⟩

theorem number_value_total (hFF : FloatsFinite) {t : Text} {m : number.Num} (ht : NumberValue t m) :
    ∃ n, value.number_value m = ok n := by
  unfold value.number_value
  cases m with
  | U64 u => simp [number.Number.Insts.CoreConvertFromNum.from]
  | I64 i => simp [number.Number.Insts.CoreConvertFromNum.from]
  | F64 f =>
    have hfin : f.isNaN = false ∧ f.isInf = false := by
      rcases ht with ⟨S, E, -, s, x, -, -, hf⟩ | ⟨u, -, S, E, -, s, x, -, -, hf⟩
      · exact hFF _ _ _ _ hf
      · exact hFF _ _ _ _ hf
    simp [core.f64.F64.is_finite, hfin.1, hfin.2, massert, number.Number.Insts.CoreConvertFromNum.from]

theorem text_enter_total (p : Parser) (fits : Fits p.src) (hi : p.pos.val < p.src.val.length)
    (hrd : 0 < p.remaining_depth.val) :
    ∃ r q, Parser.text_enter p = ok (r, q) ∧
      q = { p with pos := q.pos, remaining_depth := q.remaining_depth } ∧
      q.remaining_depth.val + 1 = p.remaining_depth.val ∧ (r = .Ok () → 0 < q.remaining_depth.val) := by
  unfold Parser.text_enter
  have hd : p.remaining_depth > 0#u16 := by show (0#u16).val < _; simpa using hrd
  rw [fb_massert hd, bind_ok]
  obtain ⟨i, hi1, hiv, -⟩ := ok_of_spec (U16.sub_spec (x := p.remaining_depth) (y := 1#u16) (by
    scalar_tac))
  rw [hi1, bind_ok]
  have hiv' : i.val + 1 = p.remaining_depth.val := by scalar_tac
  split
  · obtain ⟨e, he⟩ := peek_error_ok (p := { p with remaining_depth := i }) fits (by simp only; omega)
      .RecursionLimitExceeded
    rw [he, bind_ok]
    exact ⟨_, _, rfl, rfl, hiv', by intro h; cases h⟩
  · rename_i hne
    obtain ⟨k, hk, -⟩ := succ_ok fits (a := p.pos) (by omega)
    rw [hk, bind_ok]
    refine ⟨_, _, rfl, rfl, hiv', fun _ => ?_⟩
    show 0 < i.val
    have : i.val ≠ 0 := fun h0 => hne (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    omega

/-- What a `start` that answered changed of the depth: none for a scalar, one level for an open. -/
def StartRd (p q : Parser) : value.decode.Start → Prop
  | .Scalar _ => q.remaining_depth = p.remaining_depth
  | .Open _ => q.remaining_depth.val + 1 = p.remaining_depth.val ∧ 0 < q.remaining_depth.val

theorem start_total (p : Parser) (hr : Ready p) (floats : Slice (Std.Usize × F64))
    (hfl : floats.val = []) (hFF : FloatsFinite) (hrd : 0 < p.remaining_depth.val) :
    ∃ x, value.decode.start p floats = ok x ∧ x.2.1.src = p.src ∧ x.2.2 = floats ∧
      ∀ s, x.1 = .Ok s → StartRd p x.2.1 s := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  obtain ⟨⟨sc, P, hst⟩, hc, hstr, hsk⟩ := hp
  obtain ⟨j, hpk, hadv⟩ := peek_adv fits hi
  have hjl := hadv.2.2
  unfold value.decode.start
  simp only [hpk, bind_ok, uncurry_apply_pair]
  cases hh : (scan.rest p.src j).head? with
  | none =>
    simp only [read.Parser.eof_value]
    obtain ⟨e, he⟩ := peek_error_ok (p := { p with pos := j }) fits hjl .EofWhileParsingValue
    rw [he, bind_ok]
    exact ⟨_, rfl, rfl, rfl, fun s hs => by cases hs⟩
  | some b =>
    have hlt := lt_of_head hh
    try simp only [uncurry_apply_pair]
    obtain ⟨k, hk, hkv⟩ := succ_ok fits (a := j) (by omega)
    have hkl : k.val ≤ p.src.val.length := by omega
    -- A literal: `null`, `true` or `false`.
    have lit : ∀ (sl : Slice Std.U8) (x : value.Value), ∃ y, (do
        let parser2 ← Parser.text_eat { p with pos := j }
        let s ← lift sl
        let (r, parser3) ← parser2.text_ident s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (value.decode.Start.Scalar x), parser3, floats)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            value.decode.Start (core.convert.FromSame error.Error) residual
          ok (r1, parser3, floats)) = ok y ∧ y.2.1.src = p.src ∧ y.2.2 = floats ∧
          ∀ s, y.1 = .Ok s → StartRd p y.2.1 s := by
      intro sl x
      unfold Parser.text_eat
      rw [hk, bind_ok]
      simp only [lift, bind_ok]
      obtain ⟨⟨r0, q⟩, hid, hq⟩ := text_ident_total { p with pos := k } fits hkl sl
      rw [hid, bind_ok]
      try simp only [uncurry_apply_pair]
      simp only at hq
      cases r0 with
      | Ok u =>
        rw [branch_ok, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by
          cases hs; show q.remaining_depth = p.remaining_depth; rw [hq]⟩
      | Err e =>
        rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs⟩
    -- A number.
    have num : ∃ y, (do
        let «at» ← read.Parser.position { p with pos := j }
        let (r, parser2) ← read.Parser.text_number { p with pos := j }
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let o1 ← core.slice.Slice.first floats
          let (parser3, floats1, read) ←
            match o1 with
            | none => ok (parser2, floats, val)
            | some pr =>
              let (written, float) := pr
              if written = «at»
              then
                do
                let b ←
                  match val with
                  | number.Num.U64 _ => ok false
                  | number.Num.I64 _ => ok false
                  | number.Num.F64 _ => ok true
                massert b
                let o2 ←
                  core.slice.Slice.get
                    (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.Usize ×
                    F64)) floats { start := 1#usize }
                let floats2 ←
                  core.option.Option.unwrap_or_default
                    (Shared0Slice.Insts.CoreDefaultDefault (Std.Usize × F64)) o2
                ok (parser2, floats2, number.Num.F64 float)
              else ok (parser2, floats, val)
          let n ← value.number_value read
          ok (core.result.Result.Ok (value.decode.Start.Scalar
            (value.Value.Number n)), parser3, floats1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              value.decode.Start (core.convert.FromSame error.Error) residual
          ok (r1, parser2, floats)) = ok y ∧ y.2.1.src = p.src ∧ y.2.2 = floats ∧
          ∀ s, y.1 = .Ok s → StartRd p y.2.1 s := by
      simp only [read.Parser.position, bind_ok]
      obtain ⟨⟨r0, q⟩, hn, hq⟩ := text_number_total { p with pos := j } fits hjl
      rw [hn, bind_ok]
      try simp only [uncurry_apply_pair]
      simp only at hq
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs⟩
      | Ok m =>
        rw [branch_ok, bind_ok]
        simp only [core.slice.Slice.first, hfl, List.head?_nil, bind_ok]
        obtain ⟨-, t, -, hnum⟩ := text_number_sound (p := { p with pos := j }) fits hn
        obtain ⟨n, hnv⟩ := number_value_total hFF hnum
        simp only [uncurry_apply_pair]
        rw [hnv, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by
          cases hs; show q.remaining_depth = p.remaining_depth; rw [hq]⟩
    -- An opening bracket.
    have hrj : scan.rest p.src j = b :: (scan.rest p.src j).tail := by
      cases h2 : scan.rest p.src j with
      | nil => rw [h2] at hh; cases hh
      | cons b' r' => rw [h2] at hh; simp at hh; subst hh; rfl
    have hstj : ({ p with pos := j } : Parser).store = .Text sc P := hst
    split
    · exact lit _ _
    · exact lit _ _
    · exact lit _ _
    · exact num
    · -- A string.
      obtain ⟨⟨r0, q⟩, hts, sc', hq⟩ := text_string_total { p with pos := j } fits hv hstj
        (r := (scan.rest p.src j).tail) (by show scan.rest p.src j = _; rw [hrj]; rfl)
      simp only at hq
      rw [hts, bind_ok]
      try simp only [uncurry_apply_pair]
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs⟩
      | Ok cow =>
        simp only [branch_ok, bind_ok]
        obtain ⟨-, -, cs, d, -, -, -, hval, -⟩ := text_string_sound (p := { p with pos := j }) fits hv
          ⟨⟨sc, P, hst⟩, hc, hstr, hsk⟩ (r := (scan.rest p.src j).tail) (by show scan.rest p.src j = _; rw [hrj]; rfl) hts
        obtain ⟨s', hs'⟩ := into_owned_ok hval
        rw [hs', bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by
          cases hs; show q.remaining_depth = p.remaining_depth; rw [hq]⟩
    · -- An array opens.
      obtain ⟨r0, q, hte, hq, hqd, hq0⟩ := text_enter_total { p with pos := j } fits hlt hrd
      rw [hte, bind_ok]
      try simp only [uncurry_apply_pair]
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs⟩
      | Ok u =>
        rw [branch_ok, bind_ok]
        have hst2 : q.store = .Text sc P := by rw [hq]; exact hst
        rw [pool_lens_spec hst2, bind_ok]
        simp only [uncurry_apply_pair]
        rw [branch_ok, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs; exact ⟨hqd, hq0 rfl⟩⟩
    · -- An object opens.
      obtain ⟨r0, q, hte, hq, hqd, hq0⟩ := text_enter_total { p with pos := j } fits hlt hrd
      rw [hte, bind_ok]
      try simp only [uncurry_apply_pair]
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs⟩
      | Ok u =>
        rw [branch_ok, bind_ok]
        simp only [read.Parser.take_skip, core.mem.replace, bind_ok]
        have hsk2 : q.skip_key = .None := by rw [hq]; exact hsk
        rw [hsk2]
        simp only [uncurry_apply_pair, bind_ok, read.SkipKey.is_none]
        have hq3 : ({ q with skip_key := read.SkipKey.None } : Parser) = q := by rw [← hsk2]
        rw [hq3]
        have hst2 : q.store = .Text sc P := by rw [hq]; exact hst
        try simp only [uncurry_apply_pair]
        rw [pool_lens_spec hst2, bind_ok]
        simp only [uncurry_apply_pair]
        rw [branch_ok, bind_ok]
        exact ⟨_, rfl, by rw [hq], rfl, fun s hs => by cases hs; exact ⟨hqd, hq0 rfl⟩⟩
    · split
      · split
        · exact num
        · obtain ⟨e, he⟩ := peek_error_ok (p := { p with pos := j }) fits hjl .ExpectedSomeValue
          rw [he, bind_ok]
          exact ⟨_, rfl, rfl, rfl, fun s hs => by cases hs⟩
      · obtain ⟨e, he⟩ := peek_error_ok (p := { p with pos := j }) fits hjl .ExpectedSomeValue
        rw [he, bind_ok]
        exact ⟨_, rfl, rfl, rfl, fun s hs => by cases hs⟩

end json.read
