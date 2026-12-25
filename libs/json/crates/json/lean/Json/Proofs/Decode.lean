/-
The decoders (`src/de.rs`, `src/impls.rs`), proved on the extracted code against what the text
denotes: a decoder that answers `Ok x` has read space and one value of the grammar, and `x` is what
that value denotes, read as the decoder's type reads it. A string is the UTF-8 its characters stand
for, an option is `null` or the inner type, a vector or an array is an array of elements each read
as the element type, and a struct is an object whose members a `Fields` reads (`Json.Proofs.Struct`).
-/
module
public import Json.Proofs.Strings
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## What a decoder reads -/

/-- What a decoder may assume of the parser: plain, on a UTF-8 text with room for every offset, at
a position inside it. `from_slice` sets this up. -/
def Ready (p : Parser) : Prop :=
  Fits p.src ∧ utf8.Valid p.src.val ∧ p.pos.val ≤ p.src.val.length ∧ p.Plain

/-- From `p` to `q` the parser read space and one value, whose denotation `P` holds of. -/
def ReadValue (p q : Parser) (P : JVal → Prop) : Prop :=
  q.src = p.src ∧ q.Plain ∧ ∃ w v j, Span p.src p.pos (w ++ v) q.pos ∧ Ws w ∧ Den v j ∧ P j

/-- A decoder that answers `x` read a value that denotes some `j` with `R j x`. -/
def DecodeSound {α : Type} (dec : Parser → Result (core.result.Result α error.Error × Parser))
    (R : JVal → α → Prop) : Prop :=
  ∀ p x q, Ready p → dec p = ok (.Ok x, q) → ReadValue p q (fun j => R j x)

theorem ReadValue.ready {p q : Parser} {P} (hp : Ready p) (h : ReadValue p q P) : Ready q := by
  obtain ⟨fits, hv, hi, -⟩ := hp
  obtain ⟨hs, hq, w, v, j, hsp, -⟩ := h
  exact ⟨hs ▸ fits, hs ▸ hv, by rw [hs]; exact hsp.le hi, hq⟩

theorem _root_.json.rfc8259.Den.ne_nil {v j} (h : Den v j) : v ≠ [] := by
  obtain ⟨b, t, rfl, -⟩ := value_head h.value
  simp

theorem ReadValue.advances {p q : Parser} {P} (h : ReadValue p q P) : p.pos.val < q.pos.val := by
  obtain ⟨-, -, w, v, j, hsp, -, hv, -⟩ := h
  have := hsp.2
  have := List.length_pos_iff.mpr hv.ne_nil
  simp only [List.length_append] at *
  omega

/-- A step that changes only what the parser tracks of the keys it passed over. -/
def Tracks (p q : Parser) : Prop := q = { p with ignored := q.ignored }

theorem Tracks.ready {p q : Parser} (h : Tracks p q) (hp : Ready p) : Ready q := by
  rw [h]; exact hp

theorem Tracks.read {p q r : Parser} {P} (h : Tracks p q) (g : ReadValue q r P) : ReadValue p r P := by
  rw [h] at g; exact g

theorem enter_index_tracks {p q : Parser} {i} (h : Parser.enter_index p i = ok q) : Tracks p q := by
  unfold Parser.enter_index at h
  simp only [core.option.Option.as_mut, bind_ok, uncurry_apply_pair] at h
  split at h
  · rw [Result.ok.injEq] at h; subst h; rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, Result.ok.injEq] at h; subst h; rfl

theorem enter_key_tracks {p q : Parser} {k} (h : Parser.enter_key p k = ok q) : Tracks p q := by
  unfold Parser.enter_key at h
  simp only [core.option.Option.as_mut, bind_ok, uncurry_apply_pair] at h
  split at h
  · rw [Result.ok.injEq] at h; subst h; rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, Result.ok.injEq] at h; subst h; rfl

theorem enter_wrapped_tracks {p q : Parser} (h : Parser.enter_wrapped p = ok q) : Tracks p q := by
  unfold Parser.enter_wrapped at h
  simp only [core.option.Option.as_mut, bind_ok, uncurry_apply_pair] at h
  split at h
  · rw [Result.ok.injEq] at h; subst h; rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, Result.ok.injEq] at h; subst h; rfl

theorem step_out_tracks {p q : Parser} (h : Parser.step_out p = ok q) : Tracks p q := by
  unfold Parser.step_out at h
  simp only [core.option.Option.as_mut, bind_ok, uncurry_apply_pair] at h
  split at h
  · rw [Result.ok.injEq] at h; subst h; rfl
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, Result.ok.injEq] at h; subst h; rfl

theorem passed_over_tracks {p q : Parser} {k} (h : Parser.passed_over p k = ok q) : Tracks p q := by
  unfold Parser.passed_over at h
  simp only [core.option.Option.as_mut, bind_ok, uncurry_apply_pair] at h
  split at h
  · rw [Result.ok.injEq] at h; subst h; rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, Result.ok.injEq] at h; subst h; rfl

/-- After space, the parser is at the value: the space joins the value's. -/
theorem ReadValue.after_space {p q r : Parser} {w P} (hs : Span p.src p.pos w q.pos) (hw : Ws w)
    (hq : q.src = p.src) (g : ReadValue q r P) : ReadValue p r P := by
  obtain ⟨h1, h2, w', v, j, hsp, hw', hv, hj⟩ := g
  rw [hq] at hsp
  refine ⟨h1.trans hq, h2, w ++ w', v, j, by simpa using hs.trans hsp, Ws.append hw hw', hv, hj⟩

theorem ReadValue.mono {p q : Parser} {P Q : JVal → Prop} (h : ReadValue p q P) (g : ∀ j, P j → Q j) :
    ReadValue p q Q := by
  obtain ⟨h1, h2, w, v, j, hsp, hw, hv, hj⟩ := h
  exact ⟨h1, h2, w, v, j, hsp, hw, hv, g j hj⟩

/-! ## Strings -/

theorem into_owned_eq {cow : alloc.borrow.Cow Str String} {s : String}
    (hv : ∀ t, cow = .Borrowed t → utf8.Valid t.val)
    (h : alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString cow = ok s) :
    utf8 s = cowText cow := by
  cases cow with
  | Borrowed t =>
    obtain ⟨u, hu, hu'⟩ := utf8.stringOf_valid (hv t rfl)
    simp only [alloc.borrow.Cow.into_owned, Str.Insts.AllocBorrowToOwnedString,
      Str.Insts.AllocBorrowToOwnedString.to_owned, hu, Result.ok.injEq] at h
    subst h; exact hu'
  | Owned s' =>
    simp only [alloc.borrow.Cow.into_owned, Result.ok.injEq] at h
    subst h; rfl

/-- **`String`.** It reads a string, and answers the UTF-8 its characters stand for. -/
theorem string_sound :
    DecodeSound alloc.string.String.Insts.JsonDeDecode.decode (fun j s => IsString j (utf8 s)) := by
  intro p x q ⟨fits, hv, hi, hp⟩ h
  unfold alloc.string.String.Insts.JsonDeDecode.decode at h
  simp only [tree_text hp.1, bind_ok, uncurry_apply_pair] at h
  unfold de.decode_string at h
  rw [is_value_text hp.1, bind_ok] at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨⟨r0, p2⟩, hts, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r0 with
      | Err e =>
        rw [branch_err, bind_ok] at h
        simp [residual_error] at h
      | Ok cow =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨h1, h2, cs, d, hsp, hd, hcow, hval, -⟩ :=
          text_string_sound (p := { p with pos := j }) fits hv hp hr hts
        obtain ⟨s', hs', h⟩ := bind_eq_ok h
        have hx : utf8 s' = d := (into_owned_eq hval hs').trans hcow
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h1, h2, w, _, _, hs.trans hsp, hw, .string hd.chars, cs, rfl, hx ▸ hd⟩
    · obtain ⟨⟨e, p2⟩, -, h⟩ := bind_eq_ok h
      simp at h

/-! ## Options -/

/-- An option is `null`, or what the inner type reads. -/
def OptR {α : Type} (R : JVal → α → Prop) (j : JVal) : Option α → Prop
  | none => j = .null
  | some x => R j x

theorem ident_null {p q : Parser} {s : Slice Std.U8} (fits : Fits p.src) (hs : s.val = [117#u8, 108#u8, 108#u8])
    (h : Parser.text_ident p s = ok (.Ok (), q)) :
    q = { p with pos := q.pos } ∧ Span p.src p.pos [117#u8, 108#u8, 108#u8] q.pos := by
  unfold Parser.text_ident at h
  obtain ⟨res, hres, hsound⟩ := literal_sound (src := p.src) (i := p.pos) s fits hs
  rw [as_bytes_bind, hres, bind_ok] at h
  unfold Parser.scanned at h
  cases res with
  | Ok k =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨t, hst, rfl⟩ := hsound k rfl
    exact ⟨rfl, hst⟩
  | Err e =>
    simp only at h
    obtain ⟨⟨e', p'⟩, -, h⟩ := bind_eq_ok h
    simp [Result.ok.injEq] at h

/-- **`Option<T>`.** It reads `null` as `None`, and anything else as the inner type. -/
theorem option_sound {T : Type} (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) :
    DecodeSound (core.option.Option.Insts.JsonDeDecode.decode DI) (OptR R) := by
  intro p x q hready h
  obtain ⟨fits, hv, hi, hp⟩ := hready
  unfold core.option.Option.Insts.JsonDeDecode.decode at h
  simp only [tree_text hp.1, bind_ok, uncurry_apply_pair] at h
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  have hj : j.val ≤ p.src.val.length := hs.le hi
  by_cases hn : (scan.rest p.src j).head? = some 110#u8
  · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
        (scan.rest p.src j).head? (some 110#u8) = ok true := by rw [hn]; rfl
    rw [he, bind_ok, ite_eq_left rfl] at h
    obtain ⟨r, hr⟩ : ∃ r, scan.rest p.src j = 110#u8 :: r := by
      cases e : scan.rest p.src j with
      | nil => rw [e] at hn; cases hn
      | cons b r => rw [e] at hn; cases hn; exact ⟨r, rfl⟩
    obtain ⟨k, hk, hs1, -⟩ := advance_one fits hr
    simp only [Parser.text_eat, hk, bind_ok, lift] at h
    obtain ⟨⟨r0, p4⟩, hid, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r0 with
    | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
    | Ok u =>
      rw [branch_ok, bind_ok] at h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hq4, hs2⟩ := ident_null (p := { p with pos := k }) fits (by simp) hid
      refine ⟨by rw [hq4], by rw [hq4]; exact hp, w, [0x6E#u8, 0x75#u8, 0x6C#u8, 0x6C#u8], _,
        ?_, hw, .null, rfl⟩
      have := hs.trans (hs1.trans hs2)
      simp only [List.singleton_append] at this
      exact this
  · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
        (scan.rest p.src j).head? (some 110#u8) = ok false := by
      cases e : (scan.rest p.src j).head? with
      | none => rfl
      | some b =>
        rw [e] at hn
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU8,
          core.cmp.impls.PartialEqU8.eq, Result.ok.injEq, decide_eq_false_iff_not]
        exact fun hb => hn (by rw [hb])
    rw [he, bind_ok] at h
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨p3, hw3, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, p4⟩, hd, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r0 with
    | Err e => rw [branch_err, bind_ok] at h; simp [residual_error] at h
    | Ok y =>
      rw [branch_ok, bind_ok] at h
      obtain ⟨p5, h5, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have t3 := enter_wrapped_tracks hw3
      have r3 : Ready p3 := t3.ready (p := { p with pos := j }) ⟨fits, hv, hj, hp⟩
      have g := hT p3 y p4 r3 hd
      have t5 := step_out_tracks h5
      have g' : ReadValue p3 p5 (fun j => R j y) := by rw [t5]; exact g
      exact ReadValue.after_space (q := { p with pos := j }) hs hw rfl (t3.read g')

end json.read
