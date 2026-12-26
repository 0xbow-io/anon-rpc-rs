/-
The writer (`src/ser.rs`, and `Value`'s and `Map`'s `Encode` in `src/value.rs`), proved on the
extracted code: what `encode_string` writes for a value is a JSON text that denotes the value,
and `from_slice::<Value>` reads it back to a value that denotes the same. A string's octets are
written as themselves or as an escape that reads back as the octet (`Esc`); a float's text is
`write_finite_f64`'s, which stays opaque, so a value's floats are a premise (`FloatWrites`).
-/
module
public import Json.Proofs.ValueComplete
public import Json.Proofs.ValueAccept
public import Json.Proofs.Text
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.enc
open rfc8259 scan read

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## What the writer escapes a string's octets to -/

/-- The writer's text for the octet `b`: itself, a two-character escape that reads back as `b`, or
`\u00` and two hex digits worth `b`. -/
def EscByte (b : Std.U8) (eb : Text) : Prop :=
  (Stops b = false ∧ eb = [b]) ∨
  (∃ e, simpleEscape e = some b.val ∧ eb = [0x5C#u8, e]) ∨
  (b.val < 0x20 ∧ ∃ h, eb = 0x5C#u8 :: 0x75#u8 :: h ∧ Hex4 h b.val)

/-- `Esc d E`: the writer's text for the octets `d` is `E`. -/
inductive Esc : Text → Text → Prop
  | nil : Esc [] []
  | cons {b eb d E} : EscByte b eb → Esc d E → Esc (b :: d) (eb ++ E)

theorem Esc.append {a A} (ha : Esc a A) : ∀ {b B}, Esc b B → Esc (a ++ b) (A ++ B) := by
  induction ha with
  | nil => intro b B h; simpa using h
  | cons h _ ih => intro b B hb; rw [List.cons_append, List.append_assoc]; exact .cons h (ih hb)

theorem Esc.clean : ∀ {c : Text}, Clean c → Esc c c
  | [], _ => .nil
  | b :: c, h => by
    have hb : Stops b = false := by simpa using h b (by simp)
    have := Esc.cons (Or.inl ⟨hb, rfl⟩ : EscByte b [b]) (Esc.clean (c := c) fun x hx => h x (by simp [hx]))
    simpa using this

theorem charOctets_ascii : ∀ n : Fin 128, charOctets n.val = [⟨BitVec.ofNat 8 n.val⟩] := by
  unfold charOctets json.utf8
  decide +kernel

theorem charOctets_of {n : Nat} (h : n < 128) : charOctets n = [⟨BitVec.ofNat 8 n⟩] :=
  charOctets_ascii ⟨n, h⟩

theorem u8_ofNat_val (b : Std.U8) : (⟨BitVec.ofNat 8 b.val⟩ : Std.U8) = b := by
  apply UScalar.eq_of_val_eq; simp

theorem EscByte.unescapes {b eb} (h : EscByte b eb) : ∀ {E d}, Unescapes E d →
    Unescapes (eb ++ E) (b :: d) := by
  intro E d hd
  rcases h with ⟨hs, rfl⟩ | ⟨e, he, rfl⟩ | ⟨hl, g, rfl, hg⟩
  · have : ¬ (b.val < 0x20 ∨ b.val = 0x22 ∨ b.val = 0x5C) := fun h' => by
      rw [← stops_iff] at h'; rw [h'] at hs; cases hs
    exact .plain (by omega) (by omega) (by omega) hd
  · have hlt : b.val < 128 := by
      unfold simpleEscape at he; repeat' split at he
      all_goals first | (simp only [Option.some.injEq] at he; omega) | cases he
    have := Unescapes.escape (e := [e]) (Decodes.simple he) hd
    rw [charOctets_of hlt, u8_ofNat_val] at this
    simpa using this
  · have := Unescapes.escape (e := 0x75#u8 :: g) (Decodes.basic hg (by omega)) hd
    rw [charOctets_of (by omega), u8_ofNat_val] at this
    simpa using this

theorem Esc.unescapes {d E} (h : Esc d E) : Unescapes E d := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih => exact hb.unescapes ih

/-! ## The writer's pushes -/

theorem utf8_singleton_ascii : ∀ n : Fin 128,
    json.utf8 (String.singleton (Char.ofNat n.val)) = [⟨BitVec.ofNat 8 n.val⟩] := by
  unfold json.utf8
  decide +kernel

theorem utf8_push_ascii (s : String) (b : Std.U8) (h : b.val < 128) :
    json.utf8 (s.push (Char.ofNat b.val)) = json.utf8 s ++ [b] := by
  rw [utf8_push, utf8_singleton_ascii ⟨b.val, h⟩, u8_ofNat_val]

theorem utf8_push_lit (s : String) (c : Char) (n : Nat) (hc : c = Char.ofNat n) (h : n < 128) :
    json.utf8 (s.push c) = json.utf8 s ++ [⟨BitVec.ofNat 8 n⟩] := by
  subst hc; rw [utf8_push, utf8_singleton_ascii ⟨n, h⟩]

theorem push_str_lit (s w : String) (hs) (h : json.stringOf (toStr w hs) = some w) :
    alloc.string.String.push_str s (toStr w hs) = ok (s ++ w) := by
  simp [alloc.string.String.push_str, h]

/-- The lower-case hex digit of `n < 16`. -/
def hexD (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 (if n < 10 then 0x30 + n else 0x61 + (n - 10))⟩

theorem digit_lower (x : Std.U8) : ct_hex.digit x ct_hex.Case.Lower = ok (hexD (x.val % 16)) := rfl

theorem hexD_spec : ∀ n : Fin 16, (hexD n.val).val < 128 ∧ hexValue (hexD n.val) = some n.val := by
  unfold hexD hexValue
  decide +kernel

theorem shr4 (b : Std.U8) : ∃ z, b >>> 4#i32 = ok z ∧ z.val = b.val / 16 := by
  obtain ⟨z, hz, hv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
  exact ⟨z, hz, by rw [hv, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem and15 (b : Std.U8) : (b &&& 15#u8).val = b.val % 16 := by
  rw [UScalar.val_and]
  show b.val &&& 15 = b.val % 16
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem stringOf_u00 : json.stringOf (toStr "\\u00") = some "\\u00" := by decide +kernel
theorem utf8_u00 : json.utf8 "\\u00" = [0x5C#u8, 0x75#u8, 0x30#u8, 0x30#u8] := by decide +kernel

theorem ue_loop (x y : Std.U8) (s : String) :
    ser.Writer.unicode_escape_loop ⟨[x, y]⟩ s =
      ok ((s.push (Char.ofNat (hexD (x.val % 16)).val)).push (Char.ofNat (hexD (y.val % 16)).val)) := by
  unfold ser.Writer.unicode_escape_loop
  rw [loop_unfold]
  simp only [ser.Writer.unicode_escape_loop.body,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok,
    digit_lower, Char.Insts.CoreConvertFromU8.from, alloc.string.String.push]
  simp only [uncurry_apply_pair, bind_ok]
  rw [loop_unfold]
  simp only [ser.Writer.unicode_escape_loop.body,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok,
    digit_lower, Char.Insts.CoreConvertFromU8.from, alloc.string.String.push]
  simp only [uncurry_apply_pair, bind_ok]
  rw [loop_unfold]
  simp only [ser.Writer.unicode_escape_loop.body,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  simp only [uncurry_apply_pair, bind_ok]

theorem unicode_escape_spec (w : ser.Writer) (b : Std.U8) (hb : b.val < 0x20) :
    ∃ w', ser.Writer.unicode_escape w b = ok w' ∧ w'.floats = w.floats ∧ ∃ eb, EscByte b eb ∧
      json.utf8 w'.out = json.utf8 w.out ++ eb := by
  obtain ⟨hi, hhi, hhiv⟩ := shr4 b
  have hlo := and15 b
  have hhm : hi.val % 16 = hi.val := Nat.mod_eq_of_lt (by omega)
  have hlm : (b &&& 15#u8).val % 16 = (b &&& 15#u8).val := Nat.mod_eq_of_lt (by omega)
  obtain ⟨h1a, h1b⟩ := hexD_spec ⟨hi.val, by omega⟩
  obtain ⟨h2a, h2b⟩ := hexD_spec ⟨(b &&& 15#u8).val, by omega⟩
  refine ⟨ser.Writer.mk (((w.out ++ "\\u00").push (Char.ofNat (hexD hi.val).val)).push
      (Char.ofNat (hexD (b &&& 15#u8).val).val)) w.floats, ?_, rfl,
    [0x5C#u8, 0x75#u8, 0x30#u8, 0x30#u8, hexD hi.val, hexD (b &&& 15#u8).val], ?_, ?_⟩
  · unfold ser.Writer.unicode_escape
    rw [push_str_lit _ _ _ stringOf_u00, bind_ok, hhi, bind_ok]
    simp only [lift, bind_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      Array.make_val, ue_loop, hhm, hlm]
  · refine Or.inr (Or.inr ⟨hb, _, rfl, ?_⟩)
    refine ⟨_, _, _, _, 0, 0, hi.val, (b &&& 15#u8).val, rfl, by decide, by decide, h1b, h2b, ?_⟩
    rw [hhiv, hlo]; omega
  · show json.utf8 (((((w.out ++ "\\u00").push (Char.ofNat (hexD hi.val).val))).push
      (Char.ofNat (hexD (b &&& 15#u8).val).val))) = _
    rw [utf8_push_ascii _ _ h2a, utf8_push_ascii _ _ h1a, utf8_append, utf8_u00]
    simp

theorem simple_ascii {e : Std.U8} {c} (h : simpleEscape e = some c) : e.val < 128 := by
  unfold simpleEscape at h; repeat' split at h
  all_goals first | omega | cases h

/-- `Writer::escape` writes an octet the writer stops at as its escape. -/
theorem escape_spec (w : ser.Writer) (b e : Std.U8)
    (he : simpleEscape e = some b.val ∨ e = 0x75#u8 ∧ b.val < 0x20) :
    ∃ w', ser.Writer.escape w b e = ok w' ∧ w'.floats = w.floats ∧ ∃ eb, EscByte b eb ∧
      json.utf8 w'.out = json.utf8 w.out ++ eb := by
  rcases he with he | ⟨rfl, hb⟩
  · have hu := scan.simple_not_u he
    have ha := simple_ascii he
    refine ⟨ser.Writer.mk ((w.out.push (Char.ofNat 92)).push (Char.ofNat e.val)) w.floats, ?_, rfl,
      [0x5C#u8, e], Or.inr (Or.inl ⟨e, he, rfl⟩), ?_⟩
    rotate_left
    · show json.utf8 ((w.out.push (Char.ofNat 92)).push (Char.ofNat e.val)) = _
      rw [utf8_push_ascii _ _ ha, utf8_push_lit _ _ 92 rfl (by decide)]
      simp; rfl
    · unfold ser.Writer.escape
      have hbs : ser.BS = 92#u8 := by unfold ser.BS; rfl
      simp only [hu, ↓reduceIte, Char.Insts.CoreConvertFromU8.from, hbs, alloc.string.String.push,
        bind_ok]
      rfl
  · obtain ⟨w', h1, h2, h3⟩ := unicode_escape_spec w b hb
    refine ⟨w', ?_, h2, h3⟩
    unfold ser.Writer.escape
    simpa using h1

/-- `next_escape` finds the first octet from `i` on that the writer escapes, past a clean run. -/
theorem next_escape_spec {V : Slice Std.U8} (fits : Fits V) {i : Std.Usize}
    (hi : i.val ≤ V.val.length) :
    ∃ c j, Span V i c j ∧ Clean c ∧
      ((rest V j = [] ∧ ser.next_escape V i = ok none) ∨
        ∃ b r, rest V j = b :: r ∧ Stops b = true ∧ ser.next_escape V i = ok (some (j, b))) := by
  obtain ⟨c, j, hj, hs, hc, hst⟩ := escape_at_total fits hi
  refine ⟨c, j, hs, hc, ?_⟩
  unfold ser.next_escape
  rw [hj, bind_ok, get_eq, bind_ok]
  cases h : rest V j with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons b r =>
    have hb : Stops b = true := by
      have := hst b (by rw [h]; rfl); simpa using this
    exact .inr ⟨b, r, rfl, hb, by
      simp only [List.head?_cons, core.option.Option.map, bind_ok,
        ser.next_escape.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8PairUsizeU8.call_once]
      simp⟩

section
variable {V : Slice Std.U8} (hv : utf8.Valid V.val)

/-- A character start of the text. -/
def P (a : Nat) : Prop := (⟨a⟩ : String.Pos.Raw).IsValid (utf8.str hv)

theorem P_zero : P hv 0 := String.Pos.Raw.isValid_zero

theorem P_len : P hv V.val.length :=
  String.Pos.Raw.isValid_of_eq_rawEndPos (by
    simp only [String.rawEndPos]; congr 1; exact (utf8.str_size hv).symm)

theorem rest_get {i : Std.Usize} {b r} (h : rest V i = b :: r) :
    ∃ hi : i.val < V.val.length, V.val[i.val]'hi = b := by
  unfold rest at h
  have hi : i.val < V.val.length := by
    rcases Nat.lt_or_ge i.val V.val.length with h' | h'
    · exact h'
    · rw [List.drop_eq_nil_of_le h'] at h; cases h
  refine ⟨hi, ?_⟩
  have := congrArg List.head? h
  rw [List.head?_drop, List.getElem?_eq_getElem hi] at this
  simpa using this

theorem P_at {i : Std.Usize} {b r} (h : rest V i = b :: r) (hb : Stops b = true) : P hv i.val := by
  obtain ⟨hi, he⟩ := rest_get h
  exact utf8.valid_ascii hv hi (by rw [he]; exact stops_ascii hb)

theorem P_after {i : Std.Usize} {b r} (h : rest V i = b :: r) (hb : Stops b = true) :
    P hv (i.val + 1) := by
  obtain ⟨hi, he⟩ := rest_get h
  exact utf8.valid_after_ascii hv hi (by rw [he]; exact stops_ascii hb)

/-- The octets between two character starts, as a `str`, are the text there. -/
theorem part_string {a b : Nat} (hab : a ≤ b) (hb : b ≤ V.val.length) (ha : P hv a) (hb' : P hv b)
    (t : Str) (ht : t.val = (V.val.drop a).take (b - a)) :
    ∃ u, json.stringOf t = some u ∧ json.utf8 u = t.val := by
  apply utf8.stringOf_valid
  rw [ht]
  have := utf8.valid_between hv hab hb ha hb'
  simpa [List.extract] using this

end

theorem str_range {V : Slice Std.U8} (hv : utf8.Valid V.val) {a b : Std.Usize} (hab : a.val ≤ b.val)
    (hb : b.val ≤ V.val.length) (ha : P hv a.val) (hb' : P hv b.val) :
    core.str.Str.get core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr V
      { start := a, «end» := b } =
      ok (some (.from ((V.val.drop a.val).take (b.val - a.val))
        (by have := V.property; simp only [List.length_take, List.length_drop]; omega))) := by
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, strRange]
  rw [if_pos ⟨hab, hb, utf8.boundary_of_valid hv ha, utf8.boundary_of_valid hv hb'⟩]

theorem str_from {V : Slice Std.U8} (hv : utf8.Valid V.val) {a : Std.Usize}
    (ha : a.val ≤ V.val.length) (hp : P hv a.val) :
    core.str.Str.get core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr V
      { start := a } =
      ok (some (.from (V.val.drop a.val)
        (by have := V.property; simp only [List.length_drop]; omega))) := by
  simp only [core.str.Str.get, core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, strFrom]
  rw [if_pos ⟨ha, utf8.boundary_of_valid hv hp⟩]

theorem push_part {V : Slice Std.U8} (hv : utf8.Valid V.val) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ V.val.length) (ha : P hv a) (hb' : P hv b) (s : String) (t : Str)
    (ht : t.val = (V.val.drop a).take (b - a)) :
    ∃ s', alloc.string.String.push_str s t = ok s' ∧ json.utf8 s' = json.utf8 s ++ t.val := by
  obtain ⟨u, hu, hu'⟩ := part_string hv hab hb ha hb' t ht
  exact ⟨s ++ u, by simp [alloc.string.String.push_str, hu], by rw [utf8_append, hu']⟩

theorem take_split (l : Text) {a b : Nat} (hab : a ≤ b) :
    l.take b = l.take a ++ (l.drop a).take (b - a) := by
  have : b = a + (b - a) := by omega
  conv_lhs => rw [this]
  rw [List.take_add]

theorem take_succ_get (l : Text) {i : Nat} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]; rfl

theorem span_take {V : Slice Std.U8} {i j : Std.Usize} {c : Text} (h : Span V i c j) :
    (V.val.drop i.val).take (j.val - i.val) = c := by
  have h1 := h.1; have h2 := h.2
  unfold rest at h1
  rw [h1, show j.val - i.val = c.length by omega, List.take_left' rfl]

theorem span_le {V : Slice Std.U8} {i j : Std.Usize} {c : Text} (h : Span V i c j) : i.val ≤ j.val := by
  have := h.2; omega

theorem span_len {V : Slice Std.U8} {i j : Std.Usize} {c : Text} (h : Span V i c j)
    (hi : i.val ≤ V.val.length) : j.val ≤ V.val.length := by
  have h1 := congrArg List.length h.1
  have h2 := h.2
  simp only [rest, List.length_drop, List.length_append] at h1
  omega

theorem unwrap_some {T : Type} (inst : core.default.Default T) (x : T) :
    core.option.Option.unwrap_or_default inst (some x) = ok x := rfl

theorem escaped_loop_spec {V : Slice Std.U8} (fits : Fits V) (hv : utf8.Valid V.val) (base : Text) :
    ∀ n (self : ser.Writer) (index : Std.Usize) (byte : Std.U8) (run : Std.Usize) (E r : Text),
      V.val.length - run.val = n → run.val ≤ index.val → rest V index = byte :: r →
      Stops byte = true → Clean ((V.val.drop run.val).take (index.val - run.val)) →
      P hv run.val → json.utf8 self.out = base ++ E → Esc (V.val.take run.val) E →
      ∃ out', ser.Writer.escaped_loop self V (index, byte) run = ok (out', self.floats) ∧
        ∃ E', Esc V.val E' ∧ json.utf8 out' = base ++ E' := by
  obtain ⟨F, hF, hFb⟩ : ∃ F, (∀ a b c, ser.Writer.escaped_loop a V b c = loop F (a, b, c)) ∧
      ∀ a b c, F (a, b, c) = ser.Writer.escaped_loop.body V a b c :=
    ⟨_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro self index byte run E r hn hri hr hb hc hp hout hE
  obtain ⟨hil, hget⟩ := rest_get hr
  obtain ⟨e, he, -, hes⟩ := escape_of_spec byte
  have hpi := P_at hv hr hb
  have hpa := P_after hv hr hb
  obtain ⟨j, hj, hjs, hjr⟩ := advance_one fits hr
  have hjv : j.val = index.val + 1 := by have := hjs.2; simpa using this
  have hjl : j.val ≤ V.val.length := by omega
  have hpj : P hv j.val := by rw [hjv]; exact hpa
  have htake : V.val.take index.val = V.val.take run.val ++ (V.val.drop run.val).take (index.val - run.val) :=
    take_split _ hri
  have htake' : V.val.take j.val = V.val.take index.val ++ [byte] := by
    rw [hjv, take_succ_get _ hil, hget]
  have IH : ∀ (self1 : ser.Writer) (E1 : Text), self1.floats = self.floats →
      json.utf8 self1.out = base ++ E1 → Esc (V.val.take j.val) E1 →
      ∀ (index' : Std.Usize) (byte' : Std.U8) r', j.val ≤ index'.val → rest V index' = byte' :: r' →
      Stops byte' = true → Clean ((V.val.drop j.val).take (index'.val - j.val)) →
      ∃ out', ser.Writer.escaped_loop self1 V (index', byte') j = ok (out', self1.floats) ∧
        ∃ E', Esc V.val E' ∧ json.utf8 out' = base ++ E' := by
    intro self1 E1 _ ho hE1 index' byte' r' h1 h2 h3 h4
    exact ih (V.val.length - j.val) (by omega) self1 index' byte' j E1 r' rfl h1 h2 h3 h4 hpj ho hE1
  rw [hF, loop_unfold, hFb]
  unfold ser.Writer.escaped_loop.body
  simp only [uncurry_apply_pair]
  by_cases hlt : run < index
  · have hlt' : run.val < index.val := hlt
    rw [if_pos hlt, str_range hv hri (by omega) hp hpi]
    simp only [bind_ok, core.option.Option.is_some, Option.isSome_some, massert, ↓reduceIte,
      unwrap_some]
    obtain ⟨s1, hs1, hs1v⟩ := push_part hv hri (by omega) hp hpi self.out
      (.from ((V.val.drop run.val).take (index.val - run.val))
        (by have := V.property; simp only [List.length_take, List.length_drop]; omega))
      (by simp [Slice.from_val])
    rw [hs1, bind_ok, he, bind_ok]
    obtain ⟨w1, hw1, hw1f, eb, heb, hw1o⟩ := escape_spec { self with out := s1 } byte e (hes hb)
    rw [hw1, bind_ok, hj, bind_ok]
    generalize hEW : E ++ (V.val.drop run.val).take (index.val - run.val) ++ eb = EW
    have hEw : Esc (V.val.take j.val) EW := by
      rw [← hEW, htake', htake]
      simp only [List.append_assoc]
      exact hE.append ((Esc.clean hc).append (by simpa using Esc.cons heb .nil))
    have hw1o' : json.utf8 w1.out = base ++ EW := by
      rw [hw1o, hs1v, hout, ← hEW]; simp [Slice.from_val]
    obtain ⟨c, k, hs, hc, hcase⟩ := next_escape_spec fits hjl
    simp only [core.str.Str.as_bytes, bind_ok]
    rcases hcase with ⟨hr', hn⟩ | ⟨b', r', hr', hb', hn⟩
    · rw [hn, bind_ok]
      simp only [str_from hv hjl hpj, bind_ok, unwrap_some]
      obtain ⟨s', hs', hs'v⟩ := push_part hv hjl (le_refl _) hpj (P_len hv) w1.out
        (.from (V.val.drop j.val) (by have := V.property; simp only [List.length_drop]; omega))
        (by simp [Slice.from_val])
      rw [hs', bind_ok]
      simp only [bind_ok]
      refine ⟨s', by rw [hw1f], EW ++ c, ?_, ?_⟩
      · have hd : V.val.drop j.val = c := by
          have := hs.1; unfold rest at this hr'; rw [this, hr', List.append_nil]
        have e : V.val = V.val.take j.val ++ c := by rw [← hd, List.take_append_drop]
        rw [e]; exact hEw.append (Esc.clean hc)
      · rw [hs'v, hw1o', List.append_assoc]
        congr 2
        simp only [Slice.from_val]
        have := hs.1; unfold rest at this hr'; rw [this, hr', List.append_nil]
    · rw [hn, bind_ok]
      dsimp only
      rw [bind_ok]
      obtain ⟨o, h1, h2⟩ := IH w1 _ hw1f hw1o' hEw k b' r' (span_le hs) hr' hb'
        (by rw [span_take hs]; exact hc)
      rw [hF] at h1
      exact ⟨o, by dsimp only; rw [h1, hw1f], h2⟩
  · have heq : run.val = index.val := by
      have : ¬ run.val < index.val := hlt
      omega
    rw [if_neg hlt, he, bind_ok]
    obtain ⟨w1, hw1, hw1f, eb, heb, hw1o⟩ := escape_spec self byte e (hes hb)
    rw [hw1, bind_ok, hj, bind_ok]
    generalize hEW : E ++ eb = EW
    have hEw : Esc (V.val.take j.val) EW := by
      rw [← hEW, htake', ← heq]
      exact hE.append (by simpa using Esc.cons heb .nil)
    have hw1o' : json.utf8 w1.out = base ++ EW := by
      rw [hw1o, hout, List.append_assoc, hEW]
    obtain ⟨c, k, hs, hc, hcase⟩ := next_escape_spec fits hjl
    simp only [core.str.Str.as_bytes, bind_ok]
    rcases hcase with ⟨hr', hn⟩ | ⟨b', r', hr', hb', hn⟩
    · rw [hn, bind_ok]
      simp only [str_from hv hjl hpj, bind_ok, unwrap_some]
      obtain ⟨s', hs', hs'v⟩ := push_part hv hjl (le_refl _) hpj (P_len hv) w1.out
        (.from (V.val.drop j.val) (by have := V.property; simp only [List.length_drop]; omega))
        (by simp [Slice.from_val])
      rw [hs', bind_ok]
      simp only [bind_ok]
      refine ⟨s', by rw [hw1f], EW ++ c, ?_, ?_⟩
      · have hd : V.val.drop j.val = c := by
          have := hs.1; unfold rest at this hr'; rw [this, hr', List.append_nil]
        have e : V.val = V.val.take j.val ++ c := by rw [← hd, List.take_append_drop]
        rw [e]; exact hEw.append (Esc.clean hc)
      · rw [hs'v, hw1o', List.append_assoc]
        congr 2
        simp only [Slice.from_val]
        have := hs.1; unfold rest at this hr'; rw [this, hr', List.append_nil]
    · rw [hn, bind_ok]
      dsimp only
      rw [bind_ok]
      obtain ⟨o, h1, h2⟩ := IH w1 _ hw1f hw1o' hEw k b' r' (span_le hs) hr' hb'
        (by rw [span_take hs]; exact hc)
      rw [hF] at h1
      exact ⟨o, by dsimp only; rw [h1, hw1f], h2⟩

/-- `Writer::str` writes the text `V` as a string: its octets escaped between quotation marks. -/
theorem str_spec (w : ser.Writer) (V : Str) (fits : Fits V) (hv : utf8.Valid V.val) :
    ∃ w', ser.Writer.str w V = ok w' ∧ w'.floats = w.floats ∧ ∃ E, Esc V.val E ∧
      json.utf8 w'.out = json.utf8 w.out ++ (0x22#u8 :: (E ++ [0x22#u8])) := by
  have hlen : V.val.length + 8 ≤ Usize.max := fits
  obtain ⟨i1, hi1, -⟩ := ok_of_spec (Usize.add_spec (x := Slice.len V) (y := 2#usize)
    (by simp [Slice.len]; omega))
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨c, k, hs, hc, hcase⟩ := next_escape_spec fits (i := 0#usize) (by rw [h0]; omega)
  have hq : json.utf8 (w.out.push '"') = json.utf8 w.out ++ [0x22#u8] :=
    utf8_push_lit _ _ 0x22 rfl (by decide)
  unfold ser.Writer.str
  simp only [core.str.Str.len, bind_ok, hi1, alloc.string.String.reserve, alloc.string.String.push,
    core.str.Str.as_bytes]
  rcases hcase with ⟨hr, hn⟩ | ⟨b, r, hr, hb, hn⟩
  · have hd : V.val = c := by
      have := hs.1; simp only [rest, h0, List.drop_zero] at this hr; rw [this, hr, List.append_nil]
    obtain ⟨u, hu, hu'⟩ := utf8.stringOf_valid hv
    simp only [hn, bind_ok, alloc.string.String.push_str, hu]
    refine ⟨ser.Writer.mk (((w.out.push '"') ++ u).push '"') w.floats, rfl, rfl, V.val,
      Esc.clean (by rw [hd]; exact hc), ?_⟩
    show json.utf8 (((w.out.push '"') ++ u).push '"') = _
    rw [utf8_push_lit _ _ 0x22 rfl (by decide), utf8_append, hq, hu']
    simp; rfl
  · simp only [hn, bind_ok, ser.Writer.escaped]
    obtain ⟨out', h1, E', hE', h2⟩ := escaped_loop_spec fits hv (json.utf8 w.out ++ [0x22#u8])
      _ { w with out := w.out.push '"' } k b 0#usize [] r rfl (by rw [h0]; omega) hr hb
      (by rw [span_take hs]; exact hc)
      (P_zero hv) (by rw [hq]; simp) (by rw [h0]; exact .nil)
    rw [h1, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
    refine ⟨ser.Writer.mk (out'.push '"') w.floats, rfl, rfl, E', hE', ?_⟩
    show json.utf8 (out'.push '"') = _
    rw [utf8_push_lit _ _ 0x22 rfl (by decide), h2]
    simp; rfl

/-- A slice iterator's next element, the head of what it has left. -/
theorem slice_next {T : Type} (sl : Slice T) (i : Nat) :
    core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = (match sl.val.drop i with
      | [] => ok (none, ⟨sl, i⟩)
      | x :: _ => ok (some x, ⟨sl, i + 1⟩)) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : i < sl.val.length
  · have hd : sl.val.drop i = sl.val[i] :: sl.val.drop (i + 1) := List.drop_eq_getElem_cons h
    rw [dif_pos (by simpa [Slice.len] using h), hd]
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq, and_true]
    rfl
  · rw [dif_neg (by simpa [Slice.len] using h), List.drop_eq_nil_of_le (by omega)]

theorem push_digits_loop_spec (sl : Slice Std.U8) (hd : ∀ b ∈ sl.val, b.val < 128) :
    ∀ n i (out : String), sl.val.length - i = n →
      ∃ out', number.push_digits_loop ⟨sl, i⟩ out = ok out' ∧
        json.utf8 out' = json.utf8 out ++ sl.val.drop i := by
  obtain ⟨F, hF, hFb⟩ : ∃ F, (∀ a b, number.push_digits_loop a b = loop F (a, b)) ∧
      ∀ a b, F (a, b) = number.push_digits_loop.body a b := ⟨_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro n
  induction n with
  | zero =>
    intro i out hn
    refine ⟨out, ?_, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    rw [hF, loop_unfold, hFb]
    simp only [number.push_digits_loop.body, slice_next, List.drop_eq_nil_of_le (show sl.val.length ≤ i by omega),
      bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  | succ n ih =>
    intro i out hn
    have hi : i < sl.val.length := by omega
    have hdrop : sl.val.drop i = sl.val[i] :: sl.val.drop (i + 1) := List.drop_eq_getElem_cons hi
    have ha : sl.val[i].val < 128 := hd _ (List.getElem_mem hi)
    have hx : sl.val[i] &&& 127#u8 = sl.val[i] := UScalar.eq_of_val_eq (and_127 ha)
    obtain ⟨out', h1, h2⟩ := ih (i + 1) (out.push (Char.ofNat (sl.val[i]).val)) (by omega)
    refine ⟨out', ?_, ?_⟩
    · rw [hF, loop_unfold, hFb]
      simp only [number.push_digits_loop.body, slice_next, hdrop, bind_ok]
      simp only [uncurry_apply_pair, bind_ok, Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, hx,
        Char.Insts.CoreConvertFromU8.from, alloc.string.String.push]
      rw [hF] at h1
      exact h1
    · rw [h2, utf8_push_ascii _ _ ha, hdrop]
      simp

theorem int_ascii {t : Text} (h : Int t) : ∀ b ∈ t, b.val < 128 := by
  rcases h with rfl | ⟨d, ds, rfl, h1, h2, hds⟩
  · intro b hb; simp at hb; subst hb; decide
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := hds b hb; unfold isDigit at this; omega

theorem push_digits_spec (out : String) (sl : Slice Std.U8) (hd : ∀ b ∈ sl.val, b.val < 128) :
    ∃ out', number.push_digits out sl = ok out' ∧ json.utf8 out' = json.utf8 out ++ sl.val := by
  obtain ⟨out', h1, h2⟩ := push_digits_loop_spec sl hd _ 0 out rfl
  refine ⟨out', ?_, by simpa using h2⟩
  unfold number.push_digits
  simp only [alloc.string.String.reserve, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact h1

/-- `write_u64` writes `v` as RFC 8259's `int`. -/
theorem write_u64_spec (out : String) (v : Std.U64) : ∃ ds out', number.write_u64 out v = ok out' ∧
    json.utf8 out' = json.utf8 out ++ ds ∧ Int ds ∧ valueFrom 0 ds = v.val := by
  obtain ⟨text, start, hd, hs, hi, hv⟩ := decimal_spec v
  have hl : text.val.length = 20 := by scalar_tac
  obtain ⟨out', h1, h2⟩ := push_digits_spec out
    (.from (text.val.drop start.val) (by simp only [List.length_drop]; scalar_tac)) (by simpa [Slice.from_val] using int_ascii hi)
  refine ⟨_, out', ?_, by simpa [Slice.from_val] using h2, hi, hv⟩
  unfold number.write_u64
  simp only [hd, bind_ok, lift, uncurry_apply_pair, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos (by simp [Array.to_slice, Slice.length]; omega)]
  simp only [bind_ok, unwrap_some]
  convert h1 using 2
  simp only [Slice.drop, Array.to_slice, Slice.from_val]

/-- A finite float whose text, as `write_finite_f64` appends it to any `out`, is an RFC 8259
`number` that this crate's reader values at the float again. -/
def FloatWrites (f : F64) : Prop :=
  f.isNaN = false ∧ f.isInf = false ∧ ∀ out : String, ∃ s,
    number.write_finite_f64 out f = ok (out ++ s) ∧ Number (json.utf8 s) ∧
      NumberValue (json.utf8 s) (.F64 f)

/-- A `Number` the writer writes and the reader reads back: a negative integer is negative, and a
float writes as `FloatWrites` says. -/
def NumGood (n : number.Number) : Prop :=
  match n.n with
  | .PosInt _ => True
  | .NegInt i => i.val < 0
  | .Float f => FloatWrites f

theorem unsigned_int {t : Text} (h : Int t) : Unsigned t := ⟨t, [], [], by simp, h, .inl rfl, .inl rfl⟩

/-- `Writer::number` writes a number the reader values as the same `Number`. -/
theorem number_spec (w : ser.Writer) (hw : w.floats = none) (n : number.Number) (hn : NumGood n) :
    ∃ w', ser.Writer.number w n = ok w' ∧ w'.floats = none ∧ ∃ t,
      json.utf8 w'.out = json.utf8 w.out ++ t ∧ Number t ∧ ∃ m, NumberValue t m ∧ NumberOf m n := by
  obtain ⟨nn⟩ := n
  cases nn with
  | PosInt u =>
    obtain ⟨ds, out', h1, h2, hi, hv⟩ := write_u64_spec w.out u
    refine ⟨{ w with out := out' }, ?_, hw, ds, h2, .inl (unsigned_int hi), .U64 u,
      .inl ⟨rfl, hi, hv.symm⟩, rfl⟩
    unfold ser.Writer.number
    simp only [number.Number.is_f64, bind_ok, Bool.false_eq_true, ↓reduceIte, number.Number.write, h1]
  | NegInt i =>
    have hi0 : i.val < 0 := hn
    have hab : i.val.natAbs < 2 ^ 64 := by
      scalar_tac
    have hab' : i.val.natAbs ≤ 2 ^ 63 := by scalar_tac
    have hu : (⟨BitVec.ofNat 64 i.val.natAbs⟩ : Std.U64).val = i.val.natAbs := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hab]
    obtain ⟨ds, out', h1, h2, hi, hv⟩ := write_u64_spec (w.out.push '-') ⟨BitVec.ofNat 64 i.val.natAbs⟩
    refine ⟨{ w with out := out' }, ?_, hw, 0x2D#u8 :: ds, ?_, .inr ⟨ds, rfl, unsigned_int hi⟩, .I64 i,
      .inr ⟨ds, rfl, rfl, hi, ?_, ?_, ?_⟩, hi0, rfl⟩
    · unfold ser.Writer.number
      have hlt : i < 0#i64 := by scalar_tac
      simp only [number.Number.is_f64, bind_ok, Bool.false_eq_true, ↓reduceIte, number.Number.write,
        number.write_i64, hlt, alloc.string.String.push, core.num.I64.unsigned_abs, h1]
    · rw [h2, utf8_push_lit _ _ 0x2D rfl (by decide)]; simp; rfl
    · rw [hv, hu]; omega
    · rw [hv, hu]; exact hab'
    · rw [hv, hu]; omega
  | Float f =>
    obtain ⟨hnan, hinf, hf⟩ := (hn : FloatWrites f)
    obtain ⟨s, h1, h2, h3⟩ := hf w.out
    refine ⟨{ w with out := w.out ++ s }, ?_, hw, json.utf8 s, utf8_append _ _, h2, .F64 f, h3,
      hnan, hinf, rfl⟩
    unfold ser.Writer.number
    simp only [number.Number.is_f64, bind_ok, ↓reduceIte, number.Number.as_f64, ser.Writer.record, hw,
      number.Number.write, h1]

/-- What the writer writes for `x` when it starts from a writer that records no floats: a text of
the grammar for a `j` that denotes `x`, nesting containers at most `n` deep. -/
def Writes (n : Nat) (x : value.Value) : Prop :=
  ∀ w : ser.Writer, w.floats = none → ∃ w', value.Value.Insts.JsonSerEncode.encode x w = ok w' ∧
    w'.floats = none ∧ ∃ t j, json.utf8 w'.out = json.utf8 w.out ++ t ∧ Den t j ∧ Denotes j x ∧
      Within n j

/-- An array's elements so far: none, or a text of the grammar's elements. -/
def ElemsAcc (T : Text) (es : List JVal) : Prop := (T = [] ∧ es = []) ∨ DenElements T es

theorem _root_.json.rfc8259.DenotesAll.snoc : ∀ {es xs}, DenotesAll es xs → ∀ {j x}, Denotes j x →
    DenotesAll (es ++ [j]) (xs ++ [x])
  | _, _, .nil, _, _, h => .cons h .nil
  | _, _, .cons h1 h2, _, _, h => .cons h1 (DenotesAll.snoc h2 h)

theorem _root_.json.rfc8259.WithinAll.snoc {n} : ∀ {es}, WithinAll n es → ∀ {j}, Within n j → WithinAll n (es ++ [j])
  | _, .nil, _, h => .cons h .nil
  | _, .cons h1 h2, _, h => .cons h1 (WithinAll.snoc h2 h)

theorem _root_.json.rfc8259.DenElements.ne_nil {T es} (h : DenElements T es) : es ≠ [] := by
  cases h <;> simp

theorem take_succ_getα {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]; rfl

theorem element_spec (w : ser.Writer) (first : Bool) :
    ser.Writer.element w first =
      ok (if first then (w, false) else ({ w with out := w.out.push ',' }, false)) := by
  unfold ser.Writer.element
  cases first <;> simp [core.mem.take, Bool.Insts.CoreDefaultDefault, core.default.DefaultBool.default,
    alloc.string.String.push]

theorem utf8_comma (s : String) : json.utf8 (s.push ',') = json.utf8 s ++ [0x2C#u8] :=
  utf8_push_lit _ _ 0x2C rfl (by decide)

/-- `Value::encode`'s loop over an array's elements writes each, a comma between two. -/
theorem arr_loop {n : Nat} (sl : Slice value.Value) (hg : ∀ x ∈ sl.val, Writes n x) (base : Text) :
    ∀ k i (w : ser.Writer) T es, sl.val.length - i = k → w.floats = none →
      json.utf8 w.out = base ++ T → ElemsAcc T es → es.length = i →
      DenotesAll es (sl.val.take i) → WithinAll n es →
      ∃ w', value.Value.Insts.JsonSerEncode.encode_loop ⟨sl, i⟩ w (decide (i = 0)) = ok w' ∧
        w'.floats = none ∧ ∃ T' es', json.utf8 w'.out = base ++ T' ∧ ElemsAcc T' es' ∧
          DenotesAll es' sl.val ∧ WithinAll n es' := by
  obtain ⟨F, hF, hFb⟩ : ∃ F, (∀ a b c, value.Value.Insts.JsonSerEncode.encode_loop a b c = loop F (a, b, c)) ∧
      ∀ a b c, F (a, b, c) = value.Value.Insts.JsonSerEncode.encode_loop.body a b c := by
    refine ⟨fun x => value.Value.Insts.JsonSerEncode.encode_loop.body x.1 x.2.1 x.2.2, ?_, fun _ _ _ => rfl⟩
    intro a b c
    rw [value.Value.Insts.JsonSerEncode.encode_loop]
  intro k
  induction k with
  | zero =>
    intro i w T es hk hw ho hacc hl hd hwi
    have hi : sl.val.length ≤ i := by omega
    refine ⟨w, ?_, hw, T, es, ho, hacc, by rwa [List.take_of_length_le hi] at hd, hwi⟩
    rw [hF, loop_unfold, hFb]
    simp only [value.Value.Insts.JsonSerEncode.encode_loop.body, slice_next, List.drop_eq_nil_of_le hi,
      bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  | succ k ih =>
    intro i w T es hk hw ho hacc hl hd hwi
    have hi : i < sl.val.length := by omega
    have hdrop : sl.val.drop i = sl.val[i] :: sl.val.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hx := hg _ (List.getElem_mem hi)
    -- the writer after the separator
    obtain ⟨w1, hw1e, hw1f, T1, hT1o, hT1⟩ : ∃ w1, ser.Writer.element w (decide (i = 0)) = ok (w1, false) ∧
        w1.floats = none ∧ ∃ T1, json.utf8 w1.out = base ++ T1 ∧
          ((i = 0 ∧ T1 = []) ∨ (i ≠ 0 ∧ T1 = T ++ [0x2C#u8])) := by
      rw [element_spec]
      by_cases h0 : i = 0
      · refine ⟨w, by simp [h0], hw, [], ?_, .inl ⟨h0, rfl⟩⟩
        rcases hacc with ⟨rfl, rfl⟩ | hde
        · simpa using ho
        · exact absurd (List.length_eq_zero_iff.mp (by rw [hl]; exact h0)) hde.ne_nil
      · exact ⟨{ w with out := w.out.push ',' }, by simp [h0], hw, T ++ [0x2C#u8], by rw [utf8_comma, ho, List.append_assoc], .inr ⟨h0, rfl⟩⟩
    obtain ⟨w2, hw2, hw2f, t, j, ht, hden, hdn, hwj⟩ := hx w1 hw1f
    have hacc' : ElemsAcc (T1 ++ t) (es ++ [j]) := by
      rcases hT1 with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
      · have hes : es = [] := List.length_eq_zero_iff.mp (by rw [hl]; exact h0)
        subst hes
        refine .inr ?_
        simpa using DenElements.one (w := []) (u := []) (fun _ h => by simp at h) hden (fun _ h => by simp at h)
      · rcases hacc with ⟨rfl, rfl⟩ | hde
        · exact absurd (by simpa using hl.symm) h0
        · refine .inr ?_
          simpa using DenElements.more (w := []) (u := []) hde (fun _ h => by simp at h) hden
            (fun _ h => by simp at h)
    obtain ⟨w', h1, h2, T', es', h3, h4, h5, h6⟩ := ih (i + 1) w2 (T1 ++ t) (es ++ [j]) (by omega) hw2f
      (by rw [ht, hT1o, List.append_assoc]) hacc'
      (by simp [hl]) (by rw [take_succ_getα _ hi]; exact hd.snoc hdn) (hwi.snoc hwj)
    refine ⟨w', ?_, h2, T', es', h3, h4, h5, h6⟩
    rw [hF, loop_unfold, hFb]
    simp only [value.Value.Insts.JsonSerEncode.encode_loop.body, slice_next, hdrop, bind_ok]
    simp only [uncurry_apply_pair, bind_ok, hw1e, hw2]
    rw [hF, show decide (i + 1 = 0) = false by simp] at h1
    exact h1

theorem valid_utf8 (s : String) : utf8.Valid (json.utf8 s) := by
  unfold utf8.Valid
  have hb : bytesOf (json.utf8 s) = s.toByteArray := by
    apply ByteArray.ext
    simp only [utf8.bytesOf_data, json.utf8, List.map_map]
    simp [Function.comp_def]
  rw [hb]; exact s.isValidUTF8

theorem deref_fits (k : String) (hk : (json.utf8 k).length + 8 ≤ Usize.max) :
    ∃ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref k = ok s ∧ s.val = json.utf8 k ∧
      Fits s ∧ utf8.Valid s.val := by
  have ht : (json.utf8 k).take Usize.max = json.utf8 k := List.take_of_length_le (by omega)
  refine ⟨_, rfl, by simp [Slice.from_val, ht], ?_, ?_⟩
  · unfold Fits; simp only [Slice.from_val, ht]; exact hk
  · simp only [Slice.from_val, ht]; exact valid_utf8 k

/-- `Writer::key` writes the separator unless first, then the key as a string and a colon. -/
theorem key_spec (w : ser.Writer) (first : Bool) (s : Str) (fits : Fits s) (hv : utf8.Valid s.val) :
    ∃ w1 cs, ser.Writer.key w first s = ok (w1, false) ∧ w1.floats = w.floats ∧ Esc s.val cs ∧
      json.utf8 w1.out = json.utf8 w.out ++ ((if first then [] else [0x2C#u8]) ++
        ((0x22#u8 :: (cs ++ [0x22#u8])) ++ [0x3A#u8])) := by
  obtain ⟨w0, hw0, hw0f, hw0o⟩ : ∃ w0, (if first then ok w else ok { w with out := w.out.push ',' }) = ok w0 ∧
      w0.floats = w.floats ∧ json.utf8 w0.out = json.utf8 w.out ++ (if first then [] else [0x2C#u8]) := by
    cases first
    · exact ⟨_, rfl, rfl, by simp [utf8_comma]⟩
    · exact ⟨w, rfl, rfl, by simp⟩
  obtain ⟨w2, hw2, hw2f, cs, hcs, hw2o⟩ := str_spec w0 s fits hv
  refine ⟨{ w2 with out := w2.out.push ':' }, cs, ?_, by rw [← hw0f, ← hw2f], hcs, ?_⟩
  · unfold ser.Writer.key
    simp only [core.mem.take, Bool.Insts.CoreDefaultDefault, core.default.DefaultBool.default, bind_ok,
      uncurry_apply_pair, alloc.string.String.push]
    rw [hw0, bind_ok, hw2, bind_ok]
  · show json.utf8 (w2.out.push ':') = _
    rw [utf8_push_lit _ _ 0x3A rfl (by decide), hw2o, hw0o]
    simp; rfl

/-- An object's members so far: none, or a text of the grammar's members. -/
def MembersAcc (T : Text) (ms : List (Text × JVal)) : Prop := (T = [] ∧ ms = []) ∨ DenMembers T ms

theorem _root_.json.rfc8259.DenMembers.ne_nil {T ms} (h : DenMembers T ms) : ms ≠ [] := by
  cases h <;> simp

theorem dm_snoc {cs k j x} (hu : Unescapes cs (json.utf8 k)) (hd : Denotes j x) :
    ∀ (ms : List (Text × JVal)) {es}, DenotesMembers ms es →
      DenotesMembers (ms ++ [(cs, j)]) (es ++ [(k, x)])
  | [], _, h => by cases h; exact .cons hu hd .nil
  | _ :: ms, _, h => by
    cases h with
    | cons h1 h2 h3 => exact .cons h1 h2 (dm_snoc hu hd ms h3)

theorem macc_step {T ms} (hacc : MembersAcc T ms) {first : Bool} (hf : first = decide (ms = []))
    {d cs t j} (hcs : Esc d cs) (hden : Den t j) :
    MembersAcc (T ++ ((if first then [] else [0x2C#u8]) ++ ((0x22#u8 :: (cs ++ [0x22#u8])) ++ [0x3A#u8]))
      ++ t) (ms ++ [(cs, j)]) := by
  have hn : NameDen ((0x22#u8 :: (cs ++ [0x22#u8])) ++ [0x3A#u8]) cs :=
    ⟨[], [], by simp, fun _ h => by simp at h, hcs.unescapes.chars, fun _ h => by simp at h⟩
  refine .inr ?_
  rcases hacc with ⟨rfl, rfl⟩ | hde
  · simp only [hf, decide_true, ↓reduceIte, List.nil_append]
    simpa using DenMembers.one (w := []) (u := []) hn (fun _ h => by simp at h) hden
      (fun _ h => by simp at h)
  · have : first = false := by rw [hf]; simp [hde.ne_nil]
    subst this
    simpa using DenMembers.more (w := []) (u := []) hde hn (fun _ h => by simp at h) hden
      (fun _ h => by simp at h)

/-- An entry the writer writes: its key fits and its value writes. -/
def EntryWrites (n : Nat) (e : String × value.Value) : Prop :=
  (json.utf8 e.1).length + 8 ≤ Usize.max ∧ Writes n e.2

/-- What the object loops carry: the members written so far, `ms`, for the entries `es`. -/
def MState (n : Nat) (base : Text) (w : ser.Writer) (ms : List (Text × JVal))
    (es : List (String × value.Value)) : Prop :=
  w.floats = none ∧ ∃ T, json.utf8 w.out = base ++ T ∧ MembersAcc T ms ∧ DenotesMembers ms es ∧
    WithinAll n (ms.map Prod.snd)

theorem member_step {n base w ms es} (hs : MState n base w ms es) {e : String × value.Value}
    (he : EntryWrites n e) :
    ∃ s w1 w2 cs j, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref e.1 = ok s ∧
      ser.Writer.key w (decide (ms = [])) s = ok (w1, false) ∧
      value.Value.Insts.JsonSerEncode.encode e.2 w1 = ok w2 ∧ MState n base w2 (ms ++ [(cs, j)]) (es ++ [e]) := by
  obtain ⟨hw, T, ho, hacc, hd, hwi⟩ := hs
  obtain ⟨s, hs, hsv, hsf, hsv'⟩ := deref_fits e.1 he.1
  obtain ⟨w1, cs, hk, hw1f, hcs, hw1o⟩ := key_spec w (decide (ms = [])) s hsf hsv'
  obtain ⟨w2, hw2, hw2f, t, j, ht, hden, hdn, hwj⟩ := he.2 w1 (by rw [hw1f, hw])
  refine ⟨s, w1, w2, cs, j, hs, hk, hw2, hw2f, _, ?_, macc_step hacc rfl hcs hden, ?_, ?_⟩
  · rw [ht, hw1o, ho]; simp only [List.append_assoc]
  · rw [hsv] at hcs
    exact dm_snoc hcs.unescapes hdn _ hd
  · simpa using hwi.snoc hwj

/-- The loop over a small map's entries. -/
theorem small_loop {n : Nat} (sl : Slice (String × value.Value)) (hg : ∀ e ∈ sl.val, EntryWrites n e)
    (base : Text) :
    ∀ k i (w : ser.Writer) ms, sl.val.length - i = k → MState n base w ms (sl.val.take i) →
      ∃ w', map.MapStringValue.Insts.JsonSerEncode.encode_loop1 ⟨sl, i⟩ w (decide (ms = [])) = ok w' ∧
        ∃ ms', MState n base w' ms' sl.val := by
  obtain ⟨F, hF, hFb⟩ : ∃ F, (∀ a b c, map.MapStringValue.Insts.JsonSerEncode.encode_loop1 a b c = loop F (a, b, c)) ∧
      ∀ a b c, F (a, b, c) = map.MapStringValue.Insts.JsonSerEncode.encode_loop1.body a b c := by
    refine ⟨fun x => map.MapStringValue.Insts.JsonSerEncode.encode_loop1.body x.1 x.2.1 x.2.2, ?_,
      fun _ _ _ => rfl⟩
    intro a b c
    rw [map.MapStringValue.Insts.JsonSerEncode.encode_loop1]
  intro k
  induction k with
  | zero =>
    intro i w ms hk hs
    have hi : sl.val.length ≤ i := by omega
    refine ⟨w, ?_, ms, by rwa [List.take_of_length_le hi] at hs⟩
    rw [hF, loop_unfold, hFb]
    simp only [map.MapStringValue.Insts.JsonSerEncode.encode_loop1.body, slice_next,
      List.drop_eq_nil_of_le hi, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  | succ k ih =>
    intro i w ms hk hs
    have hi : i < sl.val.length := by omega
    have hdrop : sl.val.drop i = sl.val[i] :: sl.val.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hmem := List.getElem_mem hi
    have htk := take_succ_getα _ hi
    generalize sl.val[i] = p at hdrop hmem htk
    rcases p with ⟨key, item⟩
    obtain ⟨s, w1, w2, cs, j, h1, h2, h3, h4⟩ := member_step hs (hg _ hmem)
    rw [← htk] at h4
    obtain ⟨w', h5, h6⟩ := ih (i + 1) w2 (ms ++ [(cs, j)]) (by omega) h4
    refine ⟨w', ?_, h6⟩
    rw [hF, loop_unfold, hFb]
    simp only [map.MapStringValue.Insts.JsonSerEncode.encode_loop1.body, slice_next, hdrop, bind_ok]
    simp only [uncurry_apply_pair, bind_ok, h1, h2, h3]
    rw [hF, show decide (ms ++ [(cs, j)] = []) = false by simp] at h5
    exact h5

/-- The loop over a large map's entries, in key order. -/
theorem large_loop {n : Nat} (base : Text) :
    ∀ (rest done : List (String × value.Value)) (w : ser.Writer) ms, (∀ e ∈ rest, EntryWrites n e) →
      MState n base w ms done →
      ∃ w', map.MapStringValue.Insts.JsonSerEncode.encode_loop0 w (decide (ms = [])) (.Large ⟨rest⟩) = ok w' ∧
        ∃ ms', MState n base w' ms' (done ++ rest) := by
  obtain ⟨F, hF, hFb⟩ : ∃ F, (∀ a b c, map.MapStringValue.Insts.JsonSerEncode.encode_loop0 a b c = loop F (a, b, c)) ∧
      ∀ a b c, F (a, b, c) = map.MapStringValue.Insts.JsonSerEncode.encode_loop0.body a b c := by
    refine ⟨fun x => map.MapStringValue.Insts.JsonSerEncode.encode_loop0.body x.1 x.2.1 x.2.2, ?_,
      fun _ _ _ => rfl⟩
    intro a b c
    rw [map.MapStringValue.Insts.JsonSerEncode.encode_loop0]
  intro rest
  induction rest with
  | nil =>
    intro done w ms _ hs
    refine ⟨w, ?_, ms, by simpa using hs⟩
    rw [hF, loop_unfold, hFb]
    simp only [map.MapStringValue.Insts.JsonSerEncode.encode_loop0.body,
      map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  | cons e rest ih =>
    intro done w ms hg hs
    rcases e with ⟨key, item⟩
    obtain ⟨s, w1, w2, cs, j, h1, h2, h3, h4⟩ := member_step hs (hg (key, item) (by simp))
    obtain ⟨w', h5, ms', h6⟩ := ih (done ++ [(key, item)]) w2 (ms ++ [(cs, j)]) (fun x hx => hg x (by simp [hx])) h4
    refine ⟨w', ?_, ms', by simpa using h6⟩
    rw [hF, loop_unfold, hFb]
    simp only [map.MapStringValue.Insts.JsonSerEncode.encode_loop0.body,
      map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next, bind_ok]
    simp only [uncurry_apply_pair, bind_ok, h1, h2, h3]
    rw [hF, show decide (ms ++ [(cs, j)] = []) = false by simp] at h5
    exact h5

/-- A value the writer writes and the reader reads back, nesting containers at most `n` deep: each
number is `NumGood`, each string and key fits a slice with room for the scan, and no object
holds a key twice. -/
inductive Good : Nat → value.Value → Prop
  | null {n} : Good n .Null
  | bool {n b} : Good n (.Bool b)
  | num {n x} : NumGood x → Good n (.Number x)
  | str {n s} : (json.utf8 s).length + 8 ≤ Usize.max → Good n (.String s)
  | arr {n v} : (∀ x ∈ v.val, Good n x) → Good (n + 1) (.Array v)
  | obj {n m} : (∀ e ∈ mapEntries m, (json.utf8 e.1).length + 8 ≤ Usize.max) →
      (∀ e ∈ mapEntries m, Good n e.2) →
      ((mapEntries m).map Prod.fst).Nodup → Good (n + 1) (.Object m)

theorem stringOf_lit_null : json.stringOf (toStr "null") = some "null" := by decide +kernel
theorem stringOf_lit_true : json.stringOf (toStr "true") = some "true" := by decide +kernel
theorem stringOf_lit_false : json.stringOf (toStr "false") = some "false" := by decide +kernel

theorem push_close (s : String) (c : Char) (n : Nat) (hc : c = Char.ofNat n) (h : n < 128) :
    json.utf8 (s.push c) = json.utf8 s ++ [⟨BitVec.ofNat 8 n⟩] := utf8_push_lit s c n hc h

theorem writes_null (n : Nat) : Writes n .Null := by
  intro w hw
  refine ⟨{ w with out := w.out ++ "null" }, ?_, hw, _, _, ?_, Den.null, Denotes.null, Within.null⟩
  · unfold value.Value.Insts.JsonSerEncode.encode
    simp only [ser.Writer.null, push_str_lit _ _ _ stringOf_lit_null, bind_ok]
  · rw [utf8_append]; congr 1

theorem writes_bool (n : Nat) (b : Bool) : Writes n (.Bool b) := by
  intro w hw
  cases b
  · refine ⟨{ w with out := w.out ++ "false" }, ?_, hw, _, _, ?_, Den.fls, Denotes.fls, Within.fls⟩
    · unfold value.Value.Insts.JsonSerEncode.encode
      simp only [ser.Writer.bool, Bool.false_eq_true, ↓reduceIte,
        push_str_lit _ _ _ stringOf_lit_false, bind_ok]
    · rw [utf8_append]; congr 1
  · refine ⟨{ w with out := w.out ++ "true" }, ?_, hw, _, _, ?_, Den.tru, Denotes.tru, Within.tru⟩
    · unfold value.Value.Insts.JsonSerEncode.encode
      simp only [ser.Writer.bool, ↓reduceIte, push_str_lit _ _ _ stringOf_lit_true, bind_ok]
    · rw [utf8_append]; congr 1

theorem writes_num (n : Nat) (x : number.Number) (hx : NumGood x) : Writes n (.Number x) := by
  intro w hw
  obtain ⟨w', h1, h2, t, h3, h4, m, h5, h6⟩ := number_spec w hw x hx
  refine ⟨w', ?_, h2, t, _, h3, Den.number h4, Denotes.num h5 h6, Within.num⟩
  unfold value.Value.Insts.JsonSerEncode.encode
  exact h1

theorem writes_str (n : Nat) (s : String) (hs : (json.utf8 s).length + 8 ≤ Usize.max) :
    Writes n (.String s) := by
  intro w hw
  obtain ⟨V, hV, hVv, hVf, hVu⟩ := deref_fits s hs
  obtain ⟨w', h1, h2, E, hE, h3⟩ := str_spec w V hVf hVu
  rw [hVv] at hE
  refine ⟨w', ?_, by rw [h2, hw], _, _, h3, Den.string hE.unescapes.chars, Denotes.str hE.unescapes,
    Within.str⟩
  unfold value.Value.Insts.JsonSerEncode.encode
  simp only [hV, bind_ok]
  exact h1

theorem writes_arr (n : Nat) (v : alloc.vec.Vec value.Value) (hg : ∀ x ∈ v.val, Writes n x) :
    Writes (n + 1) (.Array v) := by
  intro w hw
  have hb : json.utf8 (w.out.push '[') = json.utf8 w.out ++ [0x5B#u8] := push_close _ _ 0x5B rfl (by decide)
  obtain ⟨w', h1, h2, T, es, h3, h4, h5, h6⟩ := arr_loop (.from v.val v.property)
    (fun x hx => hg x (by simpa [Slice.from_val] using hx))
    (json.utf8 w.out ++ [0x5B#u8]) _ 0 { w with out := w.out.push '[' } [] [] rfl hw (by rw [hb]; simp)
    (.inl ⟨rfl, rfl⟩) rfl (by simp; exact .nil) .nil
  refine ⟨{ w' with out := w'.out.push ']' }, ?_, h2, 0x5B#u8 :: (T ++ [0x5D#u8]), .arr es, ?_, ?_,
    Denotes.arr (by simpa [Slice.from_val] using h5), Within.arr h6⟩
  · unfold value.Value.Insts.JsonSerEncode.encode
    simp only [alloc.vec.Vec.as_slice, bind_ok, ser.Writer.begin_array, alloc.string.String.push,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    rw [show (true : Bool) = decide (0 = 0) from rfl, h1, bind_ok]
    simp only [ser.Writer.end_array, alloc.string.String.push]
    rw [bind_ok]
  · show json.utf8 (w'.out.push ']') = _
    rw [push_close _ _ 0x5D rfl (by decide), h3]
    simp; rfl
  · rcases h4 with ⟨rfl, rfl⟩ | hde
    · exact Den.noElements (w := []) (fun _ h => by simp at h)
    · exact Den.array hde

/-- The object's text from its members so far. -/
theorem obj_den {T ms} (h : MembersAcc T ms) : Den (0x7B#u8 :: (T ++ [0x7D#u8])) (.obj ms) := by
  rcases h with ⟨rfl, rfl⟩ | hde
  · exact Den.noMembers (w := []) (fun _ h => by simp at h)
  · exact Den.object hde

theorem writes_obj (n : Nat) (m : map.Map String value.Value)
    (hg : ∀ e ∈ mapEntries m, EntryWrites n e) (hnd : ((mapEntries m).map Prod.fst).Nodup) :
    Writes (n + 1) (.Object m) := by
  intro w hw
  have hb : json.utf8 (w.out.push '{') = json.utf8 w.out ++ [0x7B#u8] := push_close _ _ 0x7B rfl (by decide)
  have h0 : MState n (json.utf8 w.out ++ [0x7B#u8]) { w with out := w.out.push '{' } [] [] :=
    ⟨hw, [], by rw [hb]; simp, .inl ⟨rfl, rfl⟩, .nil, .nil⟩
  -- the loop over the entries, by representation
  obtain ⟨w', hloop, ms, hw'f, T, h3, h4, h5, h6⟩ : ∃ w' : ser.Writer,
      map.MapStringValue.Insts.JsonSerEncode.encode m w =
        (do let s ← alloc.string.String.push w'.out '}'; ok { w' with out := s }) ∧
      ∃ ms, MState n (json.utf8 w.out ++ [0x7B#u8]) w' ms (mapEntries m) := by
    obtain ⟨repr⟩ := m
    cases repr with
    | Small entries =>
      obtain ⟨w', h1, ms, h2⟩ := small_loop (.from entries.val entries.property)
        (fun e he => hg e (by simpa [mapEntries, Slice.from_val] using he))
        _ _ 0 _ [] rfl (by simpa using h0)
      refine ⟨w', ?_, ms, by simpa [Slice.from_val, mapEntries] using h2⟩
      unfold map.MapStringValue.Insts.JsonSerEncode.encode
      simp only [ser.Writer.begin_object, alloc.string.String.push, map.MapStringValue.as_small, bind_ok,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, alloc.vec.Vec.deref,
        ser.Writer.end_object]
      rw [show (true : Bool) = decide (([] : List (Text × JVal)) = []) from rfl, h1, bind_ok]
    | Large b =>
      obtain ⟨w', h1, ms, h2⟩ := large_loop _ b.entries [] _ [] (by simpa [mapEntries] using hg) h0
      refine ⟨w', ?_, ms, by simpa [mapEntries] using h2⟩
      unfold map.MapStringValue.Insts.JsonSerEncode.encode
      simp only [ser.Writer.begin_object, alloc.string.String.push, map.MapStringValue.as_small, bind_ok,
        SharedAMapStringValue.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAStringSharedAValueIter.into_iter,
        map.MapStringValue.iter, alloc.collections.btree.map.BTreeMap.iter, ser.Writer.end_object]
      rw [show (true : Bool) = decide (([] : List (Text × JVal)) = []) from rfl, h1, bind_ok]
  refine ⟨{ w' with out := w'.out.push '}' }, ?_, hw'f, 0x7B#u8 :: (T ++ [0x7D#u8]), .obj ms, ?_,
    obj_den h4, Denotes.obj (List.Perm.refl ms) h5 hnd, Within.obj h6⟩
  · unfold value.Value.Insts.JsonSerEncode.encode
    simp only [hloop, alloc.string.String.push, bind_ok]
  · show json.utf8 (w'.out.push '}') = _
    rw [push_close _ _ 0x7D rfl (by decide), h3]
    simp; rfl

/-- Every `Good` value writes. -/
theorem good_writes : ∀ n v, Good n v → Writes n v := by
  intro n
  induction n with
  | zero =>
    intro v hg
    cases hg with
    | null => exact writes_null _
    | bool => exact writes_bool _ _
    | num h => exact writes_num _ _ h
    | str h => exact writes_str _ _ h
  | succ n ih =>
    intro v hg
    cases hg with
    | null => exact writes_null _
    | bool => exact writes_bool _ _
    | num h => exact writes_num _ _ h
    | str h => exact writes_str _ _ h
    | arr h => exact writes_arr _ _ fun x hx => ih x (h x hx)
    | obj h1 h2 h3 => exact writes_obj _ _ (fun e he => ⟨h1 e he, ih _ (h2 e he)⟩) h3

/-- **Round trip.** What `encode_string` writes for a `Good` value nesting at most `DEPTH_MAX` deep
is a JSON text whose value `v` denotes, and `from_slice::<Value>` of its bytes answers `Ok x`
with `x` denoting the same value. -/
theorem encode_round_trip (inst : ser.Encode value.Value)
    (hinst : inst.encode = value.Value.Insts.JsonSerEncode.encode) {v : value.Value} (hg : Good 127 v) :
    ∃ s, encode_string inst v = ok s ∧ ∃ j, Document (json.utf8 s) j ∧ Denotes j v ∧ Within 127 j ∧
      ∀ bytes : Slice Std.U8, bytes.val = json.utf8 s → Fits bytes →
        ∃ x, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x) ∧ Denotes j x := by
  obtain ⟨w', h1, -, t, j, h2, h3, h4, h5⟩ := good_writes 127 v hg ⟨"", none⟩ rfl
  have hdoc : Document t j := ⟨[], t, [], by simp, fun _ h => by simp at h, h3, fun _ h => by simp at h⟩
  have ht : json.utf8 w'.out = t := by rw [h2]; simp [utf8_empty]
  refine ⟨w'.out, ?_, j, by rw [ht]; exact hdoc, h4, h5, ?_⟩
  · unfold encode_string
    simp only [ser.Writer.new, alloc.string.String.with_capacity, bind_ok, hinst, h1,
      ser.Writer.into_string]
  · intro bytes hb fits
    have hv : utf8.Valid bytes.val := by rw [hb]; exact valid_utf8 _
    exact value_from_slice_denotes fits hv (by rw [hb, ht]; exact hdoc) h5 (json.Denotes.decodable h4)

end json.enc
