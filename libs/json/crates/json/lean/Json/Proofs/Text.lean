/-
The strings of `src/scan.rs`, proved on the extracted code: the search for the octets a string can't
hold as they are, the scan to a string's closing quotation mark, and the character each escape
stands for. The writer's escape table (`src/ser.rs`) is proved against the same grammar.
-/
module
public import Aeneas
public import Json.Funs
public import Json.Proofs.Grammar
public import Json.Proofs.Scan
public import Json.Proofs.Words
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.scan
open rfc8259

theorem split_unique {p : Std.U8 → Prop} : ∀ {s s' r r' : Text}, s ++ r = s' ++ r' →
    (∀ b ∈ s, p b) → (∀ b ∈ s', p b) → Stopped p r → Stopped p r' → s = s' ∧ r = r' := by
  intro s
  induction s with
  | nil =>
    intro s' r r' h _ hs' hr _
    cases s' with
    | nil => exact ⟨rfl, h⟩
    | cons b s' =>
      rw [List.nil_append, List.cons_append] at h
      exact absurd (hs' b (by simp)) (hr b (by simp [h]))
  | cons b s ih =>
    intro s' r r' h hs hs' hr hr'
    cases s' with
    | nil =>
      rw [List.nil_append, List.cons_append] at h
      exact absurd (hs b (by simp)) (hr' b (by simp [← h]))
    | cons b' s' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2 (fun x hx => hs x (by simp [hx]))
        (fun x hx => hs' x (by simp [hx])) hr hr'
      exact ⟨by rw [h.1, h1], h2⟩

/-! ## The octets that stop a string -/

/-- No octet of `t` stops a string. -/
def Clean (t : Text) : Prop := ∀ b ∈ t, ¬ Stops b

theorem stops_iff {b : Std.U8} : Stops b = true ↔ b.val < 0x20 ∨ b.val = 0x22 ∨ b.val = 0x5C := by
  simp [Stops]

/-- The writer's table (`ESCAPE` in `src/ser.rs`) has an escape for exactly those octets, and each is
a character that RFC 8259 reads back as the octet, or `u` for the six-character form. -/
theorem escape_of_spec (b : Std.U8) : ∃ e, ser.escape_of b = ok e ∧
    (e ≠ 0#u8 ↔ Stops b) ∧ (Stops b → simpleEscape e = some b.val ∨ e = 0x75#u8 ∧ b.val < 0x20) := by
  have table : ∀ n : Fin 256, ∃ e, ser.ESCAPE.val[n.val]? = some e ∧
      (e ≠ 0#u8 ↔ (n.val < 0x20 ∨ n.val = 0x22 ∨ n.val = 0x5C)) ∧
      ((n.val < 0x20 ∨ n.val = 0x22 ∨ n.val = 0x5C) →
        simpleEscape e = some n.val ∨ e = 0x75#u8 ∧ n.val < 0x20) := by
    unfold ser.ESCAPE ser.__ ser.UU ser.BB ser.TT ser.NN ser.FF ser.RR ser.QU ser.BS
    decide +kernel
  obtain ⟨e, he, h0, hs⟩ := table ⟨b.val, by scalar_tac⟩
  refine ⟨e, ?_, by rw [h0, stops_iff], fun h => hs (stops_iff.mp h)⟩
  unfold ser.escape_of
  simp only [lift, bind_ok, get_eq, rest]
  have : (core.convert.num.FromUsizeU8.from b).val = b.val :=
    core.convert.num.FromUsizeU8.from_val_eq _
  have hg : (List.drop (core.convert.num.FromUsizeU8.from b).val
      (Array.to_slice ser.ESCAPE).val).head? = some e := by
    rw [this, List.head?_drop]; simpa [Array.to_slice] using he
  rw [hg]

theorem get_range {src i j t r} (h : Span src i t j) (hr : rest src j = r) (ht : t ≠ []) :
    ∃ s, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) src
      { start := i, «end» := j } = ok (some s) ∧ s.val = t := by
  have hl := congrArg List.length h.1
  have hp : 0 < t.length := List.length_pos_iff.mpr ht
  have hv := h.2
  simp only [rest, List.length_append, List.length_drop] at hl
  have hle : i ≤ j ∧ j ≤ src.length := by
    constructor
    · scalar_tac
    · simp only [Slice.length]; omega
  refine ⟨_, by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    rw [ite_eq_left hle], ?_⟩
  have : src.val.drop i.val = t ++ rest src j := h.1
  simp [List.slice, this, hv]

theorem get_range_none {src : Slice Std.U8} {i j : Std.Usize} (h : src.val.length < j.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) src
      { start := i, «end» := j } = ok none := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [ite_eq_right]
  rintro ⟨_, h'⟩
  have : j.val ≤ src.val.length := by simpa [Slice.length] using h'
  omega

theorem first_escape_spec (word : Array Std.U8 8#usize) : ∃ o, first_escape word = ok o ∧
    (o = none → Clean word.val) ∧ ∀ f, o = some f →
      ∃ s b r, word.val = s ++ b :: r ∧ s.length = f.val ∧ Clean s ∧ Stops b = true := by
  rw [first_escape_eq]
  unfold firstEscapeSpec
  refine ⟨_, rfl, ?_, ?_⟩
  · split
    · simp
    · rename_i h
      intro _ b hb
      have := List.findIdx?_eq_none_iff.mp h b hb
      simpa using this
  · intro f
    split
    · rename_i n h
      intro hf
      simp only [Option.some.injEq] at hf
      obtain ⟨hn, hb, hs⟩ := List.findIdx?_eq_some_iff_getElem.mp h
      refine ⟨word.val.take n, word.val[n], word.val.drop (n + 1), ?_, ?_, ?_, hb⟩
      · rw [List.getElem_cons_drop, List.take_append_drop]
      · rw [← hf]; show (List.take n word.val).length = n; rw [List.length_take]; omega
      · intro b hb
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
        simp only [List.length_take] at hk
        simpa using hs k (by omega)
    · simp

/-- The eight-octet steps pass only octets that don't stop a string, and answer true where the next
one does. -/
theorem words_total {src} (fits : Fits src) : ∀ (n : Nat) (i : Std.Usize),
    src.val.length - i.val = n → i.val ≤ src.val.length →
    ∃ s j found, escape_in_words src i = ok (j, found) ∧ Span src i s j ∧ Clean s ∧
      (found = true → ∃ b r, rest src j = b :: r ∧ Stops b = true) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hn hi
  have hadd : i.val + 8 ≤ Usize.max := by unfold Fits at fits; omega
  obtain ⟨j, hj, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 8#usize) hadd)
  have hv : j.val = i.val + 8 := hv
  by_cases hl : src.val.length < j.val
  · refine ⟨[], i, false, ?_, Span.nil, by simp [Clean], by simp⟩
    unfold escape_in_words escape_in_words_loop
    rw [loop_unfold]
    simp [escape_in_words_loop.body, hj, get_range_none hl]
  · have hspan : Span src i ((rest src i).take 8) j := by
      constructor
      · conv_lhs => rw [← List.take_append_drop 8 (rest src i)]
        congr 1
        simp [rest, hv, List.drop_drop]
      · simp [rest, hv]; omega
    have hlen : ((rest src i).take 8).length = 8 := by simp [rest]; omega
    obtain ⟨chunk, hc, hcv⟩ := get_range hspan rfl (by intro h; simp [h] at hlen)
    have hcl : chunk.val.length = 8 := by rw [hcv, hlen]
    obtain ⟨_, hcopy, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 (Array.to_slice (Array.repeat 8#usize 0#u8)) chunk
      (by simp [Slice.length, hcl]))
    generalize hword : Array.from_slice (Array.repeat 8#usize 0#u8) _ = word at hcopy
    have hwv : word.val = (rest src i).take 8 := by
      rw [← hword, Array.from_slice_val _ _ (by simpa using hcl), hcv]
    obtain ⟨o, ho, hnone, hsome⟩ := first_escape_spec word
    have hbody : escape_in_words_loop.body src i = (do
        let o1 ← ok o
        match o1 with
        | none => ok (cont j)
        | some first => do let k ← i + first; ok (done (k, true))) := by
      unfold escape_in_words_loop.body
      simp only [hj, bind_ok, hc, lift, Array.to_slice_mut]
      simp [hcopy, hword, ho]
      cases o <;> rfl
    unfold escape_in_words escape_in_words_loop
    rw [loop_unfold, hbody]
    cases o with
    | none =>
      obtain ⟨s, k, found, hk, hs, hclean, hf⟩ := ih _ (by omega) j rfl (by omega)
      refine ⟨_, k, found, by simp only [bind_ok]; exact hk, hspan.trans hs, ?_, hf⟩
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hnone rfl b (hwv ▸ hb)
      · exact hclean b hb
    | some first =>
      obtain ⟨s, b, r, hsplit, hsl, hclean, hb⟩ := hsome first rfl
      have hi8 : rest src i = s ++ (b :: r ++ rest src j) := by
        rw [hspan.1, ← hwv, hsplit]; simp
      have hwl : word.val.length = 8 := by simp
      have hfl : first.val < 8 := by
        have := congrArg List.length hsplit; simp at this; omega
      obtain ⟨k, hk, hkv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := first) (by omega))
      have hkr : rest src k = b :: r ++ rest src j := by
        have : src.val.drop (i.val + s.length) = b :: r ++ rest src j := by
          rw [← List.drop_drop]; show (rest src i).drop _ = _; rw [hi8]; simp
        simpa [rest, hkv, hsl] using this
      exact ⟨s, k, true, by simp [hk], ⟨by rw [hkr, hi8], by omega⟩, hclean,
        fun _ => ⟨b, _, hkr, hb⟩⟩

theorem is_escaped_spec (b : Std.U8) : is_escaped b = ok (Stops b) := by
  have h0 : 0#u8 ≤ b := by scalar_tac
  unfold is_escaped
  simp only [h0, ite_true]
  by_cases h1 : b ≤ 31#u8
  · have : Stops b = true := stops_iff.mpr (.inl (by scalar_tac))
    simp only [h1, ite_true, this]
  · simp only [h1, ite_false]
    split
    · rfl
    · rfl
    · rename_i h2 h3
      congr 1
      refine (Bool.eq_false_iff.mpr fun h => ?_).symm
      rcases stops_iff.mp h with h | h | h
      · exact h1 (by scalar_tac)
      · exact h2 (UScalar.eq_of_val_eq h)
      · exact h3 (UScalar.eq_of_val_eq h)

theorem escape_at_loop_total {src} (fits : Fits src) : ∀ (w : Text) (i : Std.Usize) {r},
    rest src i = w ++ r → Clean w → Stopped (fun b => ¬ Stops b = true) r →
      ∃ j, escape_at_loop i src = ok j ∧ Span src i w j ∧ rest src j = r := by
  have body : ∀ i, escape_at_loop.body src i = (match (rest src i).head? with
      | none => ok (done i)
      | some b => if Stops b then ok (done i) else do let j ← i + 1#usize; ok (cont j)) := by
    intro i
    unfold escape_at_loop.body
    rw [get_eq]
    cases (rest src i).head? with
    | none => simp
    | some b =>
      simp only [bind_ok, is_escaped_spec]
  intro w
  induction w with
  | nil =>
    intro i r h _ stop
    refine ⟨i, ?_, Span.nil, h⟩
    unfold escape_at_loop
    rw [loop_unfold, body, h]
    cases r with
    | nil => simp
    | cons b r =>
      have := stop b (by simp)
      simp at this
      simp [this]
  | cons b w ih =>
    intro i r h hw stop
    rw [List.cons_append] at h
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, ht, hr'⟩ := ih j hr (fun x hx => hw x (by simp [hx])) stop
    refine ⟨k, ?_, hs.trans ht, hr'⟩
    unfold escape_at_loop at hk ⊢
    rw [loop_unfold, body, h]
    simp [hw b (by simp), hj, hk]

theorem Span.le {src i t j} (h : Span src i t j) (hi : i.val ≤ src.val.length) :
    j.val ≤ src.val.length := by
  have := congrArg List.length h.1
  have := h.2
  simp only [rest, List.length_append, List.length_drop] at *
  omega

theorem lt_of_rest {src : Slice Std.U8} {i : Std.Usize} {b r} (h : rest src i = b :: r) :
    i.val < src.val.length := by
  by_contra hl
  simp [rest, List.drop_eq_nil_of_le (show src.val.length ≤ i.val by omega)] at h

/-- `escape_at` answers the first octet at or after `i` that stops a string, or the end. -/
theorem escape_at_total {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) :
    ∃ s j, escape_at src i = ok j ∧ Span src i s j ∧ Clean s ∧
      Stopped (fun b => ¬ Stops b = true) (rest src j) := by
  obtain ⟨s, j, found, h, hs, hclean, hf⟩ := words_total fits _ i rfl hi
  unfold escape_at
  rw [h]
  cases found with
  | true =>
    obtain ⟨b, r, hr, hb⟩ := hf rfl
    exact ⟨s, j, by simp, hs, hclean, by rw [hr]; exact .cons (by simpa using hb)⟩
  | false =>
    obtain ⟨t, r, ht, hct, hstop⟩ := split (fun b => ¬ Stops b = true) (rest src j)
    obtain ⟨k, hk, hu, hr⟩ := escape_at_loop_total fits t j ht hct hstop
    refine ⟨s ++ t, k, by simpa using hk, hs.trans hu, ?_, by rw [hr]; exact hstop⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hclean b hb
    · exact hct b hb

theorem escape_at_complete {src i s r} (fits : Fits src) (hi : i.val ≤ src.val.length)
    (h : rest src i = s ++ r) (hs : Clean s) (stop : Stopped (fun b => ¬ Stops b = true) r) :
    ∃ j, escape_at src i = ok j ∧ Span src i s j ∧ rest src j = r := by
  obtain ⟨s', j, hj, hspan, hs', stop'⟩ := escape_at_total fits hi
  obtain ⟨rfl, rfl⟩ := split_unique (h.symm.trans hspan.1) hs hs' stop stop'
  exact ⟨j, hj, hspan, rfl⟩

/-! ## Escapes -/

theorem nibble_spec (b : Std.U8) :
    ∃ o, ct_hex.nibble b = ok o ∧ o.map UScalar.val = hexValue b := by
  refine ⟨_, rfl, ?_⟩
  unfold hexValue
  by_cases h1 : 0x30 ≤ b.val ∧ b.val ≤ 0x39
  · simp only [h1, and_self, ite_true]; simp
  · by_cases h2 : 0x61 ≤ b.val ∧ b.val ≤ 0x66
    · simp only [h1, h2, and_self, ite_true, ite_false]; simp
    · by_cases h3 : 0x41 ≤ b.val ∧ b.val ≤ 0x46
      · simp only [h1, h2, h3, and_self, ite_true, ite_false]; simp
      · simp only [h1, h2, h3, ite_false]; rfl

/-- A digit's value, widened. -/
theorem wide (b : Std.U8) : ∃ w : Std.U32, core.convert.num.FromU32U8.from b = w ∧ w.val = b.val :=
  ⟨_, rfl, core.convert.num.FromU32U8.from_val_eq b⟩

theorem hexValue_lt {b : Std.U8} {x} (h : hexValue b = some x) : x < 16 := by
  unfold hexValue at h
  split at h
  · simp at h; omega
  · split at h
    · simp at h; omega
    · split at h
      · simp at h; omega
      · simp at h

theorem get_after {src : Slice Std.U8} {i j : Std.Usize} (n : Nat) (h : j.val = i.val + n) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) src j =
      ok (rest src i)[n]? := by
  rw [get_eq]; simp [rest, h, List.head?_drop]

/-- Where four octets are left, `hex_escape` answers their value, or refuses the four. -/
theorem hex_escape_spec {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) :
    ∃ res, hex_escape src i = ok res ∧
      (∀ v, res = .Ok v → ∃ t r, rest src i = t ++ r ∧ Hex4 t v.val) ∧
      ∀ t r n, rest src i = t ++ r → Hex4 t n → ∃ v, res = .Ok v ∧ v.val = n := by
  have hb : i.val + 4 ≤ Usize.max := by unfold Fits at fits; omega
  obtain ⟨i1, h1, v1⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain ⟨i2, h2, v2⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 2#usize) (by scalar_tac))
  obtain ⟨i3, h3, v3⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 3#usize) (by scalar_tac))
  obtain ⟨i4, h4, v4⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 4#usize) (by scalar_tac))
  unfold hex_escape
  simp only [h1, h2, h3, h4, bind_ok, get_after 0 (i := i) rfl, get_after 1 v1, get_after 2 v2,
    get_after 3 v3]
  have short : (rest src i).length < 4 → ∀ t r n, rest src i = t ++ r → Hex4 t n → False := by
    rintro hl t r n ht ⟨a, b, c, d, x, y, z, w, rfl, _⟩
    rw [ht] at hl; simp at hl; omega
  match hr : rest src i with
  | [] =>
    exact ⟨.Err ⟨.EofWhileParsingString, src.len, false⟩, by simp [stopped], by simp,
      fun t r n h g => (short (by simp [hr]) t r n (hr ▸ h) g).elim⟩
  | [_] =>
    exact ⟨.Err ⟨.EofWhileParsingString, src.len, false⟩, by simp [stopped], by simp,
      fun t r n h g => (short (by simp [hr]) t r n (hr ▸ h) g).elim⟩
  | [_, _] =>
    exact ⟨.Err ⟨.EofWhileParsingString, src.len, false⟩, by simp [stopped], by simp,
      fun t r n h g => (short (by simp [hr]) t r n (hr ▸ h) g).elim⟩
  | [_, _, _] =>
    exact ⟨.Err ⟨.EofWhileParsingString, src.len, false⟩, by simp [stopped], by simp,
      fun t r n h g => (short (by simp [hr]) t r n (hr ▸ h) g).elim⟩
  | a :: b :: c :: d :: r =>
    obtain ⟨oa, ha, va⟩ := nibble_spec a
    obtain ⟨ob, hb, vb⟩ := nibble_spec b
    obtain ⟨oc, hc, vc⟩ := nibble_spec c
    obtain ⟨od, hd, vd⟩ := nibble_spec d
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ha, hb, hc, hd, bind_ok]
    have inv : ∀ t r' n, a :: b :: c :: d :: r = t ++ r' → Hex4 t n → ∃ x y z w,
        hexValue a = some x ∧ hexValue b = some y ∧ hexValue c = some z ∧ hexValue d = some w ∧
          n = x * 0x1000 + y * 0x100 + z * 0x10 + w := by
      rintro t r' n ht ⟨a', b', c', d', x, y, z, w, rfl, h⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := ht
      exact ⟨x, y, z, w, h⟩
    rcases oa with _ | oa
    · refine ⟨.Err ⟨.InvalidEscape, i4, false⟩, by simp [stopped], by simp,
        fun t r' n h g => ?_⟩
      obtain ⟨x, _, _, _, h, _⟩ := inv t r' n h g; simp [h] at va
    rcases ob with _ | ob
    · refine ⟨.Err ⟨.InvalidEscape, i4, false⟩, by simp [stopped], by simp,
        fun t r' n h g => ?_⟩
      obtain ⟨_, x, _, _, _, h, _⟩ := inv t r' n h g; simp [h] at vb
    rcases oc with _ | oc
    · refine ⟨.Err ⟨.InvalidEscape, i4, false⟩, by simp [stopped], by simp,
        fun t r' n h g => ?_⟩
      obtain ⟨_, _, x, _, _, _, h, _⟩ := inv t r' n h g; simp [h] at vc
    rcases od with _ | od
    · refine ⟨.Err ⟨.InvalidEscape, i4, false⟩, by simp [stopped], by simp,
        fun t r' n h g => ?_⟩
      obtain ⟨_, _, _, x, _, _, _, h, _⟩ := inv t r' n h g; simp [h] at vd
    simp only [Option.map_some] at va vb vc vd
    have la := hexValue_lt va.symm
    have lb := hexValue_lt vb.symm
    have lc := hexValue_lt vc.symm
    have ld := hexValue_lt vd.symm
    obtain ⟨wa, ea, ua⟩ := wide oa
    obtain ⟨wb, eb, ub⟩ := wide ob
    obtain ⟨wc, ec, uc⟩ := wide oc
    obtain ⟨wd, ed, ud⟩ := wide od
    simp only [lift, bind_ok, ea, eb, ec, ed]
    rw [← ua] at va la; rw [← ub] at vb lb; rw [← uc] at vc lc; rw [← ud] at vd ld
    obtain ⟨_, hres, v, rfl, hval⟩ : ∃ res, (do
        let i3 ← wa * 4096#u32
        let i4 ← wb * 256#u32
        let i5 ← i3 + i4
        let i6 ← wc * 16#u32
        let i7 ← i5 + i6
        let i8 ← i7 + wd
        ok (core.result.Result.Ok (E := Refusal) i8)) = ok res ∧ ∃ v, res = .Ok v ∧
          v.val = wa.val * 0x1000 + wb.val * 0x100 + wc.val * 0x10 + wd.val := by
      apply ok_of_spec
      step*
    refine ⟨.Ok v, hres, ?_, ?_⟩
    · intro v' hv'
      simp only [core.result.Result.Ok.injEq] at hv'
      exact ⟨[a, b, c, d], r, rfl, a, b, c, d, _, _, _, _, rfl, va.symm, vb.symm, vc.symm,
        vd.symm, by rw [← hv', hval]⟩
    · intro t r' n h g
      obtain ⟨x, y, z, w, e1, e2, e3, e4, e5⟩ := inv t r' n h g
      rw [e1] at va; rw [e2] at vb; rw [e3] at vc; rw [e4] at vd
      simp only [Option.some.injEq] at va vb vc vd
      exact ⟨v, rfl, by rw [hval, e5, va, vb, vc, vd]⟩

theorem hex4_length {t n} (h : Hex4 t n) : t.length = 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h; rfl

/-- `skip_escape` reads exactly what may follow a backslash. -/
theorem skip_escape_complete {src i t r} (fits : Fits src) (h : rest src i = t ++ r)
    (ht : Escape t) : ReadsTo (skip_escape src i) src i t r := by
  unfold skip_escape
  rcases ht with ⟨b, c, rfl, hb⟩ | ⟨g, n, rfl, hg⟩
  · obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    refine ⟨j, ?_, hs, hr⟩
    rw [get_eq, h]
    simp only [List.singleton_append, List.head?_cons, bind_ok]
    split <;> try (simp [hj]; done)
    · exact absurd (hb.symm.trans (show simpleEscape 0x75#u8 = none by decide)) (by simp)
    · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
      unfold simpleEscape at hb
      exfalso
      repeat' split at hb
      · rename_i h
        rcases h with h | h | h
        · exact h1 (UScalar.eq_of_val_eq h)
        · exact h2 (UScalar.eq_of_val_eq h)
        · exact h3 (UScalar.eq_of_val_eq h)
      · exact h4 (UScalar.eq_of_val_eq ‹_›)
      · exact h5 (UScalar.eq_of_val_eq ‹_›)
      · exact h6 (UScalar.eq_of_val_eq ‹_›)
      · exact h7 (UScalar.eq_of_val_eq ‹_›)
      · exact h8 (UScalar.eq_of_val_eq ‹_›)
      · simp at hb
  · obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    have hi := hs.le (by have := lt_of_rest h; omega)
    obtain ⟨res, hres, _, hc⟩ := hex_escape_spec fits hi
    obtain ⟨v, rfl, _⟩ := hc g r n hr hg
    obtain ⟨k, hk, hu, hr'⟩ := advance 5#usize fits h (by simp [hex4_length hg]) (by simp)
    refine ⟨k, ?_, hu, hr'⟩
    rw [get_eq, h]
    simp [hj, hres, branch_ok, hk, oct]

theorem skip_escape_sound {src i} (fits : Fits src) : Reads (skip_escape src i) src i Escape := by
  cases h : rest src i with
  | nil =>
    refine .refused (e := ⟨.EofWhileParsingString, i, false⟩) ?_
    unfold skip_escape; rw [get_eq, h]; simp [stopped]
  | cons b r =>
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    cases hb : simpleEscape b with
    | some c =>
      have he : Escape [b] := .inl ⟨b, c, rfl, hb⟩
      exact (skip_escape_complete (t := [b]) fits h he).reads he
    | none =>
      by_cases hu : b = 0x75#u8
      · subst hu
        have hi := hs.le (by have := lt_of_rest h; omega)
        obtain ⟨res, hres, hsound, _⟩ := hex_escape_spec fits hi
        cases res with
        | Ok v =>
          obtain ⟨t, r', hr', hx⟩ := hsound v rfl
          have he : Escape (0x75#u8 :: t) := .inr ⟨t, _, rfl, hx⟩
          exact (skip_escape_complete (t := 0x75#u8 :: t) (r := r') fits
            (by rw [h, ← hr, hr']; rfl) he).reads he
        | Err e =>
          refine .refused (e := e) ?_
          unfold skip_escape; rw [get_eq, h]
          simp [hj, hres, branch_err, residual_err, oct]
      · refine .refused (e := ⟨.InvalidEscape, j, false⟩) ?_
        unfold skip_escape; rw [get_eq, h]
        simp only [List.head?_cons, bind_ok]
        split <;> first
          | exact absurd hb (Option.some_ne_none _)
          | (exact absurd rfl hu)
          | simp [hj, stopped]

/-! ## Strings -/

theorem clean_chars {s t : Text} (hs : Clean s) (ht : Chars t) : Chars (s ++ t) := by
  induction s with
  | nil => exact ht
  | cons b s ih =>
    have hb := hs b (by simp)
    rw [stops_iff] at hb
    exact .unescaped (by omega) (by omega) (by omega) (ih fun x hx => hs x (by simp [hx]))

theorem string_body {src i j} (h : escape_at src i = ok j) :
    string_end_loop.body src i = (match (rest src j).head? with
      | none => ok (done (.Err ⟨.EofWhileParsingString, j, false⟩))
      | some b => if b = 0x22#u8 then (do let k ← j + 1#usize; ok (done (.Ok k)))
        else if b = 0x5C#u8 then (do
          let k ← j + 1#usize
          let r ← skip_escape src k
          match r with
          | .Ok k => ok (cont k)
          | .Err e => ok (done (.Err e)))
        else ok (done (.Err ⟨.ControlCharacterWhileParsingString, j, false⟩))) := by
  unfold string_end_loop.body
  rw [h, bind_ok, get_eq]
  cases (rest src j).head? with
  | none => simp [stopped]
  | some b =>
    simp only [bind_ok]
    split
    · rw [ite_eq_left (show (UScalar.mk (34#8) : Std.U8) = 0x22#u8 from rfl)]
    · rw [ite_eq_right (show ¬ (UScalar.mk (92#8) : Std.U8) = 0x22#u8 by decide),
        ite_eq_left (show (UScalar.mk (92#8) : Std.U8) = 0x5C#u8 from rfl)]
      congr 1; funext k; congr 1; funext r
      cases r with
      | Ok k => simp [branch_ok]
      | Err e => simp [branch_err, residual_err]
    · rename_i h1 h2
      rw [ite_eq_right (show ¬ b = 0x22#u8 from h1), ite_eq_right (show ¬ b = 0x5C#u8 from h2)]
      simp [stopped]

/-- A string past its opening quotation mark is read to its end. -/
theorem string_complete {src} (fits : Fits src) {cs : Text} (hc : Chars cs) :
    ∀ {i : Std.Usize} {r}, rest src i = cs ++ 0x22#u8 :: r →
      ReadsTo (string_end_loop src i) src i (cs ++ [0x22#u8]) r := by
  -- A clean octet changes neither what the search finds nor what the scan answers.
  have clean : ∀ {i : Std.Usize} {b t}, rest src i = b :: t → ¬ Stops b = true →
      ∃ j, Span src i [b] j ∧ rest src j = t ∧ string_end_loop src i = string_end_loop src j := by
    intro i b t h hb
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    have hi := (lt_of_rest h).le
    obtain ⟨s, k, hk, hu, hclean, hstop⟩ := escape_at_total fits (hs.le hi)
    obtain ⟨k', hk', hu', _⟩ := escape_at_complete (s := b :: s) (r := rest src k) fits hi
      (by rw [h, ← hr, hu.1]; rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | hx; exacts [hb, hclean x hx]) hstop
    obtain rfl : k' = k := hu'.unique (hs.trans hu)
    refine ⟨j, hs, hr, ?_⟩
    unfold string_end_loop
    rw [loop_unfold, loop_unfold _ j, string_body hk, string_body hk']
  induction hc with
  | nil =>
    intro i r h
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, hu, _⟩ := escape_at_complete (s := []) fits (lt_of_rest h).le h
      (by simp [Clean]) (.cons (by simp; decide))
    obtain rfl : k = i := hu.unique Span.nil
    refine ⟨j, ?_, hs, hr⟩
    unfold string_end_loop
    rw [loop_unfold, string_body hk, h]
    simp [hj]
  | unescaped h1 h2 h3 _ ih =>
    intro i r h
    obtain ⟨j, hs, hr, he⟩ := clean h (by rw [stops_iff]; omega)
    obtain ⟨k, hk, hu, hr'⟩ := ih hr
    exact ⟨k, he ▸ hk, hs.trans hu, hr'⟩
  | @escape e t he _ ih =>
    intro i r h
    have h : rest src i = 0x5C#u8 :: (e ++ (t ++ 0x22#u8 :: r)) := by rw [h]; simp
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    obtain ⟨k, hk, hu, _⟩ := escape_at_complete (s := []) fits (lt_of_rest h).le h
      (by simp [Clean]) (.cons (by simp; decide))
    obtain rfl : k = i := hu.unique Span.nil
    obtain ⟨l, hl, hv, hr'⟩ := skip_escape_complete fits hr he
    obtain ⟨m, hm, hw, hr''⟩ := ih hr'
    refine ⟨m, ?_, ?_, hr''⟩
    · unfold string_end_loop at hm ⊢
      rw [loop_unfold, string_body hk, h]
      simp [hj, hl, hm]
    · have := hs.trans (hv.trans hw)
      simpa using this

/-- What the string scan reads past an opening quotation mark is the rest of a string. -/
theorem string_sound {src} (fits : Fits src) : ∀ (n : Nat) (i : Std.Usize),
    src.val.length - i.val = n → i.val ≤ src.val.length →
      Reads (string_end_loop src i) src i (fun t => ∃ cs, t = cs ++ [0x22#u8] ∧ Chars cs) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hn hi
  obtain ⟨s, j, hj, hs, hclean, hstop⟩ := escape_at_total fits hi
  unfold string_end_loop
  rw [loop_unfold, string_body hj]
  cases hr : rest src j with
  | nil => exact .refused (e := ⟨.EofWhileParsingString, j, false⟩) (by simp)
  | cons b r =>
    obtain ⟨k, hk, hu, hr'⟩ := advance_one fits hr
    simp only [List.head?_cons]
    by_cases hq : b = 0x22#u8
    · subst hq
      refine ReadsTo.reads (t := s ++ [0x22#u8]) (r := r) ⟨k, by simp [hk], hs.trans hu, hr'⟩
        ⟨s, rfl, by simpa using clean_chars hclean .nil⟩
    · rw [ite_eq_right hq]
      by_cases hb : b = 0x5C#u8
      · subst hb
        obtain ⟨res, hres, hsound⟩ := skip_escape_sound (i := k) fits
        rw [ite_eq_left rfl, hk]
        simp only [bind_ok, hres]
        cases res with
        | Err e => exact .refused (e := e) (by simp)
        | Ok l =>
          obtain ⟨e, hv, he⟩ := hsound l rfl
          have hle := hv.le (hu.le (hs.le hi))
          have hlt := lt_of_rest hr
          have h1 := hs.2; have h2 := hu.2; have h3 := hv.2
          simp only [List.length_singleton] at h2
          obtain ⟨res, hres', hrec⟩ := ih _ (by omega) l rfl hle
          refine ⟨res, by simpa [string_end_loop] using hres', fun m hm => ?_⟩
          obtain ⟨t, hw, cs, rfl, hcs⟩ := hrec m hm
          refine ⟨_, hs.trans (hu.trans (hv.trans hw)), s ++ 0x5C#u8 :: (e ++ cs), by simp, ?_⟩
          exact clean_chars hclean (.escape he hcs)
      · rw [ite_eq_right hb]
        exact .refused (e := ⟨.ControlCharacterWhileParsingString, j, false⟩) (by simp)

/-! ## What an escape stands for -/

/-- What an escape scan answers: the code point of a text that decodes to it. -/
def Answers (m : Result (core.result.Result (Std.U32 × Std.Usize) Refusal)) (src : Slice Std.U8)
    (i : Std.Usize) (p : Text → Nat → Prop) : Prop :=
  ∃ res, m = ok res ∧ (∀ v j, res = .Ok (v, j) → ∃ t, Span src i t j ∧ p t v.val) ∧
    ∀ t r c, rest src i = t ++ r → p t c → ∃ v j, res = .Ok (v, j)

theorem Answers.refused {m src i p e} (h : m = ok (.Err e))
    (none : ∀ t r c, rest src i = t ++ r → ¬ p t c) : Answers m src i p :=
  ⟨_, h, by simp, fun t r c ht hp => (none t r c ht hp).elim⟩

/-- `unicode_escape`'s texts: four digits, or a pair's twelve octets past its first `u`. -/
def Unicode (t : Text) (c : Nat) : Prop := Decodes (0x75#u8 :: t) c

theorem hex4_unique {t t' r r' : Text} {n n'} (h : t ++ r = t' ++ r') (ht : Hex4 t n)
    (ht' : Hex4 t' n') : t = t' ∧ n = n' ∧ r = r' := by
  obtain ⟨rfl, hr⟩ := List.append_inj h (by rw [hex4_length ht, hex4_length ht'])
  obtain ⟨a, b, c, d, x, y, z, w, rfl, h1, h2, h3, h4, rfl⟩ := ht
  obtain ⟨a', b', c', d', x', y', z', w', he, g1, g2, g3, g4, rfl⟩ := ht'
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [h1] at g1; rw [h2] at g2; rw [h3] at g3; rw [h4] at g4
  simp only [Option.some.injEq] at g1 g2 g3 g4
  exact ⟨rfl, by rw [g1, g2, g3, g4], hr⟩

theorem unicode_cases {t c} (h : Unicode t c) :
    (Hex4 t c ∧ ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)) ∨
    ∃ g l n m, t = g ++ 0x5C#u8 :: 0x75#u8 :: l ∧ Hex4 g n ∧ Hex4 l m ∧ 0xD800 ≤ n ∧ n ≤ 0xDBFF ∧
      0xDC00 ≤ m ∧ m ≤ 0xDFFF ∧ c = 0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00) := by
  unfold Unicode at h
  generalize hu : 0x75#u8 :: t = u at h
  cases h with
  | simple h =>
    simp only [List.cons.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact absurd (h.symm.trans (show simpleEscape 0x75#u8 = none by decide)) (by simp)
  | basic h hn => simp only [List.cons.injEq, true_and] at hu; exact .inl ⟨hu ▸ h, hn⟩
  | @pair g l n m h1 h2 h3 h4 h5 h6 =>
    simp only [List.cons.injEq, true_and] at hu
    exact .inr ⟨g, l, n, m, hu, h1, h2, h3, h4, h5, h6, rfl⟩

theorem unicode_escape_answers {src i} (fits : Fits src) (hi : i.val ≤ src.val.length) :
    Answers (unicode_escape src i) src i Unicode := by
  obtain ⟨res, hres, hsound, hcomplete⟩ := hex_escape_spec fits hi
  unfold unicode_escape
  cases res with
  | Err e =>
    simp only [hres, bind_ok, branch_err, residual_err]
    refine .refused (e := e) rfl fun t r c ht hp => ?_
    rcases unicode_cases hp with ⟨hx, _⟩ | ⟨g, l, n, m, rfl, hx, _⟩
    · obtain ⟨_, h, _⟩ := hcomplete t r c ht hx; simp at h
    · obtain ⟨_, h, _⟩ := hcomplete g _ n (by rw [ht, List.append_assoc]) hx; simp at h
  | Ok v =>
    simp only [hres, bind_ok, branch_ok]
    obtain ⟨g, r, hr, hg⟩ := hsound v rfl
    obtain ⟨j, hj, hs, hrj⟩ := advance 4#usize fits hr (by simp [hex4_length hg])
      (by rintro rfl; simpa using hex4_length hg)
    -- The text decodes as four digits, or as a pair whose first half they are.
    have first : ∀ t r' c, rest src i = t ++ r' → Unicode t c →
        (c = v.val ∧ ¬ (0xD800 ≤ v.val ∧ v.val ≤ 0xDFFF)) ∨
        ∃ l m, r = 0x5C#u8 :: 0x75#u8 :: (l ++ r') ∧ Hex4 l m ∧ 0xD800 ≤ v.val ∧ v.val ≤ 0xDBFF ∧
          0xDC00 ≤ m ∧ m ≤ 0xDFFF := by
      intro t r' c ht hp
      rcases unicode_cases hp with ⟨hx, hn⟩ | ⟨g', l, n, m, rfl, hx, hl, h1, h2, h3, h4, _⟩
      · obtain ⟨_, rfl, _⟩ := hex4_unique (hr.symm.trans ht) hg hx
        exact .inl ⟨rfl, hn⟩
      · obtain ⟨_, rfl, hr'⟩ := hex4_unique (hr.symm.trans (by rw [ht, List.append_assoc])) hg hx
        exact .inr ⟨l, m, by rw [hr']; simp, hl, h1, h2, h3, h4⟩
    have plain : ¬ (0xD800 ≤ v.val ∧ v.val ≤ 0xDFFF) → ∀ m, m = ok (.Ok (v, j)) →
        Answers m src i Unicode := by
      intro hn m hm
      refine ⟨_, hm, fun v' j' h => ?_, fun _ _ _ _ _ => ⟨v, j, rfl⟩⟩
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, hs, .basic hg hn⟩
    have lone : ∀ m e, m = ok (.Err e) → 0xD800 ≤ v.val → v.val ≤ 0xDFFF →
        (∀ l r' n, r = 0x5C#u8 :: 0x75#u8 :: (l ++ r') → Hex4 l n → v.val ≤ 0xDBFF → 0xDC00 ≤ n →
          n ≤ 0xDFFF → False) → Answers m src i Unicode := by
      intro m e hm h1 h2 hno
      refine .refused hm fun t r' c ht hp => ?_
      rcases first t r' c ht hp with ⟨_, hn⟩ | ⟨l, n, hr', hl, _, h3, h4, h5⟩
      · exact hn ⟨h1, h2⟩
      · exact hno l r' n hr' hl h3 h4 h5
    simp only [hj, bind_ok]
    have e1 : (55296#u32 ≤ v) ↔ 0xD800 ≤ v.val := Iff.rfl
    have e2 : (v ≤ 56319#u32) ↔ v.val ≤ 0xDBFF := Iff.rfl
    have e3 : (56320#u32 ≤ v) ↔ 0xDC00 ≤ v.val := Iff.rfl
    have e4 : (v ≤ 57343#u32) ↔ v.val ≤ 0xDFFF := Iff.rfl
    simp only [e1, e2, e3, e4]
    by_cases h1 : 0xD800 ≤ v.val
    swap
    · refine plain (by omega) _ ?_
      have : ¬ 0xDC00 ≤ v.val := by omega
      simp [h1, this]
    by_cases h2 : v.val ≤ 0xDBFF
    swap
    · by_cases h4 : v.val ≤ 0xDFFF
      · have h3 : 0xDC00 ≤ v.val := by omega
        exact lone _ ⟨.LoneLeadingSurrogateInHexEscape, j, false⟩ (by simp [h1, h2, h3, h4, stopped])
          h1 h4 fun _ _ _ _ _ h => absurd h h2
      · exact plain (by omega) _ (by simp [h1, h2, h4])
    simp only [h1, h2, ite_true, get_eq, hrj, bind_ok]
    have lone' := fun m e h h' => lone m e h h1 (by omega) h'
    cases r with
    | nil => exact lone' _ ⟨.EofWhileParsingString, j, false⟩ (by simp [stopped]) (by simp)
    | cons b r =>
    obtain ⟨k, hk, hs1, hrk⟩ := advance_one fits hrj
    simp only [List.head?_cons]
    by_cases hb : b = 0x5C#u8
    swap
    · refine lone' _ ⟨.UnexpectedEndOfHexEscape, k, false⟩ ?_ fun _ _ _ h => ?_
      · split
        · exact absurd rfl hb
        · simp [hk, stopped]
      · exact absurd (by simp at h; exact h.1) hb
    subst hb
    simp only [oct, hk, bind_ok, hrk]
    cases r with
    | nil => exact lone' _ ⟨.EofWhileParsingString, k, false⟩ (by simp [stopped]) (by simp)
    | cons b r =>
    obtain ⟨l, hl, hs2, hrl⟩ := advance 2#usize (t := [0x5C#u8, b]) fits hrj rfl (by simp)
    simp only [List.head?_cons]
    by_cases hb : b = 0x75#u8
    swap
    · refine lone' _ ⟨.UnexpectedEndOfHexEscape, l, false⟩ ?_ fun _ _ _ h => ?_
      · split
        · exact absurd rfl hb
        · simp [hl, stopped]
      · exact absurd (by simp at h; exact h.1) hb
    subst hb
    simp only [oct, hl, bind_ok]
    obtain ⟨res, hres2, hsound2, hcomplete2⟩ := hex_escape_spec fits (hs2.le (hs.le hi))
    cases res with
    | Err e =>
      simp only [hres2, bind_ok, branch_err, residual_err]
      refine lone' _ e rfl fun t r' n h ht _ _ _ => ?_
      simp only [List.cons.injEq, true_and] at h
      obtain ⟨_, h, _⟩ := hcomplete2 t r' n (by rw [hrl, h]) ht; simp at h
    | Ok w =>
      simp only [hres2, bind_ok, branch_ok]
      obtain ⟨t, r', hr', ht⟩ := hsound2 w rfl
      obtain ⟨z, hz, hs3, _⟩ := advance 6#usize (t := 0x5C#u8 :: 0x75#u8 :: t) (r := r') fits
        (by rw [hrj]; rw [hrl] at hr'; rw [hr']; rfl) (by simp [hex4_length ht]) (by simp)
      have f3 : (56320#u32 ≤ w) ↔ 0xDC00 ≤ w.val := Iff.rfl
      have f4 : (w ≤ 57343#u32) ↔ w.val ≤ 0xDFFF := Iff.rfl
      simp only [f3, f4]
      by_cases hw : 0xDC00 ≤ w.val ∧ w.val ≤ 0xDFFF
      · simp only [hw, and_self, ite_true]
        obtain ⟨res, hres, p, hp, rfl⟩ : ∃ res, (do
            let i4 ← v - 55296#u32
            let i5 ← i4 * 1024#u32
            let i6 ← w - 56320#u32
            let i7 ← i5 + i6
            let point ← i7 + 65536#u32
            let i8 ← j + 6#usize
            ok (core.result.Result.Ok (E := Refusal) (point, i8))) = ok res ∧ ∃ p : Std.U32,
              p.val = 0x10000 + (v.val - 0xD800) * 0x400 + (w.val - 0xDC00) ∧
              res = .Ok (p, z) := by
          simp only [hz, bind_ok]
          apply ok_of_spec
          step*
        refine ⟨_, hres, fun v' j' h => ?_, fun _ _ _ _ _ => ⟨p, z, rfl⟩⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, hs.trans hs3, hp ▸ .pair hg ht h1 h2 hw.1 hw.2⟩
      · refine lone' _ ⟨.LoneLeadingSurrogateInHexEscape, z, false⟩ ?_ fun t' r'' n h ht' _ h3 h4 => ?_
        · by_cases h3 : 0xDC00 ≤ w.val
          · have : ¬ w.val ≤ 0xDFFF := fun h => hw ⟨h3, h⟩
            simp [h3, this, hz, stopped]
          · simp [h3, hz, stopped]
        · simp only [List.cons.injEq, true_and] at h
          obtain ⟨_, rfl, _⟩ := hex4_unique (hr'.symm.trans (by rw [hrl, h])) ht ht'
          exact hw ⟨h3, h4⟩

theorem simple_not_u {b : Std.U8} {c} (h : simpleEscape b = some c) : b ≠ 0x75#u8 := by
  rintro rfl
  exact absurd (h.symm.trans (show simpleEscape 0x75#u8 = none by decide)) (by simp)

/-- A text that starts with an escape starts with one escape only, which stands for one character. -/
theorem decodes_unique {t t' r r' : Text} {c c'} (h : t ++ r = t' ++ r') (ht : Decodes t c)
    (ht' : Decodes t' c') : t = t' ∧ c = c' := by
  have cons : ∀ {t c}, Decodes t c → (∃ b, t = [b] ∧ simpleEscape b = some c) ∨
      ∃ u, t = 0x75#u8 :: u ∧ Unicode u c := by
    intro t c h
    cases h with
    | simple h => exact .inl ⟨_, rfl, h⟩
    | basic h hn => exact .inr ⟨_, rfl, .basic h hn⟩
    | pair h1 h2 h3 h4 h5 h6 => exact .inr ⟨_, rfl, .pair h1 h2 h3 h4 h5 h6⟩
  rcases cons ht with ⟨b, rfl, hb⟩ | ⟨u, rfl, hu⟩ <;>
    rcases cons ht' with ⟨b', rfl, hb'⟩ | ⟨u', rfl, hu'⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  · obtain ⟨rfl, _⟩ := h
    rw [hb] at hb'
    exact ⟨rfl, by simpa using hb'⟩
  · exact absurd h.1 (simple_not_u hb)
  · exact absurd h.1.symm (simple_not_u hb')
  · have h := h.2
    rcases unicode_cases hu with ⟨hx, hn⟩ | ⟨g, l, n, m, rfl, hg, hl, h1, h2, h3, h4, hc⟩ <;>
      rcases unicode_cases hu' with ⟨hx', hn'⟩ |
        ⟨g', l', n', m', rfl, hg', hl', h1', h2', h3', h4', hc'⟩
    · obtain ⟨rfl, rfl, _⟩ := hex4_unique h hx hx'; exact ⟨rfl, rfl⟩
    · obtain ⟨_, rfl, _⟩ := hex4_unique (h.trans (List.append_assoc ..)) hx hg'
      exact absurd ⟨h1', by omega⟩ hn
    · obtain ⟨_, rfl, _⟩ := hex4_unique (((List.append_assoc ..).symm).trans h) hg hx'
      exact absurd ⟨h1, by omega⟩ hn'
    · rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, rfl, h⟩ := hex4_unique h hg hg'
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl, _⟩ := hex4_unique h hl hl'
      exact ⟨rfl, hc.trans hc'.symm⟩

theorem escape_answers {src i} (fits : Fits src) : Answers (escape src i) src i Decodes := by
  cases h : rest src i with
  | nil =>
    refine .refused (e := ⟨.EofWhileParsingString, i, false⟩) ?_ fun t r c ht hp => ?_
    · unfold escape; rw [get_eq, h]; simp [stopped]
    · cases hp <;> simp [h] at ht
  | cons b r =>
    obtain ⟨j, hj, hs, hr⟩ := advance_one fits h
    have hi := hs.le (lt_of_rest h).le
    by_cases hu : b = 0x75#u8
    · subst hu
      obtain ⟨res, hres, hsound, hcomplete⟩ := unicode_escape_answers (i := j) fits hi
      refine ⟨res, ?_, fun v k hk => ?_, fun t r' c ht hp => ?_⟩
      · unfold escape; rw [get_eq, h]; simp [oct, hj, hres]
      · obtain ⟨t, ht, hp⟩ := hsound v k hk
        exact ⟨_, hs.trans ht, hp⟩
      · rw [h] at ht
        cases hp with
        | simple hb =>
          simp only [List.cons_append, List.cons.injEq] at ht
          exact absurd ht.1.symm (simple_not_u hb)
        | basic h1 h2 =>
          simp only [List.cons_append, List.cons.injEq, true_and] at ht
          exact hcomplete _ r' _ (by rw [hr, ht]) (.basic h1 h2)
        | pair h1 h2 h3 h4 h5 h6 =>
          simp only [List.cons_append, List.cons.injEq, true_and] at ht
          exact hcomplete _ r' _ (by rw [hr, ht, List.append_assoc]) (.pair h1 h2 h3 h4 h5 h6)
    · cases hb : simpleEscape b with
      | some c =>
        have key : ∃ v, escape src i = ok (.Ok (v, j)) ∧ v.val = c := by
          unfold escape
          rw [get_eq, h]
          simp only [List.head?_cons, bind_ok, lift]
          split
          case h_9 => exact absurd rfl hu
          case h_10 =>
            rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
            unfold simpleEscape at hb
            exfalso
            repeat' split at hb
            · rename_i h
              rcases h with h | h | h
              · exact h1 (UScalar.eq_of_val_eq h)
              · exact h2 (UScalar.eq_of_val_eq h)
              · exact h3 (UScalar.eq_of_val_eq h)
            · exact h4 (UScalar.eq_of_val_eq ‹_›)
            · exact h5 (UScalar.eq_of_val_eq ‹_›)
            · exact h6 (UScalar.eq_of_val_eq ‹_›)
            · exact h7 (UScalar.eq_of_val_eq ‹_›)
            · exact h8 (UScalar.eq_of_val_eq ‹_›)
            · simp at hb
          all_goals
            rw [hj, bind_ok]
            exact ⟨_, rfl, Option.some.inj hb⟩
        obtain ⟨v, hv, rfl⟩ := key
        refine ⟨_, hv, fun v' k hk => ?_, fun _ _ _ _ _ => ⟨v, j, rfl⟩⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨[b], hs, .simple hb⟩
      | none =>
        refine .refused (e := ⟨.InvalidEscape, j, false⟩) ?_ fun t r' c ht hp => ?_
        · unfold escape; rw [get_eq, h]
          simp only [List.head?_cons, bind_ok]
          split <;> first
            | exact absurd hb (Option.some_ne_none _)
            | (exact absurd rfl hu)
            | simp [hj, stopped]
        · rw [h] at ht
          cases hp with
          | simple hb' =>
            simp only [List.cons_append, List.cons.injEq] at ht
            rw [ht.1, hb'] at hb; simp at hb
          | basic =>
            simp only [List.cons_append, List.cons.injEq] at ht
            exact hu ht.1
          | pair =>
            simp only [List.cons_append, List.cons.injEq] at ht
            exact hu ht.1

/-- Every escape the grammar allows is read as the character it stands for. -/
theorem escape_complete {src i t r c} (fits : Fits src) (h : rest src i = t ++ r)
    (ht : Decodes t c) : ∃ v j, escape src i = ok (.Ok (v, j)) ∧ v.val = c ∧ Span src i t j := by
  obtain ⟨res, hres, hsound, hcomplete⟩ := escape_answers (i := i) fits
  obtain ⟨v, j, rfl⟩ := hcomplete t r c h ht
  obtain ⟨t', hs, ht'⟩ := hsound v j rfl
  obtain ⟨rfl, rfl⟩ := decodes_unique (h.symm.trans hs.1) ht ht'
  exact ⟨v, j, hres, rfl, hs⟩

/-- Whatever the scan answers is the character of the escape it read, and the scan never fails. -/
theorem escape_sound {src i} (fits : Fits src) : ∃ res, escape src i = ok res ∧
    ∀ v j, res = .Ok (v, j) → ∃ t, Span src i t j ∧ Decodes t v.val := by
  obtain ⟨res, hres, hsound, _⟩ := escape_answers (i := i) fits
  exact ⟨res, hres, hsound⟩

/-- An escape stands for a Unicode scalar value, so the parser's `char::from_u32` finds one. -/
theorem decodes_valid {t c} (h : Decodes t c) : c.isValidChar := by
  have four : ∀ {g n}, Hex4 g n → n < 0x10000 := by
    rintro g n ⟨a, b, c, d, x, y, z, w, rfl, h1, h2, h3, h4, rfl⟩
    have := hexValue_lt h1; have := hexValue_lt h2
    have := hexValue_lt h3; have := hexValue_lt h4
    omega
  unfold Nat.isValidChar
  cases h with
  | simple h =>
    unfold simpleEscape at h
    repeat' split at h
    all_goals simp at h
    all_goals omega
  | basic h hn => have := four h; omega
  | pair h1 h2 h3 h4 h5 h6 => omega

end json.scan
