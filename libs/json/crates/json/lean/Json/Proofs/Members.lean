/-
The shared members cursor (`decode_members`), which every derived struct reads its object with,
proved on the extracted code against the struct's `StructTable` and `FieldSlots`: a read that
answers `Ok` read an object of the grammar, each member once at most for a known key, read by the
field its decoded name selects, and passed over for an unknown key unless the struct denies those,
the same fold `struct_sound` gives the closure decoders. A predicted key, compared as words or as
the table's text, is taken only where its octets are the field's name and its closing quote.
-/
module
public import Json.Proofs.Slots
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## A predicted key's octets -/

/-- The words a predicted key is compared with spell `w`, its name and closing quote: up to 8
octets in the first word, zero after them; past 8, the first 8 in the first word and the last 8 in
the second. -/
def Spelled (w : Text) (first last : List Std.U8) : Prop :=
  if w.length ≤ 8 then ∀ i < 8, first.getD i 0#u8 = w.getD i 0#u8
  else ∀ i < 8, first.getD i 0#u8 = w.getD i 0#u8 ∧ last.getD i 0#u8 = w.getD (w.length - 8 + i) 0#u8

instance (w : Text) (first last : List Std.U8) : Decidable (Spelled w first last) := by
  unfold Spelled; infer_instance

theorem getD_eq_getElem {l : Text} {i : Nat} (h : i < l.length) : l.getD i 0#u8 = l[i] := by
  simp [List.getD, h]

theorem getD_ne_zero {l : Text} {i : Nat} (h : l.getD i 0#u8 ≠ 0#u8) : i < l.length := by
  by_contra hn
  exact h (by simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)])

/-- Where the octets at `start` match words that spell `w`, none of whose octets is zero, the text
at `start` is `w`. -/
theorem word_spells {src w : Text} {start : Nat} {first last : List Std.U8}
    (hz : ∀ b ∈ w, b ≠ 0#u8) (hs : Spelled w first last)
    (h : wordHit src start w.length first last) : ∃ r, src.drop start = w ++ r := by
  obtain ⟨h1, h16, -, h⟩ := h
  have hw : ∀ i (hi : i < w.length), w.getD i 0#u8 = w[i] := fun i hi => getD_eq_getElem hi
  -- Each octet of `w` is the text's, at its place past `start`.
  have each : ∀ i (hi : i < w.length), src.getD (start + i) 0#u8 = w[i] := by
    intro i hi
    unfold Spelled at hs
    split at hs
    · rename_i hq
      simp only [hq, ite_true] at h
      have := h i (by omega)
      simp only [hi, ite_true] at this
      rw [this, hs i (by omega), hw i hi]
    · rename_i hq
      simp only [hq, ite_false] at h
      obtain ⟨-, h⟩ := h
      by_cases hi8 : i < 8
      · rw [(h i hi8).1, (hs i hi8).1, hw i hi]
      · have hk : i - (w.length - 8) < 8 := by omega
        have e1 := (h _ hk).2
        have e2 := (hs _ hk).2
        rw [show start + w.length - 8 + (i - (w.length - 8)) = start + i by omega] at e1
        rw [show w.length - 8 + (i - (w.length - 8)) = i by omega] at e2
        rw [e1, e2, hw i hi]
  have hlen : start + w.length ≤ src.length := by
    have hl := each (w.length - 1) (by omega)
    have hne : src.getD (start + (w.length - 1)) 0#u8 ≠ 0#u8 := by
      rw [hl]; exact hz _ (List.getElem_mem _)
    have := getD_ne_zero hne
    omega
  refine ⟨src.drop (start + w.length), ?_⟩
  have htake : (src.drop start).take w.length = w := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_drop]
      have := each i hi2
      rw [getD_eq_getElem (by omega)] at this
      exact this
  conv_lhs => rw [← List.take_append_drop w.length (src.drop start)]
  rw [htake, List.drop_drop]

theorem opt_eq (o o' : Option Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 o o' =
      ok (decide (o = o')) := by
  cases o <;> cases o' <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqU8.eq]

theorem opt_ne (o o' : Option Std.U8) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8) o o' =
      ok (decide (o ≠ o')) := by
  have he : (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8).eq o o'
      ⦃ b => b ↔ o = o' ⦄ := by
    show core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 o o' ⦃ b => b ↔ o = o' ⦄
    rw [opt_eq]; simp
  obtain ⟨b, hb, hv⟩ := ok_of_spec (core.cmp.PartialEq.ne.trait_default.spec _ o o' he)
  rw [hb]; congr 1; cases b <;> simp_all

theorem copied_eq (o : Option Std.U8) :
    core.option.OptionShared0T.copied core.marker.CopyU8 o = ok o := by
  cases o <;> simp [core.option.OptionShared0T.copied]

theorem rest_getD {src : Slice Std.U8} {i : Std.Usize} {k : Nat} :
    (rest src i).getD k 0#u8 = src.val.getD (i.val + k) 0#u8 := by
  simp [rest, List.getD]

theorem rest_drop {src : Slice Std.U8} {i j : Std.Usize} (h : j.val = i.val + k) :
    (rest src i).drop k = rest src j := by
  simp [rest, List.drop_drop, h]

/-- `spells` answers `true` only where the text at `start` is `nm` and a closing quote. -/
theorem spells_ok {src nm : Slice Std.U8} {start : Std.Usize} :
    ∀ (n : Nat) (a : Std.Usize), nm.val.length - a.val = n → a.val ≤ nm.val.length →
      (rest src start).take a.val = nm.val.take a.val →
      read.spells_loop a src start nm = ok true →
      ∃ r, rest src start = nm.val ++ 0x22#u8 :: r := by
  intro n
  induction n with
  | zero =>
    intro a hn ha hpre h
    have ha' : a.val = nm.val.length := by omega
    unfold read.spells_loop at h
    rw [loop_unfold] at h
    obtain ⟨c, hb, h⟩ := bind_eq_ok h
    unfold read.spells_loop.body at hb
    rw [get_eq] at hb
    have hnone : (rest nm a).head? = none := by simp [rest, ha']
    rw [hnone, bind_ok] at hb
    obtain ⟨i, hi, hb⟩ := bind_eq_ok hb
    rw [get_eq, bind_ok, copied_eq, bind_ok, opt_eq, bind_ok, Result.ok.injEq] at hb
    subst hb
    simp only [Result.ok.injEq, decide_eq_true_eq] at h
    have hiv := add_ok_val hi
    obtain ⟨r, hr⟩ : ∃ r, rest src i = 0x22#u8 :: r := by
      cases e : rest src i with
      | nil => rw [e] at h; cases h
      | cons b r => rw [e] at h; cases h; exact ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [← List.take_append_drop a.val (rest src start), hpre, rest_drop hiv, hr, ha',
      List.take_length]
  | succ n ih =>
    intro a hn ha hpre h
    have ha' : a.val < nm.val.length := by omega
    unfold read.spells_loop at h
    rw [loop_unfold] at h
    obtain ⟨c, hb, h⟩ := bind_eq_ok h
    unfold read.spells_loop.body at hb
    rw [get_eq] at hb
    have hsome : (rest nm a).head? = some nm.val[a.val] := by
      simp [rest, List.head?_drop, List.getElem?_eq_getElem ha']
    rw [hsome, bind_ok] at hb
    obtain ⟨i, hi, hb⟩ := bind_eq_ok hb
    rw [get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at hb
    have hiv := add_ok_val hi
    by_cases hc : (rest src i).head? = some nm.val[a.val]
    · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at hb
      obtain ⟨a1, ha1, hb⟩ := bind_eq_ok hb
      rw [Result.ok.injEq] at hb
      subst hb
      have ha1v := add_ok_val ha1
      refine ih a1 (by simp at ha1v; omega) (by simp at ha1v; omega) ?_ (by
        unfold read.spells_loop; exact h)
      simp only [show (1#usize : Std.Usize).val = 1 from rfl] at ha1v
      rw [ha1v, List.take_add_one, List.take_add_one, hpre]
      congr 1
      have : (rest src start)[a.val]? = (rest src i).head? := by
        rw [← rest_drop hiv]; simp
      rw [this, hc, List.getElem?_eq_getElem ha']
    · simp only [ne_eq, hc, not_false_eq_true, decide_true, ite_true, Result.ok.injEq] at hb
      subst hb
      simp at h

/-- A key field's first and second words. -/
abbrev word0 (fld : de.KeyField) : List Std.U8 := (fld.words.val.getD 0 (Array.repeat 8#usize 0#u8)).val
abbrev word1 (fld : de.KeyField) : List Std.U8 := (fld.words.val.getD 1 (Array.repeat 8#usize 0#u8)).val

/-- What a table says of the field `n` it predicts with `fld`: its key `nm` is plain, with no octet
a string escapes, and `idx` maps it to `n`; `fld`'s length counts the key and its closing quote,
and its words spell them, or, past 16 octets, the table's text holds the key for a table of plain
names. The derive emits tables of which this holds by `decide`. -/
structure Predicts (t : de.StructTable) (idx : Text → Option Std.Usize) (n : Std.Usize)
    (fld : de.KeyField) (nm : Text) : Prop where
  clean : Clean nm
  index : idx nm = some n
  len : fld.len.val = nm.length + 1
  words : fld.len.val ≤ 16 → Spelled (nm ++ [0x22#u8]) (word0 fld) (word1 fld)
  key : 16 < fld.len.val → t.names_only = true →
    ∃ s : Str, de.StructTable.key t n = ok (some s) ∧ s.val = nm

theorem clean_ne_zero {nm : Text} (h : Clean nm) : ∀ b ∈ nm ++ [0x22#u8], b ≠ 0#u8 := by
  intro b hb h0
  subst h0
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with hb | hb
  · exact h _ hb (by rw [stops_iff]; left; decide)
  · cases hb

/-- A predicted key compares equal only to its name and closing quote. -/
theorem quoted_is_ok {src : Slice Std.U8} {start n : Std.Usize} {t : de.StructTable} {idx}
    {fld : de.KeyField} {nm : Text} (hp : Predicts t idx n fld nm)
    (h : read.quoted_is src start t n fld = ok true) : ∃ r, rest src start = nm ++ 0x22#u8 :: r := by
  unfold read.quoted_is at h
  simp only [lift, bind_ok] at h
  have hl : (core.convert.num.FromUsizeU8.from fld.len).val = fld.len.val :=
    core.convert.num.FromUsizeU8.from_val_eq _
  split at h
  · rename_i h16
    have h16 : fld.len.val ≤ 16 := by
      have := h16; rw [UScalar.le_equiv] at this; rw [← hl]; simpa using this
    have h := of_decide_eq_true (read.word_hit_sound h).symm
    rw [hp.len, show nm.length + 1 = (nm ++ [0x22#u8]).length by simp] at h
    obtain ⟨r, hr⟩ := word_spells (clean_ne_zero hp.clean) (hp.words h16) h
    exact ⟨r, by simpa [rest] using hr⟩
  · rename_i h16
    have h16 : 16 < fld.len.val := by
      have := h16; rw [UScalar.le_equiv] at this; rw [← hl]; simp at this; omega
    split at h
    · rename_i hno
      obtain ⟨s, hk, hs⟩ := hp.key h16 hno
      rw [hk, bind_ok] at h
      simp only [as_bytes_bind] at h
      rw [← hs]
      exact spells_ok _ 0#usize rfl (by simp) (by simp) h
    · simp at h

theorem head_some {l : Text} {b : Std.U8} (h : l.head? = some b) : ∃ r, l = b :: r := by
  cases l with
  | nil => cases h
  | cons c r => cases h; exact ⟨r, rfl⟩

theorem order_get (t : de.StructTable) (n : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice de.KeyField) t.order n =
      ok t.order.val[n.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get]

/-- The predicted key's read in a struct's loop: it moves the parser only past the separator, the
predicted field's name in quotes, space and the colon. -/
theorem text_predicted_ok {p q : Parser} {first b : Bool} {t : de.StructTable} {next : Std.Usize}
    {idx} (fits : Fits p.src)
    (hpred : ∀ fld, t.order.val[next.val]? = some fld → ∃ nm, Predicts t idx next fld nm)
    (h : Parser.text_predicted p first t next = ok (b, q)) :
    (b = false ∧ q = p) ∨
    (b = true ∧ q = { p with pos := q.pos } ∧ ∃ nm sep u,
      (∃ fld, t.order.val[next.val]? = some fld ∧ Predicts t idx next fld nm) ∧ KeySep first sep ∧
      Ws u ∧ Span p.src p.pos ((sep ++ quoted nm) ++ (u ++ [0x3A#u8])) q.pos) := by
  unfold Parser.text_predicted at h
  rw [as_bytes_bind, order_get, bind_ok] at h
  cases ho : t.order.val[next.val]? with
  | none =>
    rw [ho] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact .inl ⟨h.1.symm, h.2.symm⟩
  | some fld =>
    rw [ho] at h
    simp only at h
    obtain ⟨nm, hp⟩ := hpred fld ho
    obtain ⟨w, at0, hb0, hs0, hw0, -⟩ := blank_total fits p.pos
    rw [hb0, bind_ok] at h
    cases first with
    | true =>
      simp only [ite_true] at h
      have hsep : KeySep true w := .inl ⟨rfl, hw0⟩
      have hsepA := hs0
      rw [get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
      by_cases hq : (rest p.src at0).head? = some 34#u8
      · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
        obtain ⟨r1, hr1⟩ := head_some hq
        obtain ⟨st, hst, hs1, -⟩ := advance_one fits hr1
        rw [hst, bind_ok] at h
        obtain ⟨hb, hwb, h⟩ := bind_eq_ok h
        rw [read.word_hit_sound hwb] at h
        split at h
        · rename_i hwh
          simp only [decide_eq_true_eq] at hwh
          have h16 : fld.len.val ≤ 16 := hwh.2.1
          rw [hp.len, show nm.length + 1 = (nm ++ [0x22#u8]).length by simp] at hwh
          obtain ⟨r2, hr2⟩ := word_spells (clean_ne_zero hp.clean) (hp.words h16) hwh
          have hr2' : rest p.src st = (nm ++ [0x22#u8]) ++ r2 := by simpa [rest] using hr2
          simp only [lift, bind_ok] at h
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          obtain ⟨j, hj, hs2, -⟩ := advance (core.convert.num.FromUsizeU8.from fld.len) fits hr2'
            (by rw [core.convert.num.FromUsizeU8.from_val_eq, hp.len]; simp) (by simp)
          rw [hi1, Result.ok.injEq] at hj
          subst hj
          obtain ⟨u, a2, hb2, hs3, hu, -⟩ := blank_total fits i1
          rw [hb2, bind_ok, get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
          by_cases hc : (rest p.src a2).head? = some 58#u8
          · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
            obtain ⟨r3, hr3⟩ := head_some hc
            obtain ⟨i2, hi2, hs4, -⟩ := advance_one fits hr3
            rw [hi2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine .inr ⟨rfl, rfl, nm, _, u, ⟨fld, rfl, hp⟩, hsep, hu, ?_⟩
            have := hsepA.trans (hs1.trans (hs2.trans (hs3.trans hs4)))
            simpa using this
          · simp only [ne_eq, hc, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
              Prod.mk.injEq] at h
            exact .inl ⟨h.1.symm, h.2.symm⟩
        · simp only [Result.ok.injEq, Prod.mk.injEq] at h
          exact .inl ⟨h.1.symm, h.2.symm⟩
      · simp only [ne_eq, hq, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
          Prod.mk.injEq] at h
        exact .inl ⟨h.1.symm, h.2.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      rw [get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
      by_cases hcm : (rest p.src at0).head? = some 44#u8
      · simp only [hcm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
        obtain ⟨r0, hr0⟩ := head_some hcm
        obtain ⟨i0, hi0, hsc, -⟩ := advance_one fits hr0
        rw [hi0, bind_ok] at h
        obtain ⟨u0, at1, hb1, hs01, hu0, -⟩ := blank_total fits i0
        rw [hb1, bind_ok] at h
        have hsep : KeySep false (w ++ 0x2C#u8 :: u0) := .inr ⟨rfl, w, u0, rfl, hw0, hu0⟩
        have hsepA : Span p.src p.pos (w ++ 0x2C#u8 :: u0) at1 := by
          have := hs0.trans (hsc.trans hs01); simpa using this
        rw [get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
        by_cases hq : (rest p.src at1).head? = some 34#u8
        · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
          obtain ⟨r1, hr1⟩ := head_some hq
          obtain ⟨st, hst, hs1, -⟩ := advance_one fits hr1
          rw [hst, bind_ok] at h
          obtain ⟨hb, hwb, h⟩ := bind_eq_ok h
          rw [read.word_hit_sound hwb] at h
          split at h
          · rename_i hwh
            simp only [decide_eq_true_eq] at hwh
            have h16 : fld.len.val ≤ 16 := hwh.2.1
            rw [hp.len, show nm.length + 1 = (nm ++ [0x22#u8]).length by simp] at hwh
            obtain ⟨r2, hr2⟩ := word_spells (clean_ne_zero hp.clean) (hp.words h16) hwh
            have hr2' : rest p.src st = (nm ++ [0x22#u8]) ++ r2 := by simpa [rest] using hr2
            simp only [lift, bind_ok] at h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            obtain ⟨j, hj, hs2, -⟩ := advance (core.convert.num.FromUsizeU8.from fld.len) fits hr2'
              (by rw [core.convert.num.FromUsizeU8.from_val_eq, hp.len]; simp) (by simp)
            rw [hi1, Result.ok.injEq] at hj
            subst hj
            obtain ⟨u, a2, hb2, hs3, hu, -⟩ := blank_total fits i1
            rw [hb2, bind_ok, get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
            by_cases hc : (rest p.src a2).head? = some 58#u8
            · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
              obtain ⟨r3, hr3⟩ := head_some hc
              obtain ⟨i2, hi2, hs4, -⟩ := advance_one fits hr3
              rw [hi2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine .inr ⟨rfl, rfl, nm, _, u, ⟨fld, rfl, hp⟩, hsep, hu, ?_⟩
              have := hsepA.trans (hs1.trans (hs2.trans (hs3.trans hs4)))
              simpa using this
            · simp only [ne_eq, hc, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
                Prod.mk.injEq] at h
              exact .inl ⟨h.1.symm, h.2.symm⟩
          · simp only [Result.ok.injEq, Prod.mk.injEq] at h
            exact .inl ⟨h.1.symm, h.2.symm⟩
        · simp only [ne_eq, hq, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
            Prod.mk.injEq] at h
          exact .inl ⟨h.1.symm, h.2.symm⟩
      · simp only [ne_eq, hcm, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
          Prod.mk.injEq] at h
        exact .inl ⟨h.1.symm, h.2.symm⟩

/-- The ordered read's look at the next key: the object's end, a key it leaves unread, the start of
a key other than the predicted one, or the predicted key read through its closing quote. -/
theorem text_key_is_ok {p q : Parser} {first : Bool} {k : read.KeyIs} {t : de.StructTable}
    {next : Std.Usize} {idx} (fits : Fits p.src)
    (hpred : ∀ fld, t.order.val[next.val]? = some fld → ∃ nm, Predicts t idx next fld nm)
    (h : Parser.text_key_is p first t next = ok (k, q)) :
    (k = .End ∧ q = { p with pos := q.pos } ∧ ∃ w, Ws w ∧ Span p.src p.pos w q.pos) ∨
    (k = .Unread ∧ q = p) ∨
    (k = .Other ∧ q = { p with pos := q.pos } ∧ ∃ sep r, KeySep first sep ∧
      Span p.src p.pos sep q.pos ∧ rest p.src q.pos = 0x22#u8 :: r) ∨
    (k = .Hit ∧ q = { p with pos := q.pos } ∧ ∃ nm sep,
      (∃ fld, t.order.val[next.val]? = some fld ∧ Predicts t idx next fld nm) ∧ KeySep first sep ∧
      Span p.src p.pos (sep ++ quoted nm) q.pos) := by
  unfold Parser.text_key_is at h
  rw [as_bytes_bind] at h
  obtain ⟨w, at0, hb0, hs0, hw0, -⟩ := blank_total fits p.pos
  rw [hb0, bind_ok, get_eq, bind_ok, copied_eq, bind_ok, opt_eq, bind_ok] at h
  by_cases hend : (rest p.src at0).head? = some 125#u8
  · simp only [hend, decide_true, ite_true, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl, w, hw0, hs0⟩
  · simp only [hend, decide_false, Bool.false_eq_true, ite_false] at h
    cases first with
    | true =>
      simp only [ite_true] at h
      rw [bind_ok, opt_ne, bind_ok] at h
      have hsep : KeySep true w := .inl ⟨rfl, hw0⟩
      have hsepA := hs0
      by_cases hq : (rest p.src at0).head? = some 34#u8
      · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
        obtain ⟨r1, hr1⟩ := head_some hq
        obtain ⟨st, hst, hs1, -⟩ := advance_one fits hr1
        rw [hst, bind_ok, order_get, bind_ok] at h
        cases ho : t.order.val[next.val]? with
        | none =>
          rw [ho] at h
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr (.inr (.inl ⟨rfl, rfl, _, r1, hsep, hsepA, hr1⟩))
        | some fld =>
          rw [ho] at h
          simp only at h
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          cases b2 with
          | true =>
            obtain ⟨nm, hp⟩ := hpred fld ho
            obtain ⟨r2, hr2⟩ := quoted_is_ok hp hb2
            have hr2' : rest p.src st = (nm ++ [0x22#u8]) ++ r2 := by simp [hr2]
            simp only [ite_true, lift, bind_ok] at h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            obtain ⟨j, hj, hs2, -⟩ := advance (core.convert.num.FromUsizeU8.from fld.len) fits hr2'
              (by rw [core.convert.num.FromUsizeU8.from_val_eq, hp.len]; simp) (by simp)
            rw [hi1, Result.ok.injEq] at hj
            subst hj
            rw [Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine .inr (.inr (.inr ⟨rfl, rfl, nm, _, ⟨fld, rfl, hp⟩, hsep, ?_⟩))
            have := hsepA.trans (hs1.trans hs2)
            simpa using this
          | false =>
            simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .inr (.inr (.inl ⟨rfl, rfl, _, r1, hsep, hsepA, hr1⟩))
      · simp only [ne_eq, hq, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr (.inl ⟨rfl, rfl⟩)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      rw [bind_ok, opt_ne, bind_ok] at h
      by_cases hcm : (rest p.src at0).head? = some 44#u8
      · simp only [hcm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
        obtain ⟨r0, hr0⟩ := head_some hcm
        obtain ⟨i0, hi0, hsc, -⟩ := advance_one fits hr0
        rw [hi0, bind_ok] at h
        obtain ⟨u0, at1, hb1, hs01, hu0, -⟩ := blank_total fits i0
        rw [hb1, bind_ok, get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
        have hsep : KeySep false (w ++ 0x2C#u8 :: u0) := .inr ⟨rfl, w, u0, rfl, hw0, hu0⟩
        have hsepA : Span p.src p.pos (w ++ 0x2C#u8 :: u0) at1 := by
          have := hs0.trans (hsc.trans hs01); simpa using this
        by_cases hq : (rest p.src at1).head? = some 34#u8
        · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false] at h
          obtain ⟨r1, hr1⟩ := head_some hq
          obtain ⟨st, hst, hs1, -⟩ := advance_one fits hr1
          rw [hst, bind_ok, order_get, bind_ok] at h
          cases ho : t.order.val[next.val]? with
          | none =>
            rw [ho] at h
            simp only [Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .inr (.inr (.inl ⟨rfl, rfl, _, r1, hsep, hsepA, hr1⟩))
          | some fld =>
            rw [ho] at h
            simp only at h
            obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
            cases b2 with
            | true =>
              obtain ⟨nm, hp⟩ := hpred fld ho
              obtain ⟨r2, hr2⟩ := quoted_is_ok hp hb2
              have hr2' : rest p.src st = (nm ++ [0x22#u8]) ++ r2 := by simp [hr2]
              simp only [ite_true, lift, bind_ok] at h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              obtain ⟨j, hj, hs2, -⟩ := advance (core.convert.num.FromUsizeU8.from fld.len) fits hr2'
                (by rw [core.convert.num.FromUsizeU8.from_val_eq, hp.len]; simp) (by simp)
              rw [hi1, Result.ok.injEq] at hj
              subst hj
              rw [Result.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine .inr (.inr (.inr ⟨rfl, rfl, nm, _, ⟨fld, rfl, hp⟩, hsep, ?_⟩))
              have := hsepA.trans (hs1.trans hs2)
              simpa using this
            | false =>
              simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr (.inr (.inl ⟨rfl, rfl, _, r1, hsep, hsepA, hr1⟩))
        · simp only [ne_eq, hq, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr (.inl ⟨rfl, rfl⟩)
      · simp only [ne_eq, hcm, not_false_eq_true, decide_true, ite_true, Result.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr (.inl ⟨rfl, rfl⟩)

/-! ## A table's index -/

/-- The field a table's index gives `key`: at the first `a` whose key, the text of `keys` from the
end before to `ends[a]`, is `key`, the field `fields[a]`. -/
def scanKeys (keys key : Text) (ends : List Std.U16) (fields : List Std.U8) (a start : Nat) :
    Option Std.Usize :=
  if h : a < ends.length then
    if ends[a].val - start = key.length ∧ (keys.drop start).take key.length = key then
      fields[a]?.map core.convert.num.FromUsizeU8.from
    else scanKeys keys key ends fields (a + 1) ends[a].val
  else none
termination_by ends.length - a

theorem same_bytes_ok {keys key : Slice Std.U8} {start : Std.Usize} :
    ∀ (n : Nat) (a : Std.Usize) (b : Bool), key.val.length - a.val = n → a.val ≤ key.val.length →
      (rest keys start).take a.val = key.val.take a.val →
      de.same_bytes_loop a keys start key = ok b →
      b = decide ((rest keys start).take key.val.length = key.val) := by
  intro n
  induction n with
  | zero =>
    intro a b hn ha hpre h
    have ha' : a.val = key.val.length := by omega
    unfold de.same_bytes_loop at h
    rw [loop_unfold] at h
    obtain ⟨c, hb, h⟩ := bind_eq_ok h
    unfold de.same_bytes_loop.body at hb
    rw [get_eq] at hb
    have hnone : (rest key a).head? = none := by simp [rest, ha']
    rw [hnone, bind_ok, Result.ok.injEq] at hb
    subst hb
    simp only [Result.ok.injEq] at h
    subst h
    rw [ha'] at hpre
    simp [hpre]
  | succ n ih =>
    intro a b hn ha hpre h
    have ha' : a.val < key.val.length := by omega
    unfold de.same_bytes_loop at h
    rw [loop_unfold] at h
    obtain ⟨c, hb, h⟩ := bind_eq_ok h
    unfold de.same_bytes_loop.body at hb
    rw [get_eq] at hb
    have hsome : (rest key a).head? = some key.val[a.val] := by
      simp [rest, List.head?_drop, List.getElem?_eq_getElem ha']
    rw [hsome, bind_ok] at hb
    obtain ⟨i, hi, hb⟩ := bind_eq_ok hb
    rw [get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at hb
    have hiv := add_ok_val hi
    have hat : (rest keys start)[a.val]? = (rest keys i).head? := by
      rw [← rest_drop hiv]; simp
    by_cases hc : (rest keys i).head? = some key.val[a.val]
    · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at hb
      obtain ⟨a1, ha1, hb⟩ := bind_eq_ok hb
      rw [Result.ok.injEq] at hb
      subst hb
      have ha1v := add_ok_val ha1
      simp only [show (1#usize : Std.Usize).val = 1 from rfl] at ha1v
      refine ih a1 b (by omega) (by omega) ?_ (by unfold de.same_bytes_loop; exact h)
      rw [ha1v, List.take_add_one, List.take_add_one, hpre, hat, hc, List.getElem?_eq_getElem ha']
    · simp only [ne_eq, hc, not_false_eq_true, decide_true, ite_true, Result.ok.injEq] at hb
      subst hb
      simp only [Result.ok.injEq] at h
      subst h
      symm
      simp only [decide_eq_false_iff_not]
      intro heq
      apply hc
      rw [← hat]
      have : (rest keys start)[a.val]? = ((rest keys start).take key.val.length)[a.val]? := by
        rw [List.getElem?_take_of_lt ha']
      rw [this, heq, List.getElem?_eq_getElem ha']

theorem index_loop_ok {ends : Slice Std.U16} {fields keys key : Slice Std.U8} :
    ∀ (n : Nat) (a start : Std.Usize) (o : Option Std.Usize), ends.val.length - a.val = n →
      de.StructTable.index_bytes_loop a ends fields key keys start = ok o →
      o = scanKeys keys.val key.val ends.val fields.val a.val start.val := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a start o hn h
  unfold de.StructTable.index_bytes_loop at h
  rw [loop_unfold] at h
  obtain ⟨c, hb0, h⟩ := bind_eq_ok h
  unfold de.StructTable.index_bytes_loop.body at hb0
  simp only at hb0
  have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U16) ends a =
      ok ends.val[a.val]? := by simp [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [hg, bind_ok] at hb0
  rw [scanKeys]
  by_cases ha : a.val < ends.val.length
  · rw [List.getElem?_eq_getElem ha] at hb0
    simp only [ha, ↓reduceDIte]
    simp only [lift, bind_ok] at hb0
    obtain ⟨i, hi, hb⟩ := bind_eq_ok hb0
    clear hb0
    have hiv := sub_val hi
    rw [core.convert.num.FromUsizeU16.from_val_eq] at hiv
    -- Past this key, the loop goes on from its end.
    have next : (do let at1 ← a + 1#usize; ok (cont (at1, core.convert.num.FromUsizeU16.from ends.val[a.val]))) = ok c →
        o = scanKeys keys.val key.val ends.val fields.val (a.val + 1) ends.val[a.val].val := by
      intro hc
      obtain ⟨a1, ha1, hc⟩ := bind_eq_ok hc
      rw [Result.ok.injEq] at hc
      subst hc
      have ha1v := add_ok_val ha1
      simp only [show (1#usize : Std.Usize).val = 1 from rfl] at ha1v
      have := ih _ (by omega) a1 _ o rfl (by unfold de.StructTable.index_bytes_loop; exact h)
      rw [this, ha1v, core.convert.num.FromUsizeU16.from_val_eq]
    by_cases hlen : i = Slice.len key
    · simp only [hlen, ↓reduceIte] at hb
      have hlenv : i.val = key.val.length := by rw [hlen]; simp [Slice.len]
      obtain ⟨b, hbs, hb⟩ := bind_eq_ok hb
      have hbv := same_bytes_ok (keys := keys) (key := key) (start := start) _ 0#usize b rfl
        (by simp) (by simp) (by unfold de.same_bytes at hbs; exact hbs)
      cases b with
      | true =>
        simp only [ite_true] at hb
        have hcond : ends.val[a.val].val - start.val = key.val.length ∧
            (keys.val.drop start.val).take key.val.length = key.val := by
          refine ⟨by omega, ?_⟩
          have := hbv.symm
          simp only [decide_eq_true_eq] at this
          simpa [rest] using this
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [get_eq, bind_ok] at hb
        have hf : (rest fields a).head? = fields.val[a.val]? := by simp [rest]
        rw [hf] at hb
        cases hfa : fields.val[a.val]? with
        | none =>
          rw [hfa] at hb
          simp only [Result.ok.injEq] at hb
          subst hb
          simp only [Result.ok.injEq] at h
          rw [← h]; rfl
        | some f =>
          rw [hfa] at hb
          simp only [Result.ok.injEq] at hb
          subst hb
          simp only [Result.ok.injEq] at h
          rw [← h]; rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hb
        have hcond : ¬ (ends.val[a.val].val - start.val = key.val.length ∧
            (keys.val.drop start.val).take key.val.length = key.val) := by
          rintro ⟨-, h2⟩
          have := hbv.symm
          simp only [decide_eq_false_iff_not] at this
          exact this (by simpa [rest] using h2)
        simp only [hcond, ↓reduceIte]
        exact next hb
    · simp only [hlen, ↓reduceIte] at hb
      have hcond : ¬ (ends.val[a.val].val - start.val = key.val.length ∧
          (keys.val.drop start.val).take key.val.length = key.val) := by
        rintro ⟨h1, -⟩
        apply hlen
        apply UScalar.eq_of_val_eq
        have hl : (Slice.len key).val = key.val.length := by simp [Slice.len]
        rw [hl]
        omega
      simp only [hcond, ↓reduceIte]
      exact next hb
  · rw [List.getElem?_eq_none (by omega)] at hb0
    simp only [ha, ↓reduceDIte]
    simp only [Result.ok.injEq] at hb0
    subst hb0
    simp only [Result.ok.injEq] at h
    exact h.symm

/-- A table's index of a key's octets is `scanKeys` of its text, ends and fields. -/
theorem index_bytes_spec {t : de.StructTable} {k : Slice Std.U8} {o : Option Std.Usize}
    (h : de.StructTable.index_bytes t k = ok o) :
    o = scanKeys t.keys.val k.val t.key_ends.val t.key_fields.val 0 0 := by
  unfold de.StructTable.index_bytes at h
  simp only [as_bytes_bind] at h
  exact index_loop_ok _ 0#usize 0#usize o rfl h

/-- A table's index is `scanKeys` of its text, ends and fields. -/
theorem index_spec {t : de.StructTable} {k : Str} {o : Option Std.Usize}
    (h : de.StructTable.index t k = ok o) :
    o = scanKeys t.keys.val k.val t.key_ends.val t.key_fields.val 0 0 := by
  unfold de.StructTable.index at h
  simp only [as_bytes_bind] at h
  exact index_bytes_spec h

/-! ## A whole text's unit variant -/

/-- `unit_variant_text` names a variant only for a text that is one quoted name with whitespace
around it, the name holding no quote, backslash or control octet, and only the variant the
table's keys give that name. -/
theorem unit_variant_text_sound {src : Str} {t : de.StructTable} {i : Std.Usize} (fits : Fits src)
    (h : de.unit_variant_text src t = ok (some i)) :
    ∃ w nm w', src.val = w ++ 34#u8 :: (nm ++ 34#u8 :: w') ∧ Ws w ∧ Clean nm ∧ Ws w' ∧
      some i = scanKeys t.keys.val nm t.key_ends.val t.key_fields.val 0 0 := by
  unfold de.unit_variant_text at h
  simp only [as_bytes_bind] at h
  obtain ⟨w, j, hj, hspan, hw, -⟩ := blank_total fits 0#usize
  rw [hj, bind_ok, get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
  by_cases hq : (rest src j).head? = some 34#u8
  · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
    obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
    have hj1v := add_ok_val hj1
    simp only [show (1#usize : Std.Usize).val = 1 from rfl] at hj1v
    have hjlt : j.val < src.val.length := by
      by_contra hc
      simp [rest, List.drop_eq_nil_of_le (show src.val.length ≤ j.val by omega)] at hq
    obtain ⟨nm, e, he, hspan2, hclean, -⟩ := escape_at_total fits (i := j1) (by omega)
    rw [he, bind_ok, get_eq, bind_ok, copied_eq, bind_ok, opt_ne, bind_ok] at h
    by_cases hq2 : (rest src e).head? = some 34#u8
    · simp only [hq2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨e1, he1, h⟩ := bind_eq_ok h
      have he1v := add_ok_val he1
      simp only [show (1#usize : Std.Usize).val = 1 from rfl] at he1v
      have helt : e.val < src.val.length := by
        by_contra hc
        simp [rest, List.drop_eq_nil_of_le (show src.val.length ≤ e.val by omega)] at hq2
      obtain ⟨w', k, hk, hspan3, hw', -⟩ := blank_total fits e1
      rw [hk, bind_ok] at h
      by_cases hkl : k = Slice.len src
      · simp only [hkl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
        have hkv : k.val = src.val.length := by rw [hkl]; simp [Slice.len]
        have hle : j1.val ≤ e.val := by have := hspan2.2; omega
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at h
        have hc : j1 ≤ e ∧ e ≤ Slice.length src := ⟨hle, by simp only [Slice.length]; omega⟩
        simp only [hc.1, hc.2, and_self, ↓reduceIte] at h
        simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch] at h
        have hsc := index_bytes_spec h
        refine ⟨w, nm, w', ?_, hw, hclean, hw', ?_⟩
        · -- The text is its parts back to back.
          have r0 : rest src 0#usize = src.val := by simp [rest]
          have h1 := hspan.1
          rw [r0] at h1
          have hj' : rest src j = 34#u8 :: rest src j1 := by
            have : rest src j = src.val[j.val] :: rest src j1 := by
              simp only [rest, hj1v]
              exact List.drop_eq_getElem_cons hjlt
            rw [this]
            have hh := hq
            rw [this] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh
            rw [hh]
          have he' : rest src e = 34#u8 :: rest src e1 := by
            have : rest src e = src.val[e.val] :: rest src e1 := by
              simp only [rest, he1v]
              exact List.drop_eq_getElem_cons helt
            rw [this]
            have hh := hq2
            rw [this] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh
            rw [hh]
          have hk' : rest src k = [] := by simp [rest, hkv]
          have h3 := hspan3.1
          rw [hk', List.append_nil] at h3
          rw [h1, hj', hspan2.1, he', h3]
        · -- The key the table reads is the nm.
          have hname : (src.val.slice j1.val e.val) = nm := by
            have h2 := hspan2.1
            simp only [rest] at h2
            simp only [List.slice]
            rw [h2, List.take_append_of_le_length (by have := hspan2.2; omega)]
            rw [List.take_of_length_le (by have := hspan2.2; omega)]
          rw [hsc]
          congr 1
          rw [← hname]
          exact Slice.from_val _ _
      · simp [hkl] at h
    · simp [hq2] at h
  · simp [hq] at h

/-! ## The cursor's state -/

theorem field_bit_lt {index : Std.Usize} {bit : Std.U128} (h : de.field_bit index = ok bit) :
    index.val < 128 := by
  unfold de.field_bit at h
  by_cases hi : index < de.FIELDS_MAX
  · have : de.FIELDS_MAX.val = 128 := by unfold de.FIELDS_MAX; rfl
    have := hi; scalar_tac
  · simp [massert, hi] at h

theorem seen_again {seen bit : Std.U128} {l : List Nat} {i : Nat} (hs : SeenBits seen l)
    (hb : bit.val = 2 ^ i) (hi : i ∈ l) : SeenBits (seen ||| bit) l := by
  intro k
  rw [UScalar.val_or, hb, Nat.testBit_or, Nat.testBit_two_pow, ← hs k]
  by_cases hk : i = k
  · subst hk; simp [(hs i).mpr hi]
  · simp [hk]

/-- `found` marks the field seen and changes only the prediction besides. -/
theorem found_ok {m m' : de.Members} {t : de.StructTable} {i : Std.Usize}
    (h : de.Members.found m t i = ok m') :
    m'.first = m.first ∧ m'.skipped = m.skipped ∧ ∃ bit, de.field_bit i = ok bit ∧
      m'.seen = m.seen ||| bit := by
  unfold de.Members.found at h
  obtain ⟨bit, hbit, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  refine ?_
  split at h
  · rw [order_get, bind_ok] at h
    split at h
    · rw [Result.ok.injEq] at h; subst h; exact ⟨rfl, rfl, bit, hbit, rfl⟩
    · rw [Result.ok.injEq] at h; subst h; exact ⟨rfl, rfl, bit, hbit, rfl⟩
  · obtain ⟨i2, -, h⟩ := bind_eq_ok h
    split at h
    · rw [order_get, bind_ok] at h
      split at h
      · rw [Result.ok.injEq] at h; subst h; exact ⟨rfl, rfl, bit, hbit, rfl⟩
      · rw [Result.ok.injEq] at h; subst h; exact ⟨rfl, rfl, bit, hbit, rfl⟩
    · rw [Result.ok.injEq] at h; subst h; exact ⟨rfl, rfl, bit, hbit, rfl⟩

/-- `see` answers `Ok` for a field not yet read, and marks it. -/
theorem see_ok {m m' : de.Members} {k : Str} {i : Std.Usize} {l : List Nat}
    (hs : SeenBits m.seen l) (h : de.Members.see m k i = ok (.Ok (), m')) :
    i.val ∉ l ∧ i.val < 128 ∧ SeenBits m'.seen (i.val :: l) ∧ m' = { m with seen := m'.seen } := by
  unfold de.Members.see at h
  obtain ⟨bit, hbit, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    simp at h
  · rename_i hz
    rw [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hbv := field_bit_ok hbit
    exact ⟨seen_new hs hbv (ne_zero_false hz), field_bit_lt hbit, seen_add hs hbv, rfl⟩

/-- An unknown key, where the table allows those: its colon, then any value, passed over. -/
theorem pass_unknown_ok {p q : Parser} {t : de.StructTable} {k : Str} (hr : Ready p)
    (h : de.pass_unknown p t k = ok (.Ok (), q)) :
    t.deny_unknown_fields = false ∧ Ready q ∧ q.src = p.src ∧ ∃ u w v j, Ws u ∧ Ws w ∧ Den v j ∧
      Span p.src p.pos ((u ++ [0x3A#u8]) ++ (w ++ v)) q.pos := by
  unfold de.pass_unknown at h
  cases hd : t.deny_unknown_fields with
  | true =>
    simp only [hd, ite_true] at h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    simp only [hd, Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨r1, p2⟩, h2, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r1 with
    | Err er =>
      rw [branch_err, bind_ok] at h
      simp only [residual_error, bind_ok, Result.ok.injEq] at h
      simp at h
    | Ok u0 =>
      rw [branch_ok, bind_ok] at h
      obtain ⟨u, hsu, hu, hq2⟩ := text_colon_ok hr.1 h2
      obtain ⟨p3, h3, h⟩ := bind_eq_ok h
      have t3 := passed_over_tracks h3
      have r2 : Ready p2 := by
        rw [hq2]; exact ⟨hr.1, hr.2.1, hsu.le hr.2.2.1, hr.2.2.2⟩
      have r3 : Ready p3 := t3.ready r2
      unfold de.pass_over at h
      rw [show p3.strict = false from r3.2.2.2.2.2.1] at h
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨hq4, w, v, hsp, hw, hvv⟩ := skip_value_ok r3.1 r3.2.2.1 r3.2.2.2.1 h
      obtain ⟨j, hj⟩ := den_of_value hvv
      have hsrc3 : p3.src = p.src := by rw [t3, hq2]
      have hpos3 : p3.pos = p2.pos := by rw [t3]
      refine ⟨rfl, ?_, by rw [hq4]; exact hsrc3, u, w, v, j, hu, hw, hj, ?_⟩
      · rw [hq4]; exact ⟨r3.1, r3.2.1, hsp.le r3.2.2.1, r3.2.2.2⟩
      · rw [hsrc3, hpos3] at hsp; exact hsu.trans hsp

/-- The cursor's reading so far, from the object's first octet past its brace at `start`: the text
`T` of the members read, `ms`, the fields read `sl` and the slots after them. -/
structure CurState {F : Type} (idx : Text → Option Std.Usize) (deny : Bool)
    (S : F → Nat → JVal → F → Prop) (f0 : F) (start : Std.Usize) (p : Parser) (m : de.Members)
    (T : Text) (ms : List (Text × JVal)) (sl : List Nat) (f : F) : Prop where
  ready : Ready p
  span : Span p.src start T p.pos
  acc : MemAcc m.first T ms
  fold : MemberFold idx deny S f0 ms sl f
  seen : SeenBits m.seen sl

/-- What one turn of the cursor found, on the same text: the object's end, with members `ms'` read
up to space; or a field `x` not yet read, its key read through its colon after the members `ms1`,
the parser at its value. -/
def StepOut {F : Type} (idx : Text → Option Std.Usize) (deny : Bool)
    (S : F → Nat → JVal → F → Prop) (f0 : F) (src : Str) (start : Std.Usize) (T0 : Text) (f : F)
    (x : Std.Usize) (m' : de.Members) (q : Parser) : Prop :=
  Ready q ∧ q.src = src ∧
  ((x = de.MEMBERS_END ∧ ∃ T' ms' sl', Span src start T' q.pos ∧ MemOut T' ms' ∧
      MemberFold idx deny S f0 ms' sl' f) ∨
   (x.val < 128 ∧ m'.first = false ∧ ∃ T1 ms1 sl1 first1 sep cs d u, T0 <+: T1 ∧ MemAcc first1 T1 ms1 ∧
      MemberFold idx deny S f0 ms1 sl1 f ∧ KeySep first1 sep ∧ Unescapes cs d ∧ idx d = some x ∧
      x.val ∉ sl1 ∧ Ws u ∧ SeenBits m'.seen (x.val :: sl1) ∧
      Span src start (T1 ++ ((sep ++ quoted cs) ++ (u ++ [0x3A#u8]))) q.pos))

theorem members_end_ne {x : Std.Usize} (h : x.val < 128) : x ≠ de.MEMBERS_END := by
  intro hx
  have : de.MEMBERS_END.val = Usize.max := by
    unfold de.MEMBERS_END; simp [core.num.Usize.MAX]
  have hm : 128 ≤ Usize.max := by scalar_tac
  rw [hx] at h; omega

theorem StepOut.mono {F : Type} {idx deny S} {f0 : F} {src start T0 T0' f x m' q}
    (hp : T0 <+: T0') (h : StepOut idx deny S f0 src start T0' f x m' q) :
    StepOut idx deny S f0 src start T0 f x m' q := by
  obtain ⟨r, hs, h⟩ := h
  refine ⟨r, hs, ?_⟩
  rcases h with h | ⟨h1, h2, T1, ms1, sl1, first1, sep, cs, d, u, hT, rest⟩
  · exact .inl h
  · exact .inr ⟨h1, h2, T1, ms1, sl1, first1, sep, cs, d, u, hp.trans hT, rest⟩

/-- A known key read through its colon ends the turn at the field's value. -/
theorem known_out {F : Type} {idx deny S} {f0 : F} {start : Std.Usize} {p p1 p2 p3 : Parser}
    {m m' : de.Members} {T ms sl f sep cs d u} {i : Std.Usize}
    (hst : CurState idx deny S f0 start p m T ms sl f) (hsep : KeySep m.first sep)
    (hd : Unescapes cs d) (hid : idx d = some i) (hnew : i.val ∉ sl) (hi : i.val < 128)
    (hseen : SeenBits m'.seen (i.val :: sl)) (hfirst : m'.first = false)
    (hsrc1 : p1.src = p.src) (hr1 : Ready p1) (hs1 : Span p.src p.pos (sep ++ quoted cs) p1.pos)
    (hsu : Span p1.src p1.pos (u ++ [0x3A#u8]) p2.pos) (hu : Ws u)
    (hq2 : p2 = { p1 with pos := p2.pos }) (t3 : Tracks p2 p3) :
    StepOut idx deny S f0 p.src start T f i m' p3 := by
  have hsrc3 : p3.src = p.src := by rw [t3, hq2]; exact hsrc1
  have hpos3 : p3.pos = p2.pos := by rw [t3]
  have r2 : Ready p2 := by
    rw [hq2]; exact ⟨hr1.1, hr1.2.1, hsu.le hr1.2.2.1, hr1.2.2.2⟩
  refine ⟨t3.ready r2, hsrc3, .inr ⟨hi, hfirst, T, ms, sl, m.first, sep, cs, d, u, List.prefix_refl T, hst.acc,
    hst.fold, hsep, hd, hid, hnew, hu, hseen, ?_⟩⟩
  rw [hpos3]
  rw [hsrc1] at hsu
  exact hst.span.trans (hs1.trans hsu)

/-- An unknown key, passed over with its value, leaves the cursor a member further on. -/
theorem unknown_next {F : Type} {idx deny S} {f0 : F} {start : Std.Usize} {p p1 q : Parser}
    {m : de.Members} {T ms sl f sep cs d} {t : de.StructTable} {k : Str}
    (hdeny : t.deny_unknown_fields = deny)
    (hst : CurState idx deny S f0 start p m T ms sl f) (hsep : KeySep m.first sep)
    (hd : Unescapes cs d) (hid : idx d = none)
    (hsrc1 : p1.src = p.src) (hr1 : Ready p1) (hs1 : Span p.src p.pos (sep ++ quoted cs) p1.pos)
    (h : de.pass_unknown p1 t k = ok (.Ok (), q)) :
    q.src = p.src ∧ p.pos.val < q.pos.val ∧ ∃ T' ms', T <+: T' ∧
      CurState idx deny S f0 start q { m with first := false } T' ms' sl f := by
  obtain ⟨hd0, rq, hsq, u, w, v, j, hu, hw, hv, hsp⟩ := pass_unknown_ok hr1 h
  rw [hsrc1] at hsp
  have hlt : p.pos.val < q.pos.val := by
    have h1 := hs1.2; have h2 := hsp.2
    simp only [List.length_append, List.length_cons] at h1 h2; omega
  refine ⟨hsq.trans hsrc1, hlt, _, _, List.prefix_append _ _, ⟨rq, ?_, member_acc hst.acc hsep hd.chars hu hw hv,
    .unknown hst.fold hd hid (hdeny ▸ hd0), hst.seen⟩⟩
  rw [hsq, hsrc1]
  exact hst.span.trans (hs1.trans hsp)

/-- What the proofs read of a struct's table: where `index` answers, it maps a key's octets to a
field by `idx` alone (`index_spec` computes it), `deny_unknown_fields` is `deny`, and each field it
predicts is spelled as `Predicts` says. -/
structure TableSpec (t : de.StructTable) (idx : Text → Option Std.Usize) (deny : Bool) : Prop where
  index : ∀ (k : Str) o, de.StructTable.index t k = ok o → o = idx k.val
  deny : t.deny_unknown_fields = deny
  pred : ∀ n fld, t.order.val[n.val]? = some fld → ∃ nm, Predicts t idx n fld nm

/-- The table as the extracted loops rebuild it from its fields. -/
abbrev rebuilt (t : de.StructTable) : de.StructTable :=
  { expecting := t.expecting, keys := t.keys, key_ends := t.key_ends, key_fields := t.key_fields,
    deny_unknown_fields := t.deny_unknown_fields, order := t.order, names_only := t.names_only }

theorem TableSpec.index' {t idx deny} (ht : TableSpec t idx deny) (k : Str) o
    (h : de.StructTable.index (rebuilt t) k = ok o) : o = idx k.val := ht.index k o h

/-- A table's index is `scanKeys`, so a table is described by its own scan once each field it
predicts is spelled right, which a concrete table decides. -/
theorem TableSpec.of_scan {t : de.StructTable}
    (hpred : ∀ n fld, t.order.val[n.val]? = some fld → ∃ nm,
      Predicts t (fun k => scanKeys t.keys.val k t.key_ends.val t.key_fields.val 0 0) n fld nm) :
    TableSpec t (fun k => scanKeys t.keys.val k t.key_ends.val t.key_fields.val 0 0)
      t.deny_unknown_fields :=
  ⟨fun _ _ h => index_spec h, rfl, hpred⟩

/-- `next_any` reads keys until a known one or the object's end, passing over unknown keys. -/
theorem next_any_sound {F : Type} {idx deny S} {f0 : F} {t : de.StructTable} {start : Std.Usize}
    (ht : TableSpec t idx deny) :
    ∀ (n : Nat) (p : Parser) (m : de.Members) (T : Text) (ms : List (Text × JVal)) (sl : List Nat)
      (f : F) (x : Std.Usize) (m' : de.Members) (q : Parser),
      p.src.val.length - p.pos.val = n → CurState idx deny S f0 start p m T ms sl f →
      de.Members.next_any_loop m p t.expecting t.keys t.key_ends t.key_fields
        t.deny_unknown_fields t.order t.names_only .None = ok (.Ok x, m', q) →
      StepOut idx deny S f0 p.src start T f x m' q := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p m T ms sl f x m' q hn hst h
  obtain ⟨fits, hv, hi, hp⟩ := hst.ready
  unfold de.Members.next_any_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  unfold de.Members.next_any_loop.body at hb
  obtain ⟨⟨r0, p1, first1⟩, h1, hb⟩ := bind_eq_ok hb
  simp only [uncurry_apply_pair] at hb
  cases r0 with
  | Err er =>
    rw [branch_err, bind_ok] at hb
    simp only [residual_error, bind_ok, Result.ok.injEq] at hb
    subst hb; simp at h
  | Ok key =>
    rw [branch_ok, bind_ok] at hb
    obtain ⟨hsrc1, hpl1, hcase, -⟩ := text_next_key_ok fits hv hp h1
    have hr1 : Ready p1 := ⟨hsrc1 ▸ fits, hsrc1 ▸ hv, by
      rw [hsrc1]; rcases hcase with ⟨-, -, w, -, hs⟩ | ⟨-, k, sep, cs, d, -, -, -, -, hs⟩ <;>
        exact hs.le hi, hpl1⟩
    rcases hcase with ⟨rfl, rfl, w, hw, hs⟩ | ⟨rfl, k, sep, cs, d, rfl, hsep, hd, hk, hs⟩
    · simp only [Result.ok.injEq] at hb
      subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hr1, hsrc1, .inl ⟨rfl, T ++ w, ms, sl, hst.span.trans hs, hst.acc.out.space hw,
        hst.fold⟩⟩
    · simp only [read.SkipKey.is_none, bind_ok, ite_true] at hb
      have hle1 : p1.pos.val ≤ p.src.val.length := by have := hr1.2.2.1; rwa [hsrc1] at this
      have hdl : d.length ≤ Usize.max := by
        have h1 := hd.length_le
        have h2 := hs.2
        simp only [List.length_append, List.length_cons] at h2
        unfold Fits at fits
        omega
      obtain ⟨sk, hsk, hskv⟩ := key_deref hk hdl
      rw [hsk, bind_ok] at hb
      obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
      rw [ht.index' _ _ ho, hskv] at hb
      cases hid : idx d with
      | none =>
        rw [hid] at hb
        simp only at hb
        obtain ⟨⟨r1, p2⟩, h2, hb⟩ := bind_eq_ok hb
        simp only [uncurry_apply_pair] at hb
        cases r1 with
        | Err er =>
          rw [branch_err, bind_ok] at hb
          simp only [residual_error, bind_ok, Result.ok.injEq] at hb
          subst hb; simp at h
        | Ok u0 =>
          rw [branch_ok, bind_ok, Result.ok.injEq] at hb
          subst hb
          obtain ⟨hsq, hlt, T', ms', hpre, hst'⟩ := unknown_next (t := rebuilt t) ht.deny hst hsep hd hid hsrc1 hr1 hs h2
          have := ih _ (by rw [hsq]; have := hst'.ready.2.2.1; rw [hsq] at this; omega) p2 _ T' ms' sl f x m' q
            rfl hst' (by unfold de.Members.next_any_loop; exact h)
          rw [hsq] at this
          exact this.mono hpre
      | some index =>
        rw [hid] at hb
        simp only at hb
        obtain ⟨⟨r1, m1⟩, h2, hb⟩ := bind_eq_ok hb
        simp only [uncurry_apply_pair] at hb
        cases r1 with
        | Err er =>
          rw [branch_err, bind_ok] at hb
          simp only [residual_error, bind_ok, Result.ok.injEq] at hb
          subst hb; simp at h
        | Ok u0 =>
          rw [branch_ok, bind_ok] at hb
          obtain ⟨hnew, hi128, hseen, hm1⟩ := see_ok (m := { m with first := false }) hst.seen h2
          obtain ⟨⟨r2, p2⟩, h3, hb⟩ := bind_eq_ok hb
          simp only [uncurry_apply_pair] at hb
          cases r2 with
          | Err er =>
            rw [branch_err, bind_ok] at hb
            simp only [residual_error, bind_ok, Result.ok.injEq] at hb
            subst hb; simp at h
          | Ok u1 =>
            rw [branch_ok, bind_ok] at hb
            obtain ⟨u, hsu, hu, hq2⟩ := text_colon_ok hr1.1 h3
            obtain ⟨p3, h4, hb⟩ := bind_eq_ok hb
            rw [Result.ok.injEq] at hb
            subst hb
            simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact known_out hst hsep hd hid hnew hi128 hseen (by rw [hm1]) hsrc1 hr1 hs hsu hu hq2
              (enter_key_tracks h4)

theorem enter_predicted_tracks {p q : Parser} {t : de.StructTable} {i : Std.Usize}
    (h : Parser.enter_predicted p t i = ok q) : Tracks p q := by
  unfold Parser.enter_predicted at h
  simp only at h
  split at h
  · obtain ⟨s1, -, h⟩ := bind_eq_ok h
    obtain ⟨s2, -, h⟩ := bind_eq_ok h
    exact enter_key_tracks h
  · rw [Result.ok.injEq] at h; subst h; rfl

/-- `next_ordered` reads the predicted key, or any other, until a known one or the object's end. -/
theorem next_ordered_sound {F : Type} {idx deny S} {f0 : F} {t : de.StructTable}
    {start : Std.Usize} (ht : TableSpec t idx deny) :
    ∀ (n : Nat) (p : Parser) (m : de.Members) (T : Text) (ms : List (Text × JVal)) (sl : List Nat)
      (f : F) (x : Std.Usize) (m' : de.Members) (q : Parser),
      p.src.val.length - p.pos.val = n → CurState idx deny S f0 start p m T ms sl f →
      de.Members.next_ordered_loop m p t.expecting t.keys t.key_ends t.key_fields
        t.deny_unknown_fields t.order t.names_only = ok (.Ok x, m', q) →
      StepOut idx deny S f0 p.src start T f x m' q := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p m T ms sl f x m' q hn hst h
  obtain ⟨fits, hv, hi, hp⟩ := hst.ready
  unfold de.Members.next_ordered_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb0, h⟩ := bind_eq_ok h
  unfold de.Members.next_ordered_loop.body at hb0
  obtain ⟨⟨ki, p1⟩, h1, hb⟩ := bind_eq_ok hb0
  clear hb0
  simp only [uncurry_apply_pair] at hb
  rcases text_key_is_ok (idx := idx) fits (ht.pred m.next) h1 with
    ⟨rfl, hq1, w, hw, hs⟩ | ⟨rfl, hq1⟩ | ⟨rfl, hq1, sep, r1, hsep, hs, hr1⟩ |
    ⟨rfl, hq1, nm, sep, ⟨fld, ho, hpr⟩, hsep, hs⟩
  · -- The object's end.
    simp only [Result.ok.injEq] at hb
    subst hb
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hsrc1 : p1.src = p.src := by rw [hq1]
    refine ⟨⟨hsrc1 ▸ fits, hsrc1 ▸ hv, by rw [hsrc1]; exact hs.le hi, by rw [hq1]; exact hp⟩,
      hsrc1, .inl ⟨rfl, T ++ w, ms, sl, hst.span.trans hs, hst.acc.out.space hw, hst.fold⟩⟩
  · -- A key the look left unread: read it as `next_any` does.
    rw [hq1] at hb
    simp only at hb
    obtain ⟨⟨r0, p2, first2⟩, h2, hb⟩ := bind_eq_ok hb
    simp only [uncurry_apply_pair] at hb
    cases r0 with
    | Err er =>
      rw [branch_err, bind_ok] at hb
      simp only [residual_error, bind_ok, Result.ok.injEq] at hb
      subst hb; simp at h
    | Ok key =>
      rw [branch_ok, bind_ok] at hb
      obtain ⟨hsrc2, hpl2, hcase, -⟩ := text_next_key_ok fits hv hp h2
      have hr2 : Ready p2 := ⟨hsrc2 ▸ fits, hsrc2 ▸ hv, by
        rw [hsrc2]; rcases hcase with ⟨-, -, w, -, hs⟩ | ⟨-, k, sep, cs, d, -, -, -, -, hs⟩ <;>
          exact hs.le hi, hpl2⟩
      rcases hcase with ⟨rfl, rfl, w, hw, hs⟩ | ⟨rfl, k, sep, cs, d, rfl, hsep, hd, hk, hs2⟩
      · simp only [Result.ok.injEq] at hb
        subst hb
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hr2, hsrc2, .inl ⟨rfl, T ++ w, ms, sl, hst.span.trans hs, hst.acc.out.space hw,
          hst.fold⟩⟩
      · simp only at hb
        have hle2 : p2.pos.val ≤ p.src.val.length := by have := hr2.2.2.1; rwa [hsrc2] at this
        have hdl : d.length ≤ Usize.max := by
          have h1 := hd.length_le
          have h2 := hs2.2
          simp only [List.length_append, List.length_cons] at h2
          unfold Fits at fits
          omega
        obtain ⟨sk, hsk, hskv⟩ := key_deref hk hdl
        rw [hsk, bind_ok] at hb
        obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
        rw [ht.index' _ _ ho, hskv] at hb
        cases hid : idx d with
        | none =>
          rw [hid] at hb
          simp only at hb
          obtain ⟨⟨r1, p3⟩, h3, hb⟩ := bind_eq_ok hb
          simp only [uncurry_apply_pair] at hb
          cases r1 with
          | Err er =>
            rw [branch_err, bind_ok] at hb
            simp only [residual_error, bind_ok, Result.ok.injEq] at hb
            subst hb; simp at h
          | Ok u0 =>
            rw [branch_ok, bind_ok, Result.ok.injEq] at hb
            subst hb
            obtain ⟨hsq, hlt, T', ms', hpre, hst'⟩ :=
              unknown_next (t := rebuilt t) ht.deny hst hsep hd hid hsrc2 hr2 hs2 h3
            have := ih _ (by rw [hsq]; have := hst'.ready.2.2.1; rw [hsq] at this; omega) p3 _ T' ms' sl f
              x m' q rfl hst' (by unfold de.Members.next_ordered_loop; exact h)
            rw [hsq] at this
            exact this.mono hpre
        | some index =>
          rw [hid] at hb
          simp only at hb
          obtain ⟨o1, -, hb⟩ := bind_eq_ok hb
          obtain ⟨b3, -, hb⟩ := bind_eq_ok hb
          obtain ⟨⟨r1, m1⟩, h3, hb⟩ := bind_eq_ok hb
          simp only [uncurry_apply_pair] at hb
          cases r1 with
          | Err er =>
            rw [branch_err, bind_ok] at hb
            simp only [residual_error, bind_ok, Result.ok.injEq] at hb
            subst hb; simp at h
          | Ok u0 =>
            rw [branch_ok, bind_ok] at hb
            obtain ⟨hnew, hi128, hseen, hm1⟩ :=
              see_ok (m := { m with first := false, sorted := b3 }) hst.seen h3
            obtain ⟨m2, h4, hb⟩ := bind_eq_ok hb
            obtain ⟨hf1, -, bit, hbit, hm2⟩ := found_ok h4
            obtain ⟨⟨r2, p3⟩, h5, hb⟩ := bind_eq_ok hb
            simp only [uncurry_apply_pair] at hb
            cases r2 with
            | Err er =>
              rw [branch_err, bind_ok] at hb
              simp only [residual_error, bind_ok, Result.ok.injEq] at hb
              subst hb; simp at h
            | Ok u1 =>
              rw [branch_ok, bind_ok] at hb
              obtain ⟨u, hsu, hu, hq3⟩ := text_colon_ok hr2.1 h5
              obtain ⟨p4, h6, hb⟩ := bind_eq_ok hb
              rw [Result.ok.injEq] at hb
              subst hb
              simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hseen2 : SeenBits m2.seen (index.val :: sl) := by
                rw [hm2]; exact seen_again hseen (field_bit_ok hbit) (List.mem_cons_self ..)
              exact known_out hst hsep hd hid hnew hi128 hseen2 (by rw [hf1, hm1]) hsrc2 hr2 hs2 hsu hu
                hq3 (enter_key_tracks h6)
  · -- Another key than the predicted one: read its string.
    have hsrc1 : p1.src = p.src := by rw [hq1]
    have hp1 : p1.Plain := by rw [hq1]; exact hp
    simp only at hb
    obtain ⟨⟨r0, p2⟩, h2, hb⟩ := bind_eq_ok hb
    simp only [uncurry_apply_pair] at hb
    cases r0 with
    | Err er =>
      rw [branch_err, bind_ok] at hb
      simp only [residual_error, bind_ok, Result.ok.injEq] at hb
      subst hb; simp at h
    | Ok key =>
      rw [branch_ok, bind_ok] at hb
      simp only at hb
      obtain ⟨hsrc21, hpl2, cs, d, hsp, hd, hk, -⟩ :=
        text_string_sound (p := p1) (hsrc1 ▸ fits) (hsrc1 ▸ hv) hp1 (hsrc1 ▸ hr1) h2
      have hsrc2 : p2.src = p.src := hsrc21.trans hsrc1
      rw [hsrc1] at hsp
      have hs2 : Span p.src p.pos (sep ++ quoted cs) p2.pos := hs.trans hsp
      have hr2 : Ready p2 := ⟨hsrc2 ▸ fits, hsrc2 ▸ hv, by rw [hsrc2]; exact hs2.le hi, hpl2⟩
      have hle2 : p2.pos.val ≤ p.src.val.length := by have := hr2.2.2.1; rwa [hsrc2] at this
      have hdl : d.length ≤ Usize.max := by
        have h1 := hd.length_le
        have h2 := hs2.2
        simp only [List.length_append, List.length_cons] at h2
        unfold Fits at fits
        omega
      obtain ⟨sk, hsk, hskv⟩ := key_deref hk hdl
      rw [hsk, bind_ok] at hb
      obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
      rw [ht.index' _ _ ho, hskv] at hb
      cases hid : idx d with
      | none =>
        rw [hid] at hb
        simp only at hb
        obtain ⟨⟨r1, p3⟩, h3, hb⟩ := bind_eq_ok hb
        simp only [uncurry_apply_pair] at hb
        cases r1 with
        | Err er =>
          rw [branch_err, bind_ok] at hb
          simp only [residual_error, bind_ok, Result.ok.injEq] at hb
          subst hb; simp at h
        | Ok u0 =>
          rw [branch_ok, bind_ok, Result.ok.injEq] at hb
          subst hb
          obtain ⟨hsq, hlt, T', ms', hpre, hst'⟩ :=
            unknown_next (t := rebuilt t) ht.deny hst hsep hd hid hsrc2 hr2 hs2 h3
          have := ih _ (by rw [hsq]; have := hst'.ready.2.2.1; rw [hsq] at this; omega) p3 _ T' ms' sl f
            x m' q rfl hst' (by unfold de.Members.next_ordered_loop; exact h)
          rw [hsq] at this
          exact this.mono hpre
      | some index =>
        rw [hid] at hb
        simp only at hb
        obtain ⟨o1, -, hb⟩ := bind_eq_ok hb
        obtain ⟨b3, -, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨r1, m1⟩, h3, hb⟩ := bind_eq_ok hb
        simp only [uncurry_apply_pair] at hb
        cases r1 with
        | Err er =>
          rw [branch_err, bind_ok] at hb
          simp only [residual_error, bind_ok, Result.ok.injEq] at hb
          subst hb; simp at h
        | Ok u0 =>
          rw [branch_ok, bind_ok] at hb
          obtain ⟨hnew, hi128, hseen, hm1⟩ :=
            see_ok (m := { m with first := false, sorted := b3 }) hst.seen h3
          obtain ⟨m2, h4, hb⟩ := bind_eq_ok hb
          obtain ⟨hf1, -, bit, hbit, hm2⟩ := found_ok h4
          obtain ⟨⟨r2, p3⟩, h5, hb⟩ := bind_eq_ok hb
          simp only [uncurry_apply_pair] at hb
          cases r2 with
          | Err er =>
            rw [branch_err, bind_ok] at hb
            simp only [residual_error, bind_ok, Result.ok.injEq] at hb
            subst hb; simp at h
          | Ok u1 =>
            rw [branch_ok, bind_ok] at hb
            obtain ⟨u, hsu, hu, hq3⟩ := text_colon_ok hr2.1 h5
            obtain ⟨p4, h6, hb⟩ := bind_eq_ok hb
            rw [Result.ok.injEq] at hb
            subst hb
            simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hseen2 : SeenBits m2.seen (index.val :: sl) := by
              rw [hm2]; exact seen_again hseen (field_bit_ok hbit) (List.mem_cons_self ..)
            exact known_out hst hsep hd hid hnew hi128 hseen2 (by rw [hf1, hm1]) hsrc2 hr2 hs2 hsu hu
              hq3 (enter_key_tracks h6)
  · -- The predicted key, read through its closing quote.
    have hsrc1 : p1.src = p.src := by rw [hq1]
    have hr1 : Ready p1 := ⟨hsrc1 ▸ fits, hsrc1 ▸ hv, by rw [hsrc1]; exact hs.le hi,
      by rw [hq1]; exact hp⟩
    simp only at hb
    obtain ⟨bit, hbit, hb⟩ := bind_eq_ok hb
    simp only [lift, bind_ok] at hb
    split at hb
    · obtain ⟨s5, -, hb⟩ := bind_eq_ok hb
      obtain ⟨s6, -, hb⟩ := bind_eq_ok hb
      obtain ⟨e, -, hb⟩ := bind_eq_ok hb
      rw [Result.ok.injEq] at hb; subst hb; simp at h
    · rename_i hz
      have hbv := field_bit_ok hbit
      have hnew := seen_new hst.seen hbv (ne_zero_false hz)
      obtain ⟨m1, h3, hb⟩ := bind_eq_ok hb
      obtain ⟨hf1, -, bit1, hbit1, hm1⟩ := found_ok h3
      rw [hbit, Result.ok.injEq] at hbit1
      subst hbit1
      obtain ⟨⟨r2, p2⟩, h4, hb⟩ := bind_eq_ok hb
      simp only [uncurry_apply_pair] at hb
      cases r2 with
      | Err er =>
        rw [branch_err, bind_ok] at hb
        simp only [residual_error, bind_ok, Result.ok.injEq] at hb
        subst hb; simp at h
      | Ok u1 =>
        rw [branch_ok, bind_ok] at hb
        obtain ⟨u, hsu, hu, hq2⟩ := text_colon_ok hr1.1 h4
        obtain ⟨p3, h5, hb⟩ := bind_eq_ok hb
        rw [Result.ok.injEq] at hb
        subst hb
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hseen2 : SeenBits m1.seen (m.next.val :: sl) := by
          rw [hm1]; exact seen_add hst.seen hbv
        exact known_out hst hsep (clean_unescapes hpr.clean).2 hpr.index hnew (field_bit_lt hbit)
          hseen2 hf1 hsrc1 hr1 hs hsu hu hq2 (enter_predicted_tracks h5)

theorem next_read_sound {F : Type} {idx deny S} {f0 : F} {t : de.StructTable} {start : Std.Usize}
    (ht : TableSpec t idx deny) {p : Parser} {m : de.Members} {T ms sl} {f : F} {x m' q}
    (hst : CurState idx deny S f0 start p m T ms sl f)
    (h : de.Members.next_read m p t .None = ok (.Ok x, m', q)) :
    StepOut idx deny S f0 p.src start T f x m' q := by
  unfold de.Members.next_read at h
  simp only [read.SkipKey.is_none, bind_ok, ite_true] at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  split at h
  · exact next_any_sound ht _ p m T ms sl f x m' q rfl hst h
  · exact next_ordered_sound ht _ p m T ms sl f x m' q rfl hst h

/-- One turn of the cursor: the predicted key read in the caller's loop, or `next_read`. -/
theorem next_sound {F : Type} {idx deny S} {f0 : F} {t : de.StructTable} {start : Std.Usize}
    (ht : TableSpec t idx deny) {p : Parser} {m : de.Members} {T ms sl} {f : F} {x m' q}
    (hst : CurState idx deny S f0 start p m T ms sl f)
    (h : de.Members.impl.next m p t .None = ok (.Ok x, m', q)) :
    StepOut idx deny S f0 p.src start T f x m' q := by
  unfold de.Members.impl.next at h
  simp only [read.SkipKey.is_none, bind_ok, ite_true] at h
  split at h
  · obtain ⟨bit, hbit, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hz
      simp only [read.Parser.tracks_ignored, bind_ok] at h
      split at h
      · exact next_read_sound ht hst h
      · obtain ⟨⟨b2, p1⟩, h1, h'⟩ := bind_eq_ok h
        clear h
        simp only [uncurry_apply_pair] at h'
        obtain ⟨fits, hv, hi, hp⟩ := hst.ready
        rcases text_predicted_ok (idx := idx) fits (ht.pred m.next) h1 with ⟨rfl, rfl⟩ |
          ⟨rfl, hq1, nm, sep, u, ⟨fld, ho, hpr⟩, hsep, hu, hs⟩
        · simp only [Bool.false_eq_true, ite_false] at h'
          exact next_read_sound ht hst h'
        · simp only [ite_true] at h'
          obtain ⟨m1, h2, h⟩ := bind_eq_ok h'
          simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hf1, -, bit1, hbit1, hm1⟩ := found_ok h2
          rw [hbit, Result.ok.injEq] at hbit1
          subst hbit1
          have hbv := field_bit_ok hbit
          have hz' : (m.seen &&& bit).val = 0 := by rw [hz]; rfl
          have hsrc1 : p1.src = p.src := by rw [hq1]
          refine ⟨⟨hsrc1 ▸ fits, hsrc1 ▸ hv, by rw [hsrc1]; exact hs.le hi, by rw [hq1]; exact hp⟩,
            hsrc1, .inr ⟨field_bit_lt hbit, hf1, T, ms, sl, m.first, sep, nm, nm, u, List.prefix_refl T, hst.acc,
            hst.fold, hsep, (clean_unescapes hpr.clean).2, hpr.index, seen_new hst.seen hbv hz', hu,
            by rw [hm1]; exact seen_add hst.seen hbv, ?_⟩⟩
          exact hst.span.trans hs
    · exact next_read_sound ht hst h
  · exact next_read_sound ht hst h

/-- What a struct's `FieldSlots` does, as the proofs read it: a read of a field `idx` names that
answers `Ok` read one value, `S f i j f'` relating the slots before and after reading field `i`
from a value that denotes `j`. -/
structure SlotsSpec {F : Type} (FI : de.FieldSlots F) (idx : Text → Option Std.Usize)
    (S : F → Nat → JVal → F → Prop) : Prop where
  field : ∀ f p i q f', (∃ k, idx k = some i) → Ready p → FI.field f p i = ok (.Ok (), q, f') →
    ReadValue p q (fun j => S f i.val j f')

theorem fill_ok {F : Type} {FI : de.FieldSlots F} {idx S} (hfs : SlotsSpec FI idx S)
    {p q : Parser} {f f' : F} {i : Std.Usize} (hk : ∃ k, idx k = some i) (hr : Ready p)
    (h : de.fill FI p f i = ok (.Ok (), q, f')) : ReadValue p q (fun j => S f i.val j f') := by
  unfold de.fill at h
  obtain ⟨⟨r0, p2, f2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok u =>
    rw [branch_ok, bind_ok] at h
    obtain ⟨p3, h3, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have g := hfs.field f p i p2 f2 hk hr h2
    have t3 := step_out_tracks h3
    rw [t3]
    exact ⟨g.1, g.2.1, g.2.2⟩

/-- The cursor's loop reads members up to the closing brace, and stops before it. -/
theorem members_loop_sound {F : Type} {FI : de.FieldSlots F} {idx deny S} {t : de.StructTable}
    (ht : TableSpec t idx deny) (hfs : SlotsSpec FI idx S) {start : Std.Usize} {f0 : F} :
    ∀ (n : Nat) (p : Parser) (m : de.Members) (T : Text) (ms : List (Text × JVal)) (sl : List Nat)
      (f : F) (q : Parser) (f' : F),
      p.src.val.length - p.pos.val = n → CurState idx deny S f0 start p m T ms sl f →
      de.read_members_loop FI p f t.expecting t.keys t.key_ends t.key_fields
        t.deny_unknown_fields t.order t.names_only .None m = ok (.Ok (), q, f') →
      Ready q ∧ q.src = p.src ∧ ∃ T' ms' sl', Span p.src start T' q.pos ∧ MemOut T' ms' ∧
        MemberFold idx deny S f0 ms' sl' f' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p m T ms sl f q f' hn hst h
  unfold de.read_members_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb0, h⟩ := bind_eq_ok h
  unfold de.read_members_loop.body at hb0
  obtain ⟨⟨r0, m1, p1⟩, h1, hb⟩ := bind_eq_ok hb0
  clear hb0
  simp only [uncurry_apply_pair] at hb
  cases r0 with
  | Err er =>
    rw [branch_err, bind_ok] at hb
    simp only [residual_error, bind_ok, Result.ok.injEq] at hb
    subst hb; simp at h
  | Ok x =>
    rw [branch_ok, bind_ok] at hb
    simp only at hb
    have hout := next_sound (t := rebuilt t) ht hst h1
    split at hb
    · rename_i hx
      rw [Result.ok.injEq] at hb
      subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      obtain ⟨rq, hsq, hcase⟩ := hout
      rcases hcase with ⟨-, T', ms', sl', hT, hmo, hf⟩ | ⟨hlt, -⟩
      · exact ⟨rq, hsq, T', ms', sl', hT, hmo, hf⟩
      · exact absurd hx (members_end_ne hlt)
    · rename_i hx
      obtain ⟨⟨r1, p2, f2⟩, h2, hb⟩ := bind_eq_ok hb
      simp only [uncurry_apply_pair] at hb
      cases r1 with
      | Err er =>
        rw [branch_err, bind_ok] at hb
        simp only [residual_error, bind_ok, Result.ok.injEq] at hb
        subst hb; simp at h
      | Ok u =>
        rw [branch_ok, bind_ok, Result.ok.injEq] at hb
        subst hb
        obtain ⟨r1, hsrc1, hcase⟩ := hout
        rcases hcase with ⟨rfl, -⟩ | ⟨-, hfirst, T1, ms1, sl1, first1, sep, cs, d, u, hpre, hacc, hfold,
          hsep, hd, hid, hnew, hu, hseen, hs⟩
        · exact absurd rfl hx
        · obtain ⟨hsrc2, hpl2, w, v, j, hsp, hw, hv, hS⟩ := fill_ok hfs ⟨d, hid⟩ r1 h2
          have rv : ReadValue p1 p2 (fun j => S f x.val j f2) := ⟨hsrc2, hpl2, w, v, j, hsp, hw, hv, hS⟩
          have r2 : Ready p2 := rv.ready r1
          have hsrc2' : p2.src = p.src := hsrc2.trans hsrc1
          rw [hsrc1] at hsp
          have hspan : Span p.src start (T1 ++ ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))))
              p2.pos := by
            have := hs.trans hsp
            simpa using this
          have hlt : p.pos.val < p2.pos.val := by
            obtain ⟨tl, rfl⟩ := hpre
            have h0 := hst.span.2
            have h3 := hspan.2
            simp only [List.length_append, List.length_cons] at h0 h3
            omega
          have hst2 : CurState idx deny S f0 start p2 m1 _ _ (x.val :: sl1) f2 :=
            ⟨r2, by rw [hsrc2']; exact hspan, by rw [hfirst]; exact member_acc hacc hsep hd.chars hu hw hv,
              .known hfold hd hid hnew hS, hseen⟩
          have := ih _ (by rw [hsrc2']; have := r2.2.2.1; rw [hsrc2'] at this; omega) p2 m1 _ _ _ f2
            q f' rfl hst2 (by unfold de.read_members_loop; exact h)
          rw [hsrc2'] at this
          exact this

/-- **Derived structs, cursor form.** A struct read through the shared members cursor that answers
`Ok` read an object, whose members its slots read in order: each known key at most once, by the
field its decoded name selects, and each unknown key passed over unless the struct denies those. -/
theorem members_sound {F : Type} {FI : de.FieldSlots F} {idx deny S} {t : de.StructTable}
    (ht : TableSpec t idx deny) (hfs : SlotsSpec FI idx S) {p q : Parser} {f0 f' : F}
    (hr : Ready p) (h : de.decode_members FI p f0 t = ok (.Ok (), q, f')) :
    ReadValue p q (fun j => ∃ ms sl, j = .obj ms ∧ MemberFold idx deny S f0 ms sl f') := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  unfold de.decode_members at h
  rw [is_value_text hp.1, bind_ok] at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨r1, p1⟩, ho, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r1 with
  | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok u =>
    rw [branch_ok, bind_ok] at h
    unfold de.open_text_object at ho
    obtain ⟨w0, j0, hpk, hs0, hw0, -⟩ := text_peek_spec (p := p) fits
    simp only [hpk, bind_ok, uncurry_apply_pair] at ho
    cases hr0 : scan.rest p.src j0 with
    | nil => rw [hr0] at ho; simp only [List.head?_nil] at ho; obtain ⟨e, -, ho⟩ := bind_eq_ok ho; simp at ho
    | cons b r =>
      rw [hr0] at ho
      simp only [List.head?_cons] at ho
      split at ho
      · obtain ⟨hs1, -, hq1⟩ := text_enter_ok (p := { p with pos := j0 }) fits hr0 ho
        have hp1 : p1.Plain := by rw [hq1]; exact hp
        simp only [Parser.take_skip, core.mem.replace, hp1.2.2.2, bind_ok, uncurry_apply_pair] at h
        obtain ⟨⟨r2, p3, f1⟩, hl, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        have hp2 : ({ p1 with skip_key := SkipKey.None } : Parser) = p1 := by
          rw [← hp1.2.2.2]
        rw [hp2] at hl
        cases r2 with
        | Err er =>
          obtain ⟨⟨e2, p4⟩, hc, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          unfold de.close_text_object at hc
          obtain ⟨⟨e3, p5⟩, -, hc⟩ := bind_eq_ok hc
          simp at hc
        | Ok u2 =>
          obtain ⟨⟨r3, p4⟩, hea, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          unfold de.close_text_object at hea
          have r1 : Ready p1 := by
            rw [hq1]; exact ⟨fits, hv, hs1.le (hs0.le hi), hp⟩
          unfold de.read_members at hl
          simp only [de.Members.new, bind_ok] at hl
          obtain ⟨r3', hsrc3, T, ms, sl, hT, hout, hf⟩ := members_loop_sound ht hfs _ p1
            { seen := 0#u128, first := true, skipped := false, next := 0#usize, sorted := false,
              last := none } [] [] [] f0 p3 f1 rfl
            ⟨r1, Span.nil, by simp [MemAcc], .nil, seen_zero⟩ hl
          obtain ⟨hpl4, hsrc4, w, hw, hk⟩ := text_end_object_ok r3'.1 r3'.2.2.2 hea
          have hsrc1 : p1.src = p.src := by rw [hq1]
          rw [hsrc3, hsrc1] at hk
          rw [hsrc1] at hT
          obtain ⟨hspan, hden⟩ := object_text (h0 := hs0.trans hs1) (hT := hT) hout hw hk
          exact ⟨hsrc4.trans (hsrc3.trans hsrc1), hpl4, w0, _, _, hspan, hw0, hden, ms, sl, rfl, hf⟩
      · obtain ⟨⟨e, p2⟩, -, ho⟩ := bind_eq_ok ho
        simp at ho

/-- **Derived structs' slots, cursor form.** As `slots_sound`, for the shared members cursor. -/
theorem members_slots_sound {F : Type} {FI : de.FieldSlots F} {idx deny S} {t : de.StructTable}
    (ht : TableSpec t idx deny) (hfs : SlotsSpec FI idx S)
    {Keep : Nat → F → F → Prop} {Has : Nat → JVal → F → Prop} (hsl : SlotSpec S Keep Has)
    {p q : Parser} {f0 f' : F} (hr : Ready p)
    (h : de.decode_members FI p f0 t = ok (.Ok (), q, f')) :
    ReadValue p q (fun j => ∃ ms, j = .obj ms ∧ (∀ i, SlotOut idx Keep Has f0 ms f' i) ∧
      (deny = true → ∀ m ∈ ms, ∃ i, Names idx m.1 i)) := by
  refine (members_sound ht hfs hr h).mono ?_
  rintro j ⟨ms, sl, rfl, hf⟩
  obtain ⟨hs, hd⟩ := fold_slots hsl hf
  refine ⟨ms, rfl, fun i => ?_, hd⟩
  rcases hs i with ⟨-, hk, hno⟩ | ⟨-, rest⟩
  · exact .inl ⟨hk, hno⟩
  · exact .inr rest

end json.read
