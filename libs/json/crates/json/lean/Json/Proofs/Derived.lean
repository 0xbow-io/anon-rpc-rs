/-
What a derived struct's decoder reads, for a crate that instantiates it. The derive's struct reads
call `decode_slots` with the slots' type and its key table, which reads the object through the
members cursor (`members_slots_sound`). `scanKeys_some` says which key a table's index matched,
so that a crate's concrete table names each field by one key (`names_iff`), and `Member` and
`Absent` state, per key, what the object held.
-/
module
public import Json.Proofs.Members
@[expose] public section
open Aeneas Aeneas.Std Result

namespace json.read
open rfc8259 scan

/-- **Derived structs' entry.** `decode_slots` reads a struct's object by its slots' table, so
what `members_slots_sound` says of the cursor holds of it. -/
theorem decode_slots_sound {F : Type} {FI : de.FieldSlots F} {TI : de.SlotsTable F}
    {t : de.StructTable} {idx deny S} (htab : TI.TABLE = ok t) (ht : TableSpec t idx deny)
    (hfs : SlotsSpec FI idx S) {Keep : Nat → F → F → Prop} {Has : Nat → JVal → F → Prop}
    (hsl : SlotSpec S Keep Has) {p q : Parser} {f0 f' : F} (hr : Ready p)
    (h : de.decode_slots FI TI p f0 = ok (.Ok (), q, f')) :
    ReadValue p q (fun j => ∃ ms, j = .obj ms ∧ (∀ i, SlotOut idx Keep Has f0 ms f' i) ∧
      (deny = true → ∀ m ∈ ms, ∃ i, Names idx m.1 i)) := by
  unfold de.decode_slots at h
  rw [htab, bind_ok] at h
  exact members_slots_sound ht hfs hsl hr h

/-! ## Which key a table's index matched -/

/-- Where key `b` of a table's text starts: where the key before it ends. -/
def startOf (ends : List Std.U16) (b : Nat) : Nat :=
  if b = 0 then 0 else (ends.getD (b - 1) 0#u16).val

/-- Key `b` of a table's text. -/
def keyAt (keys : Text) (ends : List Std.U16) (b : Nat) : Text :=
  (keys.drop (startOf ends b)).take ((ends.getD b 0#u16).val - startOf ends b)

/-- A table's index found `key` only as one of its keys, and answered that key's field. -/
theorem scanKeys_some {keys key : Text} {ends : List Std.U16} {fields : List Std.U8} :
    ∀ (n a start : Nat) (k : Std.Usize), ends.length - a = n → start = startOf ends a →
    scanKeys keys key ends fields a start = some k →
    ∃ b, b < ends.length ∧ key = keyAt keys ends b ∧
      fields[b]?.map core.convert.num.FromUsizeU8.from = some k := by
  intro n
  induction n with
  | zero =>
    intro a start k hn _ h
    unfold scanKeys at h
    split at h
    · omega
    · cases h
  | succ n ih =>
    intro a start k hn hs h
    unfold scanKeys at h
    split at h
    · rename_i ha
      split at h
      · rename_i hc
        obtain ⟨hl, ht⟩ := hc
        refine ⟨a, ha, ?_, h⟩
        have hga : ends.getD a 0#u16 = ends[a] := List.getD_eq_getElem _ _ ha
        unfold keyAt
        rw [← hs, hga, hl, ht]
      · refine ih (a + 1) _ k (by omega) ?_ h
        simp only [startOf, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ ha]
    · cases h

/-- A table's index of `key`, where it answers, is the field of one of its keys that `key` is. -/
theorem scan_some {keys key : Text} {ends : List Std.U16} {fields : List Std.U8} {k : Std.Usize}
    (h : scanKeys keys key ends fields 0 0 = some k) :
    ∃ b, b < ends.length ∧ key = keyAt keys ends b ∧
      fields[b]?.map core.convert.num.FromUsizeU8.from = some k :=
  scanKeys_some _ 0 0 k rfl (by simp [startOf]) h

/-- `scanKeys` by structural recursion over the ends left, answering the field as a number, which
the kernel evaluates on a concrete table. -/
def scanList (keys key : Text) (fields : List Std.U8) : List Std.U16 → Nat → Nat → Option Nat
  | [], _, _ => none
  | e :: es, a, start =>
    if e.val - start = key.length ∧ (keys.drop start).take key.length = key then
      fields[a]?.map (·.val)
    else scanList keys key fields es (a + 1) e.val

theorem scanKeys_eq {keys key : Text} {ends : List Std.U16} {fields : List Std.U8} :
    ∀ (n a start : Nat), ends.length - a = n →
    (scanKeys keys key ends fields a start).map (·.val) =
      scanList keys key fields (ends.drop a) a start := by
  intro n
  induction n with
  | zero =>
    intro a start hn
    unfold scanKeys
    rw [dif_neg (by omega), List.drop_of_length_le (by omega)]
    rfl
  | succ n ih =>
    intro a start hn
    unfold scanKeys
    have ha : a < ends.length := by omega
    rw [dif_pos ha, List.drop_eq_getElem_cons ha]
    simp only [scanList]
    split
    · cases fields[a]? <;> simp [core.convert.num.FromUsizeU8.from_val_eq]
    · exact ih (a + 1) _ (by omega)

/-- A table's index, as the kernel evaluates it. -/
theorem scanKeys_list {keys key : Text} {ends : List Std.U16} {fields : List Std.U8} :
    (scanKeys keys key ends fields 0 0).map (·.val) = scanList keys key fields ends 0 0 :=
  scanKeys_eq _ 0 0 rfl

/-- The index answers `some k` where the kernel's evaluation answers `k`'s number. -/
theorem scanKeys_of_list {keys key : Text} {ends : List Std.U16} {fields : List Std.U8} {k : Nat}
    (h : scanList keys key fields ends 0 0 = some k) :
    ∃ u : Std.Usize, scanKeys keys key ends fields 0 0 = some u ∧ u.val = k := by
  rw [← scanKeys_list] at h
  cases hs : scanKeys keys key ends fields 0 0 with
  | none => rw [hs] at h; cases h
  | some u => rw [hs] at h; exact ⟨u, rfl, Option.some.inj h⟩

/-! ## What the object held, per key -/

/-- The object's one member whose name, as its escapes spell it, is `nm`, and of whose value `P`
holds. -/
def Member (ms : List (Text × JVal)) (nm : Text) (P : JVal → Prop) : Prop :=
  ∃ pre m post, ms = pre ++ m :: post ∧ Unescapes m.1 nm ∧ P m.2 ∧
    ∀ m' ∈ pre ++ post, ¬ Unescapes m'.1 nm

/-- No member of the object is named `nm`. -/
def Absent (ms : List (Text × JVal)) (nm : Text) : Prop := ∀ m ∈ ms, ¬ Unescapes m.1 nm

/-- Where the index maps `nm`, and only `nm`, to field `i`, a member's name selects field `i`
exactly when it spells `nm`. -/
theorem names_iff {idx : Text → Option Std.Usize} {nm : Text} {i : Nat} {k : Std.Usize}
    (hk : idx nm = some k) (hki : k.val = i)
    (huniq : ∀ d k', idx d = some k' → k'.val = i → d = nm) (cs : Text) :
    Names idx cs i ↔ Unescapes cs nm := by
  constructor
  · rintro ⟨d, k', hd, hk', hi⟩
    rw [← huniq d k' hk' hi]
    exact hd
  · intro h
    exact ⟨nm, k, h, hk, hki⟩

/-- What a field's slot ends holding, by the one key that names it: the slot as it started, with
no member of that name, or what the one member of that name read. -/
theorem slotOut_named {F : Type} {idx : Text → Option Std.Usize} {Keep : Nat → F → F → Prop}
    {Has : Nat → JVal → F → Prop} {f0 f : F} {ms : List (Text × JVal)} {i : Nat} {nm : Text}
    (hn : ∀ cs, Names idx cs i ↔ Unescapes cs nm) (h : SlotOut idx Keep Has f0 ms f i) :
    (Keep i f0 f ∧ Absent ms nm) ∨ Member ms nm (fun j => Has i j f) := by
  rcases h with ⟨hk, hno⟩ | ⟨pre, m, post, hms, hm, hh, hrest⟩
  · exact .inl ⟨hk, fun m hm => (hn m.1).not.mp (hno m hm)⟩
  · exact .inr ⟨pre, m, post, hms, (hn m.1).mp hm, hh,
      fun m' hm' => (hn m'.1).not.mp (hrest m' hm')⟩

/-! ## A table the kernel checks -/

/-- A table's index, as a crate's theorems name it. -/
abbrev scanIdx (t : de.StructTable) (k : Text) : Option Std.Usize :=
  scanKeys t.keys.val k t.key_ends.val t.key_fields.val 0 0

/-- The key of field `n`: the first of the table's keys that selects it. -/
def nameOf (t : de.StructTable) (n : Nat) : Text :=
  match (List.range t.key_ends.val.length).find?
      (fun b => t.key_fields.val[b]?.map (·.val) == some n) with
  | some b => keyAt t.keys.val t.key_ends.val b
  | none => []

/-- Key `n` as `StructTable::key` cuts it, where the cut is in order, inside the text and on
characters. -/
def keyRange (t : de.StructTable) (n : Nat) : Option Text :=
  match t.key_ends.val[n]? with
  | none => none
  | some e =>
    if startOf t.key_ends.val n ≤ e.val ∧ e.val ≤ t.keys.val.length ∧
        charBoundary t.keys.val (startOf t.key_ends.val n) ∧ charBoundary t.keys.val e.val then
      some ((t.keys.val.drop (startOf t.key_ends.val n)).take (e.val - startOf t.key_ends.val n))
    else none

/-- What `Predicts` asks of field `n`, of its key `nameOf t n`, in a form the kernel decides. -/
def FieldOk (t : de.StructTable) (n : Nat) (fld : de.KeyField) : Prop :=
  Clean (nameOf t n) ∧
  scanList t.keys.val (nameOf t n) t.key_fields.val t.key_ends.val 0 0 = some n ∧
  fld.len.val = (nameOf t n).length + 1 ∧
  (fld.len.val ≤ 16 → Spelled (nameOf t n ++ [0x22#u8]) (word0 fld) (word1 fld)) ∧
  (16 < fld.len.val → t.names_only = true → keyRange t n = some (nameOf t n))

instance (t : de.StructTable) (n : Nat) (fld : de.KeyField) : Decidable (FieldOk t n fld) := by
  unfold FieldOk Clean; infer_instance

/-- A table whose fields each have one key, that its index finds, spelled as its order says. -/
def TableOk (t : de.StructTable) : Prop :=
  (∀ p ∈ t.order.val.zipIdx, FieldOk t p.2 p.1) ∧
  (∀ b ∈ List.range t.key_ends.val.length, t.key_fields.val[b]?.all
    (fun f => keyAt t.keys.val t.key_ends.val b == nameOf t f.val) = true) ∧
  (∀ f ∈ t.key_fields.val, f.val < t.order.val.length)

instance (t : de.StructTable) : Decidable (TableOk t) := by
  unfold TableOk; infer_instance

theorem key_of_range {t : de.StructTable} {n : Std.Usize} {nm : Text}
    (h : keyRange t n.val = some nm) :
    ∃ s : Str, de.StructTable.key t n = ok (some s) ∧ s.val = nm := by
  unfold keyRange at h
  split at h
  · cases h
  · rename_i e he
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      cases h
      unfold de.StructTable.key
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, he,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
      have hcs := Usize.checked_sub_bv_spec n 1#usize
      have hfe := core.convert.num.FromUsizeU16.from_val_eq e
      have h0v : (0#usize).val = 0 := by simp
      have h1v : (1#usize).val = 1 := by simp
      cases hc : n.checked_sub 1#usize with
      | none =>
        rw [hc] at hcs
        have hn0 : n.val = 0 := by simp at hcs; omega
        simp only [startOf, hn0, ite_true] at h1 h3 ⊢
        simp only [lift, bind_ok, core.str.Str.get,
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, strRange, hfe]
        simp only [h0v, Nat.zero_le, h2, h3, h4, and_self, ↓reduceIte]
        exact ⟨_, rfl, by simp [Slice.from_val]⟩
      | some z =>
        rw [hc] at hcs
        obtain ⟨h1n, hz, -⟩ := hcs
        have hzl : z.val < t.key_ends.val.length := by
          have := (List.getElem?_eq_some_iff.mp he).1
          rw [h1v] at hz h1n
          omega
        have hst : startOf t.key_ends.val n.val = (t.key_ends.val[z.val]).val := by
          rw [h1v] at hz h1n
          simp only [startOf, if_neg (show n.val ≠ 0 by omega), ← hz]
          rw [List.getD_eq_getElem _ _ hzl]
        simp only [lift, bind_ok, List.getElem?_eq_getElem hzl, core.str.Str.get,
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, strRange, hfe,
          core.convert.num.FromUsizeU16.from_val_eq]
        rw [hst] at h1 h3 ⊢
        simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
        exact ⟨_, rfl, by simp [Slice.from_val]⟩
    · cases h

theorem tableSpec_of_ok {t : de.StructTable} (h : TableOk t) :
    TableSpec t (scanIdx t) t.deny_unknown_fields := by
  refine TableSpec.of_scan fun n fld hn => ?_
  have hm : (fld, n.val) ∈ t.order.val.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hn
  obtain ⟨hc, hs, hl, hw, hk⟩ := h.1 _ hm
  obtain ⟨u, hu, hv⟩ := scanKeys_of_list hs
  exact ⟨nameOf t n.val, hc, by rw [hu, UScalar.eq_of_val_eq hv], hl, hw,
    fun h16 hno => key_of_range (hk h16 hno)⟩

/-- A table's index answers only fields the table orders. -/
theorem scanIdx_lt {t : de.StructTable} (h : TableOk t) {k : Text} {i : Std.Usize}
    (hk : scanIdx t k = some i) : i.val < t.order.val.length := by
  obtain ⟨b, -, -, hf⟩ := scanKeys_some _ 0 0 i rfl (by simp [startOf]) hk
  cases hfb : t.key_fields.val[b]? with
  | none => rw [hfb] at hf; cases hf
  | some f =>
    rw [hfb, Option.map_some, Option.some.injEq] at hf
    subst hf
    rw [core.convert.num.FromUsizeU8.from_val_eq]
    exact h.2.2 f (List.mem_of_getElem? hfb)

/-- In a checked table, a member's name selects field `n` exactly when it spells `n`'s key. -/
theorem names_of_ok {t : de.StructTable} (h : TableOk t) {n : Nat} (hn : n < t.order.val.length)
    (cs : Text) : Names (scanIdx t) cs n ↔ Unescapes cs (nameOf t n) := by
  have hm : (t.order.val[n], n) ∈ t.order.val.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hn)
  obtain ⟨-, hs, -⟩ := h.1 _ hm
  obtain ⟨k, hk, hkv⟩ := scanKeys_of_list hs
  refine names_iff hk hkv (fun d k' hd hk'v => ?_) cs
  obtain ⟨b, hb, rfl, hf⟩ := scanKeys_some _ 0 0 k' rfl (by simp [startOf]) hd
  cases hfb : t.key_fields.val[b]? with
  | none => rw [hfb] at hf; cases hf
  | some f =>
  rw [hfb, Option.map_some, Option.some.injEq] at hf
  subst hf
  rw [core.convert.num.FromUsizeU8.from_val_eq] at hk'v
  have := h.2.1 b (List.mem_range.mpr hb)
  rw [hfb] at this
  simp only [Option.all_some, beq_iff_eq] at this
  rw [this, hk'v]

/-! ## Reading a struct's fields from its slots -/

/-- A `?` on a step's result: the step answered `Ok`, and the rest ran on its value, or it answered
`Err` and the rest ran on that. -/
theorem try_ok {α γ : Type} {x : Result (core.result.Result α error.Error)}
    {g : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) α → Result γ}
    {y : γ}
    (h : Std.bind x (fun r => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) g) = ok y) :
    (∃ v, x = ok (.Ok v) ∧ g (.Continue v) = ok y) ∨
      (∃ e, x = ok (.Err e) ∧ g (.Break (.Err e)) = ok y) := by
  obtain ⟨r, hx, h⟩ := bind_eq_ok h
  cases r with
  | Ok v => exact .inl ⟨v, hx, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩
  | Err e => exact .inr ⟨e, hx, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩

/-- The UTF-8 a string holds is the text it was made from. -/
theorem utf8_of_stringOf {t : Str} {w : String} (h : stringOf t = some w) : utf8 w = t.val := by
  unfold stringOf String.fromUTF8? at h
  split at h
  · rename_i hv
    cases h
    exact utf8.utf8_fromUTF8 hv
  · cases h

/-- A required field: the one member of its name, of whose value its decoder's relation holds. -/
theorem field_req {T : Type} {slot : Option T} {v : T}
    {absent : Result (core.result.Result T error.Error)} {ms : List (Text × JVal)} {nm : Text}
    {R : JVal → T → Prop} (ht : slot = some v ∨ (slot = none ∧ absent = ok (.Ok v)))
    (hno : absent ≠ ok (.Ok v))
    (hout : (slot = none ∧ Absent ms nm) ∨
      Member ms nm (fun j => ∃ x, slot = some x ∧ R j x)) :
    Member ms nm (fun j => R j v) := by
  rcases ht with rfl | ⟨-, ha⟩
  · rcases hout with ⟨h, -⟩ | ⟨pre, m, post, hms, hm, ⟨x, hx, hr⟩, hrest⟩
    · cases h
    · cases hx; exact ⟨pre, m, post, hms, hm, hr, hrest⟩
  · exact absurd ha hno

/-- A field that is absent where no member names it, and read where one does. -/
theorem field_or {T : Type} {slot : Option T} {v d : T} {ms : List (Text × JVal)} {nm : Text}
    {R : JVal → T → Prop} (ht : slot = some v ∨ (slot = none ∧ v = d))
    (hout : (slot = none ∧ Absent ms nm) ∨
      Member ms nm (fun j => ∃ x, slot = some x ∧ R j x)) :
    Member ms nm (fun j => R j v) ∨ (Absent ms nm ∧ v = d) := by
  rcases hout with ⟨h0, ha⟩ | ⟨pre, m, post, hms, hm, ⟨x, hx, hr⟩, hrest⟩
  · rcases ht with h | ⟨-, hv⟩
    · rw [h0] at h; cases h
    · exact .inr ⟨ha, hv⟩
  · rcases ht with h | ⟨h, -⟩
    · rw [hx] at h; cases h; exact .inl ⟨pre, m, post, hms, hm, hr, hrest⟩
    · rw [hx] at h; cases h

end json.read
