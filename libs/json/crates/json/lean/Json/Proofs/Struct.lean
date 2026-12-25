/-
The struct decoders (`decode_struct_into`, `decode_tuple_into`), proved on the extracted code against
a `Fields` read by key: a struct read that answers `Ok` read an object of the grammar, each member
once at most for a known key, read by the field its decoded name selects, and passed over for an
unknown key unless the struct denies those; or, in a tuple's array form, exactly `count` elements.
-/
module
public import Json.Proofs.Elements
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## A key's octets -/

theorem utf8_length (s : String) : (utf8 s).length = s.utf8ByteSize := by
  simp only [utf8, List.length_map, Array.length_toList]
  exact String.size_toByteArray

theorem decodes_length {e c} (h : Decodes e c) : (charOctets c).length ≤ e.length + 1 := by
  have h4 := Char.utf8Size_le_four (Char.ofNat c)
  simp only [charOctets, utf8_length, String.utf8ByteSize_singleton]
  cases h with
  | simple hs =>
    have hc : c ≤ 127 := by
      unfold simpleEscape at hs; repeat' split at hs
      all_goals simp only [Option.some.injEq, reduceCtorEq] at hs
      all_goals omega
    have all : ∀ n : Fin 128, (Char.ofNat n.val).utf8Size = 1 := by decide +kernel
    have := all ⟨c, by omega⟩
    simp only at this
    simp [this]
  | basic h _ => have := hex4_length h; simp; omega
  | pair h1 h2 _ _ _ _ => have := hex4_length h1; simp; omega

theorem _root_.json.rfc8259.Unescapes.length_le {cs d} (h : Unescapes cs d) : d.length ≤ cs.length := by
  induction h with
  | nil => simp
  | plain _ _ _ _ ih => simp; omega
  | escape he _ ih => have := decodes_length he; simp; omega

/-- A key `text_string` read is, as a `str`, its octets. -/
theorem key_deref {cow : alloc.borrow.Cow Str String} {d : Text} (hd : cowText cow = d)
    (hl : d.length ≤ Usize.max) : ∃ t : Str,
    alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString cow = ok t ∧
      t.val = d := by
  cases cow with
  | Borrowed t =>
    simp only [cowText] at hd; subst hd
    exact ⟨t, rfl, rfl⟩
  | Owned s =>
    simp only [cowText] at hd; subst hd
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref, Str.Insts.AllocBorrowToOwnedString,
      alloc.string.String.Insts.CoreBorrowBorrowStr, alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, Slice.from_val, List.take_of_length_le hl]

/-! ## Keys -/

/-- The string of a key, with its quotation marks. -/
abbrev quoted (cs : Text) : Text := 0x22#u8 :: (cs ++ [0x22#u8])

/-- What comes before a key: space, and after the first key a comma and more space. -/
def KeySep (first : Bool) (sep : Text) : Prop :=
  (first = true ∧ Ws sep) ∨ (first = false ∧ ∃ w u, sep = w ++ 0x2C#u8 :: u ∧ Ws w ∧ Ws u)

/-- `text_next_key` reads the space before the closing brace, or the separator and the next key. -/
theorem text_next_key_ok {p q : Parser} {first first' : Bool} {key} (fits : Fits p.src)
    (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (h : Parser.text_next_key p first = ok (.Ok key, q, first')) :
    q.src = p.src ∧ q.Plain ∧
      ((key = none ∧ first' = first ∧ ∃ w, Ws w ∧ Span p.src p.pos w q.pos) ∨
       (first' = false ∧ ∃ k sep cs d, key = some k ∧ KeySep first sep ∧ Unescapes cs d ∧
          cowText k = d ∧ Span p.src p.pos (sep ++ quoted cs) q.pos)) ∧ q.poolsOf = p.poolsOf ∧
      ∀ k t, key = some k → k = .Borrowed t → utf8.Valid t.val := by
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  unfold Parser.text_next_key at h
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr : scan.rest p.src j with
  | nil => rw [hr] at h; simp only [List.head?_nil] at h; obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hp, .inl ⟨rfl, rfl, w, hw, hs⟩, rfl, fun _ _ hk => by cases hk⟩
    · rename_i hb
      rw [massert_true (by by_cases hb' : b = 34#u8 <;> simp [hb']), bind_ok] at h
      split at h
      · rename_i hf
        split at h
        · obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
        · rename_i hq
          have hq : b = 0x22#u8 := UScalar.eq_of_val_eq (by simpa using hq)
          subst hq
          obtain ⟨⟨r0, p2⟩, hts, h⟩ := bind_eq_ok h
          try simp only [uncurry_apply_pair] at h
          cases r0 with
          | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
          | Ok cow =>
            rw [branch_ok, bind_ok] at h
            simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨h1, h2, cs, d, hsp, hd, hcow, hval, hpools⟩ :=
              text_string_sound (p := { p with pos := j }) fits hv hp hr hts
            exact ⟨h1, h2, .inr ⟨rfl, cow, w, cs, d, rfl, .inl ⟨hf, hw⟩, hd, hcow, hs.trans hsp⟩, hpools,
              fun k t hk => by cases hk; exact hval t⟩
      · rename_i hf
        simp only [Bool.not_eq_true] at hf
        split at h
        · obtain ⟨k, hk, hs2, hr2⟩ := advance_one fits hr
          rw [hk, bind_ok] at h
          obtain ⟨u, l, hpk2, hs3, hu, -⟩ := text_peek_spec (p := { p with pos := k }) fits
          simp only [hpk2, bind_ok, uncurry_apply_pair] at h
          cases hr3 : scan.rest p.src l with
          | nil => rw [hr3] at h; simp only [List.head?_nil] at h; obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
          | cons c r3 =>
            rw [hr3] at h
            simp only [List.head?_cons] at h
            split at h
            · obtain ⟨_, -, h⟩ := bind_eq_ok h
              obtain ⟨⟨r0, p3⟩, hts, h⟩ := bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              cases r0 with
              | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
              | Ok cow =>
                rw [branch_ok, bind_ok] at h
                simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨h1, h2, cs, d, hsp, hd, hcow, hval, hpools⟩ :=
                  text_string_sound (p := { p with pos := l }) fits hv hp hr3 hts
                refine ⟨h1, h2, .inr ⟨hf, cow, w ++ 0x2C#u8 :: u, cs, d, rfl,
                  .inr ⟨hf, w, u, rfl, hw, hu⟩, hd, hcow, ?_⟩, hpools,
                  fun k t hk => by cases hk; exact hval t⟩
                have := hs.trans (hs2.trans (hs3.trans hsp))
                simp only [List.singleton_append, List.cons_append, List.append_assoc] at this ⊢
                exact this
            · obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
            · obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
        · obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h

/-! ## Members -/

/-- What a struct's `Fields` does, as the proofs read it: `index` maps a key's octets to a field by
`idx` alone, `deny_unknown_fields` is `deny`, and a read of a field `idx` names that answers `Ok`
read one value, `S f i j f'` relating the slots before and after reading field `i` from a value that
denotes `j`. -/
structure FieldsSpec {F : Type} (FI : de.Fields F) (idx : Text → Option Std.Usize) (deny : Bool)
    (S : F → Nat → JVal → F → Prop) : Prop where
  index : ∀ f k, FI.index f k = ok (idx k.val)
  deny_unknown : ∀ f, FI.deny_unknown_fields f = ok deny
  field : ∀ f p i q f', (∃ k, idx k = some i) → Ready p → FI.field f p i = ok (.Ok (), q, f') →
    ReadValue p q (fun j => S f i.val j f')

/-- The slots after reading the members `ms` in order from `f0`, with `seen` the fields read: a
member whose decoded name `idx` maps to a field not yet read is read by it; one whose name maps to
none is passed over, which `deny` forbids. -/
inductive MemberFold {F : Type} (idx : Text → Option Std.Usize) (deny : Bool) (S : F → Nat → JVal → F → Prop)
    (f0 : F) : List (Text × JVal) → List Nat → F → Prop
  | nil : MemberFold idx deny S f0 [] [] f0
  | known {ms seen f cs d i j f'} : MemberFold idx deny S f0 ms seen f → Unescapes cs d →
      idx d = some i → i.val ∉ seen → S f i.val j f' →
      MemberFold idx deny S f0 (ms ++ [(cs, j)]) (i.val :: seen) f'
  | unknown {ms seen f cs d j} : MemberFold idx deny S f0 ms seen f → Unescapes cs d →
      idx d = none → deny = false → MemberFold idx deny S f0 (ms ++ [(cs, j)]) seen f

/-- The text of an object read so far, past its brace: nothing, or members any space completes. -/
def MemAcc (first : Bool) (T : Text) (ms : List (Text × JVal)) : Prop :=
  if first then T = [] ∧ ms = [] else ∀ u, Ws u → DenMembers (T ++ u) ms

/-- The text of an object up to its closing brace, past its opening one. -/
def MemOut (T : Text) (ms : List (Text × JVal)) : Prop :=
  (ms = [] ∧ Ws T) ∨ ∀ u, Ws u → DenMembers (T ++ u) ms

theorem MemAcc.out {first T ms} (h : MemAcc first T ms) : MemOut T ms := by
  unfold MemAcc at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, by simp [Ws]⟩
  · exact .inr h

theorem MemOut.space {T w ms} (h : MemOut T ms) (hw : Ws w) : MemOut (T ++ w) ms := by
  rcases h with ⟨rfl, hT⟩ | h
  · exact .inl ⟨rfl, Ws.append hT hw⟩
  · exact .inr fun u hu => by rw [List.append_assoc]; exact h _ (Ws.append hw hu)

theorem MemOut.den {T ms} (h : MemOut T ms) : Den (0x7B#u8 :: (T ++ [0x7D#u8])) (.obj ms) := by
  rcases h with ⟨rfl, hT⟩ | h
  · exact .noMembers hT
  · have := h [] (by simp [Ws]); rw [List.append_nil] at this; exact .object this

theorem member_acc {first T ms sep cs u w v j} (hacc : MemAcc first T ms) (hsep : KeySep first sep)
    (hc : Chars cs) (hu : Ws u) (hw : Ws w) (hv : Den v j) :
    MemAcc false (T ++ ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v)))) (ms ++ [(cs, j)]) := by
  simp only [MemAcc, Bool.false_eq_true, ite_false]
  intro u' hu'
  rcases hsep with ⟨rfl, hs⟩ | ⟨rfl, w0, w2, rfl, hw0, hw2⟩
  · have hT : T = [] ∧ ms = [] := by simpa [MemAcc] using hacc
    obtain ⟨rfl, rfl⟩ := hT
    have := DenMembers.one (n := sep ++ (quoted cs ++ (u ++ [0x3A#u8]))) ⟨sep, u, rfl, hs, hc, hu⟩
      hw hv hu'
    simpa using this
  · have hacc' : ∀ u, Ws u → DenMembers (T ++ u) ms := by simpa [MemAcc] using hacc
    have := DenMembers.more (n := w2 ++ (quoted cs ++ (u ++ [0x3A#u8]))) (hacc' w0 hw0)
      ⟨w2, u, rfl, hw2, hc, hu⟩ hw hv hu'
    simpa using this

/-- The fields read so far, as the bits of `seen`. -/
def SeenBits (seen : Std.U128) (l : List Nat) : Prop := ∀ i, seen.val.testBit i = true ↔ i ∈ l

theorem field_bit_ok {index : Std.Usize} {bit : Std.U128} (h : de.field_bit index = ok bit) :
    bit.val = 2 ^ index.val := by
  unfold de.field_bit at h
  by_cases hi : index < de.FIELDS_MAX
  · rw [massert_true hi, bind_ok] at h
    have hlt : index.val < 128 := by
      have : de.FIELDS_MAX.val = 128 := by unfold de.FIELDS_MAX; rfl
      have := hi; scalar_tac
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (U128.ShiftLeft_spec 1#u128 index (by simpa using hlt))
    rw [hz, Result.ok.injEq] at h; subst h
    rw [hzv.1, show ((1#u128 : Std.U128).val) = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by
      simp only [U128.size, U128.numBits]
      exact Nat.pow_lt_pow_right (by omega) hlt)]
  · simp [massert, hi] at h

theorem seen_new {seen bit : Std.U128} {l : List Nat} {i : Nat} (hs : SeenBits seen l)
    (hb : bit.val = 2 ^ i) (h0 : (seen &&& bit).val = 0) : i ∉ l := by
  intro hi
  have h1 := (hs i).mpr hi
  have := congrArg (·.testBit i) h0
  simp only [UScalar.val_and, hb, Nat.testBit_and, Nat.testBit_two_pow, h1, decide_true,
    Bool.and_self, Nat.zero_testBit] at this
  cases this

theorem seen_add {seen bit : Std.U128} {l : List Nat} {i : Nat} (hs : SeenBits seen l)
    (hb : bit.val = 2 ^ i) : SeenBits (seen ||| bit) (i :: l) := by
  intro k
  rw [UScalar.val_or, hb, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons, ← hs k]
  by_cases hk : i = k
  · subst hk; simp
  · simp [hk, Ne.symm hk]

theorem read_field_ok {F : Type} {FI : de.Fields F} {idx deny S} (hfs : FieldsSpec FI idx deny S)
    {p q : Parser} {f f' : F} {k : Str} {i : Std.Usize} (hk : ∃ k, idx k = some i) (hr : Ready p)
    (h : de.read_field FI p f k i = ok (.Ok (), q, f')) : ReadValue p q (fun j => S f i.val j f') := by
  unfold de.read_field at h
  obtain ⟨p1, h1, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, p2, f2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok u =>
    rw [branch_ok, bind_ok] at h
    obtain ⟨p3, h3, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have t1 := enter_key_tracks h1
    have g := hfs.field f p1 i p2 f2 hk (t1.ready hr) h2
    have t3 := step_out_tracks h3
    rw [t3]; exact t1.read g

theorem ne_zero_false {x : Std.U128} (h : ¬ (x != 0#u128) = true) : x.val = 0 := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  rw [h]; rfl

/-- `struct_fields` reads members up to the closing brace, and stops before it. -/
theorem struct_loop_sound {F : Type} {FI : de.Fields F} {idx deny S} (hfs : FieldsSpec FI idx deny S)
    {start : Std.Usize} {f0 : F} :
    ∀ (n : Nat) (p : Parser) (f : F) (seen : Std.U128) (first skipped : Bool) (T : Text)
      (ms : List (Text × JVal)) (sl : List Nat) q f',
      p.src.val.length - p.pos.val = n → Ready p → Span p.src start T p.pos → MemAcc first T ms →
      MemberFold idx deny S f0 ms sl f → SeenBits seen sl →
      de.struct_fields_loop true FI p f .None seen first skipped = ok (.Ok (), q, f') →
      Ready q ∧ q.src = p.src ∧ ∃ T' ms' sl', Span p.src start T' q.pos ∧ MemOut T' ms' ∧
        MemberFold idx deny S f0 ms' sl' f' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p f seen first skipped T ms sl q f' hn hr hT hacc hfold hseen h
  obtain ⟨fits, hv, hi, hp⟩ := hr
  unfold de.struct_fields_loop at h
  rw [loop_unfold] at h
  replace ⟨r, hb, h⟩ := bind_eq_ok h
  unfold de.struct_fields_loop.body de.next_key_in at hb
  simp only [ite_true] at hb
  replace ⟨⟨r0, p1, first1⟩, h1, hb⟩ := bind_eq_ok hb
  try simp only [uncurry_apply_pair] at hb
  cases r0 with
  | Err er =>
    rw [branch_err, bind_ok] at hb
    simp only [residual_error, bind_ok, Result.ok.injEq] at hb
    subst hb; simp at h
  | Ok key =>
    rw [branch_ok, bind_ok] at hb
    obtain ⟨hsrc1, hpl1, hcase, -⟩ := text_next_key_ok fits hv hp h1
    rcases hcase with ⟨rfl, rfl, w, hw, hs⟩ | ⟨rfl, k, sep, cs, d, rfl, hsep, hd, hk, hs⟩
    · simp only [Result.ok.injEq] at hb
      subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨⟨hsrc1 ▸ fits, hsrc1 ▸ hv, by rw [hsrc1]; exact hs.le hi, hpl1⟩, hsrc1, T ++ w, ms, sl,
        hT.trans hs, hacc.out.space hw, hfold⟩
    · simp only [read.SkipKey.is_none, bind_ok, ite_true] at hb
      have hle1 : p1.pos.val ≤ p.src.val.length := hs.le hi
      have hdl : d.length ≤ Usize.max := by
        have h1 := hd.length_le
        have h2 := hs.2
        simp only [List.length_append, List.length_cons] at h2
        unfold Fits at fits
        omega
      have hr1 : Ready p1 := ⟨hsrc1 ▸ fits, hsrc1 ▸ hv, by rw [hsrc1]; exact hle1, hpl1⟩
      have hlt1 : p.pos.val < p1.pos.val := by
        have := hs.2; simp only [List.length_append, List.length_cons] at this; omega
      obtain ⟨sk, hsk, hskv⟩ := key_deref hk hdl
      rw [hsk, bind_ok, hfs.index, bind_ok, hskv] at hb
      -- Where the member's value ends, the loop goes on.
      have next : ∀ {u w v j p4 f1 sl'} {seen' : Std.U128}, Ws u → Ws w → Den v j →
          Span p.src p1.pos ((u ++ [0x3A#u8]) ++ (w ++ v)) p4.pos → Ready p4 → p4.src = p.src →
          MemberFold idx deny S f0 (ms ++ [(cs, j)]) sl' f1 → SeenBits seen' sl' →
          de.struct_fields_loop true FI p4 f1 .None seen' false skipped = ok (.Ok (), q, f') →
          Ready q ∧ q.src = p.src ∧ ∃ T' ms' sl', Span p.src start T' q.pos ∧ MemOut T' ms' ∧
            MemberFold idx deny S f0 ms' sl' f' := by
        intro u w v j p4 f1 sl' seen' hu hw hv hsp r4 hsrc4 hf1 hs1 hl
        have hlt : p.pos.val < p4.pos.val := by
          have := hsp.2; simp only [List.length_append, List.length_cons] at this; omega
        obtain ⟨rq, hsq, T', ms', sl'', hT', hout, hf'⟩ := ih _ (by have := r4.2.2.1; rw [hsrc4] at this ⊢; omega)
          p4 f1 seen' false skipped _ _ sl' q f' rfl r4
          (by rw [hsrc4]; exact hT.trans (hs.trans hsp)) (member_acc hacc hsep hd.chars hu hw hv) hf1 hs1 hl
        exact ⟨rq, hsq.trans hsrc4, T', ms', sl'', by rw [← hsrc4]; exact hT', hout, hf'⟩
      cases hid : idx d with
      | none =>
        rw [hid] at hb
        simp only [hfs.deny_unknown, bind_ok] at hb
        cases deny with
        | true =>
          simp only [ite_true] at hb
          obtain ⟨e, -, hb⟩ := bind_eq_ok hb
          rw [Result.ok.injEq] at hb; subst hb; simp at h
        | false =>
          simp only [Bool.false_eq_true, ite_false, de.colon_in, ite_true] at hb
          obtain ⟨⟨r1, p2⟩, h2, hb⟩ := bind_eq_ok hb
          simp only [uncurry_apply_pair] at hb
          cases r1 with
          | Err er =>
            rw [branch_err, bind_ok] at hb
            simp only [residual_error, bind_ok, Result.ok.injEq] at hb
            subst hb; simp at h
          | Ok u0 =>
            rw [branch_ok, bind_ok] at hb
            obtain ⟨u, hsu, hu, hq2⟩ := text_colon_ok hr1.1 h2
            obtain ⟨p3, h3, hb⟩ := bind_eq_ok hb
            obtain ⟨⟨r2, p4⟩, h4, hb⟩ := bind_eq_ok hb
            simp only [uncurry_apply_pair] at hb
            cases r2 with
            | Err er =>
              rw [branch_err, bind_ok] at hb
              simp only [residual_error, bind_ok, Result.ok.injEq] at hb
              subst hb; simp at h
            | Ok u1 =>
              rw [branch_ok, bind_ok, Result.ok.injEq] at hb
              subst hb
              simp only at h
              have t3 := passed_over_tracks h3
              have r2 : Ready p2 := by
                rw [hq2]; exact ⟨hr1.1, hr1.2.1, hsu.le hr1.2.2.1, hr1.2.2.2⟩
              have r3 : Ready p3 := t3.ready r2
              unfold de.pass_over at h4
              rw [show p3.strict = false from r3.2.2.2.2.2.1] at h4
              simp only [Bool.false_eq_true, ite_false] at h4
              obtain ⟨hq4, w, v, hsp, hw, hvv⟩ := skip_value_ok r3.1 r3.2.2.1 r3.2.2.2.1 h4
              obtain ⟨j, hj⟩ := den_of_value hvv
              have hsrc3 : p3.src = p.src := by rw [t3, hq2, hsrc1]
              have hpos3 : p3.pos = p2.pos := by rw [t3]
              have r4 : Ready p4 := by
                rw [hq4]; exact ⟨r3.1, r3.2.1, hsp.le r3.2.2.1, r3.2.2.2⟩
              exact next (p4 := p4) hu hw hj
                (by rw [hsrc3, hpos3] at hsp; rw [hsrc1] at hsu; exact hsu.trans hsp) r4
                (by rw [hq4]; exact hsrc3) (.unknown hfold hd hid rfl) hseen h
      | some index =>
        rw [hid] at hb
        simp only at hb
        obtain ⟨bit, hbit, hb⟩ := bind_eq_ok hb
        simp only [lift, bind_ok] at hb
        split at hb
        · obtain ⟨e, -, hb⟩ := bind_eq_ok hb
          rw [Result.ok.injEq] at hb; subst hb; simp at h
        · rename_i hz
          have hbv := field_bit_ok hbit
          have hnew := seen_new hseen hbv (ne_zero_false hz)
          simp only [de.colon_in, ite_true] at hb
          obtain ⟨⟨r1, p2⟩, h2, hb⟩ := bind_eq_ok hb
          simp only [uncurry_apply_pair] at hb
          cases r1 with
          | Err er =>
            rw [branch_err, bind_ok] at hb
            simp only [residual_error, bind_ok, Result.ok.injEq] at hb
            subst hb; simp at h
          | Ok u0 =>
            rw [branch_ok, bind_ok] at hb
            obtain ⟨u, hsu, hu, hq2⟩ := text_colon_ok hr1.1 h2
            obtain ⟨⟨r2, p3, f1⟩, h3, hb⟩ := bind_eq_ok hb
            simp only [uncurry_apply_pair] at hb
            cases r2 with
            | Err er =>
              rw [branch_err, bind_ok] at hb
              simp only [residual_error, bind_ok, Result.ok.injEq] at hb
              subst hb; simp at h
            | Ok u1 =>
              rw [branch_ok, bind_ok, Result.ok.injEq] at hb
              subst hb
              simp only at h
              have r2 : Ready p2 := by
                rw [hq2]; exact ⟨hr1.1, hr1.2.1, hsu.le hr1.2.2.1, hr1.2.2.2⟩
              obtain ⟨hsrc3, hpl3, w, v, j, hsp, hw, hvv, hS⟩ := read_field_ok hfs ⟨_, hid⟩ r2 h3
              have hsrc2 : p2.src = p.src := by rw [hq2, hsrc1]
              have r3 : Ready p3 := (read_field_ok hfs ⟨_, hid⟩ r2 h3).ready r2
              exact next (p4 := p3) hu hw hvv
                (by rw [hsrc2] at hsp; rw [hsrc1] at hsu; exact hsu.trans hsp) r3
                (hsrc3.trans hsrc2) (.known hfold hd hid hnew hS) (seen_add hseen hbv) h

theorem seen_zero : SeenBits 0#u128 [] := by
  intro i; simp

/-- The object's text: the opening brace, members, the closing brace. -/
theorem object_text {src : Str} {a start b k : Std.Usize} {w0 T w : Text} {ms}
    (h0 : Span src a (w0 ++ [0x7B#u8]) start) (hT : Span src start T b)
    (hout : MemOut T ms) (hw : Ws w) (hk : Span src b (w ++ [0x7D#u8]) k) :
    Span src a (w0 ++ 0x7B#u8 :: ((T ++ w) ++ [0x7D#u8])) k ∧
      Den (0x7B#u8 :: ((T ++ w) ++ [0x7D#u8])) (.obj ms) := by
  refine ⟨?_, (hout.space hw).den⟩
  have := h0.trans (hT.trans hk)
  simpa using this

/-- **Structs.** A struct read that answers `Ok` read an object, whose members the `Fields` read in
order: each known key at most once, by the field its decoded name selects, and each unknown key
passed over unless the struct denies those. -/
theorem struct_sound {F : Type} {FI : de.Fields F} {idx deny S} (hfs : FieldsSpec FI idx deny S)
    {p q : Parser} {f0 f' : F} (hr : Ready p)
    (h : de.decode_struct_into FI p f0 = ok (.Ok (), q, f')) :
    ReadValue p q (fun j => ∃ ms sl, j = .obj ms ∧ MemberFold idx deny S f0 ms sl f') := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  unfold de.decode_struct_into at h
  rw [is_value_text hp.1, bind_ok] at h
  simp only [Bool.false_eq_true, ite_false] at h
  unfold de.struct_from_text at h
  obtain ⟨ex, -, h⟩ := bind_eq_ok h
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
          obtain ⟨r3', hsrc3, T, ms, sl, hT, hout, hf⟩ := struct_loop_sound hfs _ p1 f0 0#u128 true false
            [] [] [] p3 f1 rfl r1 Span.nil (by simp [MemAcc]) .nil seen_zero hl
          obtain ⟨hpl4, hsrc4, w, hw, hk⟩ := text_end_object_ok r3'.1 r3'.2.2.2 hea
          have hsrc1 : p1.src = p.src := by rw [hq1]
          rw [hsrc3, hsrc1] at hk
          rw [hsrc1] at hT
          obtain ⟨hspan, hden⟩ := object_text (h0 := hs0.trans hs1) (hT := hT) hout hw hk
          exact ⟨hsrc4.trans (hsrc3.trans hsrc1), hpl4, w0, _, _, hspan, hw0, hden, ms, sl, rfl, hf⟩
      · obtain ⟨⟨e, p2⟩, -, ho⟩ := bind_eq_ok ho
        simp at ho

/-- **Tuple structs.** Their array form reads exactly `count` elements. -/
theorem tuple_into_sound {E : Type} {EI : de.Elements E} {S} {count : Std.Usize}
    (hel : ElementSoundBelow EI S count.val) {p q : Parser} {ex exl : Str} {e0 e' : E} (hr : Ready p)
    (h : de.decode_tuple_into EI p ex exl count e0 = ok (.Ok (), q, e')) :
    ReadValue p q (fun j => ∃ es, j = .arr es ∧ es.length = count.val ∧ ElemFold S e0 es e') :=
  read_tuple_sound hel hr h

end json.read
