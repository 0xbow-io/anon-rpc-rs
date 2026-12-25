/-
`dirclient::parse_head` and `read_head` (`src/dirclient.rs`) against `Spec.Http.parseHead` and
`Spec.Http.readHead`, the response head of dir-spec "Standards compliance" read by RFC 9112
§2.2 (line endings), §2.3 (the version), §4 (the status line) and §5 (field lines).
-/
import AnonRpcTor.Proofs.DirClient
import AnonRpcTor.Proofs.FlowTextLen

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Head

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec.Http AnonRpcTor.Proofs

/-! Searching a slice with a closure that only reads the octet -/

theorem positionFrom_pure {T C : Type} (inst : core.ops.function.FnMut C T Bool) (f : T → Bool)
    (u : C) (hf : ∀ x, inst.call_mut u x = ok (f x, u)) :
    ∀ (l : List T) (n : Nat), positionFrom inst l u n = ok ((l.findIdx? f).map (· + n))
  | [], n => by simp [positionFrom]
  | x :: l, n => by
    simp only [positionFrom, hf, bind_ok, List.findIdx?_cons]
    cases hx : f x
    · show positionFrom inst l u (n + 1) = _
      rw [positionFrom_pure inst f u hf l (n + 1)]
      simp only [Bool.false_eq_true, ite_false, Option.map_map]
      congr 2; funext i; simp [Function.comp]; omega
    · show ok (some n) = _
      simp

/-- `position` from the front of a slice: the index of the first octet `f` accepts. -/
theorem position_spec {C : Type} (inst : core.ops.function.FnMut C Std.U8 Bool)
    (f : Std.U8 → Bool) (u : C) (hf : ∀ x, inst.call_mut u x = ok (f x, u)) (s : Slice Std.U8) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position inst ⟨s, 0⟩ u
      ⦃ o _ => o.map (·.val) = s.val.findIdx? f ⦄ := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  simp only [List.drop_zero, positionFrom_pure inst f u hf, Nat.add_zero, Option.map_id',
    bind_ok]
  cases h : s.val.findIdx? f with
  | none => simp
  | some k =>
    have : k < s.val.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    have hk : k ≤ Usize.max := by have := s.property; omega
    simp [hk]

/-- With `unwrap_or(len)`: the index of the first octet `f` accepts, or the length. -/
theorem unwrap_len (s : Slice Std.U8) (f : Std.U8 → Bool) (o : Option Std.Usize)
    (h : o.map (·.val) = s.val.findIdx? f) :
    (core.option.Option.unwrap_or o (Slice.len s)).val = s.val.findIdx f := by
  cases o with
  | none =>
    simp only [Option.map_none] at h
    simp only [core.option.Option.unwrap_or, Slice.len_val]
    rw [(List.findIdx?_eq_none_iff_findIdx_eq.mp h.symm)]
  | some k =>
    simp only [Option.map_some] at h
    simp only [core.option.Option.unwrap_or]
    exact ((List.findIdx?_eq_some_iff_findIdx_eq.mp h.symm).2).symm

/-! The cursor -/

/-- The cursor is within its octets, as every function here keeps it. -/
def Within (c : dirclient.Cursor) : Prop := c.at.val ≤ c.bytes.val.length

theorem rest_eq (c : dirclient.Cursor) (h : Within c) :
    dirclient.Cursor.rest c = ok (c.bytes.drop c.at) := by
  unfold dirclient.Cursor.rest
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos (by unfold Within at h; simpa [Slice.length] using h)]
  simp [core.option.Option.unwrap_or_default]

theorem take_spec (c : dirclient.Cursor) (len : Std.Usize)
    (hl : c.at.val + len.val ≤ c.bytes.val.length) :
    dirclient.Cursor.take c (c.bytes.drop c.at) len ⦃ s c' =>
      s.val = (c.bytes.val.drop c.at.val).take len.val ∧ c'.bytes = c.bytes ∧
      c'.at.val = c.at.val + len.val ⦄ := by
  have := c.bytes.property
  unfold dirclient.Cursor.take
  step as ⟨i, hi⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [if_pos (by simp [Slice.length]; omega)]
  simp [core.option.Option.unwrap_or_default, hi]

/-- The prefix of octets passing `p`, and what follows, in octets and in numbers. -/
theorem nats_take_findIdx (p : Nat → Bool) : ∀ l : List Std.U8,
    nats (l.take (l.findIdx (fun b => !p b.val))) = (nats l).takeWhile p ∧
    nats (l.drop (l.findIdx (fun b => !p b.val))) = (nats l).dropWhile p
  | [] => by simp
  | b :: l => by
    have ih := nats_take_findIdx p l
    rw [List.findIdx_cons]
    cases hb : p b.val
    · simp [nats, hb]
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, List.take_succ_cons,
        List.drop_succ_cons]
      simp only [nats, List.map_cons, List.takeWhile_cons, List.dropWhile_cons, hb,
        ite_true] at ih ⊢
      exact ⟨by rw [ih.1], ih.2⟩

/-- A cursor function that takes the octets up to the first one `f` accepts. -/
theorem takeBy_spec {C : Type} (c : dirclient.Cursor) (h : Within c)
    (inst : core.ops.function.FnMut C Std.U8 Bool) (f : Std.U8 → Bool) (u : C)
    (hf : ∀ x, inst.call_mut u x = ok (f x, u)) :
    (do
      let rest ← dirclient.Cursor.rest c
      let i ← core.slice.Slice.iter rest
      let (o, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position inst i u
      let len ← lift (core.option.Option.unwrap_or o (Slice.len rest))
      dirclient.Cursor.take c rest len) ⦃ s c' =>
        s.val = (c.bytes.val.drop c.at.val).take ((c.bytes.val.drop c.at.val).findIdx f) ∧
        c'.bytes = c.bytes ∧
        c'.at.val = c.at.val + (c.bytes.val.drop c.at.val).findIdx f ⦄ := by
  rw [rest_eq c h]
  simp only [bind_ok, core.slice.Slice.iter]
  step with position_spec inst f u hf as ⟨o, it, ho⟩
  have hl := unwrap_len _ f o ho
  simp only [lift, bind_ok]
  have hle := List.findIdx_le_length (xs := (c.bytes.drop c.at).val) (p := f)
  simp only [Slice.getElem!_val_drop] at hl hle
  unfold Within at h
  apply WP.spec_mono (take_spec c _ (by rw [hl]; simp at hle; omega))
  rintro ⟨s, c'⟩ ⟨h1, h2, h3⟩
  rw [hl] at h1 h3
  exact ⟨h1, h2, h3⟩

theorem u8_eq_iff (x : Std.U8) (n : Nat) (h : n < 256) :
    x = ⟨BitVec.ofNat 8 n⟩ ↔ x.val = n := by
  constructor
  · exact val_of_eq h
  · intro hx; apply UScalar.eq_of_val_eq; rw [hx]; simp [UScalar.val]; omega

/-- The octets `take_version` stops at: SP, CR, LF. -/
def versionChar (b : Nat) : Bool := !(b == 32 || b == 13 || b == 10)

theorem u8_val_iff (x y : Std.U8) : x = y ↔ x.val = y.val :=
  ⟨congrArg _, UScalar.eq_of_val_eq⟩

theorem version_call (x : Std.U8) :
    dirclient.Cursor.take_version.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (!versionChar x.val, ()) := by
  unfold dirclient.Cursor.take_version.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  simp only [versionChar, Bool.not_not, u8_val_iff]
  by_cases a : x.val = 32 <;> by_cases b : x.val = 13 <;> simp [a, b]
  by_cases c : x.val = 10 <;> simp [a, b, c]

theorem digits_call (x : Std.U8) :
    dirclient.Cursor.take_digits.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (!isDigit x.val, ()) := by
  unfold dirclient.Cursor.take_digits.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  simp [core.num.U8.is_ascii_digit, isDigit]

theorem token_call (x : Std.U8) :
    dirclient.Cursor.take_token.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (!tchar x.val, ()) := by
  unfold dirclient.Cursor.take_token.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  simp [is_token_spec]

/-- The octets `skip_blanks` passes: SP and HTAB. -/
def blank (b : Nat) : Bool := b == 32 || b == 9

theorem blanks_call (x : Std.U8) :
    dirclient.Cursor.skip_blanks.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (!blank x.val, ()) := by
  unfold dirclient.Cursor.skip_blanks.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  have e : ∀ y : Std.U8, (x == y) = decide (x.val = y.val) := by
    intro y; by_cases h : x = y
    · simp [h]
    · have : ¬ x.val = y.val := fun e => h (UScalar.eq_of_val_eq e)
      simp only [beq_eq_false_iff_ne.mpr h, this, decide_false]
  simp only [blank, bne, e]
  by_cases a : x.val = 32 <;> by_cases b : x.val = 9 <;> simp [a, b]

/-- What a cursor function that consumes a run of octets leaves. -/
def Took (p : Nat → Bool) (c c' : dirclient.Cursor) : Prop :=
  c'.bytes = c.bytes ∧ Within c' ∧ ahead c' = (ahead c).dropWhile p ∧
    c'.at.val = c.at.val + ((ahead c).takeWhile p).length

theorem took_of (p : Nat → Bool) (c c' : dirclient.Cursor) (h : Within c)
    (hb : c'.bytes = c.bytes)
    (ha : c'.at.val = c.at.val + (c.bytes.val.drop c.at.val).findIdx (fun b => !p b.val)) :
    Took p c c' := by
  have hn := nats_take_findIdx p (c.bytes.val.drop c.at.val)
  have hle := List.findIdx_le_length (xs := c.bytes.val.drop c.at.val) (p := fun b => !p b.val)
  have hlen : ((ahead c).takeWhile p).length = (c.bytes.val.drop c.at.val).findIdx (fun b => !p b.val) := by
    unfold ahead; rw [← hn.1, nats, List.length_map, List.length_take]; omega
  unfold Within at *
  simp only [List.length_drop] at hle
  refine ⟨hb, by show c'.at.val ≤ c'.bytes.val.length; rw [hb, ha]; omega, ?_,
    by rw [hlen]; exact ha⟩
  unfold ahead
  rw [hb, ha, ← hn.2, List.drop_drop, Nat.add_comm]

theorem take_version_spec (c : dirclient.Cursor) (h : Within c) :
    dirclient.Cursor.take_version c ⦃ s c' =>
      nats s.val = (ahead c).takeWhile versionChar ∧ Took versionChar c c' ⦄ := by
  unfold dirclient.Cursor.take_version
  apply WP.spec_mono (takeBy_spec c h _ (fun b => !versionChar b.val) () version_call)
  rintro ⟨s, c'⟩ ⟨h1, h2, h3⟩
  exact ⟨by rw [h1]; exact (nats_take_findIdx versionChar _).1, took_of _ c c' h h2 h3⟩

theorem take_digits_spec (c : dirclient.Cursor) (h : Within c) :
    dirclient.Cursor.take_digits c ⦃ s c' =>
      nats s.val = (ahead c).takeWhile isDigit ∧ Took isDigit c c' ⦄ := by
  unfold dirclient.Cursor.take_digits
  apply WP.spec_mono (takeBy_spec c h _ (fun b => !isDigit b.val) () digits_call)
  rintro ⟨s, c'⟩ ⟨h1, h2, h3⟩
  exact ⟨by rw [h1]; exact (nats_take_findIdx isDigit _).1, took_of _ c c' h h2 h3⟩

theorem take_token_spec (c : dirclient.Cursor) (h : Within c) :
    dirclient.Cursor.take_token c ⦃ s c' =>
      nats s.val = (ahead c).takeWhile tchar ∧ Took tchar c c' ⦄ := by
  unfold dirclient.Cursor.take_token
  apply WP.spec_mono (takeBy_spec c h _ (fun b => !tchar b.val) () token_call)
  rintro ⟨s, c'⟩ ⟨h1, h2, h3⟩
  exact ⟨by rw [h1]; exact (nats_take_findIdx tchar _).1, took_of _ c c' h h2 h3⟩

theorem skip_blanks_spec (c : dirclient.Cursor) (h : Within c) :
    dirclient.Cursor.skip_blanks c ⦃ c' => Took blank c c' ⦄ := by
  unfold dirclient.Cursor.skip_blanks
  rw [rest_eq c h]
  simp only [bind_ok, core.slice.Slice.iter]
  step with position_spec
    dirclient.Cursor.skip_blanks.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
    (fun b => !blank b.val) () blanks_call as ⟨o, it, ho⟩
  have hl := unwrap_len _ _ o ho
  simp only [lift, bind_ok]
  have hle := List.findIdx_le_length (xs := (c.bytes.drop c.at).val) (p := fun b => !blank b.val)
  simp only [Slice.getElem!_val_drop] at hl hle
  have := c.bytes.property
  unfold Within at h
  simp only [List.length_drop] at hle
  step as ⟨i, hi⟩
  exact took_of _ c _ h rfl (by rw [hi, hl])

theorem flowIsText_eq (b : Std.U8) : flowIsText b = fieldText b.val := by
  have hb : b.val < 256 := b.hBounds
  unfold flowIsText fieldText vchar obsText
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, ne_eq]
  omega

theorem take_text_spec (c : dirclient.Cursor) (h : Within c) :
    dirclient.Cursor.take_text c ⦃ s c' =>
      nats s.val = (ahead c).takeWhile fieldText ∧ Took fieldText c c' ⦄ := by
  unfold dirclient.Cursor.take_text
  rw [rest_eq c h]
  simp only [bind_ok]
  step with TextLen.text_len_spec as ⟨n, _, hn⟩
  have he : (fun b : Std.U8 => !fieldText b.val) = (fun b => !flowIsText b) := by
    funext b; rw [flowIsText_eq]
  have hn' : n.val = (c.bytes.val.drop c.at.val).findIdx (fun b => !fieldText b.val) := by
    rw [hn, he, TextLen.findIdx_not]; simp
  have hle := List.findIdx_le_length (xs := c.bytes.val.drop c.at.val) (p := fun b => !fieldText b.val)
  unfold Within at h
  simp only [List.length_drop] at hle
  apply WP.spec_mono (take_spec c n (by omega))
  rintro ⟨s, c'⟩ ⟨h1, h2, h3⟩
  rw [hn'] at h1 h3
  exact ⟨by rw [h1]; exact (nats_take_findIdx fieldText _).1, took_of _ c c' h h2 h3⟩

/-! `trimmed_len` -/

theorem takeItems_slice {T : Type} (s : Slice T) :
    ∀ n i, i + n = s.val.length →
      flowTakeItems (core.iter.traits.iterator.IteratorSliceIter T) n ⟨s, i⟩ = ok (s.val.drop i)
  | 0, i, h => by simp [flowTakeItems, List.drop_eq_nil_of_le (show s.val.length ≤ i by omega)]
  | n + 1, i, h => by
    have hi : i < s.val.length := by omega
    have hm : i + 1 ≤ Usize.max := by have := s.property; omega
    have hnext : (core.iter.traits.iterator.IteratorSliceIter T).next ⟨s, i⟩ =
        ok (some (s.val[i]'hi), ⟨s, i + 1⟩) := by
      show core.slice.iter.IteratorSliceIter.next _ = _
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos (by simpa [Slice.len_val] using hi)]
      rfl
    have ih := takeItems_slice s n (i + 1) (by omega)
    show (do
      let (o, s') ← (core.iter.traits.iterator.IteratorSliceIter T).next ⟨s, i⟩
      match o with
      | none => ok []
      | some x => do
        let r ← flowTakeItems (core.iter.traits.iterator.IteratorSliceIter T) n s'
        ok (x :: r)) = _
    rw [hnext, bind_tc_ok]
    show (do let r ← flowTakeItems (core.iter.traits.iterator.IteratorSliceIter T) n ⟨s, i + 1⟩
             ok (s.val[i]'hi :: r)) = _
    rw [ih, bind_tc_ok, List.drop_eq_getElem_cons hi]

theorem trimEnd_append (l : List Nat) (x : Nat) :
    trimEnd (l ++ [x]) = if blank x then trimEnd l else l ++ [x] := by
  unfold trimEnd
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  have : (x == 32 || x == 9) = blank x := rfl
  rw [this]
  cases blank x <;> simp

theorem rposition_trim (inst : core.ops.function.FnMut dirclient.trimmed_len.closure Std.U8 Bool)
    (hf : ∀ x, inst.call_mut () x = ok (!blank x.val, ())) (v : List Std.U8) :
    ∃ r, flowRposition inst v.reverse () = ok r ∧
      (match r with | none => 0 | some n => n + 1) = (trimEnd (nats v)).length ∧
      ∀ n, r = some n → n < v.length := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨none, by simp [flowRposition], by simp [trimEnd], by simp⟩
  | append_singleton w x ih =>
    obtain ⟨r, hr, hlen, hlt⟩ := ih
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [flowRposition, hf, bind_ok]
    have hn : nats (w ++ [x]) = nats w ++ [x.val] := by simp [nats]
    rw [hn, trimEnd_append]
    cases hb : blank x.val
    · refine ⟨some w.length, ?_, ?_, ?_⟩
      · show ok (some w.reverse.length) = _; simp
      · simp [nats]
      · intro n hn'; cases hn'; simp
    · refine ⟨r, ?_, hlen, fun n hn' => by have := hlt n hn'; simp; omega⟩
      show flowRposition inst w.reverse () = _
      exact hr

theorem trim_call (x : Std.U8) :
    dirclient.trimmed_len.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () x =
      ok (!blank x.val, ()) := by
  unfold dirclient.trimmed_len.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  have e : ∀ y : Std.U8, (x != y) = !decide (x.val = y.val) := by
    intro y; by_cases h : x = y
    · simp [h]
    · have : ¬ x.val = y.val := fun e => h (UScalar.eq_of_val_eq e)
      simp only [bne, beq_eq_false_iff_ne.mpr h, this, decide_false]
  simp only [blank, e]
  by_cases a : x.val = 32 <;> by_cases b : x.val = 9 <;> simp [a, b]

/-- `trimmed_len` is the length of the value less trailing OWS (RFC 9112 §5). -/
theorem trimmed_len_spec (v : Slice Std.U8) :
    dirclient.trimmed_len v ⦃ n => n.val = (trimEnd (nats v.val)).length ⦄ := by
  unfold dirclient.trimmed_len
  simp only [core.slice.Slice.iter, bind_ok,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition]
  rw [takeItems_slice v _ 0 (by omega), bind_ok, List.drop_zero]
  obtain ⟨r, hr, hlen, hlt⟩ := rposition_trim
    dirclient.trimmed_len.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool trim_call v.val
  rw [hr, bind_ok]
  have hmax := v.property
  cases r with
  | none => simp at hlen ⊢; omega
  | some n =>
    have hn := hlt n rfl
    simp only at hlen
    simp only [show n ≤ Usize.max by omega, _root_.dite_true]
    step*

/-! `version_prefix` -/

/-- The octets `HTTP/1.` and the minor versions `0` and `1`. -/
def versionOctet (i b : Nat) : Bool :=
  if i < 7 then decide (b = [72, 84, 84, 80, 47, 49, 46].getD i 0) else decide (b = 48 ∨ b = 49)

theorem version_byte_spec (i : Std.Usize) (b : Std.U8) :
    dirclient.version_byte i b = ok (versionOctet i.val b.val) := by
  unfold dirclient.version_byte
  simp only [lift, bind_ok, slice_get_usize, Array.val_to_slice, dirclient.VERSION_PREFIX]
  unfold versionOctet
  by_cases hi : i.val < 7
  · rw [if_pos hi]
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by
      omega
    rcases this with h | h | h | h | h | h | h <;>
      simp [h, Array.make, u8_val_iff]
  · rw [if_neg hi]
    rw [List.getElem?_eq_none (by simp [Array.make]; omega)]
    simp only [u8_val_iff]
    by_cases h48 : b.val = 48 <;> simp [h48]

theorem version_prefix_spec (v : Slice Std.U8) :
    dirclient.version_prefix v ⦃ r =>
      r = (decide (v.val.length ≤ 8) &&
        decide (∀ i (h : i < v.val.length), versionOctet i (v.val[i]'h).val = true)) ⦄ := by
  unfold dirclient.version_prefix
  simp only [lift, bind_ok]
  step*
  rename_i hle
  have h7 : dirclient.VERSION_PREFIX.to_slice.len.val = 7 := by
    simp [dirclient.VERSION_PREFIX, Array.make]
  have hl : v.val.length ≤ 8 := by
    have : ¬ v.len.val > i2.val := hle
    rw [i2_post] at this
    simp only [Slice.len_val, h7] at this ⊢
    have e : v.length = v.val.length := rfl
    omega
  simp only [hl, decide_true, Bool.true_and]
  unfold dirclient.version_prefix_loop
  apply loop.spec_decr_nat (fun (x : Bool × Std.Usize) => v.val.length - x.2.val)
    (fun x => x.2.val ≤ v.val.length ∧
      x.1 = decide (∀ j, j < x.2.val → versionOctet j (v.val.getD j 0#u8).val = true))
  · rintro ⟨same, idx⟩ ⟨hidx, hsame⟩
    unfold dirclient.version_prefix_loop.body
    simp only [Slice.len_val] at *
    split
    · rename_i hlt
      simp only [slice_get_usize, bind_ok, Slice.len_val] at hlt ⊢
      rw [List.getElem?_eq_getElem (by simpa using hlt)]
      simp only [version_byte_spec, bind_tc_ok]
      have hm : idx.val + 1 ≤ Usize.max := by have := v.property; scalar_tac
      step as ⟨i1, hi1⟩
      refine ⟨by simp at hlt; omega, ?_, by simp at hlt; omega⟩
      rw [hsame]
      simp only [hi1]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨ha, hb⟩ j hj
        rcases Nat.lt_or_ge j idx.val with h | h
        · exact ha j h
        · have : j = idx.val := by omega
          subst this
          rw [List.getD_eq_getElem _ _ (by simp at hlt; omega)]; exact hb
      · intro ha
        refine ⟨fun j hj => ha j (by omega), ?_⟩
        have := ha idx.val (by omega)
        rwa [List.getD_eq_getElem _ _ (by simp at hlt; omega)] at this
    · rename_i hge
      simp only [WP.spec_ok]
      rw [hsame]
      have : idx.val = v.val.length := by simp at hge; omega
      congr 1
      apply propext
      constructor
      · intro ha j hj
        have := ha j (by omega)
        rwa [List.getD_eq_getElem _ _ hj] at this
      · intro ha j hj
        rw [List.getD_eq_getElem _ _ (by omega)]; exact ha j (by omega)
  · refine ⟨by simp, ?_⟩
    simp

theorem versions_eq : versions = [[72, 84, 84, 80, 47, 49, 46, 48], [72, 84, 84, 80, 47, 49, 46, 49]] := by
  decide

def http10 : List Nat := [72, 84, 84, 80, 47, 49, 46, 48]
def http11 : List Nat := [72, 84, 84, 80, 47, 49, 46, 49]

theorem octet_of_10 (i : Nat) (hi : i < 8) (b : Nat) (h : b = http10.getD i 0) :
    versionOctet i b = true := by
  subst h; interval_cases i <;> decide
theorem octet_of_11 (i : Nat) (hi : i < 8) (b : Nat) (h : b = http11.getD i 0) :
    versionOctet i b = true := by
  subst h; interval_cases i <;> decide
theorem octet_low (i : Nat) (hi : i < 7) (b : Nat) (h : versionOctet i b = true) :
    b = http10.getD i 0 ∧ b = http11.getD i 0 := by
  unfold versionOctet at h
  rw [if_pos hi] at h
  simp only [decide_eq_true_eq] at h
  subst h; interval_cases i <;> decide
theorem octet_seven (b : Nat) (h : versionOctet 7 b = true) :
    b = http10.getD 7 0 ∨ b = http11.getD 7 0 := by
  unfold versionOctet at h
  simp only [show ¬ (7 : Nat) < 7 by omega, ite_false, decide_eq_true_eq] at h
  simpa [http10, http11] using h

theorem prefix_getD (l w : List Nat) :
    (l.isPrefixOf w = true) ↔ l.length ≤ w.length ∧ ∀ i, i < l.length → l.getD i 0 = w.getD i 0 := by
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_getElem]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]; exact h i hi
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    have := h i hi
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)] at this

/-- `version_prefix`'s test is `Spec.Http.statusLine`'s: the version read so far is a prefix of
`HTTP/1.0` or `HTTP/1.1`. -/
theorem version_any (l : List Nat) :
    versions.any (fun v => l.isPrefixOf v) =
      (decide (l.length ≤ 8) && decide (∀ i (h : i < l.length), versionOctet i l[i] = true)) := by
  rw [versions_eq, Bool.eq_iff_iff]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  change (l.isPrefixOf http10 = true ∨ l.isPrefixOf http11 = true) ↔ _
  rw [prefix_getD, prefix_getD]
  have h8 : http10.length = 8 := rfl
  have h8' : http11.length = 8 := rfl
  rw [h8, h8']
  constructor
  · rintro (⟨hl, h⟩ | ⟨hl, h⟩)
    · refine ⟨hl, fun i hi => octet_of_10 i (by omega) _ ?_⟩
      rw [← List.getD_eq_getElem l 0 hi]; exact h i hi
    · refine ⟨hl, fun i hi => octet_of_11 i (by omega) _ ?_⟩
      rw [← List.getD_eq_getElem l 0 hi]; exact h i hi
  · rintro ⟨hl, h⟩
    have hlow : ∀ i, i < l.length → i < 7 → l.getD i 0 = http10.getD i 0 ∧ l.getD i 0 = http11.getD i 0 :=
      fun i hi h7 => by
        have := h i hi
        rw [← List.getD_eq_getElem l 0 hi] at this
        exact octet_low i h7 _ this
    by_cases h7 : l.length ≤ 7
    · left; exact ⟨hl, fun i hi => (hlow i hi (by omega)).1⟩
    · have hs := h 7 (by omega)
      rw [← List.getD_eq_getElem l 0 (by omega)] at hs
      rcases octet_seven _ hs with e | e
      · left
        refine ⟨hl, fun i hi => ?_⟩
        by_cases hi7 : i < 7
        · exact (hlow i hi hi7).1
        · have : i = 7 := by omega
          subst this; exact e
      · right
        refine ⟨hl, fun i hi => ?_⟩
        by_cases hi7 : i < 7
        · exact (hlow i hi hi7).2
        · have : i = 7 := by omega
          subst this; exact e

/-! Comparisons -/

theorem u8_eq_ok (x y : Std.U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := by
  simp [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.eq]

theorem nats_inj {a b : List Std.U8} : nats a = nats b ↔ a = b := by
  constructor
  · intro h
    exact List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h
  · rintro rfl; rfl

theorem listEq_u8 : ∀ a b : List Std.U8,
    stdModel.listEq core.cmp.PartialEqU8 a b = ok (decide (a = b))
  | [], [] => by simp [stdModel.listEq]
  | [], _ :: _ => by simp [stdModel.listEq]
  | _ :: _, [] => by simp [stdModel.listEq]
  | x :: a, y :: b => by
    simp only [stdModel.listEq, u8_eq_ok, bind_ok, List.cons.injEq]
    by_cases h : x = y
    · simp [h, listEq_u8 a b]
    · simp [h]

theorem flowListEq_u8 : ∀ a b : List Std.U8,
    flowListEq core.cmp.PartialEqU8 a b = ok (decide (a = b))
  | [], [] => by simp [flowListEq]
  | [], _ :: _ => by simp [flowListEq]
  | _ :: _, [] => by simp [flowListEq]
  | x :: a, y :: b => by
    simp only [flowListEq, u8_eq_ok, bind_ok, List.cons.injEq]
    by_cases h : x = y
    · simp [h, flowListEq_u8 a b]
    · simp [h]

theorem slice_ne_array {N : Std.Usize} (s : Slice Std.U8) (a : Array Std.U8 N) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray N core.cmp.PartialEqU8) s a =
      ok (decide (nats s.val ≠ nats a.val)) := by
  simp only [core.cmp.impls.PartialEqShared.ne, Slice.Insts.CoreCmpPartialEqArray,
    Slice.Insts.CoreCmpPartialEqArray.ne]
  split
  · simp [listEq_u8, nats_inj]
  · rename_i h
    have : nats s.val ≠ nats a.val := fun e => h (by simpa [nats] using congrArg List.length e)
    simp [this]

theorem slice_eq_array {N : Std.Usize} (s : Slice Std.U8) (a : Array Std.U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a =
      ok (decide (nats s.val = nats a.val)) := by
  simp only [Slice.Insts.CoreCmpPartialEqArray.eq]
  split
  · simp [flowListEq_u8, nats_inj]
  · rename_i h
    have : nats s.val ≠ nats a.val := fun e => h (by simpa [nats] using congrArg List.length e)
    simp [this]

theorem option_ne (o : Option Std.U8) (y : Std.U8) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8) o (some y) =
      ok (decide (o ≠ some y)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.option.Option.Insts.CoreCmpPartialEqOption,
    core.cmp.PartialEq.ne.default]
  cases o with
  | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some x => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, u8_val_iff]

/-! `status_line` -/

/-- The status line from the status code on, as `status_line` reads it (verbatim). -/
def statusTail (digits : Slice Std.U8) (o1 : Option Std.U8) (cursor2 : dirclient.Cursor) :
  Result ((core.result.Result (dirclient.Step (Std.U16 × Std.Usize ×
    Std.Usize)) dirclient.HeadError) × dirclient.Cursor)
  := do
  let r ←
    core.array.TryFromArrayCopySlice.try_from 3#usize
      core.marker.CopyU8 digits
  let r1 ←
    core.result.Result.map_err
      dirclient.status_line.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorHeadError
      r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← Array.index_usize val 0#usize
    let b4 ← Array.index_usize val 1#usize
    let c ← Array.index_usize val 2#usize
    let i1 ← a - 48#u8
    let i2 ← lift (core.convert.num.FromU16U8.from i1)
    let i3 ← i2 * 100#u16
    let i4 ← b4 - 48#u8
    let i5 ← lift (core.convert.num.FromU16U8.from i4)
    let i6 ← i5 * 10#u16
    let i7 ← i3 + i6
    let i8 ← c - 48#u8
    let i9 ← lift (core.convert.num.FromU16U8.from i8)
    let status ← i7 + i9
    match o1 with
    | none =>
      let (r2, cursor3) ← dirclient.Cursor.newline cursor2
      match r2 with
      | core.result.Result.Ok s =>
        match s with
        | dirclient.Step.Done _ =>
          ok (core.result.Result.Ok (dirclient.Step.Done (status,
            cursor2.at, cursor2.at)), cursor3)
        | dirclient.Step.Partial =>
          ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
      | core.result.Result.Err _ =>
        ok (core.result.Result.Err dirclient.HeadError.Reason, cursor3)
    | some i10 =>
      match i10 with
      | 32#uscalar =>
        let start ← cursor2.at + 1#usize
        let (_, cursor3) ←
          dirclient.Cursor.take_text { cursor2 with «at» := start }
        let (r2, cursor4) ← dirclient.Cursor.newline cursor3
        match r2 with
        | core.result.Result.Ok s =>
          match s with
          | dirclient.Step.Done _ =>
            ok (core.result.Result.Ok (dirclient.Step.Done (status,
              start, cursor3.at)), cursor4)
          | dirclient.Step.Partial =>
            ok (core.result.Result.Ok dirclient.Step.Partial, cursor4)
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err dirclient.HeadError.Reason,
            cursor4)
      | 13#uscalar =>
        let (r2, cursor3) ← dirclient.Cursor.newline cursor2
        match r2 with
        | core.result.Result.Ok s =>
          match s with
          | dirclient.Step.Done _ =>
            ok (core.result.Result.Ok (dirclient.Step.Done (status,
              cursor2.at, cursor2.at)), cursor3)
          | dirclient.Step.Partial =>
            ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err dirclient.HeadError.Reason,
            cursor3)
      | 10#uscalar =>
        let (r2, cursor3) ← dirclient.Cursor.newline cursor2
        match r2 with
        | core.result.Result.Ok s =>
          match s with
          | dirclient.Step.Done _ =>
            ok (core.result.Result.Ok (dirclient.Step.Done (status,
              cursor2.at, cursor2.at)), cursor3)
          | dirclient.Step.Partial =>
            ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err dirclient.HeadError.Reason,
            cursor3)
      | _ =>
        ok (core.result.Result.Err dirclient.HeadError.Status, cursor2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (dirclient.Step (Std.U16 × Std.Usize × Std.Usize))
        (core.convert.FromSame dirclient.HeadError) residual
    ok (r2, cursor2)
  

/-- The status line after an accepted version, as `status_line` reads it (verbatim). -/
def statusBody (cursor1 : dirclient.Cursor) (o : Option Std.U8) :
  Result ((core.result.Result (dirclient.Step (Std.U16 × Std.Usize ×
    Std.Usize)) dirclient.HeadError) × dirclient.Cursor)
  := do
  let b2 ←
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
      core.cmp.PartialEqU8) o (some 32#u8)
  if b2
  then ok (core.result.Result.Err dirclient.HeadError.Version, cursor1)
  else
    let i ← cursor1.at + 1#usize
    let (digits, cursor2) ←
      dirclient.Cursor.take_digits { cursor1 with «at» := i }
    let o1 ← dirclient.Cursor.peek cursor2
    let b3 := core.option.Option.is_none o1
    if b3
    then
      let i1 := Slice.len digits
      if i1 < 3#usize
      then ok (core.result.Result.Ok dirclient.Step.Partial, cursor2)
      else
        let r ←
          core.array.TryFromArrayCopySlice.try_from 3#usize
            core.marker.CopyU8 digits
        let r1 ←
          core.result.Result.map_err
            dirclient.status_line.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorHeadError
            r ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let a ← Array.index_usize val 0#usize
          let b4 ← Array.index_usize val 1#usize
          let c ← Array.index_usize val 2#usize
          let i2 ← a - 48#u8
          let i3 ← lift (core.convert.num.FromU16U8.from i2)
          let i4 ← i3 * 100#u16
          let i5 ← b4 - 48#u8
          let i6 ← lift (core.convert.num.FromU16U8.from i5)
          let i7 ← i6 * 10#u16
          let i8 ← i4 + i7
          let i9 ← c - 48#u8
          let i10 ← lift (core.convert.num.FromU16U8.from i9)
          let status ← i8 + i10
          match o1 with
          | none =>
            let (r2, cursor3) ← dirclient.Cursor.newline cursor2
            match r2 with
            | core.result.Result.Ok s =>
              match s with
              | dirclient.Step.Done _ =>
                ok (core.result.Result.Ok (dirclient.Step.Done (status,
                  cursor2.at, cursor2.at)), cursor3)
              | dirclient.Step.Partial =>
                ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err dirclient.HeadError.Reason,
                cursor3)
          | some i11 =>
            match i11 with
            | 32#uscalar =>
              let start ← cursor2.at + 1#usize
              let (_, cursor3) ←
                dirclient.Cursor.take_text { cursor2 with «at» := start }
              let (r2, cursor4) ← dirclient.Cursor.newline cursor3
              match r2 with
              | core.result.Result.Ok s =>
                match s with
                | dirclient.Step.Done _ =>
                  ok (core.result.Result.Ok (dirclient.Step.Done (status,
                    start, cursor3.at)), cursor4)
                | dirclient.Step.Partial =>
                  ok (core.result.Result.Ok dirclient.Step.Partial,
                    cursor4)
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err dirclient.HeadError.Reason,
                  cursor4)
            | 13#uscalar =>
              let (r2, cursor3) ← dirclient.Cursor.newline cursor2
              match r2 with
              | core.result.Result.Ok s =>
                match s with
                | dirclient.Step.Done _ =>
                  ok (core.result.Result.Ok (dirclient.Step.Done (status,
                    cursor2.at, cursor2.at)), cursor3)
                | dirclient.Step.Partial =>
                  ok (core.result.Result.Ok dirclient.Step.Partial,
                    cursor3)
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err dirclient.HeadError.Reason,
                  cursor3)
            | 10#uscalar =>
              let (r2, cursor3) ← dirclient.Cursor.newline cursor2
              match r2 with
              | core.result.Result.Ok s =>
                match s with
                | dirclient.Step.Done _ =>
                  ok (core.result.Result.Ok (dirclient.Step.Done (status,
                    cursor2.at, cursor2.at)), cursor3)
                | dirclient.Step.Partial =>
                  ok (core.result.Result.Ok dirclient.Step.Partial,
                    cursor3)
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err dirclient.HeadError.Reason,
                  cursor3)
            | _ =>
              ok (core.result.Result.Err dirclient.HeadError.Status,
                cursor2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (dirclient.Step (Std.U16 × Std.Usize × Std.Usize))
              (core.convert.FromSame dirclient.HeadError) residual
          ok (r2, cursor2)
    else
      let r ←
        core.array.TryFromArrayCopySlice.try_from 3#usize
          core.marker.CopyU8 digits
      let r1 ←
        core.result.Result.map_err
          dirclient.status_line.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorHeadError
          r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.index_usize val 0#usize
        let b4 ← Array.index_usize val 1#usize
        let c ← Array.index_usize val 2#usize
        let i1 ← a - 48#u8
        let i2 ← lift (core.convert.num.FromU16U8.from i1)
        let i3 ← i2 * 100#u16
        let i4 ← b4 - 48#u8
        let i5 ← lift (core.convert.num.FromU16U8.from i4)
        let i6 ← i5 * 10#u16
        let i7 ← i3 + i6
        let i8 ← c - 48#u8
        let i9 ← lift (core.convert.num.FromU16U8.from i8)
        let status ← i7 + i9
        match o1 with
        | none =>
          let (r2, cursor3) ← dirclient.Cursor.newline cursor2
          match r2 with
          | core.result.Result.Ok s =>
            match s with
            | dirclient.Step.Done _ =>
              ok (core.result.Result.Ok (dirclient.Step.Done (status,
                cursor2.at, cursor2.at)), cursor3)
            | dirclient.Step.Partial =>
              ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err dirclient.HeadError.Reason, cursor3)
        | some i10 =>
          match i10 with
          | 32#uscalar =>
            let start ← cursor2.at + 1#usize
            let (_, cursor3) ←
              dirclient.Cursor.take_text { cursor2 with «at» := start }
            let (r2, cursor4) ← dirclient.Cursor.newline cursor3
            match r2 with
            | core.result.Result.Ok s =>
              match s with
              | dirclient.Step.Done _ =>
                ok (core.result.Result.Ok (dirclient.Step.Done (status,
                  start, cursor3.at)), cursor4)
              | dirclient.Step.Partial =>
                ok (core.result.Result.Ok dirclient.Step.Partial, cursor4)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err dirclient.HeadError.Reason,
                cursor4)
          | 13#uscalar =>
            let (r2, cursor3) ← dirclient.Cursor.newline cursor2
            match r2 with
            | core.result.Result.Ok s =>
              match s with
              | dirclient.Step.Done _ =>
                ok (core.result.Result.Ok (dirclient.Step.Done (status,
                  cursor2.at, cursor2.at)), cursor3)
              | dirclient.Step.Partial =>
                ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err dirclient.HeadError.Reason,
                cursor3)
          | 10#uscalar =>
            let (r2, cursor3) ← dirclient.Cursor.newline cursor2
            match r2 with
            | core.result.Result.Ok s =>
              match s with
              | dirclient.Step.Done _ =>
                ok (core.result.Result.Ok (dirclient.Step.Done (status,
                  cursor2.at, cursor2.at)), cursor3)
              | dirclient.Step.Partial =>
                ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err dirclient.HeadError.Reason,
                cursor3)
          | _ =>
            ok (core.result.Result.Err dirclient.HeadError.Status, cursor2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (dirclient.Step (Std.U16 × Std.Usize × Std.Usize))
            (core.convert.FromSame dirclient.HeadError) residual
        ok (r2, cursor2)
  

theorem statusBody_eq (cursor1 : dirclient.Cursor) (o : Option Std.U8) :
    statusBody cursor1 o = (do
      let b2 ← core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8) o (some 32#u8)
      if b2 then ok (core.result.Result.Err dirclient.HeadError.Version, cursor1)
      else do
        let i ← cursor1.at + 1#usize
        let (digits, cursor2) ← dirclient.Cursor.take_digits { cursor1 with «at» := i }
        let o1 ← dirclient.Cursor.peek cursor2
        if core.option.Option.is_none o1 then
          if Slice.len digits < 3#usize then ok (core.result.Result.Ok dirclient.Step.Partial, cursor2)
          else statusTail digits o1 cursor2
        else statusTail digits o1 cursor2) := rfl

theorem status_line_eq (cursor : dirclient.Cursor) :
    dirclient.status_line cursor = (do
      let (version, cursor1) ← dirclient.Cursor.take_version cursor
      let o ← dirclient.Cursor.peek cursor1
      if core.option.Option.is_none o then do
        let b1 ← dirclient.version_prefix version
        if b1 then ok (core.result.Result.Ok dirclient.Step.Partial, cursor1)
        else ok (core.result.Result.Err dirclient.HeadError.Version, cursor1)
      else do
        let b1 ← core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray
            8#usize core.cmp.PartialEqU8) version
            (Array.make 8#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 48#u8])
        if b1 then do
          let b2 ← core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray
              8#usize core.cmp.PartialEqU8) version
              (Array.make 8#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8])
          if b2 then ok (core.result.Result.Err dirclient.HeadError.Version, cursor1)
          else statusBody cursor1 o
        else statusBody cursor1 o) := rfl

/-! Relating results -/

/-- The Rust error for each refusal of the specification. -/
def toErr : HeadError → dirclient.HeadError
  | .version => .Version
  | .status => .Status
  | .reason => .Reason
  | .headerName => .HeaderName
  | .headerValue => .HeaderValue
  | .newLine => .NewLine
  | .tooManyHeaders => .TooManyHeaders
  | .tooLong => .TooLong

/-- The octets of `bytes` from `s` to `e`. -/
def piece (bytes : Slice Std.U8) (s e : Nat) : List Nat := nats ((bytes.val.drop s).take (e - s))

theorem ahead_length (c : dirclient.Cursor) : (ahead c).length = c.bytes.val.length - c.at.val := by
  simp [ahead, nats]

theorem within_of_ahead (c : dirclient.Cursor) (n : Nat) (h : n ≤ (ahead c).length)
    (hw : Within c) (a : Std.Usize) (ha : a.val = c.at.val + n) : Within { c with «at» := a } := by
  rw [ahead_length] at h
  have hw' : c.at.val ≤ c.bytes.val.length := hw
  show a.val ≤ c.bytes.val.length
  omega

/-- `newline` with the cursor it leaves. -/
theorem newline_cases (c : dirclient.Cursor) (hw : Within c) :
    dirclient.Cursor.newline c ⦃ r c' =>
      match lineEnd (ahead c) with
      | .ends n => r = .Ok (.Done ()) ∧ c'.bytes = c.bytes ∧ Within c' ∧
          ahead c' = (ahead c).drop n ∧ c'.at.val = c.at.val + n
      | .more => r = .Ok .Partial
      | .bad => r = .Err .NewLine ⦄ := by
  have h := newline_spec c
  apply WP.spec_mono h
  rintro ⟨r, c'⟩ hc
  split
  · rename_i n hn
    rw [hn] at hc
    obtain ⟨hr, hc', ha⟩ := hc
    have hle := (lineEnd_ends _ n hn).2
    refine ⟨hr, by rw [hc'], ?_, ?_, ha⟩
    · rw [hc']; exact within_of_ahead c n hle hw c'.at ha
    · rw [hc']; exact ahead_move c c'.at n ha
  · rename_i hn; rw [hn] at hc; exact hc.1
  · rename_i hn; rw [hn] at hc; exact hc.1

theorem piece_takeWhile (c : dirclient.Cursor) (p : Nat → Bool) (e : Nat)
    (he : e = c.at.val + ((ahead c).takeWhile p).length) :
    piece c.bytes c.at.val e = (ahead c).takeWhile p := by
  unfold piece
  rw [he, Nat.add_sub_cancel_left]
  show List.map (fun x : Std.U8 => x.val) (List.take _ _) = _
  rw [List.map_take]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix p)).symm

theorem piece_self (bytes : Slice Std.U8) (s : Nat) : piece bytes s s = [] := by
  simp [piece]

/-- How a Rust status-line result matches the specification's. -/
def SRel (bytes : Slice Std.U8) (sp : Read (Nat × List Nat))
    (r : core.result.Result (dirclient.Step (Std.U16 × Std.Usize × Std.Usize)) dirclient.HeadError)
    (c' : dirclient.Cursor) : Prop :=
  match sp with
  | .more => r = .Ok .Partial
  | .error e => r = .Err (toErr e)
  | .done (st, reason) rest => ∃ st' s e, r = .Ok (.Done (st', s, e)) ∧ st'.val = st ∧
      s.val ≤ e.val ∧ e.val ≤ bytes.val.length ∧ piece bytes s.val e.val = reason ∧
      c'.bytes = bytes ∧ Within c' ∧ ahead c' = rest

/-- `statusLine` after three digits or more. -/
def tailRead (code rest : List Nat) : Read (Nat × List Nat) :=
  if code.length ≠ 3 then .error .status
  else
    let status := digits3 code
    match rest with
    | [] => .more
    | b :: after =>
      if b = 32 then
        let (reason, after) := span fieldText after
        match endLine after .reason with
        | .done () rest => .done (status, reason) rest
        | .more => .more
        | .error e => .error e
      else if b = 13 ∨ b = 10 then
        match endLine rest .reason with
        | .done () rest => .done (status, []) rest
        | .more => .more
        | .error e => .error e
      else .error .status

/-- The line terminator that ends a status line, and the status line read. -/
theorem nl_status (c : dirclient.Cursor) (hw : Within c) (st : Std.U16) (s e : Std.Usize)
    (n : Nat) (reason : List Nat) (hst : st.val = n) (hse : s.val ≤ e.val)
    (he : e.val ≤ c.bytes.val.length) (hp : piece c.bytes s.val e.val = reason) :
    (do
      let (r2, cursor3) ← dirclient.Cursor.newline c
      match r2 with
      | core.result.Result.Ok s' =>
        match s' with
        | dirclient.Step.Done _ =>
          ok (core.result.Result.Ok (dirclient.Step.Done (st, s, e)), cursor3)
        | dirclient.Step.Partial => ok (core.result.Result.Ok dirclient.Step.Partial, cursor3)
      | core.result.Result.Err _ => ok (core.result.Result.Err dirclient.HeadError.Reason, cursor3))
      ⦃ r c' => SRel c.bytes (match endLine (ahead c) .reason with
        | .done () rest => .done (n, reason) rest
        | .more => .more
        | .error e => .error e) r c' ⦄ := by
  apply WP.spec_bind (newline_cases c hw)
  rintro ⟨r2, c3⟩ h
  unfold endLine
  cases hk : lineEnd (ahead c) with
  | ends k =>
    simp only [hk] at h
    obtain ⟨rfl, hb, hw3, ha, _⟩ := h
    have : SRel c.bytes (.done (n, reason) ((ahead c).drop k))
        (core.result.Result.Ok (dirclient.Step.Done (st, s, e))) c3 :=
      ⟨st, s, e, rfl, hst, hse, he, hp, hb, hw3, ha⟩
    simpa using this
  | more =>
    simp only [hk] at h
    subst h
    simp [SRel]
  | bad =>
    simp only [hk] at h
    subst h
    simp [SRel, toErr]

theorem statusTail_spec (digits : Slice Std.U8) (c : dirclient.Cursor) (hw : Within c)
    (hd : ∀ x ∈ nats digits.val, isDigit x = true) :
    statusTail digits c.bytes.val[c.at.val]? c ⦃ r c' =>
      SRel c.bytes (tailRead (nats digits.val) (ahead c)) r c' ⦄ := by
  unfold statusTail
  simp only [core.array.TryFromArrayCopySlice.try_from]
  split
  · rename_i hl
    simp only [bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    have h3 : digits.val.length = 3 := by simpa using hl
    obtain ⟨a, b, d, hdig⟩ : ∃ a b d, digits.val = [a, b, d] := by
      match hm : digits.val, h3 with
      | [a, b, d], _ => exact ⟨a, b, d, rfl⟩
    rw [hdig] at hd
    simp only [nats, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ⟨hd0, hd1⟩⟩ := hd
    step as ⟨x0, hx0⟩
    step as ⟨x1, hx1⟩
    step as ⟨x2, hx2⟩
    simp only [Array.from_val, hdig] at hx0 hx1 hx2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx0 hx1 hx2
    subst hx0 hx1 hx2
    simp only [lift, bind_ok]
    step as ⟨i1, hi1⟩
    have e1 := core.convert.num.FromU16U8.from_val_eq i1
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e4 := core.convert.num.FromU16U8.from_val_eq i4
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    have e8 := core.convert.num.FromU16U8.from_val_eq i8
    step as ⟨st, hst⟩
    have hstv : st.val = digits3 (nats digits.val) := by
      simp only [hdig, digits3, nats, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      omega
    clear hst hi7 hi6 hi3 e1 e4 e8 hi1 hi4 hi8
    have hlen : (nats digits.val).length = 3 := by simp [nats, h3]
    unfold tailRead
    rw [if_neg (by omega)]
    split
    · rename_i hg
      rw [show ahead c = [] from drop_nil_of_get hg]
      have h := nl_status c hw st c.at c.at _ [] hstv (le_refl _) hw (piece_self _ _)
      rw [show ahead c = [] from drop_nil_of_get hg] at h
      exact h
    · rename_i x hg
      rw [show ahead c = _ from drop_cons_of_get hg]
      have hlt : c.at.val < c.bytes.val.length := (List.getElem?_eq_some_iff.mp hg).1
      have hmax := c.bytes.property
      have hc : ahead c = _ := drop_cons_of_get hg
      split
      · rename_i hg'
        simp only [u8_lit, ite_true, show (32 : Nat) = 32 from rfl, span]
        step as ⟨start, hstart⟩
        have hws : Within { c with «at» := start } := by
          show start.val ≤ c.bytes.val.length; omega
        apply WP.spec_bind (take_text_spec _ hws)
        rintro ⟨txt, c3⟩ ⟨htxt, hb3, hw3, ha3, hat3⟩
        dsimp only at hb3 hat3
        have hafter : ahead { c with «at» := start } = nats (c.bytes.val.drop (c.at.val + 1)) := by
          rw [ahead_move c start 1 hstart, hc]; rfl
        rw [hafter] at ha3 hat3
        have hse : start.val ≤ c3.at.val := by rw [hat3]; omega
        have he : c3.at.val ≤ c.bytes.val.length := by rw [← hb3]; exact hw3
        have hp : piece c.bytes start.val c3.at.val =
            (nats (c.bytes.val.drop (c.at.val + 1))).takeWhile fieldText := by
          have := piece_takeWhile { c with «at» := start } fieldText c3.at.val
            (by rw [hat3, hafter])
          rw [hafter] at this; exact this
        have key := nl_status c3 hw3 st start c3.at _
          ((nats (c.bytes.val.drop (c.at.val + 1))).takeWhile fieldText) hstv hse
          (by rw [hb3]; try exact he) (by rw [hb3]; try exact hp)
        rw [ha3, hb3] at key
        rw [if_pos (by decide)]
        exact key
      · rename_i hg'
        simp only [u8_lit]
        have key := nl_status c hw st c.at c.at _ [] hstv (le_refl _) hw (piece_self _ _)
        rw [hc] at key
        rw [if_neg (by decide), if_pos (by decide)]
        exact key
      · rename_i hg'
        simp only [u8_lit]
        have key := nl_status c hw st c.at c.at _ [] hstv (le_refl _) hw (piece_self _ _)
        rw [hc] at key
        rw [if_neg (by decide), if_pos (by decide)]
        exact key
      · rename_i n32 n13 n10
        have h32 : x.val ≠ 32 := val_ne_of_ne (by decide) n32
        have h13 : x.val ≠ 13 := val_ne_of_ne (by decide) n13
        have h10 : x.val ≠ 10 := val_ne_of_ne (by decide) n10
        simp [WP.spec_ok, SRel, h32, h13, h10, toErr]
  · rename_i hl
    simp only [bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      dirclient.status_line.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorHeadError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    have hlen : (nats digits.val).length ≠ 3 := by simpa [nats] using hl
    unfold tailRead
    rw [if_pos hlen]
    simp [WP.spec_ok, SRel, toErr]

/-- `version_prefix` is `statusLine`'s test for a version cut short. -/
theorem version_prefix_any (v : Slice Std.U8) :
    dirclient.version_prefix v ⦃ r => r = versions.any (fun w => (nats v.val).isPrefixOf w) ⦄ := by
  apply WP.spec_mono (version_prefix_spec v)
  intro r hr
  rw [hr, version_any]
  simp only [nats, List.length_map, List.getElem_map]

theorem statusLine_parts (l : List Nat) : statusLine l =
    let version := l.takeWhile versionChar
    let rest := l.dropWhile versionChar
    if rest = [] then (if versions.any (fun v => version.isPrefixOf v) then .more else .error .version)
    else if !(versions.contains version) then .error .version
    else match rest with
      | [] => .error .version
      | s :: after =>
        if s ≠ 32 then .error .version
        else if after.dropWhile isDigit = [] ∧ (after.takeWhile isDigit).length < 3 then .more
        else tailRead (after.takeWhile isDigit) (after.dropWhile isDigit) := by
  unfold statusLine tailRead span versionChar
  rfl

theorem nats_http10 :
    nats (Array.make 8#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 48#u8]).val = http10 := rfl
theorem nats_http11 :
    nats (Array.make 8#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8]).val = http11 := rfl

theorem versions_contains (v : List Nat) : versions.contains v = (decide (v = http10) || decide (v = http11)) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, versions_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true]
  exact ⟨fun h => h.imp (fun e => decide_eq_true e) (fun e => decide_eq_true e),
    fun h => h.imp of_decide_eq_true of_decide_eq_true⟩

theorem all_takeWhile (p : Nat → Bool) (l : List Nat) : ∀ x ∈ l.takeWhile p, p x = true :=
  fun x hx => List.all_eq_true.mp List.all_takeWhile x hx

theorem statusBody_spec (c1 : dirclient.Cursor) (hw1 : Within c1) (x : Std.U8)
    (hg : c1.bytes.val[c1.at.val]? = some x) :
    statusBody c1 (some x) ⦃ r c' => SRel c1.bytes
      (if x.val ≠ 32 then .error .version
      else if (nats (c1.bytes.val.drop (c1.at.val + 1))).dropWhile isDigit = [] ∧
          ((nats (c1.bytes.val.drop (c1.at.val + 1))).takeWhile isDigit).length < 3 then .more
      else tailRead ((nats (c1.bytes.val.drop (c1.at.val + 1))).takeWhile isDigit)
        ((nats (c1.bytes.val.drop (c1.at.val + 1))).dropWhile isDigit)) r c' ⦄ := by
  have hlt : c1.at.val < c1.bytes.val.length := (List.getElem?_eq_some_iff.mp hg).1
  have hmax := c1.bytes.property
  rw [statusBody_eq, option_ne]
  simp only [bind_ok]
  by_cases hx : x.val = 32
  · have hx' : x = 32#u8 := UScalar.eq_of_val_eq hx
    simp only [hx', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    rw [if_neg (by decide)]
    step as ⟨i, hi⟩
    have hwi : Within { c1 with «at» := i } := by show i.val ≤ c1.bytes.val.length; omega
    step with take_digits_spec as ⟨digits, c2, hdg, hT⟩
    obtain ⟨hb2, hw2, ha2, hat2⟩ := hT
    have hc1 : ahead c1 = _ := drop_cons_of_get hg
    have hafter : ahead { c1 with «at» := i } = nats (c1.bytes.val.drop (c1.at.val + 1)) := by
      rw [ahead_move c1 i 1 hi, hc1]; rfl
    rw [hafter] at hdg ha2
    rw [← hdg, ← ha2]
    have hd : ∀ y ∈ nats digits.val, isDigit y = true := by
      rw [hdg]; exact all_takeWhile _ _
    have key := statusTail_spec digits c2 hw2 hd
    dsimp only at hb2
    simp only [peek_eq, bind_ok]
    cases hg2 : c2.bytes.val[c2.at.val]? with
    | none =>
      rw [hg2, hb2] at key
      rw [show ahead c2 = [] from drop_nil_of_get hg2] at key ⊢
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true, true_and, Slice.len_val]
      have hl : (nats digits.val).length = digits.val.length := by simp [nats]
      by_cases h3 : digits.val.length < 3
      · simp only [show digits.len < 3#usize from by scalar_tac, ite_true, hl, h3, WP.spec_ok, SRel]
        rfl
      · simp only [show ¬ digits.len < 3#usize from by scalar_tac, ite_false, hl, h3]
        exact key
    | some y =>
      rw [hg2, hb2] at key
      rw [show ahead c2 = _ from drop_cons_of_get hg2] at key ⊢
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
        reduceCtorEq, false_and]
      exact key
  · have hx' : x ≠ 32#u8 := fun e => hx (by rw [e]; rfl)
    simp only [ne_eq, Option.some.injEq, hx', not_false_eq_true, decide_true, ite_true, hx]
    simp [WP.spec_ok, SRel, toErr]

/-- `status_line` reads the status line as `Spec.Http.statusLine` does (RFC 9112 §4): the same
refusals, `Partial` exactly when the specification asks for more octets, and on success the
status code, the span of the reason phrase and the cursor after the line terminator. -/
theorem status_line_spec (c : dirclient.Cursor) (hw : Within c) :
    dirclient.status_line c ⦃ r c' => SRel c.bytes (statusLine (ahead c)) r c' ⦄ := by
  rw [status_line_eq, statusLine_parts]
  step with take_version_spec as ⟨version, c1, hv, hT⟩
  obtain ⟨hb1, hw1, ha1, hat1⟩ := hT
  simp only [peek_eq, bind_ok]
  rw [← hv, ← ha1, ← hb1]
  have hmax := c1.bytes.property
  cases hg : c1.bytes.val[c1.at.val]? with
  | none =>
    rw [show ahead c1 = [] from drop_nil_of_get hg]
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
    step with version_prefix_any as ⟨b1, hb⟩
    rw [hb]
    split <;> simp_all [WP.spec_ok, SRel, toErr]
  | some x =>
    have hc : ahead c1 = _ := drop_cons_of_get hg
    have hlt : c1.at.val < c1.bytes.val.length := (List.getElem?_eq_some_iff.mp hg).1
    rw [hc]
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
      reduceCtorEq, List.cons_ne_nil, versions_contains, slice_ne_array, nats_http10, nats_http11,
      bind_ok]
    by_cases h10 : nats version.val = http10
    · have h11 : nats version.val ≠ http11 := by rw [h10]; decide
      simp only [h10, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
        decide_true, Bool.true_or, Bool.not_true]
      exact statusBody_spec c1 hw1 x hg
    · by_cases h11 : nats version.val = http11
      · simp only [h10, h11, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
          decide_true, Bool.or_true, Bool.not_true, not_false_eq_true, ite_true]
        exact statusBody_spec c1 hw1 x hg
      · simp only [h10, h11, ne_eq, not_false_eq_true, decide_true, decide_false, ite_true,
          Bool.or_false, Bool.not_false, WP.spec_ok, SRel, toErr]
        rfl

/-! `header` -/

/-- How a Rust field-line result matches the specification's. -/
def HRel (bytes : Slice Std.U8) (sp : Read (List Nat × List Nat))
    (r : core.result.Result (dirclient.Step ((Slice Std.U8) × Std.Usize × Std.Usize))
      dirclient.HeadError)
    (c' : dirclient.Cursor) : Prop :=
  match sp with
  | .more => r = .Ok .Partial
  | .error e => r = .Err (toErr e)
  | .done (nam, value) rest => ∃ nm s e, r = .Ok (.Done (nm, s, e)) ∧ nats nm.val = nam ∧
      s.val ≤ e.val ∧ e.val ≤ bytes.val.length ∧ piece bytes s.val e.val = value ∧
      c'.bytes = bytes ∧ Within c' ∧ ahead c' = rest

theorem nl_header (c : dirclient.Cursor) (hw : Within c) (nm : Slice Std.U8) (s e : Std.Usize)
    (nam value : List Nat) (hn : nats nm.val = nam) (hse : s.val ≤ e.val)
    (he : e.val ≤ c.bytes.val.length) (hp : piece c.bytes s.val e.val = value) :
    (do
      let (r, cursor4) ← dirclient.Cursor.newline c
      match r with
      | core.result.Result.Ok s1 =>
        match s1 with
        | dirclient.Step.Done _ =>
          ok (core.result.Result.Ok (dirclient.Step.Done (nm, s, e)), cursor4)
        | dirclient.Step.Partial => ok (core.result.Result.Ok dirclient.Step.Partial, cursor4)
      | core.result.Result.Err _ =>
        ok (core.result.Result.Err dirclient.HeadError.HeaderValue, cursor4))
      ⦃ r c' => HRel c.bytes (match endLine (ahead c) .headerValue with
        | .done () rest => .done (nam, value) rest
        | .more => .more
        | .error e => .error e) r c' ⦄ := by
  apply WP.spec_bind (newline_cases c hw)
  rintro ⟨r2, c3⟩ h
  unfold endLine
  cases hk : lineEnd (ahead c) with
  | ends k =>
    simp only [hk] at h
    obtain ⟨rfl, hb, hw3, ha, _⟩ := h
    have : HRel c.bytes (.done (nam, value) ((ahead c).drop k))
        (core.result.Result.Ok (dirclient.Step.Done (nm, s, e))) c3 :=
      ⟨nm, s, e, rfl, hn, hse, he, hp, hb, hw3, ha⟩
    simpa using this
  | more =>
    simp only [hk] at h
    subst h
    simp [HRel]
  | bad =>
    simp only [hk] at h
    subst h
    simp [HRel, toErr]

theorem trimEnd_prefix (v : List Nat) : v.take (trimEnd v).length = trimEnd v := by
  have h : (trimEnd v) <+: v := by
    unfold trimEnd
    refine ⟨(v.reverse.takeWhile (fun b => b == 32 || b == 9)).reverse, ?_⟩
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  exact (List.prefix_iff_eq_take.mp h).symm

theorem take_takeWhile (p : Nat → Bool) (l : List Nat) (k : Nat) (hk : k ≤ (l.takeWhile p).length) :
    l.take k = (l.takeWhile p).take k := by
  conv => lhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]
  exact List.take_append_of_le_length hk

theorem fieldLineRead_parts (l : List Nat) : fieldLineRead l =
    match l.dropWhile tchar with
    | [] => .more
    | c :: rest =>
      if c = 0x3a ∧ l.takeWhile tchar ≠ [] then
        match endLine ((rest.dropWhile blank).dropWhile fieldText) .headerValue with
        | .done () rest' => .done (l.takeWhile tchar, trimEnd ((rest.dropWhile blank).takeWhile fieldText)) rest'
        | .more => .more
        | .error e => .error e
      else .error .headerName := by
  unfold fieldLineRead span blank
  rfl

/-- `header` reads a field line as `Spec.Http.fieldLineRead` does (RFC 9112 §5): the name, the
span of the value less trailing OWS, and the cursor after the line terminator. -/
theorem header_spec (c : dirclient.Cursor) (hw : Within c) :
    dirclient.header c ⦃ r c' => HRel c.bytes (fieldLineRead (ahead c)) r c' ⦄ := by
  unfold dirclient.header
  rw [fieldLineRead_parts]
  step with take_token_spec as ⟨nm, c1, hn, hT⟩
  obtain ⟨hb1, hw1, ha1, hat1⟩ := hT
  simp only [peek_eq, bind_ok]
  rw [← hn, ← ha1, ← hb1]
  have hmax := c1.bytes.property
  cases hg : c1.bytes.val[c1.at.val]? with
  | none =>
    rw [show ahead c1 = [] from drop_nil_of_get hg]
    simp [WP.spec_ok, HRel]
  | some x =>
    have hc : ahead c1 = _ := drop_cons_of_get hg
    have hlt : c1.at.val < c1.bytes.val.length := (List.getElem?_eq_some_iff.mp hg).1
    rw [hc]
    simp only
    split
    · rename_i hx
      simp only [core.slice.Slice.is_empty, bind_ok]
      rw [show ((58#8#uscalar : Std.U8).val = 0x3a) from rfl]
      by_cases he : nm.length = 0
      · have : nats nm.val = [] := by simp [nats]; simpa using he
        simp [he, this, WP.spec_ok, HRel, toErr]
      · have : nats nm.val ≠ [] := by simpa [nats] using he
        simp only [he, decide_false, Bool.false_eq_true, ite_false, true_and, ne_eq, this,
          not_false_eq_true, ite_true]
        step as ⟨i1, hi1⟩
        have hwi : Within { c1 with «at» := i1 } := by show i1.val ≤ c1.bytes.val.length; omega
        have hafter : ahead { c1 with «at» := i1 } = nats (c1.bytes.val.drop (c1.at.val + 1)) := by
          rw [ahead_move c1 i1 1 hi1, hc]; rfl
        step with skip_blanks_spec as ⟨c2, hT2⟩
        obtain ⟨hb2, hw2, ha2, hat2⟩ := hT2
        step with take_text_spec as ⟨txt, c3, htxt, hT3⟩
        obtain ⟨hb3, hw3, ha3, hat3⟩ := hT3
        step with trimmed_len_spec as ⟨i2, hi2⟩
        dsimp only at hb2 hat2
        rw [hafter] at ha2
        have hlen3 : c3.at.val ≤ c1.bytes.val.length := by rw [← hb2, ← hb3]; exact hw3
        have hle : (trimEnd (nats txt.val)).length ≤ (nats txt.val).length := by
          rw [← trimEnd_prefix (nats txt.val), List.length_take]; exact Nat.min_le_right _ _
        have hi2' : i2.val ≤ ((ahead c2).takeWhile fieldText).length := by
          rw [hi2, ← htxt]; exact hle
        step as ⟨e, he'⟩
        have hp : piece c1.bytes c2.at.val e.val = trimEnd ((ahead c2).takeWhile fieldText) := by
          unfold piece
          rw [he', Nat.add_sub_cancel_left, ← hb2]
          show (List.map (fun x : Std.U8 => x.val) (List.take _ _)) = _
          rw [List.map_take]
          show (ahead c2).take i2.val = _
          rw [take_takeWhile fieldText _ _ hi2', hi2, htxt, trimEnd_prefix]
        have hse : c2.at.val ≤ e.val := by omega
        have he2 : e.val ≤ c3.bytes.val.length := by rw [hb3, hb2]; omega
        have key := nl_header c3 hw3 nm c2.at e _ (trimEnd ((ahead c2).takeWhile fieldText)) rfl hse he2
          (by rw [hb3, hb2]; exact hp)
        rw [ha3, hb3, hb2, ha2] at key
        exact key
    · rename_i n58
      have h58 : x.val ≠ 0x3a := val_ne_of_ne (by decide) n58
      simp [h58, WP.spec_ok, HRel, toErr]

/-! `line` and `fields` -/

/-- A Content-Encoding span of the Rust and the value of the specification. -/
def CeRel (bytes : Slice Std.U8) : Option (Std.Usize × Std.Usize) → Option (List Nat) → Prop
  | none, none => True
  | some (s, e), some v => s.val ≤ e.val ∧ e.val ≤ bytes.val.length ∧ piece bytes s.val e.val = v
  | _, _ => False

/-- How a Rust result for the field lines matches the specification's. -/
def FRel (bytes : Slice Std.U8) (sp : Read Head)
    (r : core.result.Result (dirclient.Step (Option (Std.Usize × Std.Usize))) dirclient.HeadError)
    (c' : dirclient.Cursor) : Prop :=
  match sp with
  | .more => r = .Ok .Partial
  | .error e => r = .Err (toErr e)
  | .done h rest => ∃ o, r = .Ok (.Done o) ∧ CeRel bytes o h.contentEncoding ∧
      c'.bytes = bytes ∧ Within c' ∧ ahead c' = rest

/-- How the result of one `line` matches one step of `Spec.Http.fields`. -/
def LRel (bytes : Slice Std.U8) (st : Nat) (rs : List Nat) (n : Nat) (ce : Option (List Nat))
    (l0 : List Nat) (l : dirclient.Line) (c' : dirclient.Cursor) : Prop :=
  match l with
  | .Field found => c'.bytes = bytes ∧ Within c' ∧ ∃ ce', CeRel bytes found ce' ∧
      fields st rs (n + 1) ce l0 = fields st rs n ce' (ahead c')
  | .End e => FRel bytes (fields st rs (n + 1) ce l0) e c'

theorem nl_line (c : dirclient.Cursor) (hw : Within c) (o : Option (Std.Usize × Std.Usize))
    (ce : Option (List Nat)) (hce : CeRel c.bytes o ce) (st : Nat) (rs : List Nat) :
    (do
      let (r, cursor1) ← dirclient.Cursor.newline c
      match r with
      | core.result.Result.Ok s =>
        match s with
        | dirclient.Step.Done _ =>
          ok (dirclient.Line.End (core.result.Result.Ok (dirclient.Step.Done o)), cursor1)
        | dirclient.Step.Partial =>
          ok (dirclient.Line.End (core.result.Result.Ok dirclient.Step.Partial), cursor1)
      | core.result.Result.Err error => ok (dirclient.Line.End (core.result.Result.Err error), cursor1))
      ⦃ l c' => ∃ e, l = .End e ∧ FRel c.bytes (match endLine (ahead c) .newLine with
        | .done () rest => .done ⟨st, rs, ce⟩ rest
        | .more => .more
        | .error e => .error e) e c' ⦄ := by
  apply WP.spec_bind (newline_cases c hw)
  rintro ⟨r2, c3⟩ h
  unfold endLine
  cases hk : lineEnd (ahead c) with
  | ends k =>
    simp only [hk] at h
    obtain ⟨rfl, hb, hw3, ha, _⟩ := h
    have : FRel c.bytes (.done ⟨st, rs, ce⟩ ((ahead c).drop k))
        (core.result.Result.Ok (dirclient.Step.Done o)) c3 := ⟨o, rfl, hce, hb, hw3, ha⟩
    simpa using this
  | more =>
    simp only [hk] at h
    subst h
    simp [FRel]
  | bad =>
    simp only [hk] at h
    subst h
    simp [FRel, toErr]

theorem nats_ce :
    nats (Array.make 16#usize [67#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 45#u8,
      69#u8, 110#u8, 99#u8, 111#u8, 100#u8, 105#u8, 110#u8, 103#u8]).val = contentEncodingName := by
  decide

theorem fields_succ_nl (st : Nat) (rs : List Nat) (n : Nat) (ce : Option (List Nat)) (b : Nat)
    (rest : List Nat) (hb : b = 13 ∨ b = 10) :
    fields st rs (n + 1) ce (b :: rest) = match endLine (b :: rest) .newLine with
      | .done () rest => .done ⟨st, rs, ce⟩ rest
      | .more => .more
      | .error e => .error e := by
  rcases hb with rfl | rfl <;> rfl

theorem fields_succ_field (st : Nat) (rs : List Nat) (n : Nat) (ce : Option (List Nat)) (b : Nat)
    (rest : List Nat) (hb : ¬ (b = 13 ∨ b = 10)) :
    fields st rs (n + 1) ce (b :: rest) = match fieldLineRead (b :: rest) with
      | .done (nam, value) rest =>
        fields st rs n (if nam = contentEncodingName ∧ ce = none then some value else ce) rest
      | .more => .more
      | .error e => .error e := by
  show (if b = 13 ∨ b = 10 then _ else _) = _
  rw [if_neg hb]
  rfl

/-- One `line`: the empty line that ends the head, or a field line, as one step of
`Spec.Http.fields` (RFC 9112 §5, keeping the first Content-Encoding of RFC 9110 §8.4). -/
theorem line_spec (c : dirclient.Cursor) (hw : Within c) (o : Option (Std.Usize × Std.Usize))
    (ce : Option (List Nat)) (hce : CeRel c.bytes o ce) (st : Nat) (rs : List Nat) (n : Nat) :
    dirclient.line c o ⦃ l c' => LRel c.bytes st rs n ce (ahead c) l c' ⦄ := by
  unfold dirclient.line
  simp only [peek_eq, bind_ok]
  cases hg : c.bytes.val[c.at.val]? with
  | none =>
    rw [show ahead c = [] from drop_nil_of_get hg]
    simp [WP.spec_ok, LRel, FRel, fields]
  | some x =>
    have hc : ahead c = _ := drop_cons_of_get hg
    simp only
    split
    · apply WP.spec_mono (nl_line c hw o ce hce st rs)
      rintro ⟨l, c'⟩ ⟨e, rfl, h⟩
      show LRel c.bytes st rs n ce (ahead c) (.End e) c'
      simp only [LRel]
      rw [hc] at h ⊢
      rw [fields_succ_nl _ _ _ _ _ _ (by decide)]
      exact h
    · apply WP.spec_mono (nl_line c hw o ce hce st rs)
      rintro ⟨l, c'⟩ ⟨e, rfl, h⟩
      show LRel c.bytes st rs n ce (ahead c) (.End e) c'
      simp only [LRel]
      rw [hc] at h ⊢
      rw [fields_succ_nl _ _ _ _ _ _ (by decide)]
      exact h
    · rename_i n13 n10
      have h13 : x.val ≠ 13 := val_ne_of_ne (by decide) n13
      have h10 : x.val ≠ 10 := val_ne_of_ne (by decide) n10
      have hf := fields_succ_field st rs n ce x.val (nats (c.bytes.val.drop (c.at.val + 1)))
        (by omega)
      rw [← hc] at hf
      step with header_spec as ⟨r, c1, hr⟩
      simp only [LRel]
      rw [hf]
      revert hr
      cases fieldLineRead (ahead c) with
      | more => intro hr; simp only [HRel] at hr; subst hr; simp [FRel]
      | error e => intro hr; simp only [HRel] at hr; subst hr; simp [FRel]
      | done v rest =>
        obtain ⟨nam, value⟩ := v
        intro hr
        obtain ⟨nm, s, e, rfl, hnm, hse, he, hp, hb, hw1, ha⟩ := hr
        simp only [slice_eq_array, nats_ce, bind_ok]
        show (if decide (nats nm.val = contentEncodingName) = true then _ else _) ⦃ l c' => _ ⦄
        by_cases hn : nam = contentEncodingName
        · subst hn
          simp only [hnm, decide_true, ite_true, true_and]
          cases o with
          | none =>
            cases ce with
            | none =>
              simp only [core.option.Option.is_none, Option.isNone_none, ite_true, WP.spec_ok]
              exact ⟨hb, hw1, some value, ⟨hse, he, hp⟩, by simp [ha]⟩
            | some _ => exact absurd hce id
          | some se =>
            cases ce with
            | none => exact absurd hce id
            | some v =>
              simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
                ite_false, WP.spec_ok, reduceCtorEq, and_false]
              refine ⟨hb, hw1, some v, ?_, by simp [ha]⟩
              exact hce
        · simp only [hnm, hn, decide_false, Bool.false_eq_true, ite_false, false_and, WP.spec_ok]
          refine ⟨hb, hw1, ce, hce, by simp [ha]⟩

/-- The values a `RangeInclusive` still yields. -/
def fuel (r : core.ops.range.RangeInclusive Std.Usize) : Nat :=
  if r.exhausted ∨ r.«end».val < r.start.val then 0 else r.«end».val - r.start.val + 1

/-- `fields_loop` reads field lines as `Spec.Http.fields` does, one line for each value the range
still yields, and refuses with `TooManyHeaders` once it is spent. -/
theorem fields_loop_spec (iter : core.ops.range.RangeInclusive Std.Usize) (c : dirclient.Cursor)
    (hw : Within c) (o : Option (Std.Usize × Std.Usize)) (ce : Option (List Nat))
    (hce : CeRel c.bytes o ce) (st : Nat) (rs : List Nat) :
    dirclient.fields_loop iter c o ⦃ c' r =>
      FRel c.bytes (fields st rs (fuel iter) ce (ahead c)) r c' ⦄ := by
  unfold dirclient.fields_loop
  apply loop.spec_decr_nat (fun x => fuel x.1)
    (fun x => Within x.2.1 ∧ x.2.1.bytes = c.bytes ∧ ∃ ceS, CeRel c.bytes x.2.2 ceS ∧
      fields st rs (fuel x.1) ceS (ahead x.2.1) = fields st rs (fuel iter) ce (ahead c))
  · rintro ⟨it, cur, oc⟩ ⟨hwc, hbc, ceS, hcs, heq⟩
    dsimp only at hwc hbc hcs heq
    unfold dirclient.fields_loop.body
    step as ⟨on, it1, hn⟩
    by_cases hemp : it.exhausted ∨ it.«end».val < it.start.val
    · simp only [hemp, ite_true] at hn
      obtain ⟨hon, _⟩ := hn
      subst hon
      have hf : fuel it = 0 := by simp [fuel, hemp]
      simp only [WP.spec_ok]
      rw [← heq, hf]
      simp [fields, FRel, toErr]
    · simp only [hemp, ite_false] at hn
      have hf : fuel it = fuel it1 + 1 ∧ on = some it.start := by
        by_cases hlt : it.start.val < it.«end».val
        · simp only [hlt, ite_true] at hn
          obtain ⟨h1, h2, h3, h4⟩ := hn
          refine ⟨?_, h1⟩
          simp only [fuel, h3, h4, Bool.false_eq_true, false_or]
          rw [if_neg hemp, if_neg (by omega)]
          omega
        · simp only [hlt, ite_false] at hn
          obtain ⟨h1, h2, h3, h4⟩ := hn
          refine ⟨?_, h1⟩
          simp only [fuel, h3, h4, true_or, ite_true]
          rw [if_neg hemp]
          omega
      obtain ⟨hf, rfl⟩ := hf
      simp only
      rw [← hbc] at hcs
      step with line_spec (st := st) (rs := rs) (n := fuel it1) (ce := ceS) as ⟨l, c1, hl⟩
      rw [hbc] at hl
      cases l with
      | Field found =>
        obtain ⟨hb1, hw1, ce', hce', hstep⟩ := hl
        rw [WP.spec_ok]
        show Within c1 ∧ c1.bytes = c.bytes ∧ (∃ ceS, CeRel c.bytes found ceS ∧
          fields st rs (fuel it1) ceS (ahead c1) = fields st rs (fuel iter) ce (ahead c)) ∧
          fuel it1 < fuel it
        refine ⟨hw1, hb1, ⟨ce', hce', ?_⟩, by omega⟩
        rw [← heq, hf, hstep]
      | End e =>
        simp only [WP.spec_ok]
        rw [← heq, hf]
        exact hl
  · exact ⟨hw, rfl, ce, hce, rfl⟩

/-! `parse_head` and `read_head` -/

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl
theorem residual_err (T : Type) (e : dirclient.HeadError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame dirclient.HeadError) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem within_of_ne (c : dirclient.Cursor) (h : ahead c ≠ []) : Within c := by
  unfold Within
  by_contra hc
  apply h
  simp [ahead, nats, List.drop_eq_nil_of_le (show c.bytes.val.length ≤ c.at.val by omega)]

theorem skipEmpty_error : ∀ (l : List Nat) (e : HeadError), skipEmpty l = .error e → e = .newLine
  | [], e, h => by simp [skipEmpty] at h
  | b :: rest, e, h => by
    unfold skipEmpty at h
    by_cases h10 : b = 10
    · simp only [h10, ite_true] at h; exact skipEmpty_error rest e h
    · by_cases h13 : b = 13
      · subst h13
        simp only [show (13 : Nat) ≠ 10 by decide, ite_false, ite_true] at h
        match rest, h with
        | [], h => simp at h
        | c :: rest', h =>
          by_cases hc : c = 10
          · simp only [hc, ite_true] at h; exact skipEmpty_error rest' e h
          · simp only [hc, ite_false, Read.error.injEq] at h; exact h.symm
      · simp [h10, h13] at h

theorem skipEmpty_done : ∀ (l rest : List Nat), skipEmpty l = .done () rest → rest ≠ []
  | [], rest, h => by simp [skipEmpty] at h
  | b :: l, rest, h => by
    unfold skipEmpty at h
    by_cases h10 : b = 10
    · simp only [h10, ite_true] at h; exact skipEmpty_done l rest h
    · by_cases h13 : b = 13
      · subst h13
        simp only [show (13 : Nat) ≠ 10 by decide, ite_false, ite_true] at h
        match l, h with
        | [], h => simp at h
        | c :: rest', h =>
          by_cases hc : c = 10
          · simp only [hc, ite_true] at h; exact skipEmpty_done rest' rest h
          · simp [hc] at h
      · simp only [h10, h13, ite_false, Read.done.injEq] at h
        rw [← h.2]; simp

theorem fields_head (st : Nat) (rs : List Nat) :
    ∀ (n : Nat) (ce : Option (List Nat)) (l : List Nat) (h : Head) (rest : List Nat),
      fields st rs n ce l = .done h rest → h.status = st ∧ h.reason = rs
  | 0, _, _, _, _, hf => by simp [fields] at hf
  | _ + 1, _, [], _, _, hf => by simp [fields] at hf
  | n + 1, ce, b :: l, h, rest, hf => by
    by_cases hb : b = 13 ∨ b = 10
    · rw [fields_succ_nl _ _ _ _ _ _ hb] at hf
      revert hf
      cases endLine (b :: l) .newLine with
      | done u r => intro hf; simp only [Read.done.injEq] at hf; rw [← hf.1]; exact ⟨rfl, rfl⟩
      | more => intro hf; simp at hf
      | error e => intro hf; simp at hf
    · rw [fields_succ_field _ _ _ _ _ _ hb] at hf
      revert hf
      cases fieldLineRead (b :: l) with
      | done v r => intro hf; exact fields_head st rs n _ r h rest hf
      | more => intro hf; simp at hf
      | error e => intro hf; simp at hf

theorem range_get (bytes : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ bytes.val.length) :
    ∃ t : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
        { start := s, «end» := e } = ok (some t) ∧ nats t.val = piece bytes s.val e.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  rw [if_pos ⟨hse, by simpa using he⟩]
  refine ⟨_, rfl, ?_⟩
  simp [piece, List.slice, nats]

theorem unwrap_some (t : Slice Std.U8) :
    core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) (some t) =
      ok t := rfl

/-- How a Rust head result matches the specification's. -/
def PRel (sp : Read (Head × Nat))
    (r : core.result.Result (Option (dirclient.Head × Std.Usize)) dirclient.HeadError) : Prop :=
  match sp with
  | .more => r = .Ok none
  | .error e => r = .Err (toErr e)
  | .done (h, n) _ => ∃ hd k, r = .Ok (some (hd, k)) ∧ hd.status.val = h.status ∧
      nats hd.reason.val = h.reason ∧ hd.content_encoding.map (fun t => nats t.val) = h.contentEncoding ∧
      k.val = n

theorem fuel_headers :
    fuel { start := 0#usize, «end» := dirclient.HEADERS_MAX, exhausted := false } = headersMax + 1 := by
  simp [fuel, dirclient.HEADERS_MAX, headersMax]

/-- `fields` reads the field lines as `Spec.Http.fields` with `headersMax + 1` lines of fuel. -/
theorem fields_spec (c : dirclient.Cursor) (hw : Within c) (st : Nat) (rs : List Nat) :
    dirclient.fields c ⦃ r c' => FRel c.bytes (fields st rs (headersMax + 1) none (ahead c)) r c' ⦄ := by
  unfold dirclient.fields
  simp only [core.ops.range.RangeInclusive.new, bind_ok]
  have h := fields_loop_spec { start := 0#usize, «end» := dirclient.HEADERS_MAX, exhausted := false }
    c hw none none trivial st rs
  rw [fuel_headers] at h
  apply WP.spec_bind h
  rintro ⟨c', r⟩ hr
  simpa using hr

theorem ce_map (bytes : Slice Std.U8) (o : Option (Std.Usize × Std.Usize)) (v : Option (List Nat))
    (h : CeRel bytes o v) :
    ∃ m, core.option.Option.map
      dirclient.parse_head.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeShared0SliceU8
      o bytes = ok m ∧ m.map (fun t => nats t.val) = v := by
  cases o with
  | none => cases v with
    | none => exact ⟨none, rfl, rfl⟩
    | some _ => exact absurd h id
  | some se =>
    cases v with
    | none => exact absurd h id
    | some v =>
      obtain ⟨s, e⟩ := se
      obtain ⟨hse, he, hp⟩ := h
      obtain ⟨t, ht, hnt⟩ := range_get bytes s e hse he
      refine ⟨some t, ?_, by simp [hnt, hp]⟩
      simp only [core.option.Option.map,
        dirclient.parse_head.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeShared0SliceU8,
        dirclient.parse_head.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeShared0SliceU8.call_once]
      show (do
        let mapped ← (do
          let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := s, «end» := e }
          core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o)
        ok (some mapped)) = _
      rw [ht]; simp [unwrap_some]

/-- `parse_head` is `Spec.Http.parseHead`: the same refusals, `None` exactly when the
specification asks for more octets, and on success the status code, the reason phrase, the
first Content-Encoding value and the length of the head. -/
theorem parse_head_spec (bytes : Slice Std.U8) :
    dirclient.parse_head bytes ⦃ r => PRel (parseHead (nats bytes.val)) r ⦄ := by
  unfold dirclient.parse_head
  step with skip_empty_lines_spec as ⟨r0, c1, hb1, hr0⟩
  have ha0 : ahead { bytes := bytes, «at» := 0#usize } = nats bytes.val := by simp [ahead]
  rw [ha0] at hr0
  unfold parseHead
  revert hr0
  cases hs : skipEmpty (nats bytes.val) with
  | more => intro hr0; subst hr0; simp [branch_ok, PRel]
  | error e =>
    intro hr0; subst hr0
    rw [skipEmpty_error _ _ hs]
    simp [branch_err, residual_err, PRel, toErr]
  | done u rest0 =>
    rintro ⟨rfl, ha1⟩
    simp only [branch_ok, bind_ok]
    have hw1 : Within c1 := within_of_ne c1 (by rw [ha1]; exact skipEmpty_done _ _ hs)
    step with status_line_spec as ⟨r1, c2, hr1⟩
    rw [ha1, hb1] at hr1
    revert hr1
    cases statusLine rest0 with
    | more => intro hr1; simp only [SRel] at hr1; subst hr1; simp [branch_ok, PRel]
    | error e => intro hr1; simp only [SRel] at hr1; subst hr1; simp [branch_err, residual_err, PRel]
    | done v rest1 =>
      obtain ⟨st, rs⟩ := v
      rintro ⟨st', s, e, rfl, hst, hse, he, hp, hb2, hw2, ha2⟩
      simp only [branch_ok, bind_ok]
      obtain ⟨t, ht, hnt⟩ := range_get bytes s e hse he
      show (do
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := s, «end» := e }
        let reason ← core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o
        let (r2, cursor2) ← dirclient.fields c2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | dirclient.Step.Done value1 => do
            let content_encoding ← core.option.Option.map
              dirclient.parse_head.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeShared0SliceU8
              value1 bytes
            ok (core.result.Result.Ok
              (some (({ status := st', reason := reason, content_encoding := content_encoding } : dirclient.Head), cursor2.at)))
          | dirclient.Step.Partial => ok (core.result.Result.Ok none)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (dirclient.Head × Std.Usize)) (core.convert.FromSame dirclient.HeadError) residual)
        ⦃ r => _ ⦄
      rw [ht, bind_ok, unwrap_some, bind_ok]
      step with fields_spec (st := st) (rs := rs) as ⟨r2, c3, hr2⟩
      rw [hb2, ha2] at hr2
      revert hr2
      cases hf : fields st rs (headersMax + 1) none rest1 with
      | more => intro hr2; simp only [FRel] at hr2; subst hr2; simp [branch_ok, PRel]
      | error e => intro hr2; simp only [FRel] at hr2; subst hr2; simp [branch_err, residual_err, PRel]
      | done h rest =>
        rintro ⟨o, rfl, hce, hb3, hw3, ha3⟩
        simp only [branch_ok, bind_ok]
        obtain ⟨m, hm, hmv⟩ := ce_map bytes o _ hce
        rw [hm, bind_ok]
        obtain ⟨hhs, hhr⟩ := fields_head st rs _ _ _ h rest hf
        simp only [WP.spec_ok, PRel]
        refine ⟨_, c3.at, rfl, by rw [hhs]; exact hst, by rw [hhr, hnt, hp], hmv, ?_⟩
        rw [← ha3, ahead_length]
        have : c3.at.val ≤ c3.bytes.val.length := hw3
        rw [hb3] at this
        simp only [nats, List.length_map]
        rw [hb3]
        omega

/-- `read_head` is `Spec.Http.readHead`: `parse_head`, and `TooLong` once a head still
unfinished reaches `headersLenMax` octets. -/
theorem read_head_spec (buffer : Slice Std.U8) :
    dirclient.read_head buffer ⦃ r => PRel (readHead (nats buffer.val)) r ⦄ := by
  unfold dirclient.read_head readHead
  step with parse_head_spec as ⟨r, hr⟩
  revert hr
  cases parseHead (nats buffer.val) with
  | more =>
    intro hr; simp only [PRel] at hr; subst hr
    simp only [branch_ok, bind_ok, Slice.len, dirclient.HEADERS_LEN_MAX]
    have hl : (nats buffer.val).length = buffer.val.length := by simp [nats]
    by_cases h : headersLenMax ≤ buffer.val.length
    · have h' : headersLenMax ≤ (nats buffer.val).length := by rw [hl]; exact h
      simp only [headersLenMax] at h
      rw [if_pos (by scalar_tac)]
      simp [headersLenMax, h, PRel, toErr]
    · have h' : ¬ headersLenMax ≤ (nats buffer.val).length := by rw [hl]; exact h
      simp only [headersLenMax] at h
      rw [if_neg (by scalar_tac)]
      simp [headersLenMax, h, PRel]
  | error e => intro hr; simp only [PRel] at hr; subst hr; simp [branch_err, residual_err, PRel]
  | done v rest =>
    obtain ⟨h, n⟩ := v
    rintro ⟨hd, k, rfl, h1, h2, h3, h4⟩
    simp only [branch_ok, bind_ok, WP.spec_ok, PRel]
    exact ⟨hd, k, rfl, h1, h2, h3, h4⟩

/-! Examples that reach `Ok` -/

/-- A head with a reason phrase and a Content-Encoding line whose value has trailing OWS. -/
def sampleHead : List Std.U8 := [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8, 32#u8, 50#u8, 48#u8, 48#u8, 32#u8, 79#u8, 75#u8, 13#u8, 10#u8, 67#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 45#u8, 69#u8, 110#u8, 99#u8, 111#u8, 100#u8, 105#u8, 110#u8, 103#u8, 58#u8, 32#u8, 100#u8, 101#u8, 102#u8, 108#u8, 97#u8, 116#u8, 101#u8, 32#u8, 13#u8, 10#u8, 13#u8, 10#u8]

theorem sampleHead_len : sampleHead.length = 47 := rfl

theorem sample_read : readHead (nats sampleHead) =
    .done (⟨200, ascii "OK", some (ascii "deflate")⟩, 47) [] := by rfl

/-- `read_head` reaches `Ok (Some ..)` on `sampleHead`: status 200, reason `OK`, Content-Encoding
`deflate` less its trailing SP, and all 47 octets. -/
example : dirclient.read_head (Slice.from sampleHead (by rw [sampleHead_len]; scalar_tac)) ⦃ r =>
    ∃ hd k, r = .Ok (some (hd, k)) ∧ hd.status.val = 200 ∧ nats hd.reason.val = ascii "OK" ∧
      hd.content_encoding.map (fun t => nats t.val) = some (ascii "deflate") ∧ k.val = 47 ⦄ := by
  apply WP.spec_mono (read_head_spec _)
  intro r h
  simp only [Slice.from_val] at h
  rw [sample_read] at h
  exact h

theorem sample_parse : parseHead (nats sampleHead) =
    .done (⟨200, ascii "OK", some (ascii "deflate")⟩, 47) [] := by rfl

/-- `parse_head` reaches `Ok (Some ..)` on `sampleHead`. -/
example : dirclient.parse_head (Slice.from sampleHead (by rw [sampleHead_len]; scalar_tac)) ⦃ r =>
    ∃ hd k, r = .Ok (some (hd, k)) ∧ hd.status.val = 200 ∧ k.val = 47 ⦄ := by
  apply WP.spec_mono (parse_head_spec _)
  intro r h
  simp only [Slice.from_val] at h
  rw [sample_parse] at h
  obtain ⟨hd, k, h1, h2, -, -, h5⟩ := h
  exact ⟨hd, k, h1, h2, h5⟩

def sampleStatus : List Std.U8 := [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 48#u8, 32#u8, 52#u8, 48#u8, 52#u8, 32#u8, 78#u8, 111#u8, 116#u8, 13#u8, 10#u8]
def sampleField : List Std.U8 := [83#u8, 101#u8, 114#u8, 118#u8, 101#u8, 114#u8, 58#u8, 32#u8, 116#u8, 111#u8, 114#u8, 32#u8, 9#u8, 13#u8, 10#u8]
def sampleValue : List Std.U8 := [103#u8, 122#u8, 105#u8, 112#u8, 32#u8, 9#u8, 32#u8]

theorem sample_status : statusLine (nats sampleStatus) = .done (404, ascii "Not") [] := by rfl
theorem sample_field : fieldLineRead (nats sampleField) = .done (ascii "Server", ascii "tor") [] := by rfl

/-- `status_line` reaches `Ok (Done ..)` with status 404 on `HTTP/1.0 404 Not` CRLF. -/
example : dirclient.status_line
    ⟨Slice.from sampleStatus (by simp [sampleStatus]; scalar_tac), 0#usize⟩ ⦃ r _ =>
      ∃ st s e, r = .Ok (.Done (st, s, e)) ∧ st.val = 404 ⦄ := by
  apply WP.spec_mono (status_line_spec _ (Nat.zero_le _))
  rintro ⟨r, c'⟩ h
  have ha : ahead ⟨Slice.from sampleStatus (by simp [sampleStatus]; scalar_tac), 0#usize⟩ =
      nats sampleStatus := by simp [ahead]
  rw [ha, sample_status] at h
  obtain ⟨st, s, e, h1, h2, -⟩ := h
  exact ⟨st, s, e, h1, h2⟩

def sampleFieldSlice : Slice Std.U8 := Slice.from sampleField (by simp [sampleField]; scalar_tac)

/-- `header` reaches `Ok (Done ..)` on `Server: tor` with trailing OWS: the name `Server` and a
value span holding `tor`. -/
example : dirclient.header ⟨sampleFieldSlice, 0#usize⟩ ⦃ r _ =>
      ∃ nm s e, r = .Ok (.Done (nm, s, e)) ∧ nats nm.val = ascii "Server" ∧
        piece sampleFieldSlice s.val e.val = ascii "tor" ⦄ := by
  apply WP.spec_mono (header_spec _ (Nat.zero_le _))
  rintro ⟨r, c'⟩ h
  have ha : ahead ⟨sampleFieldSlice, 0#usize⟩ = nats sampleField := by
    simp [ahead, sampleFieldSlice]
  rw [ha, sample_field] at h
  obtain ⟨nm, s, e, h1, h2, -, -, hp, -⟩ := h
  exact ⟨nm, s, e, h1, h2, hp⟩

/-- `trimmed_len` reaches `Ok 4` on `gzip` followed by SP HTAB SP. -/
example : dirclient.trimmed_len (Slice.from sampleValue (by simp [sampleValue]; scalar_tac))
    ⦃ n => n.val = 4 ⦄ := by
  apply WP.spec_mono (trimmed_len_spec _)
  intro n h
  rw [h]; rfl

/-- `version_prefix` reaches `Ok true` on `HTTP/1.`, a version cut short. -/
example : dirclient.version_prefix (Slice.from [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8]
    (by simp; scalar_tac)) ⦃ r => r = true ⦄ := by
  apply WP.spec_mono (version_prefix_any _)
  intro r h
  rw [h]; rfl

end AnonRpcTor.Proofs.Head