/-
The `u64` decoder, proved on the extracted code: a `u64` read that answers `Ok` read an `int` of the
grammar, and answers the value its digits write.
-/
module
public import Json.Proofs.Struct
public import Json.Proofs.Digits
public import Json.Proofs.Number
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## Words of eight octets -/

/-- The value of octets read little-endian, the first in the lowest octet. -/
def leNat (l : List Std.U8) : Nat := l.foldr (fun b acc => b.val + 256 * acc) 0

theorem toNat_fromLEBytes (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have hb := b.isLt
    have hl := (BitVec.fromLEBytes l).isLt
    rw [ih] at hl
    unfold BitVec.fromLEBytes
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, ih, List.foldr_cons]
    generalize l.foldr (fun b acc => b.toNat + 256 * acc) 0 = L at hl ⊢
    simp only [List.length_cons] at hl ⊢
    have h8 : (2 : Nat) ^ 8 = 256 := rfl
    have hpow : (2 : Nat) ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_succ, Nat.pow_add]
    have hbl : b.toNat < 2 ^ (8 * (l.length + 1)) := by
      rw [hpow]; have := Nat.one_le_two_pow (n := 8 * l.length); omega
    have hL : L < 2 ^ (8 * (l.length + 1)) := by
      rw [hpow]; have := Nat.one_le_two_pow (n := 8 * l.length); omega
    rw [Nat.mod_eq_of_lt hbl, Nat.mod_eq_of_lt hL, Nat.shiftLeft_eq, h8,
      Nat.mod_eq_of_lt (by rw [hpow]; omega), Nat.or_comm]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by rw [h8]; exact hb) L
    rw [Nat.shiftLeft_eq, h8] at this
    omega

theorem from_le_bytes_ok (word : Array Std.U8 8#usize) :
    ∃ y, lift (core.num.U64.from_le_bytes word) = ok y ∧ y.val = leNat word.val := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (core.num.U64.from_le_bytes.step_spec word)
  refine ⟨y, hy, ?_⟩
  have := congrArg BitVec.toNat hyv
  rw [BitVec.toNat_cast, toNat_fromLEBytes, List.foldr_map] at this
  rw [UScalar.val, this]
  rfl

theorem leNat_octet : ∀ (l : List Std.U8) (i : Nat) (hi : i < l.length),
    leNat l / 256 ^ i % 256 = l[i].val
  | [], _, hi => by simp at hi
  | b :: l, 0, _ => by
    have := b.hBounds; simp only [leNat, List.foldr_cons, Nat.pow_zero, Nat.div_one]
    simp [U8.size, U8.numBits] at this; simp
  | b :: l, i + 1, hi => by
    have hb : b.val < 256 := by have := b.hBounds; simpa [U8.size, U8.numBits] using this
    have ih := leNat_octet l i (by simpa using hi)
    simp only [leNat, List.foldr_cons] at ih ⊢
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul,
      show (b.val + 256 * l.foldr (fun b acc => b.val + 256 * acc) 0) / 256
        = l.foldr (fun b acc => b.val + 256 * acc) 0 by omega]
    simpa using ih

theorem wordOctets_le {l : List Std.U8} (hl : l.length = 8) : wordOctets (leNat l) = l.map (·.val) := by
  apply List.ext_getElem
  · simp [wordOctets, hl]
  · intro i h1 h2
    simp only [wordOctets, List.getElem_map, List.getElem_range]
    exact leNat_octet l i (by simp [wordOctets] at h1; omega)

theorem eightValue_map (l : List Std.U8) : eightValue (l.map (·.val)) = json.scan.valueFrom 0 l := by
  simp only [eightValue, json.scan.valueFrom, List.foldl_map]
  rfl

theorem valueFrom_lt {s : Text} (hs : Digits s) (v : Nat) :
    json.scan.valueFrom v s < (v + 1) * 10 ^ s.length := by
  induction s generalizing v with
  | nil => simp [json.scan.valueFrom_nil]
  | cons d s ih =>
    have hd := (hs d List.mem_cons_self).2
    rw [json.scan.valueFrom_cons, List.length_cons, Nat.pow_succ]
    have := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (json.scan.shift v d)
    have hsh : json.scan.shift v d + 1 ≤ (v + 1) * 10 := by unfold json.scan.shift; omega
    calc _ < _ := this
      _ ≤ (v + 1) * 10 * 10 ^ s.length := Nat.mul_le_mul_right _ hsh
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm 10]

/-- `word_at` reads the eight octets at `a`, where there are eight. -/
theorem word_at_ok {src : Slice Std.U8} {a : Std.Usize} (fits : Fits src)
    (ha : a.val + 8 ≤ src.val.length) : ∃ w : Std.U64, read.word_at src a = ok (some w) ∧
      wordOctets w.val = ((rest src a).take 8).map (·.val) ∧ ((rest src a).take 8).length = 8 ∧
      ∃ j : Std.Usize, a + 8#usize = ok j ∧ Span src a ((rest src a).take 8) j := by
  have hadd : a.val + 8 ≤ Usize.max := by unfold Fits at fits; omega
  obtain ⟨j, hj, hv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) hadd)
  have hv : j.val = a.val + 8 := hv
  have hspan : Span src a ((rest src a).take 8) j := by
    constructor
    · conv_lhs => rw [← List.take_append_drop 8 (rest src a)]
      congr 1
      simp [rest, hv, List.drop_drop]
    · simp [rest, hv]; omega
  have hlen : ((rest src a).take 8).length = 8 := by simp [rest]; omega
  obtain ⟨chunk, hc, hcv⟩ := get_range hspan rfl (by intro h; simp [h] at hlen)
  have hcl : chunk.val.length = 8 := by rw [hcv, hlen]
  obtain ⟨_, hcopy, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 (Array.to_slice (Array.repeat 8#usize 0#u8)) chunk
    (by simp [Slice.length, hcl]))
  generalize hword : Array.from_slice (Array.repeat 8#usize 0#u8) _ = word at hcopy
  have hwv : word.val = (rest src a).take 8 := by
    rw [← hword, Array.from_slice_val _ _ (by simpa using hcl), hcv]
  obtain ⟨y, hy, hyv⟩ := from_le_bytes_ok word
  refine ⟨y, ?_, by rw [hyv, wordOctets_le (by rw [hwv, hlen]), hwv], hlen, j, hj, hspan⟩
  unfold read.word_at
  simp only [hj, bind_ok, hc, lift, Array.to_slice_mut]
  simp only [lift, Result.ok.injEq] at hy
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, uncurry_apply_pair]
  simp only [hcopy, bind_ok, hword, hy]

theorem eight_ok {w : Std.U64} {l : Text} (hl : l.length = 8) (hw : wordOctets w.val = l.map (·.val))
    {o} (h : read.eight_digits w = ok o) :
    o = none ∨ ∃ e : Std.U64, o = some e ∧ Digits l ∧ e.val = json.scan.valueFrom 0 l := by
  rw [read.eight_digits_eq] at h
  unfold read.eightDigitsSpec at h
  rw [hw, Result.ok.injEq] at h
  subst h
  split
  · rename_i hall
    have hd : Digits l := by
      intro b hb
      have := List.all_eq_true.mp hall b.val (List.mem_map_of_mem hb)
      simpa [isDigit] using this
    refine .inr ⟨_, rfl, hd, ?_⟩
    rw [eightValue_map]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := valueFrom_lt hd 0
    rw [hl] at this
    omega
  · exact .inl rfl

/-- What the digit loops answer: the digits from `a` to `a'`, and the value they write after `v`. -/
def DigitsRead (src : Slice Std.U8) (a : Std.Usize) (v : Nat) (v' : Std.U64) (a' : Std.Usize) : Prop :=
  ∃ s, Span src a s a' ∧ Digits s ∧ v'.val = json.scan.valueFrom v s

theorem DigitsRead.nil {src a} {v : Std.U64} : DigitsRead src a v.val v a :=
  ⟨[], Span.nil, by simp [Digits], rfl⟩

theorem DigitsRead.cons {src a s j v v1 v' a'} (hs : Span src a s j) (hd : Digits s)
    (hv : v1 = json.scan.valueFrom v s) (h : DigitsRead src j v1 v' a') : DigitsRead src a v v' a' := by
  obtain ⟨t, ht, hdt, hval⟩ := h
  refine ⟨s ++ t, hs.trans ht, ?_, by rw [hval, hv, json.scan.valueFrom_append]⟩
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  exacts [hd b hb, hdt b hb]

/-- The loop over words of eight digits. -/
theorem loop0_sound {src : Slice Std.U8} (fits : Fits src) {fin : Std.Usize}
    (hfin : fin.val ≤ src.val.length) :
    ∀ (n : Nat) (a : Std.Usize) (v v' : Std.U64) (a' : Std.Usize), fin.val - a.val = n →
      read.Parser.text_plain_unsigned_loop0 src v a fin = ok (v', a') → DigitsRead src a v.val v' a' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a v v' a' hn h
  unfold read.Parser.text_plain_unsigned_loop0 at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  unfold read.Parser.text_plain_unsigned_loop0.body at hb
  obtain ⟨i, hi, hb⟩ := bind_eq_ok hb
  have hiv := add_val hi
  have hiv : i.val = a.val + 8 := by rw [hiv]; rfl
  split at hb
  · rename_i hle
    have hle' : i.val ≤ fin.val := by scalar_tac
    obtain ⟨w, hw, hwo, hlen, j, hj, hspan⟩ := word_at_ok fits (a := a) (by omega)
    rw [hj, Result.ok.injEq] at hi
    subst hi
    rw [hw, bind_ok] at hb
    obtain ⟨o1, ho1, hb⟩ := bind_eq_ok hb
    simp only [core.option.Option.and_then, P.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
      P.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once] at ho1
    rcases eight_ok hlen hwo ho1 with rfl | ⟨e, rfl, hd, hev⟩
    · simp only [Result.ok.injEq] at hb
      subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact DigitsRead.nil
    · simp only at hb
      obtain ⟨i1, hi1, hb⟩ := bind_eq_ok hb
      obtain ⟨v1, hv1, hb⟩ := bind_eq_ok hb
      rw [Result.ok.injEq] at hb
      subst hb
      simp only at h
      have := ih _ (by omega) j v1 v' a' rfl (by unfold read.Parser.text_plain_unsigned_loop0; exact h)
      refine DigitsRead.cons hspan hd ?_ this
      rw [add_val hv1, mul_val hi1, hev, json.scan.valueFrom_eq v.val, hlen]
      rfl
  · simp only [Result.ok.injEq] at hb
    subst hb
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact DigitsRead.nil

/-- The loop over single digits. -/
theorem loop1_sound {src : Slice Std.U8} (fits : Fits src) {fin : Std.Usize} :
    ∀ (n : Nat) (a : Std.Usize) (v v' : Std.U64) (a' : Std.Usize), fin.val - a.val = n →
      read.Parser.text_plain_unsigned_loop1 src v a fin = ok (v', a') → DigitsRead src a v.val v' a' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a v v' a' hn h
  unfold read.Parser.text_plain_unsigned_loop1 at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  dsimp only at hb
  unfold read.Parser.text_plain_unsigned_loop1.body at hb
  have stop : r = done (v, a) → DigitsRead src a v.val v' a' := by
    rintro rfl
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact DigitsRead.nil
  split at hb
  · rename_i hlt
    have hlt' : a.val < fin.val := by scalar_tac
    simp only [get_eq, bind_ok, core.option.OptionShared0T.copied] at hb
    cases hr : rest src a with
    | nil => rw [hr] at hb; simp only [List.head?_nil, Result.ok.injEq] at hb; exact stop hb.symm
    | cons d t =>
      rw [hr] at hb
      simp only [List.head?_cons] at hb
      split at hb
      · split at hb
        · rename_i h1 h2
          obtain ⟨i, hi, hb⟩ := bind_eq_ok hb
          obtain ⟨i1, hi1, hb⟩ := bind_eq_ok hb
          obtain ⟨i2, hi2, hb⟩ := bind_eq_ok hb
          obtain ⟨v1, hv1, hb⟩ := bind_eq_ok hb
          obtain ⟨j, hj, hb⟩ := bind_eq_ok hb
          rw [Result.ok.injEq] at hb
          subst hb
          simp only at h
          obtain ⟨j', hj', hs, -⟩ := advance_one fits hr
          rw [hj, Result.ok.injEq] at hj'
          subst hj'
          have := ih _ (by have := hs.2; simp at this; omega) j v1 v' a' rfl
            (by unfold read.Parser.text_plain_unsigned_loop1; exact h)
          have hdig : isDigit d := digit_iff.mpr ⟨h1, h2⟩
          refine DigitsRead.cons hs (by simpa [Digits] using hdig) ?_ this
          simp only [lift, Result.ok.injEq] at hi2
          rw [add_val hv1, mul_val hi, ← hi2, core.convert.num.FromU64U8.from_val_eq]
          have := sub_val hi1
          simp only [json.scan.valueFrom_cons, json.scan.valueFrom_nil, json.scan.shift]
          have h48 : (48#u8 : Std.U8).val = 48 := rfl
          rw [h48] at this
          show _ = v.val * 10 + (d.val - 48)
          have h10 : (10#u64 : Std.U64).val = 10 := rfl
          rw [h10]; omega
        · rw [Result.ok.injEq] at hb; exact stop hb.symm
      · rw [Result.ok.injEq] at hb; exact stop hb.symm
  · rw [Result.ok.injEq] at hb; exact stop hb.symm

/-- What `text_plain_unsigned` answers: after space, an `int` and its value, or nothing. -/
def PlainRead (p : Parser) (o : Option Std.U64) (q : Parser) : Prop :=
  ∃ w j, Span p.src p.pos w j ∧ Ws w ∧
    ((o = none ∧ q = { p with pos := j }) ∨
     ∃ x t, o = some x ∧ q = { p with pos := q.pos } ∧ Span p.src j t q.pos ∧ Int t ∧
       x.val = json.scan.valueFrom 0 t)

theorem plain_unsigned_ok {p q : Parser} {max : Std.U64} {o} (fits : Fits p.src)
    (h : Parser.text_plain_unsigned p max = ok (o, q)) : PlainRead p o q := by
  unfold Parser.text_plain_unsigned at h
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  refine ⟨w, j, hs, hw, ?_⟩
  cases hr : rest p.src j with
  | nil =>
    rw [hr] at h
    simp only [List.head?_nil, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact .inl ⟨h.1.symm, h.2.symm⟩
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.num.U8.is_ascii_digit] at h
    split at h
    · rename_i hdig
      have hdig : 48 ≤ b.val ∧ b.val ≤ 57 := by simpa using hdig
      rw [as_bytes_bind] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      have hiv := sub_val hi
      simp only [lift, bind_ok] at h
      obtain ⟨k, hk, hsk, hrk⟩ := advance_one fits hr
      rw [hk, bind_ok] at h
      have hvalue : (core.convert.num.FromU64U8.from i).val = json.scan.shift 0 b := by
        rw [core.convert.num.FromU64U8.from_val_eq]
        have h48 : (48#u8 : Std.U8).val = 48 := rfl
        rw [h48] at hiv; unfold json.scan.shift; omega
      split at h
      · rename_i hne
        have hne : b.val ≠ 48 := by
          intro e; apply absurd hne; simp only [bne_iff_ne, ne_eq, Decidable.not_not]
          exact UScalar.eq_of_val_eq e
        obtain ⟨i2, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨v1, a1⟩, h0, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨v2, a2⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        have d0 := loop0_sound fits (by simp [Slice.len, Slice.length]) _ k _ v1 a1 rfl h0
        have d1 := loop1_sound fits _ a1 v1 v2 a2 rfl h1
        obtain ⟨o1, -, h⟩ := bind_eq_ok h
        obtain ⟨nx, -, h⟩ := bind_eq_ok h
        split at h
        · simp only [Result.ok.injEq, Prod.mk.injEq] at h
          exact .inl ⟨h.1.symm, h.2.symm⟩
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          cases b1
          · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨s0, hs0, hd0, hv0⟩ := d0
            obtain ⟨s1, hs1, hd1, hv1⟩ := d1
            refine .inr ⟨v2, b :: (s0 ++ s1), rfl, rfl, ?_, ?_, ?_⟩
            · have := hsk.trans (hs0.trans hs1); simpa using this
            · refine .inr ⟨b, s0 ++ s1, rfl, by omega, hdig.2, ?_⟩
              intro c hc
              rcases List.mem_append.mp hc with hc | hc
              exacts [hd0 c hc, hd1 c hc]
            · rw [hv1, hv0, hvalue, json.scan.valueFrom_cons, json.scan.valueFrom_append]
          · simp only [ite_true, Result.ok.injEq, Prod.mk.injEq] at h
            exact .inl ⟨h.1.symm, h.2.symm⟩
      · rename_i heq
        have hb48 : b = 48#u8 := UScalar.eq_of_val_eq (by simpa using heq)
        obtain ⟨o1, -, h⟩ := bind_eq_ok h
        obtain ⟨nx, -, h⟩ := bind_eq_ok h
        split at h
        · simp only [Result.ok.injEq, Prod.mk.injEq] at h
          exact .inl ⟨h.1.symm, h.2.symm⟩
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          cases b1
          · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            subst hb48
            refine .inr ⟨_, [48#u8], rfl, rfl, hsk, .inl rfl, ?_⟩
            rw [hvalue]; rfl
          · simp only [ite_true, Result.ok.injEq, Prod.mk.injEq] at h
            exact .inl ⟨h.1.symm, h.2.symm⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact .inl ⟨h.1.symm, h.2.symm⟩

/-! ## The number reader -/

/-- What a number read answers, where it is a `u64`: an `int`, and the value it writes. -/
def IntRead (p : Parser) (x : Std.U64) (q : Parser) : Prop :=
  q = { p with pos := q.pos } ∧ ∃ t, Span p.src p.pos t q.pos ∧ Int t ∧ x.val = json.scan.valueFrom 0 t

theorem unsigned_read_ok {p q : Parser} {max : Std.U64} {ex : Str} {x} (fits : Fits p.src)
    (h : de.unsigned_read true p max ex = ok (.Ok x, q)) :
    ∃ w j, Span p.src p.pos w j ∧ Ws w ∧ IntRead { p with pos := j } x q := by
  unfold de.unsigned_read de.peek_in at h
  simp only [ite_true] at h
  obtain ⟨w, j, hpk, hs, hw, -⟩ := text_peek_spec (p := p) fits
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  refine ⟨w, j, hs, hw, ?_⟩
  have number : ∀ {r1 : core.result.Result number.Num error.Error} {p2 : Parser},
      Parser.text_number { p with pos := j } = ok (r1, p2) →
      (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          match val with
          | number.Num.U64 value =>
            if value <= max
            then ok (core.result.Result.Ok value, p2)
            else do
              let error ← error.Error.invalid_value (error.Unexpected.Unsigned value) ex
              let e ← read.Parser.fix p2 error
              ok (core.result.Result.Err e, p2)
          | number.Num.I64 value => do
            let r1 ← U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from value
            match r1 with
            | core.result.Result.Ok value1 =>
              if value1 <= max
              then ok (core.result.Result.Ok value1, p2)
              else do
                let error ← error.Error.invalid_value (error.Unexpected.Signed value) ex
                let e ← read.Parser.fix p2 error
                ok (core.result.Result.Err e, p2)
            | core.result.Result.Err _ => do
              let error ← error.Error.invalid_value (error.Unexpected.Signed value) ex
              let e ← read.Parser.fix p2 error
              ok (core.result.Result.Err e, p2)
          | number.Num.F64 value => do
            let error ← error.Error.invalid_type (error.Unexpected.Float value) ex
            let e ← read.Parser.fix p2 error
            ok (core.result.Result.Err e, p2)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.U64 (core.convert.FromSame error.Error) residual
          ok (r1, p2)) = ok (.Ok x, q) → IntRead { p with pos := j } x q := by
    intro r1 p2 hn h
    cases r1 with
    | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
    | Ok n =>
      rw [branch_ok, bind_ok] at h
      obtain ⟨hq, t, ht, hv⟩ := text_number_sound (p := { p with pos := j }) fits hn
      simp only at h
      cases n with
      | U64 v =>
        rcases hv with ⟨-, hint, hval⟩ | ⟨u, -, hu, -⟩
        · simp only at h
          split at h
          · simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hq, t, ht, hint, hval⟩
          · obtain ⟨e, -, h⟩ := bind_eq_ok h; obtain ⟨e2, -, h⟩ := bind_eq_ok h; simp at h
        · exact absurd hu Bool.false_ne_true
      | I64 v =>
        have hneg : v.val < 0 := by
          rcases hv with ⟨hu, -⟩ | ⟨u, -, -, -, h0, -, hv⟩
          · cases hu
          · omega
        simp only at h
        obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        unfold U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from at hr2
        rw [dif_neg (by omega), Result.ok.injEq] at hr2
        subst hr2
        obtain ⟨e, -, h⟩ := bind_eq_ok h; obtain ⟨e2, -, h⟩ := bind_eq_ok h; simp at h
      | F64 v =>
        simp only at h
        obtain ⟨e, -, h⟩ := bind_eq_ok h; obtain ⟨e2, -, h⟩ := bind_eq_ok h; simp at h
  cases hr : rest p.src j with
  | nil => rw [hr] at h; exact absurd h err_ne
  | cons b r =>
    rw [hr] at h
    simp only [List.head?_cons] at h
    split at h
    · obtain ⟨⟨r1, p2⟩, hn, h⟩ := bind_eq_ok h
      exact number hn h
    · split at h
      · split at h
        · obtain ⟨⟨r1, p2⟩, hn, h⟩ := bind_eq_ok h
          exact number hn h
        · obtain ⟨⟨e, p2⟩, -, h⟩ := bind_eq_ok h; simp at h
      · obtain ⟨⟨e, p2⟩, -, h⟩ := bind_eq_ok h; simp at h

/-- `decode_unsigned` reads an `int` after space, and answers the value its digits write. -/
theorem decode_unsigned_ok {p q : Parser} {max : Std.U64} {ex : Str} {x} (fits : Fits p.src)
    (ht : p.Text) (h : de.decode_unsigned p max ex = ok (.Ok x, q)) :
    ∃ w j, Span p.src p.pos w j ∧ Ws w ∧ IntRead { p with pos := j } x q := by
  unfold de.decode_unsigned at h
  simp only [tree_text ht, bind_ok, uncurry_apply_pair] at h
  obtain ⟨⟨o1, p2⟩, hpu, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨w, j, hs, hw, hcase⟩ := plain_unsigned_ok fits hpu
  rcases hcase with ⟨rfl, rfl⟩ | ⟨x1, t, rfl, hq, hst, hint, hv⟩
  · obtain ⟨w', j', hs', hw', hir⟩ := unsigned_read_ok (p := { p with pos := j }) fits h
    exact ⟨w ++ w', j', hs.trans hs', Ws.append hw hw', hir⟩
  · simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w, j, hs, hw, hq, t, hst, hint, hv⟩

/-- A number that writes `x` with no sign, fraction or exponent. -/
def U64R (j : JVal) (x : Std.U64) : Prop := ∃ t, j = .num t ∧ Int t ∧ x.val = json.scan.valueFrom 0 t

/-- **`u64`.** It reads an `int`, and answers the value its digits write. -/
theorem u64_sound : DecodeSound U64.Insts.JsonDeDecode.decode U64R := by
  intro p x q ⟨fits, hv, hi, hp⟩ h
  unfold U64.Insts.JsonDeDecode.decode at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨mx, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, p1⟩, hd, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r1 with
  | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok val =>
    rw [branch_ok, bind_ok] at h
    simp only [core.convert.TryFromTUNever.Blanket.try_from, core.convert.IntoFrom,
      core.convert.IntoFrom.into, core.convert.FromSame, bind_ok] at h
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq,
      core.convert.FromSame.from] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨w, j, hs, hw, hq, t, hst, hint, hval⟩ := decode_unsigned_ok fits hp.1 hd
    refine ⟨by rw [hq], by rw [hq]; exact plain_at hp _, w, t, .num t, hs.trans hst, hw,
      .number (.inl ⟨t, [], [], by simp, hint, .inl rfl, .inl rfl⟩), t, rfl, hint, hval⟩

end json.read
