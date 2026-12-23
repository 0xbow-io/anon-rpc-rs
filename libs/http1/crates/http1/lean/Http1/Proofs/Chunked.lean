/-
The chunked decoder on the extracted code. `decode_spec`: from every state the decoder reaches,
`decode` is the automaton of `Http1.Spec.Chunked` (RFC 9112 7.1) over the input's octets. It
fails exactly where the automaton has no step, and otherwise takes the octets the automaton
reads, appends the data octets it gives and stops in the automaton's state. The one hypothesis is
room in `out` for the input (`usize::MAX` octets in all), which `Vec` keeps in Rust. `new_spec`:
a new decoder is the automaton's start. Hex digits are ct-hex's `nibble`, bound to its extraction
and proved there (`ct_hex.nibble_spec`). The octet classes are the decoder's table `CLASS`, which
`class_table` checks against the specification's classes for every octet by `decide`.
-/
import Http1.Funs
import Http1.Spec.Chunked
import CtHex.Proofs.Entry
open Aeneas Aeneas.Std Result

namespace http1

open Http1.Chunked

attribute [local step] ct_hex.nibble_spec

@[step] theorem get_at_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ o => o = s.val[i.val]? ⦄ := by
  simp [core.slice.Slice.get, WP.spec_ok]

@[step] theorem first_spec {T : Type} (s : Slice T) :
    core.slice.Slice.first s ⦃ o => o = s.val.head? ⦄ := by
  simp [core.slice.Slice.first, WP.spec_ok]

/-- `?` on an error of the same type passes the error on. -/
theorem residual_eq {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `out.extend_from_slice(s)` appends `s`, given room for it. -/
@[step] theorem extend_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ := by
  simp only [alloc.vec.Vec.extend_from_slice, h, _root_.dite_true]
  apply WP.spec_bind (List.clone_spec (fun x _ => by
    simp [liftFun1, core.clone.impls.CloneU8.clone]))
  rintro l ⟨hl, -⟩
  simp [WP.spec_ok, hl]

/-- `s.get(..e)` is the first `e` elements, given `e` at most the length. -/
@[step] theorem get_to_spec (s : Slice Std.U8) (e : Std.Usize) (h : e.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := e }
      ⦃ o => ∃ t : Slice Std.U8, o = some t ∧ t.val = s.val.take e.val ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, h]

/-- `s.get(i..)` is all but the first `i` elements, given `i` at most the length. -/
@[step] theorem get_from_spec (s : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i }
      ⦃ o => ∃ t : Slice Std.U8, o = some t ∧ t.val = s.val.drop i.val ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, h]

/-- `usize::try_from(x).unwrap_or(usize::MAX)`: `x`, or `usize::MAX` past it. -/
@[step] theorem usize_of_spec (x : Std.U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
      ⦃ r => (core.result.Result.unwrap_or r core.num.Usize.MAX).val = min x.val Usize.max ⦄ := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  split <;> rename_i h <;> rw [UScalar.max_USize_eq] at h <;>
    simp only [WP.spec_ok, core.result.Result.unwrap_or]
  · have hm : x.val % 2 ^ UScalarTy.Usize.numBits = x.val := by
      apply Nat.mod_eq_of_lt
      simp only [Usize.max, Usize.numBits] at h
      have := Nat.two_pow_pos UScalarTy.Usize.numBits
      omega
    rw [UScalar.cast_val_eq, hm]; omega
  · simp [core.num.Usize.MAX]; omega

/-- `u64::try_from(n)` for an `n` that fits. -/
@[step] theorem u64_of_spec (x : Std.Usize) (h : x.val ≤ U64.max) :
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x
      ⦃ r => ∃ y : Std.U64, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  simp [h, WP.spec_ok]

theorem hex_lt {b x : Nat} (h : hex b = some x) : x < 16 := by
  unfold hex ct_hex.hexValue at h
  split_ifs at h <;> simp at h <;> omega

theorem shift_or (v x : Nat) (hx : x < 16) : (v <<< 4) ||| x = 16 * v + x := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hx), Nat.shiftLeft_eq]; ring

@[step] theorem line_max_spec : chunked.CHUNK_LINE_BYTES_MAX ⦃ x => x.val = lineMax ⦄ := by
  unfold chunked.CHUNK_LINE_BYTES_MAX lineMax; step*

@[step] theorem trailer_max_spec : chunked.TRAILER_BYTES_MAX ⦃ x => x.val = trailerMax ⦄ := by
  unfold chunked.TRAILER_BYTES_MAX trailerMax; step*

@[step] theorem extension_max_spec :
    chunked.EXTENSION_BYTES_MAX ⦃ x => x.val = extensionMax ⦄ := by
  unfold chunked.EXTENSION_BYTES_MAX extensionMax; step*

theorem fields_max_val : chunked.TRAILER_FIELDS_MAX.val = fieldsMax := by
  simp [chunked.TRAILER_FIELDS_MAX, fieldsMax]

theorem size_start_eq : chunked.SIZE_START = chunked.State.Size 0#u64 0#u8 .Digits := by
  unfold chunked.SIZE_START; rfl

/-! ## Octet classes -/

@[step] theorem is_space_spec (b : Std.U8) : chunked.is_space b ⦃ r => r = isSpace b.val ⦄ := by
  unfold chunked.is_space isSpace
  split_ifs <;> simp_all [WP.spec_ok, UScalar.eq_equiv, UScalar.ofNat]

/-- The class bits the table gives an octet. -/
def classBits (b : Nat) : Nat := (chunked.CLASS.val.getD b 0#u8).val

theorem in_class_spec (b c : Std.U8) :
    chunked.in_class b c ⦃ r => r = decide (classBits b.val &&& c.val ≠ 0) ⦄ := by
  unfold chunked.in_class
  have hb : b.val < 256 := by scalar_tac
  have hlen : chunked.CLASS.val.length = 256 := by simpa using chunked.CLASS.property
  have hi : (core.convert.num.FromUsizeU8.from b).val = b.val := by
    simp [core.convert.num.FromUsizeU8.from_val_eq]
  have hget : (Array.to_slice chunked.CLASS).val[(core.convert.num.FromUsizeU8.from b).val]? =
      some (chunked.CLASS.val.getD b.val 0#u8) := by
    simp [Array.to_slice, hi, hlen, hb, List.getD_eq_getElem?_getD]
  simp only [lift, bind_ok]
  refine WP.spec_bind (get_at_spec _ _) ?_
  intro o ho
  rw [ho, hget]
  unfold classBits
  generalize chunked.CLASS.val.getD b.val 0#u8 = x
  simp only [WP.spec_ok]
  by_cases h : x.val &&& c.val = 0
  · have : x &&& c = 0#u8 := UScalar.eq_of_val_eq (by simp [UScalar.val_and, h])
    simp [this, h]
  · have : x &&& c ≠ 0#u8 := fun e => h (by simpa [UScalar.val_and] using congrArg UScalar.val e)
    simp [bne_iff_ne.mpr this, h]

set_option maxRecDepth 100000 in
/-- The table's bits are the octet classes. -/
theorem class_table : ∀ b : Nat, b < 256 →
    decide (classBits b &&& 2 ≠ 0) = isTchar b ∧ decide (classBits b &&& 4 ≠ 0) = isQdtext b ∧
      decide (classBits b &&& 8 ≠ 0) = isFieldByte b := by
  unfold classBits chunked.CLASS
  decide

@[step] theorem is_tchar_spec (b : Std.U8) : chunked.is_tchar b ⦃ r => r = isTchar b.val ⦄ := by
  unfold chunked.is_tchar
  refine WP.spec_mono (in_class_spec _ _) ?_
  intro r hr
  rw [hr, ← (class_table b.val (by scalar_tac)).1]
  simp [chunked.TCHAR]

@[step] theorem is_qdtext_spec (b : Std.U8) :
    chunked.is_qdtext b ⦃ r => r = isQdtext b.val ⦄ := by
  unfold chunked.is_qdtext
  refine WP.spec_mono (in_class_spec _ _) ?_
  intro r hr
  rw [hr, ← (class_table b.val (by scalar_tac)).2.1]
  simp [chunked.QDTEXT]

@[step] theorem is_field_byte_spec (b : Std.U8) :
    chunked.is_field_byte b ⦃ r => r = isFieldByte b.val ⦄ := by
  unfold chunked.is_field_byte
  refine WP.spec_mono (in_class_spec _ _) ?_
  intro r hr
  rw [hr, ← (class_table b.val (by scalar_tac)).2.2]
  simp [chunked.FIELD]

/-! ## Lines -/

/-- The automaton's place in a chunk-size line. -/
def absLine : chunked.Line → Line
  | .Digits => .digits
  | .Space => .space
  | .NameStart => .nameStart
  | .Name => .name
  | .NameEnd => .nameEnd
  | .ValueStart => .valueStart
  | .Token => .token
  | .Quoted => .quoted
  | .Escape => .escape
  | .Closed => .closed
  | .ValueEnd => .valueEnd
  | .Lf => .lf

/-- The automaton's place in a trailer line. -/
def absField : chunked.Field → Field
  | .Start => .start
  | .Name => .name
  | .Value => .value
  | .Lf => .lf
  | .EndLf => .endLf

@[step] theorem in_extension_spec (l : chunked.Line) :
    chunked.in_extension l ⦃ r => r = inExtension (absLine l) ⦄ := by
  cases l <;> simp [chunked.in_extension, inExtension, absLine, WP.spec_ok]

@[step] theorem after_value_spec (b : Std.U8) :
    chunked.after_value b ⦃ r => r.map absLine = afterValue b.val ⦄ := by
  unfold chunked.after_value afterValue
  step* <;> (try split_ifs) <;> simp_all [WP.spec_ok, UScalar.eq_equiv, UScalar.ofNat, absLine]

@[step] theorem line_next_spec (l : chunked.Line) (b : Std.U8) :
    chunked.line_next l b ⦃ r => r.map absLine = lineNext (absLine l) b.val ⦄ := by
  cases l <;> unfold chunked.line_next <;> simp only [absLine, lineNext]
  all_goals (step* <;> (try split_ifs) <;> simp_all [WP.spec_ok, UScalar.eq_equiv, UScalar.ofNat, absLine])

@[step] theorem field_next_spec (f : chunked.Field) (b : Std.U8) :
    chunked.field_next f b ⦃ r => r.map absField = fieldNext (absField f) b.val ⦄ := by
  cases f <;> unfold chunked.field_next <;> simp only [absField, fieldNext]
  all_goals (step* <;> (try split_ifs) <;> simp_all [WP.spec_ok, UScalar.eq_equiv, UScalar.ofNat, absField])

/-! ## The decoder's state -/

/-- The automaton's phase of a decoder state. -/
def absPhase : chunked.State → Phase
  | .Size v d l => .size v.val d.val (absLine l)
  | .Data l => .data l.val
  | .DataEnd c => .dataEnd c
  | .Trailer f => .trailer (absField f)
  | .Done => .done

/-- The automaton's state of a decoder. -/
def abs (d : chunked.ChunkedDecoder) : St :=
  ⟨absPhase d.state, d.line_bytes.val, d.trailer_bytes.val, d.extension_bytes.val,
    d.trailer_fields.val⟩

/-- What every reachable decoder state keeps: the counters within their caps, a size within its
digits, and chunk data with an octet left. -/
def PhaseOk : chunked.State → Prop
  | .Size v d _ => d.val ≤ digitsMax ∧ v.val < 16 ^ d.val
  | .Data l => 0 < l.val
  | _ => True

def Inv (d : chunked.ChunkedDecoder) : Prop :=
  d.line_bytes.val ≤ lineMax ∧ d.trailer_bytes.val ≤ trailerMax ∧
    d.extension_bytes.val ≤ extensionMax ∧ d.trailer_fields.val ≤ fieldsMax ∧ PhaseOk d.state

theorem line_end_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (size : Std.U64) :
    self.line_end byte size ⦃ r =>
      match r.1 with
      | .Ok st => lineEnd size.val byte.val = some (absPhase st) ∧
          r.2 = { self with line_bytes := 0#u32 } ∧ PhaseOk st
      | .Err _ => lineEnd size.val byte.val = none ⦄ := by
  unfold chunked.ChunkedDecoder.line_end lineEnd
  split_ifs <;> simp_all [WP.spec_ok, UScalar.eq_equiv, absPhase, absField, PhaseOk] <;> omega

theorem extension_byte_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (size : Std.U64)
    (digits : Std.U8) (line : chunked.Line) (he : self.extension_bytes.val ≤ extensionMax)
    (hd : digits.val ≤ digitsMax) (hv : size.val < 16 ^ digits.val) :
    self.extension_byte byte size digits line ⦃ r =>
      match r.1 with
      | .Ok st => extensionByte size.val digits.val (absLine line) self.extension_bytes.val
            byte.val = some (absPhase st, r.2.extension_bytes.val) ∧
          r.2.line_bytes = self.line_bytes ∧ r.2.trailer_bytes = self.trailer_bytes ∧
          r.2.trailer_fields = self.trailer_fields ∧ r.2.extension_bytes.val ≤ extensionMax ∧
          PhaseOk st
      | .Err _ => extensionByte size.val digits.val (absLine line) self.extension_bytes.val
            byte.val = none ⦄ := by
  unfold chunked.ChunkedDecoder.extension_byte extensionByte
  have h0 : (core.convert.num.FromU32Bool.from false).val = 0 := by
    simp [core.convert.num.FromU32Bool.from]
  have h1 : (core.convert.num.FromU32Bool.from true).val = 1 := by
    simp [core.convert.num.FromU32Bool.from]
  step with in_extension_spec
  have hcount : ∀ c : Bool, c = (inExtension (absLine line) && decide (byte.val ≠ 13)) →
      (if b then ok (byte != 13#u8) else ok false : Result Bool) = ok c := by
    intro c hc'
    subst hc'
    cases hb : inExtension (absLine line)
    · simp [b_post, hb]
    simp only [b_post, hb, Bool.true_and, ite_true]
    by_cases h : byte.val = 13
    · have : byte = 13#u8 := UScalar.eq_of_val_eq (by simp [h])
      simp [this]
    · have : byte ≠ 13#u8 := fun e => h (by simp [e])
      have hne := bne_iff_ne.mpr this
      simp [hne, h]
  rw [hcount _ rfl]
  generalize (inExtension (absLine line) && decide (byte.val ≠ 13)) = c
  cases c
  all_goals
    simp only [bind_ok, lift]
    step*
    all_goals simp_all [extensionMax, PhaseOk, absPhase]
    all_goals scalar_tac


theorem size_byte_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (size : Std.U64)
    (digits : Std.U8) (line : chunked.Line) (hl : self.line_bytes.val ≤ lineMax)
    (he : self.extension_bytes.val ≤ extensionMax) (hd : digits.val ≤ digitsMax)
    (hv : size.val < 16 ^ digits.val) :
    self.size_byte byte size digits line ⦃ r =>
      match r.1 with
      | .Ok st => sizeByte size.val digits.val (absLine line) self.line_bytes.val
            self.extension_bytes.val byte.val =
            some (absPhase st, r.2.line_bytes.val, r.2.extension_bytes.val) ∧
          r.2.trailer_bytes = self.trailer_bytes ∧ r.2.trailer_fields = self.trailer_fields ∧
          r.2.line_bytes.val ≤ lineMax ∧ r.2.extension_bytes.val ≤ extensionMax ∧ PhaseOk st
      | .Err _ => sizeByte size.val digits.val (absLine line) self.line_bytes.val
            self.extension_bytes.val byte.val = none ⦄ := by
  unfold chunked.ChunkedDecoder.size_byte
  have hl' : self.line_bytes.val ≤ 4096 := hl
  step as ⟨i, hi⟩
  step with line_max_spec as ⟨i1, hi1⟩
  by_cases hgt : i > i1
  · simp only [hgt, ↓reduceIte]
    have : lineMax < self.line_bytes.val + 1 := by scalar_tac
    simp [WP.spec_ok, sizeByte, this]
  simp only [hgt, ↓reduceIte]
  have hle : ¬ lineMax < self.line_bytes.val + 1 := by scalar_tac
  have hil : i.val ≤ lineMax := by omega
  have hlt' : self.line_bytes.val < lineMax := by omega
  -- An octet past the digits: `extension_byte` on the counted line.
  have hext : ∀ l : chunked.Line, l ≠ .Lf →
      chunked.ChunkedDecoder.extension_byte { self with line_bytes := i } byte size digits l
        ⦃ r => match r.1 with
          | .Ok st => (extensionByte size.val digits.val (absLine l) self.extension_bytes.val
                byte.val).map (fun (p, e) => (p, self.line_bytes.val + 1, e)) =
                some (absPhase st, r.2.line_bytes.val, r.2.extension_bytes.val) ∧
              r.2.trailer_bytes = self.trailer_bytes ∧ r.2.trailer_fields = self.trailer_fields ∧
              r.2.line_bytes.val ≤ lineMax ∧ r.2.extension_bytes.val ≤ extensionMax ∧ PhaseOk st
          | .Err _ => (extensionByte size.val digits.val (absLine l) self.extension_bytes.val
                byte.val).map (fun (p, e) => (p, self.line_bytes.val + 1, e)) = none ⦄ := by
    intro l _
    refine WP.spec_mono (extension_byte_spec _ byte size digits l he hd hv) ?_
    rintro ⟨r, d⟩ h
    rcases r with st | e
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      simp only at h1 h2 h3 h4 h5 h6 ⊢
      rw [h1]
      simp [h2, h3, h4, h5, h6, hi, hlt']
    · simp only at h ⊢
      rw [h]; rfl
  simp only [sizeByte, hle, ite_false]
  cases line
  case Lf =>
    refine WP.spec_mono (line_end_spec _ byte size) ?_
    rintro ⟨r, d⟩ h
    rcases r with st | e
    · obtain ⟨h1, h2, h3⟩ := h
      simp only at h1 h2 ⊢
      subst h2
      simp [absLine, h1, h3, he, lineMax]
    · simp only at h ⊢
      simp [absLine, h]
  case Digits =>
    simp only [absLine]
    step as ⟨o, ho⟩
    rcases o with _ | v
    · simp only [Option.map_none] at ho
      simp only [hex, ← ho]
      by_cases h0 : digits = 0#u8
      · simp only [h0, ↓reduceIte]
        have : digits.val = 0 := by scalar_tac
        simp [WP.spec_ok, this]
      · simp only [h0, ↓reduceIte]
        have : digits.val ≠ 0 := by intro h; apply h0; scalar_tac
        simp only [this, ite_false]
        have hx := hext .Digits (by simp)
        simp only [absLine] at hx
        exact hx
    · simp only [Option.map_some] at ho
      simp only [hex, ← ho]
      by_cases hdm : digits ≥ chunked.CHUNK_SIZE_DIGITS_MAX
      · simp only [hdm, ↓reduceIte]
        have : digitsMax ≤ digits.val := by
          simp only [chunked.CHUNK_SIZE_DIGITS_MAX] at hdm; simp [digitsMax]; scalar_tac
        simp [WP.spec_ok, this]
      · simp only [hdm, ↓reduceIte]
        have hlt : digits.val < digitsMax := by
          simp only [chunked.CHUNK_SIZE_DIGITS_MAX] at hdm; simp [digitsMax]; scalar_tac
        have hx : v.val < 16 := hex_lt ho.symm
        have hnot : ¬ digitsMax ≤ digits.val := by omega
        simp only [hnot, ↓reduceIte]
        simp only [digitsMax] at hlt hd
        have hp : 16 ^ digits.val ≤ 16 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
        step*
        have hlt2 : size.val <<< 4 < U64.size := by
          have hs : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
          rw [Nat.shiftLeft_eq, hs]; omega
        have h4 : i4.val = 16 * size.val + v.val := by
          rw [i4_post, UScalar.val_or, i2_post, i3_post, Nat.mod_eq_of_lt hlt2, shift_or _ _ hx]
        have h7 : i4.val < 16 ^ i5.val := by rw [h4, i5_post, pow_succ]; omega
        have h6 : i5.val ≤ 16 := by rw [i5_post]; omega
        have h8 : 16 * size.val + v.val < 16 ^ (digits.val + 1) := by rw [← h4, ← i5_post]; exact h7
        simp [absPhase, absLine, PhaseOk, digitsMax, h4, i5_post, hi, hlt', he, hlt, h8]
  all_goals
    simp only [absLine]
    exact hext _ (by simp)

theorem field_end_spec (self : chunked.ChunkedDecoder) (byte : Std.U8)
    (hf : self.trailer_fields.val ≤ fieldsMax) :
    self.field_end byte ⦃ r =>
      match r.1 with
      | .Ok st => trailerByte .lf self.trailer_fields.val byte.val =
            some (absPhase st, r.2.trailer_fields.val) ∧
          r.2 = { self with trailer_fields := r.2.trailer_fields } ∧
          r.2.trailer_fields.val ≤ fieldsMax ∧ PhaseOk st
      | .Err _ => trailerByte .lf self.trailer_fields.val byte.val = none ⦄ := by
  unfold chunked.ChunkedDecoder.field_end trailerByte
  have hmax := fields_max_val
  split_ifs <;> (try step*) <;>
    simp_all [WP.spec_ok, UScalar.eq_equiv, absPhase, absField, PhaseOk, fieldsMax] <;> omega

theorem trailer_byte_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (field : chunked.Field)
    (ht : self.trailer_bytes.val ≤ trailerMax) (hf : self.trailer_fields.val ≤ fieldsMax) :
    self.trailer_byte byte field ⦃ r =>
      match r.1 with
      | .Ok st => ¬ trailerMax < self.trailer_bytes.val + 1 ∧
          trailerByte (absField field) self.trailer_fields.val byte.val =
            some (absPhase st, r.2.trailer_fields.val) ∧
          r.2.trailer_bytes.val = self.trailer_bytes.val + 1 ∧ r.2.line_bytes = self.line_bytes ∧
          r.2.extension_bytes = self.extension_bytes ∧ r.2.trailer_fields.val ≤ fieldsMax ∧
          PhaseOk st
      | .Err _ => trailerMax < self.trailer_bytes.val + 1 ∨
          trailerByte (absField field) self.trailer_fields.val byte.val = none ⦄ := by
  unfold chunked.ChunkedDecoder.trailer_byte
  have ht' : self.trailer_bytes.val ≤ 16383 := ht
  step as ⟨i, hi⟩
  step with trailer_max_spec as ⟨i1, hi1⟩
  by_cases hgt : i > i1
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
    left; scalar_tac
  simp only [hgt, ↓reduceIte]
  have hle : ¬ trailerMax < self.trailer_bytes.val + 1 := by scalar_tac
  have hnext : ∀ f : chunked.Field, f ≠ .Lf → f ≠ .EndLf →
      (do
        let o ← chunked.field_next f byte
        match o with
        | none => ok (core.result.Result.Err (), { self with trailer_bytes := i })
        | some next => ok (core.result.Result.Ok (chunked.State.Trailer next),
            { self with trailer_bytes := i }) :
        Result ((core.result.Result chunked.State chunked.ChunkedError) ×
          chunked.ChunkedDecoder)) ⦃ r =>
      match r.1 with
      | .Ok st => ¬ trailerMax < self.trailer_bytes.val + 1 ∧
          trailerByte (absField f) self.trailer_fields.val byte.val =
            some (absPhase st, r.2.trailer_fields.val) ∧
          r.2.trailer_bytes.val = self.trailer_bytes.val + 1 ∧ r.2.line_bytes = self.line_bytes ∧
          r.2.extension_bytes = self.extension_bytes ∧ r.2.trailer_fields.val ≤ fieldsMax ∧
          PhaseOk st
      | .Err _ => trailerMax < self.trailer_bytes.val + 1 ∨
          trailerByte (absField f) self.trailer_fields.val byte.val = none ⦄ := by
    intro f h1 h2
    step with field_next_spec as ⟨o, ho⟩
    have hspec : trailerByte (absField f) self.trailer_fields.val byte.val =
        (fieldNext (absField f) byte.val).map fun f' => (.trailer f', self.trailer_fields.val) := by
      cases f <;> simp_all [trailerByte, absField]
    rcases o with _ | next
    · simp only [Option.map_none] at ho
      simp [WP.spec_ok, hspec, ← ho]
    · simp only [Option.map_some] at ho
      simp [WP.spec_ok, hspec, ← ho, absPhase, PhaseOk, hi, hle, hf]
  cases field
  case Lf =>
    refine WP.spec_mono (field_end_spec _ byte hf) ?_
    rintro ⟨r, d⟩ h
    rcases r with st | e
    · obtain ⟨h1, h2, h3, h4⟩ := h
      simp only at h1 h2 h3 h4 ⊢
      rw [h2]
      simp [absField, h1, h3, h4, hi, hle]
    · simp only at h ⊢
      exact Or.inr (by simpa [absField] using h)
  case EndLf =>
    by_cases h10 : byte = 10#u8
    · simp only [h10, ↓reduceIte, WP.spec_ok]
      simp [absField, trailerByte, absPhase, PhaseOk, hi, hle, hf]
    · simp only [h10, ↓reduceIte]
      have hn : byte.val ≠ 10 := fun e => h10 (UScalar.eq_of_val_eq (by simp [e]))
      step with field_next_spec as ⟨o, ho⟩
      have : o = none := by
        cases o <;> simp_all [absField, fieldNext]
      subst this
      simp [WP.spec_ok, absField, trailerByte, hn]
  all_goals exact hnext _ (by simp) (by simp)

/-- One octet of framing (any phase but chunk data) is one step of the automaton. -/
theorem step_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (hi : Inv self)
    (hd : ∀ l, self.state ≠ .Data l) :
    self.step byte ⦃ r =>
      match r.1 with
      | .Ok _ => Http1.Chunked.step (abs self) byte.val = some (abs r.2, []) ∧ Inv r.2
      | .Err _ => Http1.Chunked.step (abs self) byte.val = none ⦄ := by
  obtain ⟨state, lb, tb, eb, fb⟩ := self
  obtain ⟨hl, ht, he, hf, hp⟩ := hi
  unfold chunked.ChunkedDecoder.step
  cases state with
  | Size v d l =>
    obtain ⟨hd', hv⟩ := hp
    step with size_byte_spec
    rename_i self1
    rcases r with st | e <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq,
        WP.spec_ok] at r_post ⊢
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := r_post
      simp only at hl ht he hf
      simp [abs, absPhase, Http1.Chunked.step, h1, Inv, h2, h3, h4, h5, h6, ht, hf]
    · simp [abs, absPhase, Http1.Chunked.step, r_post, residual_eq, WP.spec_ok]
  | Data l => exact absurd rfl (hd l)
  | DataEnd c =>
    simp only [abs, absPhase, Http1.Chunked.step, Inv, PhaseOk, size_start_eq] at *
    cases c <;> split_ifs <;> simp_all [absLine]
  | Trailer f =>
    step with trailer_byte_spec
    rename_i self1
    rcases r with st | e <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq,
        WP.spec_ok] at r_post ⊢
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := r_post
      simp only at hl ht he hf
      have h8 : self1.trailer_bytes.val ≤ trailerMax := by omega
      have h9 : tb.val < trailerMax := by omega
      simp [abs, absPhase, Http1.Chunked.step, h1, h2, h3, h4, h5, h6, h7, h8, h9, Inv, hl, he]
    · rcases r_post with h | h
      · simp [abs, absPhase, Http1.Chunked.step, h, residual_eq, WP.spec_ok]
      · simp [abs, absPhase, Http1.Chunked.step, h, residual_eq, WP.spec_ok]
  | Done => simp [abs, absPhase, Http1.Chunked.step, WP.spec_ok]

/-- The octets' values. -/
def vals (l : List Std.U8) : List Nat := l.map (·.val)

/-- What one `advance` leaves: it took a nonempty prefix of `rest`, over which the automaton
reaches the decoder's new state and gives the octets appended to `out`; or it failed where the
automaton has no step. -/
def Took (self : chunked.ChunkedDecoder) (rest : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (r : core.result.Result Std.Usize chunked.ChunkedError × chunked.ChunkedDecoder ×
      alloc.vec.Vec Std.U8) : Prop :=
  match r.1 with
  | .Ok n => 0 < n.val ∧ n.val ≤ rest.length ∧ Inv r.2.1 ∧
      ∃ o, r.2.2.val = out.val ++ o ∧ o.length ≤ n.val ∧
        feed (abs self) (vals rest.val) =
          (feed (abs r.2.1) ((vals rest.val).drop n.val)).map
            fun (t, o', m) => (t, vals o ++ o', m + n.val)
  | .Err _ => feed (abs self) (vals rest.val) = none

/-- `data` copies chunk data: as many octets as are left of the chunk and of `rest`. -/
theorem data_spec (left : Std.U64) (lb tb eb fb : Std.U32) (rest : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hi : Inv ⟨.Data left, lb, tb, eb, fb⟩) (hr : 0 < rest.length)
    (hc : out.length + rest.length ≤ Usize.max) :
    chunked.ChunkedDecoder.data ⟨.Data left, lb, tb, eb, fb⟩ rest left out ⦃ r =>
      Took ⟨.Data left, lb, tb, eb, fb⟩ rest out r ⦄ := by
  unfold Took
  have hl0 : 0 < left.val := hi.2.2.2.2
  unfold chunked.ChunkedDecoder.data
  step*
  subst o_post
  have hlen : rest.len.val = rest.length := Slice.len_val rest
  have htk : take.val = min left.val rest.length := by
    rw [take_post, core.cmp.impls.OrdUsize.min_val, hlen, i_post, r_post]
    have := Slice.length_ineq rest; simp only [Slice.length] at this ⊢; omega
  have htl : t.length = take.val := by
    simp only [Slice.length, o_post1, List.length_take]; simp only [Slice.length] at htk; omega
  have hU : take.val ≤ U64.max := by have := U64.le_max left; rw [U64.max_eq]; omega
  have hext : out.length + t.length ≤ Usize.max := by
    simp only [Slice.length, alloc.vec.Vec.length] at hc htl htk ⊢; omega
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    bind_tc_ok]
  step with extend_spec
  step*
  subst r2_post
  simp only [core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    bind_tc_ok]
  step*
  all_goals
    have hk0 : 0 < take.val := by simp only [Slice.length] at hr htk; omega
    have hkl : take.val ≤ rest.length := by omega
    have hfeed := feed_data take.val left.val lb.val tb.val eb.val fb.val (vals rest.val) hk0
      (by omega)
      (by simp only [vals, List.length_map]; exact hkl)
    have hvt : (vals rest.val).take take.val = vals t.val := by simp [vals, o_post1, List.map_take]
    obtain ⟨hl, ht, he, hf, -⟩ := hi
  · rename_i h0
    have hkt : take.val = left.val := by have := congrArg UScalar.val h0; simp at this; omega
    refine ⟨hk0, hkl, ⟨hl, ht, he, hf, trivial⟩, t.val, out1_post, by simp [htl], ?_⟩
    rw [show abs ⟨.Data left, lb, tb, eb, fb⟩ = ⟨.data left.val, lb.val, tb.val, eb.val, fb.val⟩
      from rfl, hfeed, hvt]
    simp only [hkt, ite_true, abs, absPhase]
  · rename_i h0
    have hkt : take.val ≠ left.val := by
      intro h; apply h0; apply UScalar.eq_of_val_eq; simp [left1_post, r2_post1, h]
    refine ⟨hk0, hkl, ⟨hl, ht, he, hf, by simp [PhaseOk, left1_post, r2_post1]; omega⟩, t.val,
      out1_post,
      by simp [htl], ?_⟩
    rw [show abs ⟨.Data left, lb, tb, eb, fb⟩ = ⟨.data left.val, lb.val, tb.val, eb.val, fb.val⟩
      from rfl, hfeed, hvt]
    simp only [hkt, ite_false, abs, absPhase, left1_post, r2_post1]

/-- One octet of a chunk-size line is one step of the automaton. -/
theorem size_step {cur self1 : chunked.ChunkedDecoder} {size : Std.U64} {digits : Std.U8}
    {line : chunked.Line} {b : Nat} {st : chunked.State}
    (h1 : sizeByte size.val digits.val (absLine line) cur.line_bytes.val
      cur.extension_bytes.val b = some (absPhase st, self1.line_bytes.val, self1.extension_bytes.val))
    (h2 : self1.trailer_bytes = cur.trailer_bytes) (h3 : self1.trailer_fields = cur.trailer_fields) :
    Http1.Chunked.step (abs { cur with state := .Size size digits line }) b =
      some (abs { self1 with state := st }, []) := by
  simp [abs, absPhase, Http1.Chunked.step, h1, h2, h3]

theorem size_stuck {cur : chunked.ChunkedDecoder} {size : Std.U64} {digits : Std.U8}
    {line : chunked.Line} {b : Nat}
    (h : sizeByte size.val digits.val (absLine line) cur.line_bytes.val
      cur.extension_bytes.val b = none) :
    Http1.Chunked.step (abs { cur with state := .Size size digits line }) b = none := by
  simp [abs, absPhase, Http1.Chunked.step, h]

/-- What the size-line loop keeps: the octets before `taken` took the automaton from `self0`'s
state to the current one, which is still `self0`'s before the first octet. -/
def SizeInv (self0 : chunked.ChunkedDecoder) (rest : Slice Std.U8) (cur : chunked.ChunkedDecoder)
    (state : chunked.State) (taken : Nat) : Prop :=
  taken ≤ rest.length ∧ Inv { cur with state } ∧ (taken = 0 → state = self0.state) ∧
    feed (abs self0) (vals rest.val) =
      (feed (abs { cur with state }) ((vals rest.val).drop taken)).map
        fun (t, o, m) => (t, o, m + taken)

/-- `size_run` reads a chunk-size line as far as `rest` goes: one step of the automaton for
each octet, up to the line's LF. -/
theorem size_run_spec (self0 : chunked.ChunkedDecoder) (size : Std.U64) (digits : Std.U8)
    (line : chunked.Line) (hs : self0.state = .Size size digits line) (rest : Slice Std.U8)
    (hi : Inv self0) (hr : 0 < rest.length) :
    self0.size_run rest size digits line ⦃ r =>
      match r.1 with
      | .Ok n => 0 < n.val ∧ n.val ≤ rest.length ∧ Inv r.2 ∧
          feed (abs self0) (vals rest.val) =
            (feed (abs r.2) ((vals rest.val).drop n.val)).map fun (t, o, m) => (t, o, m + n.val)
      | .Err _ => feed (abs self0) (vals rest.val) = none ⦄ := by
  unfold chunked.ChunkedDecoder.size_run chunked.ChunkedDecoder.size_run_loop
  have hvl : (vals rest.val).length = rest.length := by simp [vals, Slice.length]
  apply loop.spec_decr_nat
    (fun (p : chunked.ChunkedDecoder × chunked.State × Std.Usize) => rest.length - p.2.2.val)
    (fun p => SizeInv self0 rest p.1 p.2.1 p.2.2.val)
  · rintro ⟨cur, state, taken⟩ ⟨htk, hinv, hzero, hf⟩
    simp only at htk hinv hzero hf ⊢
    unfold chunked.ChunkedDecoder.size_run_loop.body
    have hlen : (Slice.len rest).val = rest.length := Slice.len_val rest
    by_cases hlt : taken < Slice.len rest
    · simp only [hlt, ↓reduceIte]
      have hlt' : taken.val < rest.length := by scalar_tac
      obtain ⟨b, hb⟩ : ∃ b, rest.val[taken.val]? = some b :=
        ⟨rest.val[taken.val]'(by simpa [Slice.length] using hlt'), by simp⟩
      have hdrop : (vals rest.val).drop taken.val = b.val :: (vals rest.val).drop (taken.val + 1) := by
        have : taken.val < (vals rest.val).length := by omega
        rw [List.drop_eq_getElem_cons this]
        simp [vals, List.getElem?_eq_some_iff.mp hb |>.2]
      cases state
      case Size sz dg ln =>
        simp only
        refine WP.spec_bind (get_at_spec _ _) ?_
        intro o ho
        rw [hb] at ho
        subst ho
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨hl, ht, he, hfl, hp⟩ := hinv
        obtain ⟨hd, hv⟩ := hp
        refine WP.spec_bind (size_byte_spec cur b sz dg ln hl he hd hv) ?_
        rintro ⟨r1, self1⟩ hr1
        rcases r1 with st | e
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr1
          simp only at h1 h2 h3 h4 h5 h6
          try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hstep := size_step (cur := cur) h1 h2 h3
          step*
          refine ⟨⟨by omega, ⟨h4, by rw [h2]; exact ht, h5, by rw [h3]; exact hfl, h6⟩,
            by intro h; omega, ?_⟩, by scalar_tac⟩
          rw [hf, hdrop, feed_cons _ _ _ (by simp [abs, absPhase]), hstep, taken1_post]
          simp only []
          generalize feed (abs { self1 with state := st }) (List.drop (taken.val + 1)
            (vals rest.val)) = z
          rcases z with _ | ⟨t, o, m⟩
          · rfl
          · simp only [Option.map_some, List.nil_append, Option.some.injEq, Prod.mk.injEq, true_and]
            omega
        · try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
            WP.spec_ok]
          rw [hf, hdrop, feed_cons _ _ _ (by simp [abs, absPhase]), size_stuck hr1]
          simp [residual_eq, WP.spec_ok]
      all_goals
        simp only [WP.spec_ok]
        have hpos : 0 < taken.val := by
          rcases Nat.eq_zero_or_pos taken.val with h | h
          · have := hzero h; rw [hs] at this; cases this
          · exact h
        exact ⟨hpos, by omega, hinv, hf⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : taken.val = rest.length := by scalar_tac
      have hpos : 0 < taken.val := by omega
      exact ⟨hpos, by omega, hinv, hf⟩
  · refine ⟨by simp, ?_, by simp [hs], ?_⟩
    · have : { self0 with state := chunked.State.Size size digits line } = self0 := by
        rw [← hs]
      rw [this]; exact hi
    · have : { self0 with state := chunked.State.Size size digits line } = self0 := by
        rw [← hs]
      rw [this]
      simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, Nat.add_zero]
      have hid : (fun x : St × List Nat × Nat => (x.1, x.2.1, x.2.2)) = id := by
        funext ⟨a, b, c⟩; rfl
      rw [hid, Option.map_id]; rfl

/-- `advance` takes a nonempty prefix of `rest`: the automaton over it reaches the decoder's new
state and gives the octets appended to `out`. -/
theorem advance_spec (self : chunked.ChunkedDecoder) (rest : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hi : Inv self) (hn : self.state ≠ .Done)
    (hr : 0 < rest.length) (hc : out.length + rest.length ≤ Usize.max) :
    self.advance rest out ⦃ r => Took self rest out r ⦄ := by
  obtain ⟨b, bs, hrest⟩ : ∃ b bs, rest.val = b :: bs := by
    cases h : rest.val with
    | nil => simp [Slice.length, h] at hr
    | cons b bs => exact ⟨b, bs, rfl⟩
  obtain ⟨state, lb, tb, eb, fb⟩ := self
  unfold chunked.ChunkedDecoder.advance
  cases state
  case Done => exact absurd rfl hn
  case Data left => exact data_spec left lb tb eb fb rest out hi hr hc
  case Size size digits line =>
    simp only
    have hsr := size_run_spec _ size digits line rfl rest hi hr
    step with hsr
    unfold Took
    rcases r with n | e
    · obtain ⟨h1, h2, h3, h4⟩ := r_post
      refine ⟨h1, h2, h3, [], by simp, by simp, ?_⟩
      rw [h4]; simp [vals]
    · exact r_post
  all_goals
    unfold Took
    simp only [core.slice.Slice.first, hrest, List.head?_cons, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    have hs := step_spec _ b hi (by simp)
    step with hs
    rcases r1 with _ | e <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, residual_eq,
        WP.spec_ok] at *
    · obtain ⟨hs1, hi'⟩ := r1_post
      refine ⟨by simp, by simp [Slice.length, hrest], hi', [], by simp, by simp, ?_⟩
      simp only [vals, List.map_cons]
      rw [feed_cons _ _ _ (by simp [abs, absPhase]), hs1]
      simp
    · simp only [vals, List.map_cons]
      rw [feed_cons _ _ _ (by simp [abs, absPhase]), r1_post]


@[step] theorem is_done_spec (self : chunked.ChunkedDecoder) :
    self.is_done ⦃ b => (b = true ↔ self.state = .Done) ⦄ := by
  unfold chunked.ChunkedDecoder.is_done; split <;> simp_all [WP.spec_ok]

/-- What the loop keeps: the bytes before `index` were fed to the automaton from `d0`'s state,
which reached `self`'s and appended `o` to `out0`. -/
def LoopInv (d0 : chunked.ChunkedDecoder) (input : Slice Std.U8) (out0 : alloc.vec.Vec Std.U8)
    (self : chunked.ChunkedDecoder) (out : alloc.vec.Vec Std.U8) (index : Nat) : Prop :=
  index ≤ input.length ∧ Inv self ∧ ∃ o, out.val = out0.val ++ o ∧ o.length ≤ index ∧
    feed (abs d0) (vals input.val) =
      (feed (abs self) ((vals input.val).drop index)).map
        fun (t, o', m) => (t, vals o ++ o', m + index)

theorem decode_loop_spec (d0 : chunked.ChunkedDecoder) (input : Slice Std.U8)
    (out0 : alloc.vec.Vec Std.U8) (self : chunked.ChunkedDecoder) (out : alloc.vec.Vec Std.U8)
    (index : Std.Usize) (hinv : LoopInv d0 input out0 self out index.val)
    (hc : out0.length + input.length ≤ Usize.max) :
    chunked.ChunkedDecoder.decode_loop self input out index ⦃ r =>
      match r.1 with
      | .Ok n => n.val ≤ input.length ∧ Inv r.2.1 ∧ ∃ o, r.2.2.val = out0.val ++ o ∧
          feed (abs d0) (vals input.val) = some (abs r.2.1, vals o, n.val)
      | .Err _ => feed (abs d0) (vals input.val) = none ⦄ := by
  unfold chunked.ChunkedDecoder.decode_loop
  apply loop.spec_decr_nat
    (fun (p : chunked.ChunkedDecoder × alloc.vec.Vec Std.U8 × Std.Usize) =>
      input.length - p.2.2.val)
    (fun p => LoopInv d0 input out0 p.1 p.2.1 p.2.2.val)
  · rintro ⟨cur, buf, idx⟩ ⟨hidx, hi, o, ho, hol, hf⟩
    simp only at hidx hi ho hol hf ⊢
    unfold chunked.ChunkedDecoder.decode_loop.body
    have hvl : (vals input.val).length = input.length := by simp [vals]
    step*
    -- The body ended: the automaton takes nothing more after it.
    · rename_i hd
      have hd' : (abs cur).phase = .done := by simp [abs, absPhase, b_post.mp hd]
      rw [feed_done _ _ hd'] at hf
      exact ⟨hidx, hi, o, ho, by simpa using hf⟩
    -- One `advance` over the rest.
    · rename_i hd
      have hnd : cur.state ≠ .Done := fun h => hd (b_post.mpr h)
      subst o_post
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        bind_tc_ok]
      have hlt : idx.val < input.length := by scalar_tac
      have htl : t.length = input.length - idx.val := by simp [Slice.length, o_post1]
      have hvt : vals t.val = (vals input.val).drop idx.val := by simp [vals, o_post1, List.map_drop]
      have h1 : buf.val.length = out0.val.length + o.length := by rw [ho]; simp
      have h2 : t.val.length = input.val.length - idx.val := by simp [o_post1]
      have hpos : 0 < t.length := by simp only [Slice.length] at hlt ⊢; omega
      have hcap : buf.length + t.length ≤ Usize.max := by
        simp only [alloc.vec.Vec.length, Slice.length] at hc hlt hol ⊢; omega
      step with advance_spec
      rcases r1 with n | e <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
          residual_eq] at r1_post ⊢
      · obtain ⟨hn0, hnl, hi1, o2, ho2, ho2l, hf2⟩ := r1_post
        step*
        refine ⟨⟨by scalar_tac, hi1, o ++ o2, by rw [ho2, ho]; simp, by simp; scalar_tac, ?_⟩,
          by scalar_tac⟩
        have hdrop : (vals input.val).drop index1.val = (vals t.val).drop n.val := by
          rw [hvt, List.drop_drop, index1_post]
        rw [hf, ← hvt, hf2, hdrop]
        generalize feed (abs self1) (List.drop n.val (vals t.val)) = z
        rcases z with _ | ⟨s1, o3, m⟩
        · rfl
        · simp only [Option.map_some, vals, List.map_append, List.append_assoc, index1_post]
          rw [Nat.add_assoc, Nat.add_comm n.val]
      · simp only [WP.spec_ok]
        rw [hf, ← hvt, r1_post]; rfl
    -- The input ran out.
    · have he : idx.val = input.length := by scalar_tac
      rw [he, show (vals input.val).drop input.length = [] by simp [vals], feed_nil] at hf
      exact ⟨hidx, hi, o, ho, by simpa [he] using hf⟩
  · exact hinv

/-- A new decoder is the automaton's start, before the first chunk. -/
theorem new_spec : chunked.ChunkedDecoder.new ⦃ d => abs d = init ∧ Inv d ⦄ := by
  simp [chunked.ChunkedDecoder.new, WP.spec_ok, abs, absPhase, absLine, init, Inv, PhaseOk,
    size_start_eq, lineMax, trailerMax, extensionMax, fieldsMax, digitsMax]

/-- **`decode` is the automaton.** From any state the decoder reaches, with room in `out` for the
input, `decode` fails exactly when the automaton meets an octet it can't take before the body
ends. Otherwise it takes the octets the automaton reads, up to the body's end or all of them,
appends the data octets the automaton gives, and stops in the automaton's state. -/
theorem decode_spec (self : chunked.ChunkedDecoder) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hi : Inv self) (hc : out.length + input.length ≤ Usize.max) :
    self.decode input out ⦃ r =>
      match r.1 with
      | .Ok n => Inv r.2.1 ∧ ∃ o, r.2.2.val = out.val ++ o ∧
          feed (abs self) (vals input.val) = some (abs r.2.1, vals o, n.val)
      | .Err _ => feed (abs self) (vals input.val) = none ⦄ := by
  unfold chunked.ChunkedDecoder.decode
  apply WP.spec_mono (decode_loop_spec self input out self out 0#usize ?_ hc)
  · rintro ⟨r, d, o⟩ h
    rcases r with n | e
    · exact ⟨h.2.1, h.2.2⟩
    · exact h
  · refine ⟨by simp, hi, [], by simp, by simp, ?_⟩
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    simp only [vals, List.map_nil, List.nil_append, h0, Nat.add_zero, List.drop_zero]
    have hid : (fun x : St × List Nat × Nat => (x.1, x.2.1, x.2.2)) = id := by
      funext ⟨a, b, c⟩; rfl
    rw [hid, Option.map_id]; rfl

end http1
