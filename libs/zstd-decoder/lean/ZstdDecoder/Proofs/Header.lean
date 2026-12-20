/-
The frame header parser `Header::read` (src/lib.rs), proved on the extracted code against
`spec.verdict`, RFC 8878 section 3.1.1.1 written from the RFC: for every input it returns, never
panics, and either gives the window size, content size and checksum flag the RFC's fields encode,
with the reader after the header, or refuses with the fault the specification names.
-/
module
public import ZstdDecoder.Proofs.Basic
@[expose] public section
open Aeneas Aeneas.Std Result

namespace zstd_decoder

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `Header::window`: nothing for a single segment, else the Window_Size of the next byte, or
`CUT`. -/
theorem window_spec (b : Bytes) (single : Bool) : Header.impl.window b single ⦃ r rest =>
    (single → r = .Ok none ∧ rest = b) ∧
    (single = false → (∀ x l, b.val = x :: l → ∃ w : Std.U64, r = .Ok (some w) ∧
        w.val = spec.windowSize x.val ∧ rest.val = l) ∧ (b.val = [] → r = .Err CUT ∧
            rest = b)) ⦄ := by
  unfold Header.impl.window
  cases single
  · simp only [Bool.false_eq_true, ite_false]
    cases h : b.val with
    | nil => simp [byte_nil b h]
    | cons x l =>
      simp only [byte_cons b x l h, core.result.Result.Insts.CoreOpsTry.branch]
      have hx : x.val < 256 := x.hBounds
      step*
      have hi1 : i1.val = 10 + x.val / 8 := by
        rw [i1_post, i_post, Nat.shiftRight_eq_div_pow]
      have hle : 10 + x.val / 8 ≤ 41 := by omega
      have hbase : base.val = 2 ^ (10 + x.val / 8) := by
        rw [base_post, Nat.one_shiftLeft, hi1]
        apply Nat.mod_eq_of_lt
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hle) (by simp [U64.size,
            U64.numBits])
      have hi3 : i3.val = x.val % 8 := by
        rw [i3_post, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod x.val 3
      have hb41 : base.val ≤ 2 ^ 41 := by rw [hbase]; exact Nat.pow_le_pow_right (by norm_num) hle
      have hi4 : (core.convert.num.FromU64U8.from i3).val = x.val % 8 := by
        rw [core.convert.num.FromU64U8.from_val_eq, hi3]
      have hi2 : i2.val ≤ 2 ^ 38 := by omega
      have hmul : i2.val * (core.convert.num.FromU64U8.from i3).val ≤ 2 ^ 38 * 7 := by
        rw [hi4]; exact Nat.mul_le_mul hi2 (by omega)
      simp only [lift]
      step*
      · refine ⟨fun h => h.elim, fun x' l' hxl => ?_, fun h => by cases h⟩
        simp only [List.cons.injEq] at hxl
        obtain ⟨rfl, rfl⟩ := hxl
        refine ⟨_, rfl, ?_, by simp⟩
        rw [i6_post, i5_post, hi4, i2_post, hbase]
        simp [spec.windowSize]
  · simp

/-- The four values of the descriptor's Dictionary_ID_Flag. -/
theorem and3_cases (d : Std.U8) : (d &&& 3#u8 = 0#u8 ∧ d.val % 4 = 0) ∨ (d &&& 3#u8 = 1#u8 ∧
    d.val % 4 = 1) ∨
    (d &&& 3#u8 = 2#u8 ∧ d.val % 4 = 2) ∨ (d &&& 3#u8 = 3#u8 ∧ d.val % 4 = 3) := by
  have h : (d &&& 3#u8).val = d.val % 4 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod d.val 2
  have h4 : d.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : d.val % 4 = 0 ∨ d.val % 4 = 1 ∨ d.val % 4 = 2 ∨
      d.val % 4 = 3) with e | e | e | e
  · exact .inl ⟨UScalar.eq_of_val_eq (by rw [h, e]; rfl), e⟩
  · exact .inr (.inl ⟨UScalar.eq_of_val_eq (by rw [h, e]; rfl), e⟩)
  · exact .inr (.inr (.inl ⟨UScalar.eq_of_val_eq (by rw [h, e]; rfl), e⟩))
  · exact .inr (.inr (.inr ⟨UScalar.eq_of_val_eq (by rw [h, e]; rfl), e⟩))

/-- `Header::dictionary` reads the Dictionary_ID field the descriptor sizes. -/
theorem dictionary_spec (b : Bytes) (d : Std.U8) : Header.dictionary b d ⦃ r rest =>
    Read b (spec.dictionaryIdSize d.val)
      (fun v : Std.U64 =>
          v.val = spec.le (nats (b.val.take (spec.dictionaryIdSize d.val)))) r rest ⦄ := by
  unfold Header.dictionary
  rcases and3_cases d with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
  · simp only [lift, h, spec.dictionaryIdSize, e, bind_ok]
    split
    · simp [Read, spec.le]
    · rename_i hc; cases hc
    · rename_i hc; cases hc
    · rename_i h0 _ _; exact absurd rfl h0
  · simp only [lift, h, spec.dictionaryIdSize, e, bind_ok]
    exact integer_read b 1#usize (by simp)
  · simp only [lift, h, spec.dictionaryIdSize, e, bind_ok]
    exact integer_read b 2#usize (by simp)
  · simp only [lift, h, spec.dictionaryIdSize, e, bind_ok]
    exact integer_read b 4#usize (by simp)

/-- The decoder's refusal of an 8-byte content size of 2^64-2 or 2^64-1. -/
def RESERVED_CONTENT : zstd_decoder.Error :=
  .Invalid (toStr "the zstd frame declares a reserved content size")

/-- `Header::content` reads the Frame_Content_Size field the descriptor sizes, refuses a reserved
8-byte value and is `CUT` when the field runs past the input. -/
theorem content_spec (b : Bytes) (d : Std.U8) :
    Header.impl.content b d (spec.singleSegment d.val) ⦃ r rest =>
      let n := spec.contentSizeSize d.val
      let v := spec.contentSize d.val (spec.le (nats (b.val.take n)))
      (n ≤ b.val.length → rest.val = b.val.drop n ∧
        (n = 8 ∧ 2 ^ 64 - 2 ≤ v → r = .Err RESERVED_CONTENT) ∧
        (¬ (n = 8 ∧ 2 ^ 64 - 2 ≤ v) → ∃ c,
            r = .Ok c ∧ c.map (·.val) = if n = 0 then none else some v)) ∧
      (b.val.length < n → r = .Err CUT ∧ rest = b) ⦄ := by
  unfold Header.impl.content
  step as ⟨i, hi⟩
  have hd : d.val < 256 := d.hBounds
  have hi' : i.val = d.val / 64 := by rw [hi, Nat.shiftRight_eq_div_pow]
  rcases (by omega : d.val / 64 = 0 ∨ d.val / 64 = 1 ∨ d.val / 64 = 2 ∨
      d.val / 64 = 3) with e | e | e | e
  · have : i = 0#u8 := UScalar.eq_of_val_eq (by rw [hi', e]; rfl)
    subst this
    split
    · cases hs : spec.singleSegment d.val
      · have hn : spec.contentSizeSize d.val = 0 := by simp [spec.contentSizeSize, e, hs]
        simp [hn, WP.spec_ok]
      · have hn : spec.contentSizeSize d.val = 1 := by simp [spec.contentSizeSize, e, hs]
        simp only [hn, ite_true]
        by_cases hl : 1 ≤ b.val.length
        · obtain ⟨v, rest, he, hv, hr⟩ := integer_ok b 1#usize (by simp) hl
          rw [he]
          step*
          simp only [cf_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
          subst_vars
          simp [hr, hv, spec.contentSize, hn]
          intro h; simp [h] at hl
        · rw [integer_cut b 1#usize (by simp) (by scalar_tac)]
          step*
    · rename_i hc; cases hc
    · rename_i hc; cases hc
    · rename_i h0 _ _; exact absurd rfl h0
  · have : i = 1#u8 := UScalar.eq_of_val_eq (by rw [hi', e]; rfl)
    subst this
    clear hi hi'
    have hn : spec.contentSizeSize d.val = 2 := by simp [spec.contentSizeSize, e]
    simp only [hn]
    split
    · rename_i hc; cases hc
    · by_cases hl : 2 ≤ b.val.length
      · obtain ⟨v, rest, he, hv, hr⟩ := integer_ok b 2#usize (by simp) hl
        have hv2 : v.val = spec.le (nats (List.take 2 b.val)) := by simpa using hv
        have hv' : v.val < 2 ^ 16 := by
          rw [hv2]
          have := le_lt (List.take 2 b.val)
          simp only [List.length_take] at this
          have h2 : min 2 b.val.length = 2 := by omega
          rw [h2] at this
          simpa using this
        clear hv
        rw [he]
        simp only [spec.contentSize, hn, ite_true]
        generalize spec.le (nats (List.take 2 b.val)) = x at *
        step*
        simp only [cf_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        subst_vars
        refine ⟨fun _ => ⟨by simp [hr], by omega, fun _ => ⟨_, rfl, ?_⟩⟩, fun h => by omega⟩
        simp [i1_post]
      · rw [integer_cut b 2#usize (by simp) (by scalar_tac)]
        step*
    · rename_i hc; cases hc
    · rename_i _ h1 _; exact absurd rfl h1
  · have : i = 2#u8 := UScalar.eq_of_val_eq (by rw [hi', e]; rfl)
    subst this
    clear hi hi'
    have hn : spec.contentSizeSize d.val = 4 := by simp [spec.contentSizeSize, e]
    simp only [hn]
    split
    · rename_i hc; cases hc
    · rename_i hc; cases hc
    · by_cases hl : 4 ≤ b.val.length
      · obtain ⟨v, rest, he, hv, hr⟩ := integer_ok b 4#usize (by simp) hl
        have hv2 : v.val = spec.le (nats (List.take 4 b.val)) := by simpa using hv
        clear hv
        rw [he]
        simp only [spec.contentSize, hn]
        generalize spec.le (nats (List.take 4 b.val)) = x at *
        step*
        simp only [cf_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        subst_vars
        refine ⟨fun _ => ⟨by simp [hr], by omega, fun _ => ⟨_, rfl, ?_⟩⟩, fun h => by omega⟩
        simp
      · rw [integer_cut b 4#usize (by simp) (by scalar_tac)]
        step*
    · rename_i _ _ h2; exact absurd rfl h2
  · have : i = 3#u8 := UScalar.eq_of_val_eq (by rw [hi', e]; rfl)
    subst this
    clear hi hi'
    have hn : spec.contentSizeSize d.val = 8 := by simp [spec.contentSizeSize, e]
    have hc : spec.contentSize d.val = fun x => x := by funext x; simp [spec.contentSize, hn]
    simp only [hn, hc]
    split
    · rename_i hc; cases hc
    · rename_i hc; cases hc
    · rename_i hc; cases hc
    · by_cases hl : 8 ≤ b.val.length
      · obtain ⟨v, rest, he, hv, hr⟩ := integer_ok b 8#usize (by simp) hl
        have hv2 : v.val = spec.le (nats (List.take 8 b.val)) := by simpa using hv
        clear hv
        rw [he]
        generalize spec.le (nats (List.take 8 b.val)) = x at *
        have hmax : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax]
        step*
        all_goals simp only [cf_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        all_goals subst_vars
        · rename_i hge
          have hge' : i1.val ≤ val.val := hge
          refine ⟨fun _ => ⟨by simp [hr], fun _ => rfl, fun h => absurd (by omega) h⟩,
              fun h => by omega⟩
        · rename_i hlt
          have hlt' : ¬ i1.val ≤ val.val := hlt
          refine ⟨fun _ => ⟨by simp [hr], fun h => absurd h (by omega), fun _ => ⟨_, rfl, by simp⟩⟩,
            fun h => by omega⟩
      · rw [integer_cut b 8#usize (by simp) (by scalar_tac)]
        step*

/-- Masking with 2^i keeps a nonzero value exactly when bit `i` is set. -/
theorem and_two_pow_ne_zero (d i : Nat) : d &&& 2 ^ i ≠ 0 ↔ spec.bit d i = true := by
  have hdiv : (d &&& 2 ^ i) / 2 ^ i = d / 2 ^ i % 2 := by
    rw [Nat.and_div_two_pow, Nat.pow_div (le_refl _) (by norm_num), Nat.sub_self, Nat.pow_zero]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hmod : (d &&& 2 ^ i) % 2 ^ i = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have h := Nat.div_add_mod (d &&& 2 ^ i) (2 ^ i)
  rw [hdiv, hmod] at h
  simp only [spec.bit, decide_eq_true_eq]
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  constructor
  · intro hne
    rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ i) with h0 | h1
    · rw [h0] at h; simp at h; exact absurd h hne
    · exact h1
  · intro h1 hz
    rw [h1, hz] at h
    simp at h

/-- Comparing `u8` lists item by item is equality of their values. -/
theorem listEq_u8 (l m : List Std.U8) : listEq core.cmp.PartialEqU8 l m = ok
    (decide (nats l = nats m)) := by
  induction l generalizing m with
  | nil => cases m <;> simp [listEq]
  | cons a l ih =>
    cases m with
    | nil => simp [listEq]
    | cons c m =>
      simp only [listEq, core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.eq, nats,
        List.map_cons, List.cons.injEq]
      by_cases h : a = c
      · subst h; simp [ih, nats]
      · have : a.val ≠ c.val := fun e => h (UScalar.eq_of_val_eq e)
        simp [h, this]

/-- Comparing a slice with `MAGIC` is comparing its values with the specification's magic number. -/
theorem magic_ne (t : Slice Std.U8) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 t MAGIC =
      ok (decide (nats t.val ≠ spec.magic)) := by
  unfold Shared0Slice.Insts.CoreCmpPartialEqArray.ne
  rw [listEq_u8]
  simp only [bind_ok]
  have : nats MAGIC.val = spec.magic := by simp [MAGIC, nats, spec.magic]
  rw [this]
  simp

/-- `magic_ne` as a triple, for `step`. -/
@[step] theorem magic_ne_spec (t : Slice Std.U8) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 t MAGIC ⦃ e =>
      e = decide (nats t.val ≠ spec.magic) ⦄ := by
  rw [magic_ne]; simp

/-- The decoder's refusal of a wrong magic number. -/
def NOT_ZSTD : zstd_decoder.Error := .Invalid (toStr "not a zstd frame")

/-- The decoder's refusal of a set reserved bit. -/
def RESERVED_BIT : zstd_decoder.Error := .Invalid
    (toStr "a reserved bit of the frame header is set")

/-- The decoder's refusal of a frame that needs a dictionary. -/
def DICTIONARY : zstd_decoder.Error := .Invalid (toStr "the zstd frame needs a dictionary")

/-- The parser's result and rest agree with the decoder's verdict on the frame `b`. -/
def Agrees (v : spec.Verdict) (b : Bytes) (r : core.result.Result Header zstd_decoder.Error)
    (rest : Bytes) : Prop :=
  match v with
  | .header w c k n => ∃ h : Header, r = .Ok h ∧ h.window.val = w ∧ h.content.map (·.val) = c ∧
      h.checksum = k ∧ rest.val = b.val.drop n
  | .short => r = .Err CUT
  | .notZstd => r = .Err NOT_ZSTD
  | .reservedBit => r = .Err RESERVED_BIT
  | .dictionary => r = .Err DICTIONARY
  | .reservedContent => r = .Err RESERVED_CONTENT

/-- A single segment has no Window_Descriptor. -/
theorem window_single (b : Bytes) : Header.impl.window b true = ok (.Ok none, b) := by
  obtain ⟨⟨r, rest⟩, he, h1, -⟩ := ok_of_spec (window_spec b true)
  obtain ⟨rfl, rfl⟩ := h1 rfl
  exact he

/-- Without a single segment, the Window_Descriptor is the next byte. -/
theorem window_ok (b : Bytes) (x : Std.U8) (l : List Std.U8) (h : b.val = x :: l) :
    ∃ w rest, Header.impl.window b false = ok (.Ok (some w), rest) ∧
      w.val = spec.windowSize x.val ∧ rest.val = l := by
  obtain ⟨⟨r, rest⟩, he, -, h2⟩ := ok_of_spec (window_spec b false)
  obtain ⟨w, rfl, hw, hr⟩ := (h2 rfl).1 x l h
  exact ⟨w, rest, he, hw, hr⟩

/-- Without a single segment and with no byte left, `Header::window` is `CUT`. -/
theorem window_cut (b : Bytes) (h : b.val = []) : Header.impl.window b false = ok (.Err CUT,
    b) := by
  obtain ⟨⟨r, rest⟩, he, -, h2⟩ := ok_of_spec (window_spec b false)
  obtain ⟨rfl, rfl⟩ := (h2 rfl).2 h
  exact he

/-- `Header::dictionary` with enough bytes returns the field's value. -/
theorem dictionary_ok (b : Bytes) (d : Std.U8) (hl : spec.dictionaryIdSize d.val ≤ b.val.length) :
    ∃ v rest, Header.dictionary b d = ok (.Ok v, rest) ∧
      v.val = spec.le (nats (b.val.take (spec.dictionaryIdSize d.val))) ∧
      rest.val = b.val.drop (spec.dictionaryIdSize d.val) := by
  obtain ⟨⟨r, rest⟩, he, h1, -⟩ := ok_of_spec (dictionary_spec b d)
  obtain ⟨v, rfl, hv, hr⟩ := h1 hl
  exact ⟨v, rest, he, hv, hr⟩

/-- `Header::dictionary` with too few bytes is `CUT`. -/
theorem dictionary_cut (b : Bytes) (d : Std.U8) (hl : b.val.length < spec.dictionaryIdSize d.val) :
    Header.dictionary b d = ok (.Err CUT, b) := by
  obtain ⟨⟨r, rest⟩, he, -, h2⟩ := ok_of_spec (dictionary_spec b d)
  obtain ⟨rfl, rfl⟩ := h2 hl
  exact he

/-- `Header::content` refuses a reserved 8-byte content size. -/
theorem content_reserved (b : Bytes) (d : Std.U8)
    (hl : spec.contentSizeSize d.val ≤ b.val.length)
    (hr : spec.contentSizeSize d.val = 8 ∧ 2 ^ 64 - 2 ≤
      spec.contentSize d.val (spec.le (nats (b.val.take (spec.contentSizeSize d.val))))) :
    ∃ rest, Header.impl.content b d (spec.singleSegment d.val) = ok (.Err RESERVED_CONTENT,
        rest) := by
  obtain ⟨⟨r, rest⟩, he, h1, -⟩ := ok_of_spec (content_spec b d)
  obtain ⟨-, h, -⟩ := h1 hl
  rw [h hr] at he
  exact ⟨rest, he⟩

/-- `Header::content` with enough bytes and an unreserved value returns the content size. -/
theorem content_ok (b : Bytes) (d : Std.U8)
    (hl : spec.contentSizeSize d.val ≤ b.val.length)
    (hr : ¬ (spec.contentSizeSize d.val = 8 ∧ 2 ^ 64 - 2 ≤
      spec.contentSize d.val (spec.le (nats (b.val.take (spec.contentSizeSize d.val)))))) :
    ∃ c rest, Header.impl.content b d (spec.singleSegment d.val) = ok (.Ok c, rest) ∧
      c.map (·.val) = (if spec.contentSizeSize d.val = 0 then none else
        some (spec.contentSize d.val (spec.le (nats (b.val.take (spec.contentSizeSize d.val)))))) ∧
      rest.val = b.val.drop (spec.contentSizeSize d.val) := by
  obtain ⟨⟨r, rest⟩, he, h1, -⟩ := ok_of_spec (content_spec b d)
  obtain ⟨hrest, -, h⟩ := h1 hl
  obtain ⟨c, rfl, hc⟩ := h hr
  exact ⟨c, rest, he, hc, hrest⟩

/-- `Header::content` with too few bytes is `CUT`. -/
theorem content_cut (b : Bytes) (d : Std.U8) (hl : b.val.length < spec.contentSizeSize d.val) :
    Header.impl.content b d (spec.singleSegment d.val) = ok (.Err CUT, b) := by
  obtain ⟨⟨r, rest⟩, he, -, h2⟩ := ok_of_spec (content_spec b d)
  obtain ⟨rfl, rfl⟩ := h2 hl
  exact he

/-- The verdict on a frame that starts with the magic number and the descriptor `d`, read from the
bytes after them. -/
theorem verdict_after (m : List Nat) (hm : m = spec.magic) (d : Nat) (l : List Nat) :
    spec.verdict (m ++ d :: l) =
      if spec.reserved d then .reservedBit
      else
        let w := spec.windowDescriptorSize d
        let contentAt := w + spec.dictionaryIdSize d
        let size := contentAt + spec.contentSizeSize d
        if l.length < contentAt then .short
        else if spec.field l w (spec.dictionaryIdSize d) ≠ 0 then .dictionary
        else if l.length < size then .short
        else
          let content := spec.contentSize d (spec.field l contentAt (spec.contentSizeSize d))
          if spec.contentSizeSize d = 8 ∧ 2 ^ 64 - 2 ≤ content then .reservedContent
          else
            .header (if spec.singleSegment d then content else spec.windowSize (l.getD 0 0))
              (if spec.contentSizeSize d = 0 then none else some content) (spec.checksum d)
                  (5 + size) := by
  subst hm
  have hfield : ∀ k n, spec.field (spec.magic ++ d :: l) (5 + k) n = spec.field l k n := by
    intro k n
    simp only [spec.field]
    congr 2
    rw [← List.drop_drop]
    rfl
  have hw : spec.windowDescriptorSize d ≤ 1 := by unfold spec.windowDescriptorSize; split <;> omega
  have hfield0 : spec.field (spec.magic ++ d :: l) 5 = spec.field l 0 := by
    funext n; simpa using hfield 0 n
  simp only [spec.verdict, Nat.add_assoc, hfield]
  have hlen : (spec.magic ++ d :: l).length = l.length + 5 := by simp [spec.magic]
  have ht : (spec.magic ++ d :: l).take 4 = spec.magic := by simp [spec.magic]
  have hg4 : (spec.magic ++ d :: l).getD 4 0 = d := by simp [spec.magic]
  have hg5 : (spec.magic ++ d :: l).getD 5 0 = l.getD 0 0 := by simp [spec.magic]
  simp only [hlen, ht, hg4, hg5, ne_eq, not_true_eq_false, ite_false]
  split_ifs <;> first | rfl | omega

/-- `Header::window` with enough bytes, single segment or not. -/
theorem window_any (b : Bytes) (single : Bool) (hl : (if single then 0 else 1) ≤ b.val.length) :
    ∃ w rest, Header.impl.window b single = ok (.Ok w, rest) ∧
      w.map (·.val) = (if single then none else some (spec.windowSize (nats b.val |>.getD 0 0))) ∧
      rest.val = b.val.drop (if single then 0 else 1) := by
  cases single
  · cases h : b.val with
    | nil => rw [h] at hl; simp at hl
    | cons x l =>
      obtain ⟨w, rest, he, hw, hr⟩ := window_ok b x l h
      exact ⟨some w, rest, he, by simp [hw, nats], by simp [hr]⟩
  · exact ⟨none, b, window_single b, by simp, by simp⟩

/-- `Header::window` with too few bytes is `CUT`. -/
theorem window_any_cut (b : Bytes) (single : Bool) (hl : b.val.length < (if single then 0 else 1)) :
    Header.impl.window b single = ok (.Err CUT, b) := by
  cases single
  · exact window_cut b (by simpa using hl)
  · simp at hl

/-- Masking a `u8` with 2^i and comparing with 0 reads bit `i`. -/
theorem mask_bit (d m : Std.U8) (i : Nat)
    (hm : m.val = 2 ^ i) : ((d &&& m) != 0#u8) = spec.bit d.val i := by
  have h := and_two_pow_ne_zero d.val i
  have hv : (d &&& m).val = d.val &&& 2 ^ i := by rw [UScalar.val_and, hm]
  by_cases hb : spec.bit d.val i = true
  · have : (d &&& m) ≠ 0#u8 := fun e => h.mpr hb (by rw [← hv, e]; rfl)
    simp [hb, this]
  · have : (d &&& m) = 0#u8 := UScalar.eq_of_val_eq (by
      rw [hv]; by_contra hne; exact hb (h.mp hne))
    simp only [Bool.not_eq_true] at hb
    simp [hb, this]

/-- The parser's Single_Segment_Flag test is the specification's. -/
theorem single_bit (d : Std.U8) : ((d &&& 32#u8) != 0#u8) = spec.singleSegment d.val :=
  mask_bit d 32#u8 5 rfl

/-- A field of the input's values is the little-endian value of the input's bytes there. -/
theorem field_nats (l : List Std.U8) (offset n : Nat) :
    spec.field (nats l) offset n = spec.le (nats ((l.drop offset).take n)) := by
  simp [spec.field, nats, List.map_take, List.map_drop]

/-- `Header::read` is total and agrees with RFC 8878 section 3.1.1.1: on every input it returns,
with the header the specification describes and the reader after it, or with the refusal the
specification names. -/
theorem read_spec (input : Bytes) :
    Header.read input ⦃ r rest => Agrees (spec.verdict (nats input.val)) input r rest ⦄ := by
  unfold Header.read
  by_cases h4 : 4 ≤ input.val.length
  swap
  · have hv : spec.verdict (nats input.val) = .short := by simp [spec.verdict]; omega
    rw [hv, take_eq, dite_eq_right (by simpa using h4)]
    step*
    simp_all [Agrees]
  rw [take_eq, dite_eq_left (by simpa using h4)]
  step*
  all_goals simp only [cf_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
  all_goals subst_vars
  · have hv : spec.verdict (nats input.val) = .notZstd := by
      have : (nats input.val).take 4 ≠ spec.magic := by
        have hne := b_post.symm
        simp only [decide_eq_true_eq] at hne
        simpa [nats, List.map_take] using hne
      simp only [spec.verdict]
      rw [ite_eq_right (by simp [nats]; omega), ite_eq_left this]
    rw [hv]; rfl
  · rename_i heq
    have hm : (nats input.val).take 4 = spec.magic := by simpa [nats, List.map_take] using heq
    have hsplit : nats input.val = spec.magic ++ nats (input.val.drop 4) := by
      rw [← hm]; simp only [nats]; rw [List.map_drop, List.take_append_drop]
    cases hb : (input.val.drop 4) with
    | nil =>
      have hv : spec.verdict (nats input.val) = .short := by
        rw [hsplit, hb]; simp [spec.verdict, spec.magic, nats]
      rw [byte_nil _ (by simpa using hb)]
      step*
      simp_all [Agrees]
    | cons d l =>
      rw [hsplit, hb, nats, List.map_cons, verdict_after _ rfl]
      obtain ⟨rest, hbyte, hrest⟩ := byte_ok (input.val.drop (4#usize).val)
        (by have := input.property; simp only [List.length_drop]; omega) d l (by simpa using hb)
      rw [hbyte]
      step*
      all_goals simp only [cf1_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
      all_goals subst_vars
      · have hi : i = val1 &&& 8#u8 := UScalar.eq_of_val_eq i_post
        subst hi
        rename_i hr
        rw [mask_bit val1 8#u8 3 rfl] at hr
        have : spec.reserved val1.val = true := hr
        simp only [this, ite_true]; rfl
      · have hi : i = val1 &&& 8#u8 := UScalar.eq_of_val_eq i_post
        have hi1 : i1 = val1 &&& 32#u8 := UScalar.eq_of_val_eq i1_post
        subst hi hi1
        rename_i hr
        rw [mask_bit val1 8#u8 3 rfl] at hr
        have hres : spec.reserved val1.val = false := by simpa [spec.reserved] using hr
        rw [single_bit]
        simp only [hres, Bool.false_eq_true, ite_false, List.length_map]
        have hW : spec.windowDescriptorSize val1.val =
            if spec.singleSegment val1.val then 0 else 1 := rfl
        by_cases h1 : (if spec.singleSegment val1.val then 0 else 1) ≤ rest.val.length
        swap
        · rw [window_any_cut _ _ (by omega)]
          step*
          rw [ite_eq_left (by omega)]
          simp_all [Agrees]
        obtain ⟨w, rest1, hw, hwv, hr1⟩ := window_any rest _ h1
        rw [hw]
        step*
        simp only [cf2_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        subst_vars
        clear i_post i_post1 i1_post i1_post1 hbyte heq hr
        rw [← hW] at h1 hr1
        by_cases h2 : spec.dictionaryIdSize val1.val ≤ rest1.val.length
        swap
        · rw [dictionary_cut _ _ (by omega)]
          step*
          rw [ite_eq_left (by simp only [hr1, List.length_drop] at h2; omega)]
          simp_all [Agrees]
        obtain ⟨v, rest2, hd, hv, hr2⟩ := dictionary_ok rest1 val1 h2
        have hfield : spec.field (nats rest.val) (spec.windowDescriptorSize val1.val)
            (spec.dictionaryIdSize val1.val) = v.val := by rw [hv, hr1, field_nats]
        rw [hd]
        step*
        all_goals clear hd
        all_goals simp only [cf3_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        all_goals subst_vars
        all_goals rw [ite_eq_right (by simp only [hr1, List.length_drop] at h2; omega), hfield]
        · rename_i hne
          have hne' : val3 ≠ 0#u64 := by simpa using hne
          have : val3.val ≠ 0 := fun h0 => hne' (UScalar.eq_of_val_eq (by simpa using h0))
          rw [ite_eq_left this]; rfl
        rename_i hz
        have hz'' : val3.val = 0 := by simpa using hz
        rw [ite_eq_right (by omega)]
        clear hz hfield hv
        have hl2 : rest2.val.length = rest.val.length - spec.windowDescriptorSize val1.val -
            spec.dictionaryIdSize val1.val := by rw [hr2, hr1, List.length_drop, List.length_drop]
        have hl1 : rest1.val.length = rest.val.length - spec.windowDescriptorSize val1.val := by
          rw [hr1, List.length_drop]
        by_cases h3 : spec.contentSizeSize val1.val ≤ rest2.val.length
        swap
        · rw [content_cut _ _ (by omega)]
          step*
          rw [ite_eq_left (by omega)]
          simp_all [Agrees]
        rw [ite_eq_right (show ¬
            (rest.val.length < spec.windowDescriptorSize val1.val + spec.dictionaryIdSize val1.val +
          spec.contentSizeSize val1.val) by omega)]
        have hcf : spec.field (nats rest.val)
            (spec.windowDescriptorSize val1.val + spec.dictionaryIdSize val1.val)
            (spec.contentSizeSize val1.val) =
            spec.le (nats (rest2.val.take (spec.contentSizeSize val1.val))) := by
          rw [field_nats, hr2, hr1, List.drop_drop]
        rw [hcf]
        by_cases hres2 : spec.contentSizeSize val1.val = 8 ∧ 2 ^ 64 - 2 ≤
            spec.contentSize val1.val
                (spec.le (nats (rest2.val.take (spec.contentSizeSize val1.val))))
        · obtain ⟨rest3, hc⟩ := content_reserved rest2 val1 h3 hres2
          rw [hc]
          step*
          rw [ite_eq_left hres2]
          simp_all [Agrees]
        rw [ite_eq_right hres2]
        obtain ⟨c, rest3, hc, hcv, hr3⟩ := content_ok rest2 val1 h3 hres2
        rw [hc]
        step*
        simp only [cf4_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
        subst_vars
        have hdrop : (input.val.drop
            (5 + (spec.windowDescriptorSize val1.val + spec.dictionaryIdSize val1.val +
            spec.contentSizeSize val1.val))) = rest3.val := by
          rw [show ∀ k, 5 + k = 4 + (k + 1) from fun k => by omega, ← List.drop_drop, hb,
            List.drop_succ_cons, hr3, hr2, hr1, List.drop_drop, List.drop_drop]
          congr 1; omega
        have hck : ((val1 &&& 4#u8) != 0#u8) = spec.checksum val1.val := mask_bit val1 4#u8 2 rfl
        cases hs : spec.singleSegment val1.val
        · obtain ⟨w, rfl,
            hw'⟩ : ∃ w, val2 = some w ∧ w.val = spec.windowSize ((nats rest.val).getD 0 0) := by
            cases val2 <;> simp_all
          simp only [core.option.Option.or]
          step*
          simp only [Agrees]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · simp_all
          · simp_all
          · rw [UScalar.eq_of_val_eq i3_post, hck]
          · simp_all
        · have hC : spec.contentSizeSize val1.val ≠ 0 := by
            unfold spec.contentSizeSize; split <;> simp [hs]
          obtain rfl : val2 = none := by cases val2 <;> simp_all
          obtain ⟨x, rfl, hx⟩ : ∃ x, val4 = some x ∧ x.val = spec.contentSize val1.val
              (spec.le (nats (List.take (spec.contentSizeSize val1.val) rest2.val))) := by
            cases val4 <;> simp_all
          simp only [core.option.Option.or]
          step*
          simp only [Agrees]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · simp_all
          · simp_all
          · rw [UScalar.eq_of_val_eq i3_post, hck]
          · simp_all

/-- `Header::read` never panics or diverges: it returns on every input. -/
theorem read_total (input : Bytes) :
    ∃ r rest, Header.read input = ok (r,
        rest) ∧ Agrees (spec.verdict (nats input.val)) input r rest := by
  obtain ⟨⟨r, rest⟩, he, h⟩ := ok_of_spec (read_spec input)
  exact ⟨r, rest, he, h⟩

end zstd_decoder
