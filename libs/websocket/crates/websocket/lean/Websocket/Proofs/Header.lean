import Websocket.Funs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
open Aeneas Aeneas.Std Result

namespace websocket.header

/-- RFC 6455 section 5.2: the 7-bit payload length field for a payload of `len` bytes. -/
def lenCode (len : Nat) : Nat := if len ≤ 125 then len else if len ≤ 65535 then 126 else 127

/-- The bytes of the extended payload length: none, 16 bits or 64 bits. -/
def extLen (len : Nat) : Nat := if len ≤ 125 then 0 else if len ≤ 65535 then 2 else 8

/-- The length of the header RFC 6455 section 5.2 lays out for `f`. -/
def wireLen (f : FrameHeader) : Nat :=
  2 + extLen f.payload_len.val + (if f.mask.isSome then 4 else 0)

/-- Byte `i` of that header: FIN, RSV1-3 and the opcode, then MASK and the length code, the
extended length in network byte order, then the masking key. -/
def wireByte (f : FrameHeader) (i : Nat) : Nat :=
  let len := f.payload_len.val
  let e := extLen len
  if i = 0 then (if f.fin then 128 else 0) + f.rsv.val * 16 + f.opcode.val
  else if i = 1 then (if f.mask.isSome then 128 else 0) + lenCode len
  else if i < 2 + e then len / 256 ^ (1 + e - i) % 256
  else match f.mask with
    | some m => (m.val[i - 2 - e]!).val
    | none => 0

theorem extLen_cases (n : Nat) : extLen n = 0 ∨ extLen n = 2 ∨ extLen n = 8 := by
  unfold extLen; split <;> [simp; split <;> simp]

theorem byte_val : (BYTE : Std.U64).val = 256 := by unfold BYTE; rfl

@[step]
theorem byte_of_spec (v : Std.U64) (s : Std.U32) (hs : s.val < 64) :
    byte_of v s ⦃ b => b.val = v.val / 2 ^ s.val % 256 ⦄ := by
  unfold byte_of
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1⟩
  · simp [byte_val]
  · simp only [UScalar.cast_val_eq]
    rw [hi1, byte_val, hi, Nat.shiftRight_eq_div_pow]
    simp

@[step]
theorem write_mask_spec (out : Array Std.U8 14#usize) (at' : Std.Usize) (mask : Array Std.U8 4#usize)
    (hat : at'.val = 2 ∨ at'.val = 4 ∨ at'.val = 10) :
    write_mask out at' mask ⦃ out' => ∀ i < 14, out'.val[i]! =
      if at'.val ≤ i ∧ i < at'.val + 4 then mask.val[i - at'.val]! else out.val[i]! ⦄ := by
  unfold write_mask
  have hl := out.property
  split
  · rename_i h2
    step*
    subst_vars
    interval_cases i <;> simp [hl]
  · rename_i h2
    split
    · rename_i h4
      step*
      subst_vars
      interval_cases i <;> simp [hl]
    · rename_i h4
      step*
      subst_vars
      have : at'.val = 10 := by
        rcases hat with h | h | h
        · exact absurd (by scalar_tac) h2
        · exact absurd (by scalar_tac) h4
        · exact h
      rw [this]
      interval_cases i <;> simp [hl]

@[simp] theorem consts :
    OPCODE_LIMIT.val = 16 ∧ RSV_LIMIT.val = 8 ∧ FIN_WEIGHT.val = 128 ∧ RSV_WEIGHT.val = 16 ∧
    MASK_BIT.val = 128 ∧ LEN_16_CODE.val = 126 ∧ LEN_64_CODE.val = 127 ∧
    LEN_7_MAX.val = 125 ∧ LEN_16_MAX.val = 65535 := by
  simp only [OPCODE_LIMIT, RSV_LIMIT, FIN_WEIGHT, RSV_WEIGHT, MASK_BIT, LEN_16_CODE, LEN_64_CODE,
    LEN_7_MAX, LEN_16_MAX]
  decide

@[step]
theorem first_byte_spec (f : FrameHeader) (hop : f.opcode.val < 16) (hrsv : f.rsv.val < 8) :
    first_byte f ⦃ b => b.val = (if f.fin then 128 else 0) + f.rsv.val * 16 + f.opcode.val ⦄ := by
  unfold first_byte
  split <;> step* <;> simp_all [U8.max, U8.numBits] <;> omega

@[step]
theorem write_len_spec (out : Array Std.U8 14#usize) (len : Std.U64) (mb : Std.U8)
    (hmb : mb.val = 0 ∨ mb.val = 128) :
    write_len out len mb ⦃ r => r.1.val = 2 + extLen len.val ∧
      (r.2.val[1]!).val = mb.val + lenCode len.val ∧
      (∀ i, 2 ≤ i → i < r.1.val → (r.2.val[i]!).val = len.val / 256 ^ (r.1.val - 1 - i) % 256) ∧
      r.2.val[0]! = out.val[0]! ∧
      (∀ i, r.1.val ≤ i → i < 14 → r.2.val[i]! = out.val[i]!) ⦄ := by
  unfold write_len
  have hl := out.property
  split
  · rename_i h
    have h' : len.val ≤ 125 := by simpa using h
    step*
    · simp [U8.max, U8.numBits] at *; omega
    · subst_vars
      refine ⟨by simp [extLen, h'], ?_, ?_, by simp [hl], ?_⟩
      · simp [hl, *, lenCode, h']; omega
      · intro i h2 h3; simp at h3; omega
      · intro i h2 h3; simp at h2
        interval_cases i <;> simp [hl]
  · rename_i h
    have h' : ¬ len.val ≤ 125 := by simpa using h
    split
    · rename_i h16
      have h16' : len.val ≤ 65535 := by simpa using h16
      step*
      · simp [U8.max, U8.numBits] at *; omega
      · subst_vars
        refine ⟨by simp [extLen, h', h16'], ?_, ?_, by simp [hl], ?_⟩
        · simp [hl, *, lenCode, h', h16']
        · intro i h2 h3; simp at h3
          interval_cases i <;> simp [hl, *]
        · intro i h2 h3; simp at h2
          interval_cases i <;> simp [hl]
    · rename_i h16
      have h16' : ¬ len.val ≤ 65535 := by simpa using h16
      step*
      · simp [U8.max, U8.numBits] at *; omega
      · subst_vars
        refine ⟨by simp [extLen, h', h16'], ?_, ?_, by simp [hl], ?_⟩
        · simp [hl, *, lenCode, h', h16']
        · intro i h2 h3; simp at h3
          interval_cases i <;> simp [hl, *]
        · intro i h2 h3; simp at h2
          interval_cases i <;> simp [hl]

set_option linter.unusedSimpArgs false

theorem encode_header_spec (f : FrameHeader) (out : Array Std.U8 14#usize)
    (hop : f.opcode.val < 16) (hrsv : f.rsv.val < 8) :
    encode_header f out ⦃ r => r.1.val = wireLen f ∧
      ∀ i < wireLen f, (r.2.val[i]!).val = wireByte f i ⦄ := by
  obtain ⟨fin, rsv, opcode, mask, len⟩ := f
  unfold encode_header
  have hl := out.property
  cases mask with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step*
    · simp_all
    · simp_all
    · refine ⟨by simp [wireLen, at_post], ?_⟩
      intro i hi
      simp only [wireLen, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hi
      unfold wireByte
      by_cases h0 : i = 0
      · subst h0; rw [at_post3, out1_post]; simp [hl, i_post]
      by_cases h1 : i = 1
      · subst h1; rw [at_post1]; simp
      have he : i < 2 + extLen len.val := by omega
      simp only [h0, h1, he, ↓reduceIte]
      rw [at_post2 i (by omega) (by omega), at_post]
      congr 3
      omega
  | some m =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    have he := extLen_cases len.val
    step*
    · simp_all
    · simp_all
    · simp_all
    · rw [at_post]; omega
    · scalar_tac
    · refine ⟨by simp [wireLen, at1_post, at_post], ?_⟩
      intro i hi
      simp only [wireLen, Option.isSome_some, ↓reduceIte] at hi
      have hi14 : i < 14 := by omega
      rw [out3_post i hi14]
      unfold wireByte
      by_cases h0 : i = 0
      · subst h0; simp only [show ¬ (at.val ≤ 0) by omega, false_and, ↓reduceIte]
        rw [at_post3, out1_post]; simp [hl, i_post]
      by_cases h1 : i = 1
      · subst h1; simp only [show ¬ (at.val ≤ 1) by omega, false_and, ↓reduceIte]
        rw [at_post1]; simp
      by_cases he' : i < 2 + extLen len.val
      · simp only [h0, h1, he', show ¬ (at.val ≤ i) by omega, false_and, ↓reduceIte]
        rw [at_post2 i (by omega) (by omega), at_post]
        congr 3
        omega
      · simp only [h0, h1, he', show at.val ≤ i ∧ i < at.val + 4 by omega, and_self, ↓reduceIte]
        rw [at_post, Nat.sub_sub]

/-! ## Decoding -/

theorem horner16 (x : Nat) (h : x ≤ 65535) : x / 256 % 256 * 256 + x % 256 = x := by omega

theorem horner64 (x : Nat) (h : x < 2 ^ 64) :
    (((x / 256 ^ 7 % 256 * 256 + x / 256 ^ 6 % 256) * 256 + x / 256 ^ 5 % 256) * 256 +
        x / 256 ^ 4 % 256) * (256 * 256 * 256 * 256) +
      (((x / 256 ^ 3 % 256 * 256 + x / 256 ^ 2 % 256) * 256 + x / 256 ^ 1 % 256) * 256 +
        x / 256 ^ 0 % 256) = x := by
  simp only [pow_succ, pow_zero, one_mul, Nat.div_one]
  omega

@[step]
theorem header_len_spec (second : Std.U8) :
    header_len second ⦃ n => n.val = 2 +
      (if second.val % 128 = 126 then 2 else if second.val % 128 = 127 then 8 else 0) +
      (if 128 ≤ second.val then 4 else 0) ⦄ := by
  unfold header_len
  step*
  · simp
  · have hc : code.val = second.val % 128 := by simpa using code_post
    have e16 : (code = LEN_16_CODE) ↔ second.val % 128 = 126 := by
      rw [UScalar.eq_equiv]; simp [hc]
    have e64 : (code = LEN_64_CODE) ↔ second.val % 128 = 127 := by
      rw [UScalar.eq_equiv]; simp [hc]
    have em : (second ≥ MASK_BIT) ↔ 128 ≤ second.val := by simp
    simp only [e16, e64, em]
    split_ifs <;> step*

@[step]
theorem len_16_spec (head : Array Std.U8 14#usize) :
    len_16 head ⦃ v => v.val = (head.val[2]!).val * 256 + (head.val[3]!).val ⦄ := by
  unfold len_16
  have hl := head.property
  step*
  all_goals simp_all [byte_val, U64.max, U64.numBits]
  all_goals scalar_tac

@[step]
theorem len_64_spec (head : Array Std.U8 14#usize) :
    len_64 head ⦃ v => v.val =
      (((((head.val[2]!).val * 256 + (head.val[3]!).val) * 256 + (head.val[4]!).val) * 256 +
          (head.val[5]!).val) * (256 * 256 * 256 * 256) +
        ((((head.val[6]!).val * 256 + (head.val[7]!).val) * 256 + (head.val[8]!).val) * 256 +
          (head.val[9]!).val)) ⦄ := by
  unfold len_64
  have hl := head.property
  step*
  all_goals simp_all [byte_val, U64.max, U64.numBits]
  all_goals scalar_tac

@[step]
theorem read_len_spec (head : Array Std.U8 14#usize) (code : Std.U8) :
    read_len head code ⦃ r =>
      (code.val = 126 → r.2.val = 4 ∧
        r.1.val = (head.val[2]!).val * 256 + (head.val[3]!).val) ∧
      (code.val = 127 → r.2.val = 10 ∧ r.1.val =
        (((((head.val[2]!).val * 256 + (head.val[3]!).val) * 256 + (head.val[4]!).val) * 256 +
            (head.val[5]!).val) * (256 * 256 * 256 * 256) +
          ((((head.val[6]!).val * 256 + (head.val[7]!).val) * 256 + (head.val[8]!).val) * 256 +
            (head.val[9]!).val))) ∧
      (code.val ≠ 126 → code.val ≠ 127 → r.2.val = 2 ∧ r.1.val = code.val) ⦄ := by
  unfold read_len
  have e16 : (code = LEN_16_CODE) ↔ code.val = 126 := by rw [UScalar.eq_equiv]; simp
  have e64 : (code = LEN_64_CODE) ↔ code.val = 127 := by rw [UScalar.eq_equiv]; simp
  simp only [e16, e64]
  split_ifs <;> step*

@[step]
theorem read_mask_spec (head : Array Std.U8 14#usize) (at' : Std.Usize)
    (hat : at'.val = 2 ∨ at'.val = 4 ∨ at'.val = 10) :
    read_mask head at' ⦃ m => ∀ j < 4, m.val[j]! = head.val[at'.val + j]! ⦄ := by
  unfold read_mask
  have hl := head.property
  split
  · step*
    subst_vars
    intro j hj
    interval_cases j <;> simp [Array.make, hl, getElem!_pos]
  · rename_i h2
    split
    · step*
      subst_vars
      intro j hj
      interval_cases j <;> simp [Array.make, hl, getElem!_pos]
    · rename_i h4
      step*
      have : at'.val = 10 := by
        rcases hat with h | h | h
        · exact absurd (by scalar_tac) h2
        · exact absurd (by scalar_tac) h4
        · exact h
      intro j hj
      rw [this]
      subst_vars
      interval_cases j <;> simp [Array.make, hl, getElem!_pos]

@[step]
theorem first_fields_spec (first : Std.U8) :
    first_fields first ⦃ r => r.1 = decide (128 ≤ first.val) ∧ r.2.1.val = first.val / 16 % 8 ∧
      r.2.2.val = first.val % 16 ⦄ := by
  unfold first_fields
  step* <;> simp_all

theorem lenCode_lt (n : Nat) : lenCode n < 128 := by
  unfold lenCode; split <;> [omega; split <;> omega]

theorem wireLen_ge (f : FrameHeader) : 2 ≤ wireLen f ∧ wireLen f ≤ 14 := by
  unfold wireLen; have := extLen_cases f.payload_len.val; split <;> omega

/-- The payload length that the extended length bytes of `f`'s header spell out. -/
theorem payload_of_bytes (f : FrameHeader) (head : Array Std.U8 14#usize)
    (H : ∀ i < wireLen f, (head.val[i]!).val = wireByte f i) :
    (lenCode f.payload_len.val = 126 →
      (head.val[2]!).val * 256 + (head.val[3]!).val = f.payload_len.val) ∧
    (lenCode f.payload_len.val = 127 →
      (((((head.val[2]!).val * 256 + (head.val[3]!).val) * 256 + (head.val[4]!).val) * 256 +
          (head.val[5]!).val) * (256 * 256 * 256 * 256) +
        ((((head.val[6]!).val * 256 + (head.val[7]!).val) * 256 + (head.val[8]!).val) * 256 +
          (head.val[9]!).val)) = f.payload_len.val) := by
  have hb := f.payload_len.hBounds
  have hw : ∀ i, 2 ≤ i → i < 2 + extLen f.payload_len.val →
      (head.val[i]!).val = f.payload_len.val / 256 ^ (1 + extLen f.payload_len.val - i) % 256 := by
    intro i h2 h3
    rw [H i (by unfold wireLen; omega)]
    simp only [wireByte, show i ≠ 0 by omega, show i ≠ 1 by omega, h3, ↓reduceIte]
  constructor
  · intro h
    have he : extLen f.payload_len.val = 2 := by
      unfold lenCode at h; unfold extLen; split_ifs at h ⊢ <;> omega
    have hle : f.payload_len.val ≤ 65535 := by
      unfold lenCode at h; split_ifs at h <;> omega
    rw [hw 2 (by omega) (by omega), hw 3 (by omega) (by omega), he]
    simpa using horner16 _ hle
  · intro h
    have he : extLen f.payload_len.val = 8 := by
      unfold lenCode at h; unfold extLen; split_ifs at h ⊢ <;> omega
    rw [hw 2 (by omega) (by omega), hw 3 (by omega) (by omega), hw 4 (by omega) (by omega),
      hw 5 (by omega) (by omega), hw 6 (by omega) (by omega), hw 7 (by omega) (by omega),
      hw 8 (by omega) (by omega), hw 9 (by omega) (by omega), he]
    exact horner64 _ (by simpa [U64.size, U64.numBits] using hb)

theorem decode_header_spec (f : FrameHeader) (head : Array Std.U8 14#usize) (avail : Std.Usize)
    (hop : f.opcode.val < 16) (hrsv : f.rsv.val < 8)
    (H : ∀ i < wireLen f, (head.val[i]!).val = wireByte f i) (ha : wireLen f ≤ avail.val) :
    decode_header head avail ⦃ d => ∃ n : Std.Usize, n.val = wireLen f ∧ d = .Done f n ⦄ := by
  have hw := wireLen_ge f
  have h0 := H 0 (by omega)
  have h1 := H 1 (by omega)
  have hp := payload_of_bytes f head H
  simp only [wireByte, ↓reduceIte] at h0 h1
  simp only [show (1 = 0) = False by simp, ↓reduceIte] at h1
  have hc := lenCode_lt f.payload_len.val
  have hl := head.property
  unfold decode_header
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  have hiv : i.val = (if f.mask.isSome then 128 else 0) + lenCode f.payload_len.val := by
    rw [hi, ← h1]; simp [getElem!_pos, hl]
  step as ⟨hlen, hhlen⟩
  have hlv : hlen.val = wireLen f := by
    rw [hhlen, hiv]; unfold wireLen extLen
    have := lenCode_lt f.payload_len.val
    cases f.mask.isSome <;> simp [lenCode] <;> split_ifs <;> omega
  rw [if_neg (by scalar_tac)]
  step as ⟨i1, hi1⟩
  · simp
  have hi1v : i1.val = lenCode f.payload_len.val := by
    rw [hi1, hiv]; simp; split <;> omega
  step as ⟨pl, at', hp16, hp64, hp7⟩
  have hext : at'.val = 2 + extLen f.payload_len.val ∧ pl.val = f.payload_len.val := by
    unfold extLen
    by_cases h126 : lenCode f.payload_len.val = 126
    · have := hp16 (by omega); have := hp.1 h126
      unfold lenCode at h126; split_ifs at h126 ⊢ <;> omega
    by_cases h127 : lenCode f.payload_len.val = 127
    · have := hp64 (by omega); have := hp.2 h127
      unfold lenCode at h127; split_ifs at h127 ⊢ <;> omega
    have := hp7 (by omega) (by omega)
    unfold lenCode at h126 h127 hi1v; split_ifs at h126 h127 hi1v ⊢ <;> omega
  have hbyte0 : (head.val[0]).val = (if f.fin = true then 128 else 0) + f.rsv.val * 16 +
      f.opcode.val := by rw [← h0]; simp [getElem!_pos, hl]
  cases hm : f.mask with
  | none =>
    have hlt : ¬ (i ≥ MASK_BIT) := by
      intro h
      have h' : MASK_BIT.val ≤ i.val := h
      simp [hiv, hm] at h'
      omega
    rw [if_neg hlt]
    step as ⟨i2, hi2⟩
    step as ⟨fin', rsv', op', hfin, hrsv', hop'⟩
    refine ⟨hlen, hlv, ?_⟩
    congr 1
    obtain ⟨fin, rsv, opcode, mask, len⟩ := f
    simp only at hm hbyte0 hext hop hrsv ⊢
    subst hm
    simp only [FrameHeader.mk.injEq, and_true, true_and]
    rw [hi2] at hfin hrsv' hop'
    refine ⟨?_, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq hext.2⟩
    · rw [hfin, hbyte0]; cases fin <;> simp <;> omega
    · rw [hrsv', hbyte0]; cases fin <;> simp <;> omega
    · rw [hop', hbyte0]; cases fin <;> simp <;> omega
  | some m =>
    have hge : i ≥ MASK_BIT := by
      have h' : MASK_BIT.val ≤ i.val := by simp [hiv, hm]
      exact h'
    rw [if_pos hge]
    have hat3 : at'.val = 2 ∨ at'.val = 4 ∨ at'.val = 10 := by
      rcases extLen_cases f.payload_len.val with h | h | h <;> omega
    step as ⟨m', hm'⟩
    step as ⟨i2, hi2⟩
    step as ⟨fin', rsv', op', hfin, hrsv', hop'⟩
    refine ⟨hlen, hlv, ?_⟩
    have hmask : m' = m := by
      apply Aeneas.Std.Array.ext
      have hl4 := m'.property
      have hm4 := m.property
      apply List.ext_getElem (by simp [hl4, hm4])
      intro j hj1 hj2
      have hj : j < 4 := by simp [hl4] at hj1; omega
      rw [← getElem!_pos m'.val j hj1, ← getElem!_pos m.val j hj2]
      · rw [hm' j hj, hext.1]
        have := H (2 + extLen f.payload_len.val + j) (by unfold wireLen; simp [hm]; omega)
        simp only [wireByte, show 2 + extLen f.payload_len.val + j ≠ 0 by omega,
          show 2 + extLen f.payload_len.val + j ≠ 1 by omega,
          show ¬ (2 + extLen f.payload_len.val + j < 2 + extLen f.payload_len.val) by omega,
          ↓reduceIte, hm] at this
        apply UScalar.eq_of_val_eq
        rw [this]
        congr 2
        omega
    subst hmask
    congr 1
    obtain ⟨fin, rsv, opcode, mask, len⟩ := f
    simp only at hm hbyte0 hext hop hrsv ⊢
    subst hm
    simp only [FrameHeader.mk.injEq, and_true, true_and]
    rw [hi2] at hfin hrsv' hop'
    refine ⟨?_, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq hext.2⟩
    · rw [hfin, hbyte0]; cases fin <;> simp <;> omega
    · rw [hrsv', hbyte0]; cases fin <;> simp <;> omega
    · rw [hop', hbyte0]; cases fin <;> simp <;> omega

theorem decode_partial (f : FrameHeader) (head : Array Std.U8 14#usize) (avail : Std.Usize)
    (H : ∀ i < wireLen f, (head.val[i]!).val = wireByte f i) (ha : avail.val < wireLen f) :
    decode_header head avail ⦃ d => d = .Partial ⦄ := by
  have hw := wireLen_ge f
  unfold decode_header
  by_cases h2 : avail.val < 2
  · rw [if_pos (by scalar_tac)]; simp
  rw [if_neg (by scalar_tac)]
  have h1 := H 1 (by omega)
  simp only [wireByte, show (1 = 0) = False by simp, ↓reduceIte] at h1
  have hl := head.property
  have hc := lenCode_lt f.payload_len.val
  step as ⟨i, hi⟩
  have hiv : i.val = (if f.mask.isSome then 128 else 0) + lenCode f.payload_len.val := by
    rw [hi, ← h1]; simp [getElem!_pos, hl]
  step as ⟨hlen, hhlen⟩
  have hlv : hlen.val = wireLen f := by
    rw [hhlen, hiv]; unfold wireLen extLen
    cases f.mask.isSome <;> simp [lenCode] <;> split_ifs <;> omega
  rw [if_pos (by scalar_tac)]
  simp

/-- Decoding the bytes `encode_header` writes gives back the header it was given, and
consumes exactly the bytes written; any shorter prefix decodes as `Partial`. -/
theorem decode_encode (f : FrameHeader) (out : Array Std.U8 14#usize) (avail : Std.Usize)
    (hop : f.opcode.val < 16) (hrsv : f.rsv.val < 8) :
    (do
      let (n, head) ← encode_header f out
      let d ← decode_header head avail
      ok (n, d)) ⦃ r => (r.1.val ≤ avail.val → r.2 = .Done f r.1) ∧
        (avail.val < r.1.val → r.2 = .Partial) ⦄ := by
  have he := encode_header_spec f out hop hrsv
  step as ⟨n, head, hn, hb⟩
  by_cases ha : wireLen f ≤ avail.val
  · have hd := decode_header_spec f head avail hop hrsv hb ha
    step as ⟨d, n', hn', hd'⟩
    have : n' = n := UScalar.eq_of_val_eq (by rw [hn', hn])
    subst this
    simp [hd']
    omega
  · have hd := decode_partial f head avail hb (by omega)
    step as ⟨d, hd'⟩
    simp [hd']
    omega

end websocket.header
