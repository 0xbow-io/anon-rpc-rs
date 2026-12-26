/-
The block decoder's fast path against RFC 1951. `FR` relates a run of the fast loop to a state of
the specification; `stretch_spec`, `tail_mode_spec` and `fast_loop_spec` say what the stretch, the
tail and the loop do to it, and `fast_sim` says `Inflate::fast`, the decoder's step on a symbol
when the chunk has `FAST_INPUT_BYTES` and the output has room, keeps the relation `InvS` and lowers
the measure `μ`, or stops where the specification stops. `step_spec` is the whole step.
-/

import Inflate.Proofs.Blocks

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

theorem testBit_bitsAt (I : ByteArray) (p n j : Nat) :
    (bitsAt I p n).testBit j = (decide (j < n) && bitAt I (p + j) == 1) := by
  by_cases hj : j < n
  · have h := bitsAt_bit I p n j hj
    rw [Nat.and_comm] at h
    simp only [Nat.testBit, h, hj, decide_true, Bool.true_and]
    rcases bitAt_cases I (p + j) with h0 | h0 <;> simp [h0]
  · simp only [hj, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsAt_lt I p n) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem bitAt_testBit (I : ByteArray) (k : Nat) :
    (bitAt I k == 1) = (I.get! (k / 8)).toNat.testBit (k % 8) := by
  unfold bitAt
  rw [Nat.testBit, Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one ((I.get! (k / 8)).toNat >>> (k % 8)) with h | h <;>
    simp [Nat.and_one_is_mod, h]

theorem word_val (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (at' : Nat)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (base + j)).toNat) (h : at' + 8 ≤ inp.length)
    (a : Std.Array Std.U8 8#usize) (ha : a.val = List.take 8 (inp.val.drop at')) :
    (core.num.U64.from_le_bytes a).val = bitsAt I (8 * (base + at')) 64 := by
  have hl : a.val.length = 8 := by simp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsAt, bitAt_testBit]
  simp only [core.num.U64.from_le_bytes, UScalar.val]
  rw [BitVec.toNat_cast, BitVec.testBit_toNat]
  by_cases hj : j < 64
  · have hil : inp.val.length = inp.length := rfl
    rw [BitVec.getLsbD_eq_getElem (by simp; omega)]
    rw [BitVec.fromLEBytes_getElem]
    simp only [List.getElem_map, hj, decide_true, Bool.true_and]
    have hjj : at' + j / 8 < inp.length := by omega
    have e := hb (at' + j / 8) hjj
    rw [getElem!_pos inp.val (at' + j / 8) hjj] at e
    simp only [ha, List.getElem_take, List.getElem_drop, Byte.testBit]
    rw [show (inp.val[at' + j / 8]).bv.toNat = (inp.val[at' + j / 8]).val from rfl]
    rw [e, show (8 * (base + at') + j) / 8 = base + (at' + j / 8) by omega,
      show (8 * (base + at') + j) % 8 = j % 8 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by simp [hl]; omega)]
    simp [hj]

/-- A refill's word over the held bits: the 64 bits from the same place. -/
theorem refill_or (I : ByteArray) (P b R : Nat) (hb : b ≤ R) (hR : R ≤ 64) :
    bitsAt I P R ||| (bitsAt I (P + b) 64 * 2 ^ b) % 2 ^ 64 = bitsAt I P 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, testBit_bitsAt, testBit_bitsAt, Nat.testBit_mul_two_pow,
    testBit_bitsAt]
  by_cases hjb : j < b
  · simp [show j < R by omega, show j < 64 by omega, show ¬ b ≤ j by omega]
  · rw [show P + b + (j - b) = P + j by omega]
    by_cases hj : j < 64
    · by_cases hjR : j < R
      · simp [hjR, hj, show j - b < 64 by omega, show b ≤ j by omega]
      · simp [hjR, hj, show j - b < 64 by omega, show b ≤ j by omega]
    · simp [hj, show ¬ j < R by omega]

/-- The fast path's bit reader: `hold` holds the input's next `R` bits from bit `P`, `bits` of
them counted, and the input slice is `I` from byte `base`. -/
structure RunRd (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R : Nat) (r : inflate.Run) :
    Prop where
  held : r.hold.val = bitsAt I P R
  le : r.bits.val ≤ R
  R64 : R ≤ 64
  pos : P + r.bits.val = 8 * (base + r.at.val)
  inb : P + R ≤ 8 * I.size
  fits : base + inp.length ≤ I.size
  bytes : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (base + j)).toNat

theorem refill_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R : Nat) (r : inflate.Run)
    (h : RunRd I base inp P R r) (hat : r.at.val + 8 ≤ inp.length) (hb : r.bits.val < 64) :
    inflate.Run.refill r inp ⦃ r' => RunRd I base inp P 64 r' ∧
      r'.bits.val = 56 + r.bits.val % 8 ∧ r'.at.val = r.at.val + (7 - r.bits.val / 8) ∧
      r'.to = r.to ∧ r'.stop = r.stop ∧ r'.floor = r.floor ⦄ := by
  unfold inflate.Run.refill
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos (by scalar_tac)]
  simp only [bind_ok, unwrap_default_some, core.slice.Slice.first_chunk]
  rw [dif_pos (by simp; scalar_tac)]
  simp only [bind_ok, core.option.Option.is_some, core.option.OptionShared0T.copied, Option.isSome_some]
  simp only [massert_True, bind_ok]
  simp only [core.option.Option.unwrap_or_default, bind_ok, lift]
  have hl : (List.take 8 (inp.val.drop r.at.val)).length = 8 := by
    simp; have : inp.val.length = inp.length := rfl; omega
  have hBM : inflate.REFILLED_BITS_MIN = ok 56#u32 := by
    unfold inflate.REFILLED_BITS_MIN; rfl
  have hWM : inflate.REFILL_WORDS_MAX = ok 7#u32 := by
    unfold inflate.REFILL_WORDS_MAX; rw [hBM, bind_ok]; rfl
  step as ⟨i, hi⟩
  rw [word_val I base inp r.at.val h.bytes hat _ (by simp [Array.make, Slice.drop])] at hi
  step as ⟨i2, hi2⟩
  rw [hWM, bind_ok]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  rw [hBM, bind_ok]
  simp only [WP.spec_ok]
  have hbits : (r.bits ||| 56#u32).val = 56 + r.bits.val % 8 := by
    rw [UScalar.val_or]
    show r.bits.val ||| 56 = 56 + r.bits.val % 8
    have key : ∀ x < 64, x ||| 56 = 56 + x % 8 := by decide +kernel
    exact key _ hb
  have hor : (r.hold ||| i).val = bitsAt I P 64 := by
    rw [UScalar.val_or, h.held, hi, Nat.shiftLeft_eq, ← h.pos]
    rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; exact refill_or I P r.bits.val R h.le h.R64
  have hP := h.pos
  refine ⟨⟨hor, by rw [hbits]; omega, le_refl _, ?_, by have := h.fits; omega, h.fits, h.bytes⟩, hbits, by rw [hi6, hi5, hi4, hi2], trivial,
    trivial, trivial⟩
  show P + (r.bits ||| 56#u32).val = 8 * (base + i6.val)
  rw [hbits, hi6, hi5, hi4, hi2]
  have := h.pos; omega

theorem runRd_drop (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R u : Nat) (r : inflate.Run)
    (h : RunRd I base inp P R r) (hu : u ≤ r.bits.val) (hold' : Std.U64) (bits' : Std.U32)
    (hh : hold'.val = r.hold.val >>> u) (hb : bits'.val = r.bits.val - u) :
    RunRd I base inp (P + u) (R - u) { r with hold := hold', bits := bits' } := by
  have := h.le; have := h.pos
  refine ⟨?_, ?_, by have := h.R64; omega, ?_, by have := h.inb; omega, h.fits, h.bytes⟩
  · show hold'.val = _
    rw [hh, h.held, bitsAt_shift _ _ _ _ (by omega)]
  · show bits'.val ≤ _; omega
  · show P + u + bits'.val = 8 * (base + r.at.val); omega

/-- `drop_entry` drops the `u` bits an entry takes when its shift is `u`. -/
theorem drop_entry_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R u : Nat) (r : inflate.Run)
    (e : Std.U32) (h : RunRd I base inp P R r) (hu : u ≤ r.bits.val)
    (hused : huffman.entry_used e = ok ⟨BitVec.ofNat _ u⟩)
    (hsh : ∀ hold : Std.U64, (core.num.U64.wrapping_shr hold e).val = hold.val >>> u) :
    inflate.Run.drop_entry r e ⦃ r' => RunRd I base inp (P + u) (R - u) r' ∧ r'.bits.val = r.bits.val - u ∧
      r'.at = r.at ∧ r'.to = r.to ∧ r'.stop = r.stop ∧ r'.floor = r.floor ⦄ := by
  have hu32 : u < 2 ^ 32 := by have := r.bits.hBounds; scalar_tac
  unfold inflate.Run.drop_entry
  simp only [lift, bind_ok, hused]
  have hv : (⟨BitVec.ofNat _ u⟩ : Std.U32).val = u := ofNat_val32 _ hu32
  step as ⟨b', hb'⟩
  rw [hv] at hb'
  exact ⟨runRd_drop I base inp P R u r h hu _ _ (hsh _) hb', hb'⟩

theorem drop_bits_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R : Nat) (r : inflate.Run)
    (c : Std.U32) (h : RunRd I base inp P R r) (hc : c.val ≤ r.bits.val) (hc64 : c.val < 64) :
    inflate.Run.drop_bits r c ⦃ r' => RunRd I base inp (P + c.val) (R - c.val) r' ∧
      r'.bits.val = r.bits.val - c.val ∧ r'.at = r.at ∧ r'.to = r.to ∧ r'.stop = r.stop ∧
      r'.floor = r.floor ⦄ := by
  have := h.le; have := h.R64
  unfold inflate.Run.drop_bits
  step*
  all_goals first | omega | exact ⟨runRd_drop I base inp P R c.val r h hc _ _ i_post i1_post, i1_post⟩

/-- `take` reads the next `c` bits, the first as the least significant. -/
theorem run_take_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R : Nat) (r : inflate.Run)
    (c : Std.U32) (h : RunRd I base inp P R r) (hc : c.val ≤ r.bits.val) (hc32 : c.val < 32) :
    inflate.Run.take r c ⦃ x => x.1.val = bitsAt I P c.val ∧ RunRd I base inp (P + c.val) (R - c.val) x.2 ∧
      x.2.bits.val = r.bits.val - c.val ∧ x.2.at = r.at ∧ x.2.to = r.to ∧ x.2.stop = r.stop ∧
      x.2.floor = r.floor ⦄ := by
  have := h.le; have := h.R64
  have hp : 2 ^ c.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos := Nat.two_pow_pos c.val
  unfold inflate.Run.take
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e : i1.val = 2 ^ c.val - 1 := by
    rw [hi1, hi, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt hp (by simp [U64.size, U64.numBits])
  have hand : (r.hold &&& i1).val = bitsAt I P c.val := by
    rw [UScalar.val_and, e, Nat.and_two_pow_sub_one_eq_mod, h.held, bitsAt_mod _ _ _ _ (by omega)]
  simp only [lift, bind_ok]
  have hlt : (r.hold &&& i1).val < 2 ^ 32 := by
    rw [hand]; exact lt_of_lt_of_le (bitsAt_lt _ _ _) hp
  step as ⟨rr, hrr⟩
  apply WP.spec_bind (drop_bits_spec I base inp P R r c h hc (by omega))
  rintro r' ⟨h1, h2, h3, h4, h5, h6⟩
  rw [WP.spec_ok, hrr]
  refine ⟨?_, h1, h2, h3, h4, h5, h6⟩
  simp only [core.result.Result.unwrap_or]
  rw [UScalar.cast_val_eq, hand, Nat.mod_eq_of_lt (by rw [← hand]; simpa using hlt)]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The spec's side of a fast-path code -/

/-- A code found in `a` bits from `P` is found the same in any `b` bits that hold it. -/
theorem find_bits (code : Code) (I : ByteArray) (P a b sym len : Nat)
    (hf : find code (bitsAt I P a) = some (sym, len)) (ha : len ≤ a) (hb : len ≤ b) :
    find code (bitsAt I P b) = some (sym, len) := by
  have h1 : find code (bitsAt I P (a + b)) = some (sym, len) := by
    rw [← bitsAt_mod I P a (a + b) (by omega)] at hf
    exact (find_mod code _ a sym len ha).mp hf
  rw [← bitsAt_mod I P b (a + b) (by omega)]
  exact (find_mod code _ b sym len hb).mpr h1

theorem find_bits_none (code : Code) (I : ByteArray) (P R : Nat) (hR : max code.longest 1 ≤ R)
    (hf : find code (bitsAt I P R) = none) : find code (bitsAt I P (max code.longest 1)) = none := by
  rw [← bitsAt_mod I P _ R hR, find_mod_eq code _ _ (le_refl _), hf]

/-- The spec decodes the code the fast path finds in its held bits. -/
theorem decode_fast (code : Code) (I : ByteArray) (s : St) (R sym len : Nat)
    (hf : find code (bitsAt I s.bits R) = some (sym, len)) (hR : len ≤ R)
    (hin : s.bits + len ≤ 8 * I.size) :
    code.decode (envOf I ocap) s = .ok (some sym) { s with bits := s.bits + len } := by
  rw [decode_run code _ s (by show s.bits ≤ 8 * I.size; omega)]
  have hl := find_len_le code _ _ _ hf
  rw [find_bits code I s.bits R _ sym len hf hR hl]
  dsimp only
  rw [if_pos (by show s.bits + len ≤ 8 * I.size; omega)]

theorem decode_fast_none (code : Code) (I : ByteArray) (s : St) (R : Nat)
    (hf : find code (bitsAt I s.bits R) = none) (hR : max code.longest 1 ≤ R)
    (hin : s.bits + R ≤ 8 * I.size) :
    code.decode (envOf I ocap) s = .ok none { s with bits := s.bits + max code.longest 1 } := by
  rw [decode_run code _ s (by show s.bits ≤ 8 * I.size; omega), find_bits_none code I s.bits R hR hf]
  dsimp only
  rw [if_pos (by show s.bits + max code.longest 1 ≤ 8 * I.size; omega)]

/-- One literal of the fast path on the spec's side. -/
theorem lit_step (I : ByteArray) (lit dist : Code) (m : Nat) (f : Unit → M Unit) (s : St) (R b u : Nat)
    (hf : find lit (bitsAt I s.bits R) = some (b, u)) (hb : b < 256) (hR : u ≤ R)
    (hin : s.bits + u ≤ 8 * I.size) (hc : ∀ k, ocap = some k → s.out.size ≤ k)
    (hm : Fuel I m s) :
    ∃ m', Fuel I m' { s with bits := s.bits + u, out := s.out.push b.toUInt8 } ∧
      (codesK lit dist m >>= f) (envOf I ocap) s =
        (codesK lit dist m' >>= f) (envOf I ocap) { s with bits := s.bits + u, out := s.out.push b.toUInt8 } := by
  have hu := find_pos lit _ _ _ hf
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by unfold Fuel at hm; omega⟩
  refine ⟨m', by unfold Fuel at hm ⊢; dsimp only; omega, ?_⟩
  rw [codesK_bind_succ, decode_fast lit I s R b u hf hR hin]
  dsimp only
  rw [if_pos hb, bind_run, put_none _ _ { s with bits := s.bits + u } hc]

/-! ## Bits from before the chunk

The fast path may start with up to 15 bits of the previous chunk in its buffer, when the slow
path waited inside a code. Its first code takes them all. `Qp` says so: the spec has read all but
seven bits before the chunk, or the code it reads next ends inside the chunk. -/

def Qp (I : ByteArray) (lit : Code) (base P : Nat) : Prop :=
  8 * base ≤ P + 7 ∨ ∃ sym u, find lit (bitsAt I P 15) = some (sym, u) ∧ 8 * base ≤ P + u

/-- Reading past the code at `P` reads all but seven bits before the chunk. -/
theorem qp_step (I : ByteArray) (lit : Code) (base P P' R sym u : Nat) (hq : Qp I lit base P)
    (hf : find lit (bitsAt I P R) = some (sym, u)) (hR : u ≤ R) (h15 : u ≤ 15) (hle : P + u ≤ P') :
    8 * base ≤ P' + 7 := by
  rcases hq with h | ⟨sy, v, hv, h⟩
  · omega
  · rw [find_bits lit I P R 15 sym u hf hR h15] at hv
    cases hv; omega

theorem qp_of (I : ByteArray) (lit : Code) (base P : Nat) (h : 8 * base ≤ P + 7) : Qp I lit base P :=
  Or.inl h

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A run of up to four literals from the fast table -/

theorem fast_entry_built (h : huffman.Huffman) (code : Code) (hb : Built h code .Literals) (hold : Std.U64) :
    h.fast_entry hold = ok (fastOf code .Literals hold.val) := by
  rw [hb.2.2.2 (by simp) hold]; rfl

theorem fastOf_ne_zero (code : Code) (p : Nat) (hsl : SymLt code) :
    fastOf code .Literals p ≠ 0#u32 := by
  intro h0
  have hv : (fastOf code .Literals p).val = 0 := by rw [h0]; rfl
  rcases fastOf_cases code .Literals p with hw | ⟨s, len, hf, hl, he⟩
  · rw [hw, walkEntry_val] at hv; omega
  · rw [he, entryOf_val _ s len (hsl _ _ _ hf) (by omega)] at hv
    have := entN_mod' .Literals s len (hsl _ _ _ hf) (by omega)
    have := find_pos code _ _ _ hf
    omega

abbrev LTup := Std.U64 × Std.U32 × Std.Usize × Std.Usize × Std.Usize × Std.Usize ×
  Std.Array Std.U8 4#usize × Std.U32 × Std.Usize

abbrev LRes := Std.U32 × Std.U64 × Std.U32 × Std.Usize × Std.Usize × Std.Usize × Std.Usize ×
  Std.Array Std.U8 4#usize

/-- What the spec has done after `k` literals of a run that started at `s0`, the bytes in
`slot`. -/
def Lits0 (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r : inflate.Run) (k : Nat) (slot : Nat → Nat) : Prop :=
  ∃ s m R, RunRd I base inp s.bits R r ∧ s0.bits + k ≤ s.bits ∧
    s.out.size = s0.out.size + k ∧ (∀ i < s0.out.size, s.out.get! i = s0.out.get! i) ∧
    (∀ j < k, slot j = (s.out.get! (s0.out.size + j)).toNat) ∧ Fuel I m s ∧
    (codesK lit dist m0 >>= f) (envOf I ocap) s0 = (codesK lit dist m >>= f) (envOf I ocap) s ∧
    (Qp I lit base s0.bits → Qp I lit base s.bits) ∧
    (0 < k → Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)

def LInv (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (x : LTup) : Prop :=
  match x with
  | (hold, bits, at_, tt, stop, floor, slots, entry, ix) =>
    ix.val ≤ 4 ∧ at_ = r0.at ∧ stop = r0.stop ∧ floor = r0.floor ∧ tt.val = r0.to.val + ix.val ∧
    entry = fastOf lit .Literals hold.val ∧ 56 ≤ bits.val + 10 * ix.val ∧ bits.val < 64 ∧
    Lits0 I ocap base inp lit dist f s0 m0 ⟨hold, bits, at_, tt, stop, floor⟩ ix.val
      (fun j => (slots.val[j]!).val)

def LPost (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (y : LRes) : Prop :=
  match y with
  | (entry, hold, bits, at_, tt, stop, floor, slots) =>
    at_ = r0.at ∧ stop = r0.stop ∧ floor = r0.floor ∧ bits.val < 64 ∧
    ∃ k, k ≤ 4 ∧ tt.val = r0.to.val + k ∧
    Lits0 I ocap base inp lit dist f s0 m0 ⟨hold, bits, at_, tt, stop, floor⟩ k
      (fun j => (slots.val[j]!).val) ∧
    (entry = 0#u32 → k = 4) ∧ (entry ≠ 0#u32 → entry = fastOf lit .Literals hold.val ∧ 20 ≤ bits.val)

theorem literals_loop_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (h : huffman.Huffman)
    (hb : Built h lit .Literals) (hsl : SymLt lit)
    (hcap : ∀ c, ocap = some c → s0.out.size + 4 ≤ c + 1) (htoM : r0.to.val + 4 ≤ Usize.max) (x : LTup)
    (hx : LInv I ocap base inp lit dist f s0 m0 r0 x) :
    inflate.Inflate.literals_run_loop h x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 ⦃ y =>
      LPost I ocap base inp lit dist f s0 m0 r0 y ⦄ := by
  unfold inflate.Inflate.literals_run_loop
  apply loop_run _ (fun x : LTup => 4 - x.2.2.2.2.2.2.2.2.val)
    (LInv I ocap base inp lit dist f s0 m0 r0) (fun _ y => LPost I ocap base inp lit dist f s0 m0 r0 y)
    _ x hx
  rintro ⟨hold, bits, at_, tt, stop, floor, slots, entry, ix⟩ hinv
  obtain ⟨hat4, rfl, rfl, rfl, hto, hent, hb56, hb64, s, m, R, hrd, hsb, hso, hpre, hsl0, hm, hT, hq1, hq2⟩ := hinv
  unfold inflate.Inflate.literals_run_loop.body
  simp only [lift, bind_ok, Array.to_slice, Slice.len]
  have hLE : huffman.LITERAL_ENTRY = 0#u32 := by unfold huffman.LITERAL_ENTRY; rfl
  have hl0 : Lits0 I ocap base inp lit dist f s0 m0 ⟨hold, bits, r0.at, tt, r0.stop, r0.floor⟩ ix.val
      (fun j => (slots.val[j]!).val) := ⟨s, m, R, hrd, hsb, hso, hpre, hsl0, hm, hT, hq1, hq2⟩
  split
  · rename_i h4
    have h4' : ix.val = 4 := by rw [h4]; simp
    simp only [WP.spec_ok, Steps, LPost, hLE]
    exact ⟨trivial, trivial, trivial, hb64, ix.val, hat4, hto, hl0, fun _ => h4', fun h => absurd rfl h⟩
  · rename_i h4
    have h4' : ix.val < 4 := by
      have : ix.val ≠ 4 := fun e => h4 (by apply UScalar.eq_of_val_eq; simp [e])
      omega
    have hdone : LPost I ocap base inp lit dist f s0 m0 r0
        (entry, hold, bits, r0.at, tt, r0.stop, r0.floor, slots) :=
      ⟨rfl, rfl, rfl, hb64, ix.val, by omega, hto, hl0, fun h0 => by
        exfalso; rw [hent] at h0; exact fastOf_ne_zero lit hold.val hsl h0, fun _ => ⟨hent, by omega⟩⟩
    rcases fastOf_cases lit .Literals hold.val with hw | ⟨sy, len, hf, hl10, he⟩
    · rw [hent, hw, entry_is_literal_walk, bind_ok]
      simp only [Bool.false_eq_true, if_false, WP.spec_ok, Steps]
      rw [← hw, ← hent]; exact hdone
    · have hsy := hsl _ _ _ hf
      rw [hent, he, entry_is_literal_literals sy len hsy (by omega), bind_ok]
      by_cases hs256 : sy < 256
      · simp only [hs256, decide_true, if_true]
        have hlu : len ≤ bits.val := by omega
        have hR : bits.val ≤ R := hrd.le
        have hu1 := find_pos lit _ _ _ hf
        rw [entry_byte_literals sy len hs256 (by omega), bind_ok]
        step as ⟨a, ha⟩
        step as ⟨i8, hi8⟩
        have hrd' : RunRd I base inp s.bits R
            { hold := hold, bits := bits, «at» := r0.at, «to» := i8, stop := r0.stop, floor := r0.floor } :=
          ⟨hrd.held, hrd.le, hrd.R64, hrd.pos, hrd.inb, hrd.fits, hrd.bytes⟩
        apply WP.spec_bind (drop_entry_spec I base inp s.bits R len _ _ hrd' hlu
          (entry_used_entryOf _ sy len hsy (by omega))
          (fun hd => wrapping_shr_entryOf hd _ sy len hsy (by omega)))
        rintro r1 ⟨hrd1, hb1, hat1, hto1, hst1, hfl1⟩
        dsimp only at hb1 hat1 hto1 hst1 hfl1
        rw [fast_entry_built h lit hb r1.hold, bind_ok]
        step as ⟨ix1, hix1⟩
        simp only [WP.spec_ok, Steps]
        have hfR : find lit (bitsAt I s.bits R) = some (sy, len) := by rw [← hrd.held]; exact hf
        have hin : s.bits + len ≤ 8 * I.size := by have := hrd.inb; omega
        obtain ⟨m', hm', hT'⟩ := lit_step (ocap := ocap) I lit dist m f s R sy len hfR hs256 (by omega) hin
          (fun c hc => by have := hcap c hc; omega) hm
        refine ⟨⟨by omega, hat1, hst1, hfl1, by rw [hto1, hi8, hix1, hto]; omega, rfl,
          by rw [hb1, hix1]; omega, by rw [hb1]; omega, ?_⟩, by rw [hix1]; omega,
          fun y hy => hy⟩
        have hq' : Qp I lit base s0.bits → 8 * base ≤ s.bits + len + 7 := fun hq =>
          qp_step I lit base s.bits (s.bits + len) R sy len (hq1 hq) hfR (by omega) (by omega) (le_refl _)
        refine ⟨_, m', R - len, hrd1, by dsimp only; rw [hix1]; omega, ?_, ?_, ?_, hm', hT.trans hT',
          fun hq => qp_of _ _ _ _ (hq' hq), fun _ hq => hq' hq⟩
        · dsimp only; rw [ByteArray.size_push, hso, hix1]; omega
        · intro i hi; dsimp only; rw [get!_push, if_neg (by omega)]; exact hpre i hi
        · intro j hj
          dsimp only
          rw [hix1] at hj
          rw [ha, Std.Array.set_val_eq, get!_push]
          by_cases hjx : j = ix.val
          · subst hjx
            rw [if_pos (by omega), getElem!_set_eq _ _ _ (by simp; omega)]
            show (BitVec.ofNat 8 sy).toNat = (UInt8.ofNat sy).toNat
            rw [BitVec.toNat_ofNat, UInt8.toNat_ofNat_of_lt' hs256, Nat.mod_eq_of_lt hs256]
          · rw [if_neg (by omega), getElem!_set_ne _ _ _ _ hjx]
            exact hsl0 j (by omega)
      · simp only [hs256, decide_false, Bool.false_eq_true, if_false, WP.spec_ok, Steps]
        rw [← he, ← hent]; exact hdone

end inflate_decoder

namespace inflate_decoder
open Inflate.Spec

/-- What a literal or pair run leaves: the run moved on by `k` bytes, which the spec wrote, and
the entry that stopped it, if any. -/
def RunPost (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (y : Std.U32 × Slice Std.U8 × inflate.Run) : Prop :=
  match y with
  | (entry, b, r) =>
    r.at = r0.at ∧ r.stop = r0.stop ∧ r.floor = r0.floor ∧ r.bits.val < 64 ∧ b.length = b0.length ∧
    (∀ i < r0.to.val, b.val[i]! = b0.val[i]!) ∧
    ∃ k, k ≤ 8 ∧ r.to.val = r0.to.val + k ∧
    Lits0 I ocap base inp lit dist f s0 m0 r k (fun j => (b.val[r0.to.val + j]!).val) ∧
    (entry = 0#u32 → 1 ≤ k) ∧ (entry ≠ 0#u32 → entry = fastOf lit .Literals r.hold.val ∧ 20 ≤ r.bits.val)

theorem front_write (b : Slice Std.U8) (t : Std.Usize) (N : Std.Usize)
    (h : t.val + N.val ≤ b.length) :
    ∃ rest back, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := t } b = ok (rest, back) ∧
      ∃ c, core.slice.Slice.first_chunk_mut N rest = ok (some c, fun o => match o with
          | some a => replaceFront rest a.val | none => rest) ∧
        c.val = (b.val.drop t.val).take N.val ∧
        ∀ a : Std.Array Std.U8 N, (back (replaceFront rest a.val)).length = b.length ∧
          (∀ i < t.val, (back (replaceFront rest a.val)).val[i]! = b.val[i]!) ∧
          (∀ j < N.val, (back (replaceFront rest a.val)).val[t.val + j]! = a.val[j]!) := by
  refine ⟨b.drop t, fun s2 => .from (b.val.setSlice! t.val s2) (by simp), ?_, ?_⟩
  · simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
    rw [if_pos (by scalar_tac)]
  · have hdl : (b.drop t).length = b.length - t.val := by simp [Slice.drop, Slice.length]
    have hdv : (b.drop t).val = b.val.drop t.val := by simp [Slice.drop]
    refine ⟨Array.make N ((b.drop t).val.take N.val) (by simp; scalar_tac), ?_, by simp [hdv], ?_⟩
    · simp only [core.slice.Slice.first_chunk_mut, core.slice.Slice.first_chunk]
      rw [dif_pos (by simp; scalar_tac)]
      simp only [bind_ok, Option.isSome_some, if_true]
      congr 2; funext o; cases o <;> rfl
    · intro a
      have hal : a.val.length = N.val := by simp
      have hrf : (replaceFront (b.drop t) a.val).val = a.val ++ (b.val.drop t.val).drop N.val := by
        unfold replaceFront; rw [dif_pos (by rw [hal, hdl]; omega)]; simp [hdv]
      have hl : (b.val.setSlice! t.val (replaceFront (b.drop t) a.val).val).length = b.length :=
        List.length_setSlice! _ _ _
      refine ⟨by simpa using hl, fun i hi => ?_, fun j hj => ?_⟩
      · simp only [Slice.from_val]; exact List.getElem!_setSlice!_prefix _ _ _ _ hi
      · simp only [Slice.from_val]
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hrf]; simp; omega, by
          have : b.val.length = b.length := rfl; omega⟩, hrf, show t.val + j - t.val = j by omega,
          List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getElem!_eq_getElem?_getD]

theorem useful_eq (p : huffman.Pairs) : huffman.Pairs.impl.useful p = ok p.useful := by
  unfold huffman.Pairs.impl.useful; rfl

/-- Without the pair table, a run of up to four literals. -/
theorem literals_plain_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 R0 : Nat) (σ : inflate.Inflate) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (hu : σ.pairs.useful = false) (hb : Built σ.literals lit .Literals) (hsl : SymLt lit)
    (hrd : RunRd I base inp s0.bits R0 r0) (h56 : 56 ≤ r0.bits.val) (h64 : r0.bits.val < 64)
    (hcap : ∀ c, ocap = some c → s0.out.size + 8 ≤ c + 1) (hroom : r0.to.val + 8 ≤ b0.length)
    (hm : Fuel I m0 s0) :
    inflate.Inflate.literals_run σ b0 r0 ⦃ y => RunPost I ocap base inp lit dist f s0 m0 b0 r0 y ⦄ := by
  unfold inflate.Inflate.literals_run
  rw [useful_eq, hu, bind_ok]
  simp only [Bool.false_eq_true, if_false]
  obtain ⟨rest, back, hix, c, hfc, hcv, hback⟩ := front_write b0 r0.to 4#usize (by show r0.to.val + 4 ≤ b0.length; omega)
  step with (show core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := r0.to } b0
      ⦃ p => p = (rest, back) ⦄ by rw [hix, WP.spec_ok]) as ⟨rest', back', he, he'⟩
  subst rest' back'
  step with (show core.slice.Slice.first_chunk_mut 4#usize rest ⦃ p => p.1 = some c ∧
      ∀ a, p.2 (some a) = replaceFront rest a.val ⦄ by rw [hfc, WP.spec_ok]; exact ⟨rfl, fun _ => rfl⟩)
    as ⟨sl, bk, hsl1, hbk⟩
  subst hsl1
  simp only [Option.isSome_some, massert_True, bind_ok]
  rw [fast_entry_built σ.literals lit hb r0.hold, bind_ok]
  have hM : r0.to.val + 4 ≤ Usize.max := by have := b0.property; simp [Slice.length] at hroom; omega
  apply WP.spec_bind (literals_loop_spec I base inp lit dist f s0 m0 r0 σ.literals hb hsl
    (fun c hc => by have := hcap c hc; omega) hM
    (r0.hold, r0.bits, r0.at, r0.to, r0.stop, r0.floor, c, fastOf lit .Literals r0.hold.val, 0#usize)
    ⟨by simp, rfl, rfl, rfl, by simp, rfl, by simp; omega, h64,
      s0, m0, R0, hrd, by simp, by simp, fun _ _ => rfl, fun j hj => by simp at hj, hm, rfl, id, fun h => by simp at h⟩)
  rintro ⟨entry, hold, bits, at_, tt, stop, floor, slots⟩ ⟨rfl, rfl, rfl, hb64, k, hk, hto, hl0, he0, hne⟩
  obtain ⟨hlen, hpre, hnew⟩ := hback slots
  show (ok (entry, back (bk (some slots)),
    ({ hold := hold, bits := bits, «at» := r0.at, «to» := tt, stop := r0.stop, floor := r0.floor } : inflate.Run))
      : Result (Std.U32 × Slice Std.U8 × inflate.Run)) ⦃ _ ⦄
  rw [WP.spec_ok, hbk]
  simp only [RunPost]
  refine ⟨trivial, trivial, trivial, hb64, hlen, hpre, k, by omega, hto, ?_, fun h => by rw [he0 h]; omega, hne⟩
  obtain ⟨s, m, R, hrd1, hsb, hso, hpo, hsl1, hm1, hT1⟩ := hl0
  refine ⟨s, m, R, hrd1, hsb, hso, hpo, fun j hj => ?_, hm1, hT1⟩
  show (_ : Std.U8).val = _
  rw [hnew j (by show j < 4; omega)]; exact hsl1 j hj

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A run of up to four pair lookups -/

abbrev PTup := core.ops.range.Range Std.U32 × inflate.Run × Std.Array Std.U8 8#usize × Std.Usize

abbrev PRes := Std.U32 × Slice Std.U8 × Std.U64 × Std.U32 × Std.Usize × Std.Usize × Std.Usize × Std.Usize

def PrInv (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (x : PTup) : Prop :=
  match x with
  | (it, r, slots, ix) =>
    it.end = 4#u32 ∧ it.start.val ≤ 4 ∧ it.start.val ≤ ix.val ∧ ix.val ≤ 2 * it.start.val ∧
    r.at = r0.at ∧ r.to = r0.to ∧ r.stop = r0.stop ∧ r.floor = r0.floor ∧
    56 ≤ r.bits.val + 12 * it.start.val ∧ r.bits.val < 64 ∧
    Lits0 I ocap base inp lit dist f s0 m0 r ix.val (fun j => (slots.val[j]!).val)

theorem pairs_loop_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (σ : inflate.Inflate) (b0 rest : Slice Std.U8) (r0 : inflate.Run)
    (back : Slice Std.U8 → Slice Std.U8) (bk : Option (Std.Array Std.U8 8#usize) → Slice Std.U8)
    (hbk : ∀ a, bk (some a) = replaceFront rest a.val)
    (hback : ∀ a : Std.Array Std.U8 8#usize, (back (replaceFront rest a.val)).length = b0.length ∧
          (∀ i < r0.to.val, (back (replaceFront rest a.val)).val[i]! = b0.val[i]!) ∧
          (∀ j < 8, (back (replaceFront rest a.val)).val[r0.to.val + j]! = a.val[j]!))
    (hP : PairsOf σ.pairs lit) (hb : Built σ.literals lit .Literals) (hsl : SymLt lit)
    (hcap : ∀ c, ocap = some c → s0.out.size + 8 ≤ c + 1) (htoM : r0.to.val + 8 ≤ Usize.max) (x : PTup)
    (hx : PrInv I ocap base inp lit dist f s0 m0 r0 x) :
    inflate.Inflate.pairs_run_loop back bk x.1 σ x.2.1 x.2.2.1 x.2.2.2 ⦃ y =>
      RunPost I ocap base inp lit dist f s0 m0 b0 r0
        (y.1, y.2.1, ⟨y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2⟩) ⦄ := by
  unfold inflate.Inflate.pairs_run_loop
  apply loop_run _ (fun x : PTup => 4 - x.1.start.val)
    (PrInv I ocap base inp lit dist f s0 m0 r0) (fun _ (y : PRes) => RunPost I ocap base inp lit dist f s0 m0 b0 r0
        (y.1, y.2.1, ⟨y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2⟩))
    _ x hx
  rintro ⟨it, r, slots, ix⟩ hinv
  obtain ⟨hend, hs4, hsix, hix2, hat, hto, hst, hfl, hb56, hb64, s, m, R, hrd, hsb, hso, hpre, hsl0, hm, hT, hq1, hq2⟩ := hinv
  unfold inflate.Inflate.pairs_run_loop.body
  step as ⟨o, it1, hit, hit1e⟩
  have hLE : huffman.LITERAL_ENTRY = 0#u32 := by unfold huffman.LITERAL_ENTRY; rfl
  have hlR : ∀ t : Std.Usize, RunRd I base inp s.bits R
      { hold := r.hold, bits := r.bits, «at» := r.at, «to» := t, stop := r.stop, floor := r.floor } :=
    fun t => ⟨hrd.held, hrd.le, hrd.R64, hrd.pos, hrd.inb, hrd.fits, hrd.bytes⟩
  -- a finished run: `ix` bytes out, which the slots hold
  have hfin : ∀ (e : Std.U32) (t : Std.Usize), t.val = r.to.val + ix.val → (e = 0#u32 → 1 ≤ ix.val) →
      (e ≠ 0#u32 → e = fastOf lit .Literals r.hold.val ∧ 20 ≤ r.bits.val) →
      RunPost I ocap base inp lit dist f s0 m0 b0 r0
        (e, back (bk (some slots)), ⟨r.hold, r.bits, r.at, t, r.stop, r.floor⟩) := by
    intro e t ht h0 h1
    obtain ⟨hlen, hpr, hnw⟩ := hback slots
    rw [hbk]
    refine ⟨hat, hst, hfl, hb64, hlen, hpr, ix.val, by omega, by rw [ht, hto], ?_, h0, h1⟩
    refine ⟨s, m, R, hlR t, hsb, hso, hpre, fun j hj => ?_, hm, hT, hq1, hq2⟩
    show (_ : Std.U8).val = _
    rw [hnw j (by omega)]; exact hsl0 j hj
  have hM : r.to.val + ix.val ≤ Usize.max := by rw [hto]; omega
  by_cases hlt : it.start.val < it.end.val
  case neg =>
    rw [if_neg hlt] at hit
    obtain ⟨rfl, -⟩ := hit
    rw [hend] at hlt
    step as ⟨i, hi⟩
    simp only [WP.spec_ok, Steps]
    rw [hLE]
    exact hfin 0#u32 i hi (fun _ => by simp at hlt; omega) (fun h => absurd rfl h)
  rw [if_pos hlt] at hit
  obtain ⟨rfl, hit1⟩ := hit
  rw [hend] at hlt
  have hlt4 : it.start.val < 4 := by simpa using hlt
  simp only []
  rw [hP r.hold, bind_ok]
  rcases pairOf_cases lit r.hold.val with ⟨hmiss, -⟩ | ⟨b, u, hfb, hb256, hu1, hu10, ⟨hone, hnot⟩ | ⟨c, v, hfc, hc256, hv1, hv10, huv, htwo⟩⟩
  · rw [hmiss, pairMiss_facts, bind_ok]
    simp only [if_true]
    step as ⟨i, hi⟩
    rw [fast_entry_built σ.literals lit hb r.hold, bind_ok]
    simp only [WP.spec_ok, Steps]
    exact hfin _ i hi (fun h => absurd h (fastOf_ne_zero lit _ hsl)) (fun _ => ⟨rfl, by omega⟩)
  · obtain ⟨hm1, hc1, hu1', hpb1, hsh1⟩ := pairSingle_facts u b ⟨hu1, hu10⟩ hb256
    rw [hone, hm1, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    step as ⟨sl, tsb, hslv, htsb⟩
    step as ⟨i, hi⟩
    have hsll : sl.length = 8 := by show sl.val.length = 8; rw [hslv]; simp
    step with get_mut_range_spec sl ix i ⟨by omega, by omega⟩ as ⟨o1, gmb, two, ho1, htwol, hgmb⟩
    subst ho1
    obtain ⟨a, ha, hav⟩ := ok_of_spec hpb1
    simp only []
    rw [ha, bind_ok]
    simp only [lift, bind_ok, core.slice.Slice.copy_from_slice]
    have hal : a.val.length = 2 := by simp
    rw [if_pos (by apply UScalar.eq_of_val_eq; simp [Array.to_slice, Slice.len, Slice.length] at htwol ⊢; omega),
      bind_ok, hc1, bind_ok]
    step as ⟨ix1, hix1⟩
    have hR : r.bits.val ≤ R := hrd.le
    apply WP.spec_bind (drop_entry_spec I base inp s.bits R u r _ hrd (by omega) hu1' hsh1)
    rintro r1 ⟨hrd1, hb1, hat1, hto1, hst1, hfl1⟩
    simp only [WP.spec_ok, Steps]
    have hts : (a.to_slice).length = 2 := by simp [Array.to_slice, Slice.length]
    have hS : (tsb (gmb (some a.to_slice))).val = slots.val.setSlice! ix.val a.val := by
      rw [htsb]; unfold Std.Array.from_slice
      rw [dif_pos (by rw [hgmb _ (by rw [hts]; omega), List.length_setSlice!, hslv]; simp)]
      simp only [Std.Array.from_val]
      rw [hgmb _ (by rw [hts]; omega), hslv]; simp [Array.to_slice]
    have hfR : find lit (bitsAt I s.bits R) = some (b, u) := by rw [← hrd.held]; exact hfb
    have hin : s.bits + u ≤ 8 * I.size := by have := hrd.inb; omega
    obtain ⟨m', hm', hT'⟩ := lit_step (ocap := ocap) I lit dist m f s R b u hfR hb256 (by omega) hin
      (fun c hc => by have := hcap c hc; omega) hm
    refine ⟨⟨by rw [hit1e, hend], by omega, by rw [hix1]; omega, by rw [hix1]; omega,
      by rw [hat1, hat], by rw [hto1, hto], by rw [hst1, hst], by rw [hfl1, hfl],
      by rw [hb1]; omega, by rw [hb1]; omega, ?_⟩, by omega, fun y hy => hy⟩
    have hq' : Qp I lit base s0.bits → 8 * base ≤ s.bits + u + 7 := fun hq =>
      qp_step I lit base s.bits (s.bits + u) R b u (hq1 hq) hfR (by omega) (by omega) (le_refl _)
    refine ⟨_, m', R - u, hrd1, by dsimp only; rw [hix1]; omega, ?_, ?_, ?_, hm', hT.trans hT',
      fun hq => qp_of _ _ _ _ (hq' hq), fun _ hq => hq' hq⟩
    · dsimp only; rw [ByteArray.size_push, hso, hix1]; omega
    · intro i' hi'; dsimp only; rw [get!_push, if_neg (by omega)]; exact hpre i' hi'
    · intro j hj
      dsimp only
      rw [hix1] at hj
      rw [hS, get!_push]
      by_cases hjx : j = ix.val
      · subst hjx
        rw [if_pos (by omega), List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hal]; omega,
          by simp; omega⟩, Nat.sub_self]
        have h0 : (a.val[0]!).val = b := by
          have := congrArg (·[0]!) hav; simpa using this
        rw [h0]
        rw [UInt8.toNat_ofNat_of_lt' hb256]
      · rw [if_neg (by omega), List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
        exact hsl0 j (by omega)
  · obtain ⟨hm1, hc1, hu1', hpb1, hsh1⟩ := pairTwo_facts u v b c ⟨by omega, huv⟩ hb256 hc256
    rw [htwo, hm1, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    step as ⟨sl, tsb, hslv, htsb⟩
    step as ⟨i, hi⟩
    have hsll : sl.length = 8 := by show sl.val.length = 8; rw [hslv]; simp
    step with get_mut_range_spec sl ix i ⟨by omega, by omega⟩ as ⟨o1, gmb, two, ho1, htwol, hgmb⟩
    subst ho1
    obtain ⟨a, ha, hav⟩ := ok_of_spec hpb1
    simp only []
    rw [ha, bind_ok]
    simp only [lift, bind_ok, core.slice.Slice.copy_from_slice]
    have hal : a.val.length = 2 := by simp
    rw [if_pos (by apply UScalar.eq_of_val_eq; simp [Array.to_slice, Slice.len, Slice.length] at htwol ⊢; omega),
      bind_ok, hc1, bind_ok]
    step as ⟨ix1, hix1⟩
    have hR : r.bits.val ≤ R := hrd.le
    apply WP.spec_bind (drop_entry_spec I base inp s.bits R (u + v) r _ hrd (by omega) hu1' hsh1)
    rintro r1 ⟨hrd1, hb1, hat1, hto1, hst1, hfl1⟩
    simp only [WP.spec_ok, Steps]
    have hts : (a.to_slice).length = 2 := by simp [Array.to_slice, Slice.length]
    have hS : (tsb (gmb (some a.to_slice))).val = slots.val.setSlice! ix.val a.val := by
      rw [htsb]; unfold Std.Array.from_slice
      rw [dif_pos (by rw [hgmb _ (by rw [hts]; omega), List.length_setSlice!, hslv]; simp)]
      simp only [Std.Array.from_val]
      rw [hgmb _ (by rw [hts]; omega), hslv]; simp [Array.to_slice]
    have hfR : find lit (bitsAt I s.bits R) = some (b, u) := by rw [← hrd.held]; exact hfb
    have hin : s.bits + u ≤ 8 * I.size := by have := hrd.inb; omega
    obtain ⟨m', hm', hT'⟩ := lit_step (ocap := ocap) I lit dist m f s R b u hfR hb256 (by omega) hin
      (fun c hc => by have := hcap c hc; omega) hm
    have hfR2 : find lit (bitsAt I (s.bits + u) (R - u)) = some (c, v) := by
      rw [← bitsAt_shift I s.bits u R (by omega), ← hrd.held]
      exact hfc
    obtain ⟨m'', hm'', hT''⟩ := lit_step (ocap := ocap) I lit dist m' f
      { s with bits := s.bits + u, out := s.out.push b.toUInt8 } (R - u) c v hfR2 hc256 (by omega)
      (by dsimp only; have := hrd.inb; omega)
      (fun c' hc' => by have := hcap c' hc'; dsimp only; rw [ByteArray.size_push]; omega) hm'
    refine ⟨⟨by rw [hit1e, hend], by omega, by rw [hix1]; omega, by rw [hix1]; omega,
      by rw [hat1, hat], by rw [hto1, hto], by rw [hst1, hst], by rw [hfl1, hfl],
      by rw [hb1]; omega, by rw [hb1]; omega, ?_⟩, by omega, fun y hy => hy⟩
    have hrd1' : RunRd I base inp (s.bits + u + v) (R - u - v) r1 := by
      rw [show s.bits + u + v = s.bits + (u + v) by omega, show R - u - v = R - (u + v) by omega]
      exact hrd1
    have hq' : Qp I lit base s0.bits → 8 * base ≤ s.bits + u + v + 7 := fun hq =>
      qp_step I lit base s.bits (s.bits + u + v) R b u (hq1 hq) hfR (by omega) (by omega) (by omega)
    refine ⟨_, m'', R - u - v, hrd1', by dsimp only; rw [hix1]; omega, ?_, ?_, ?_, hm'',
      (hT.trans hT').trans hT'', fun hq => qp_of _ _ _ _ (hq' hq), fun _ hq => hq' hq⟩
    · dsimp only; rw [ByteArray.size_push, ByteArray.size_push, hso, hix1]; omega
    · intro i' hi'; dsimp only
      rw [get!_push, if_neg (by rw [ByteArray.size_push]; omega), get!_push, if_neg (by omega)]
      exact hpre i' hi'
    · intro j hj
      dsimp only
      rw [hix1] at hj
      rw [hS, get!_push, get!_push]
      have hb0 : (a.val[0]!).val = b := by
        have := congrArg (·[0]!) hav; simpa using this
      have hc0 : (a.val[1]!).val = c := by
        have := congrArg (·[1]!) hav; simpa using this
      by_cases hjx : j = ix.val
      · subst hjx
        rw [if_neg (by rw [ByteArray.size_push]; omega), if_pos (by omega),
          List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hal]; omega, by simp; omega⟩, Nat.sub_self,
          hb0, UInt8.toNat_ofNat_of_lt' hb256]
      · by_cases hjx1 : j = ix.val + 1
        · subst hjx1
          rw [if_pos (by rw [ByteArray.size_push]; omega),
            List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hal]; omega, by simp; omega⟩,
            show ix.val + 1 - ix.val = 1 by omega, hc0, UInt8.toNat_ofNat_of_lt' hc256]
        · rw [if_neg (by rw [ByteArray.size_push]; omega), if_neg (by omega),
            List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
          exact hsl0 j (by omega)

theorem pairs_run_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 R0 : Nat) (σ : inflate.Inflate) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (hP : PairsOf σ.pairs lit) (hb : Built σ.literals lit .Literals) (hsl : SymLt lit)
    (hrd : RunRd I base inp s0.bits R0 r0) (h56 : 56 ≤ r0.bits.val) (h64 : r0.bits.val < 64)
    (hcap : ∀ c, ocap = some c → s0.out.size + 8 ≤ c + 1) (hroom : r0.to.val + 8 ≤ b0.length)
    (hm : Fuel I m0 s0) :
    inflate.Inflate.pairs_run σ b0 r0 ⦃ y => RunPost I ocap base inp lit dist f s0 m0 b0 r0 y ⦄ := by
  unfold inflate.Inflate.pairs_run
  obtain ⟨rest, back, hix, c, hfc, hcv, hback⟩ := front_write b0 r0.to 8#usize (by show r0.to.val + 8 ≤ b0.length; omega)
  step with (show core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := r0.to } b0
      ⦃ p => p = (rest, back) ⦄ by rw [hix, WP.spec_ok]) as ⟨rest', back', he, he'⟩
  subst rest' back'
  step with (show core.slice.Slice.first_chunk_mut 8#usize rest ⦃ p => p.1 = some c ∧
      ∀ a, p.2 (some a) = replaceFront rest a.val ⦄ by rw [hfc, WP.spec_ok]; exact ⟨rfl, fun _ => rfl⟩)
    as ⟨sl, bk, hsl1, hbk⟩
  subst hsl1
  simp only [Option.isSome_some, massert_True, bind_ok]
  have hM : r0.to.val + 8 ≤ Usize.max := by have := b0.property; simp [Slice.length] at hroom; omega
  have hPL : inflate.PAIR_LOOKUPS = 4#u32 := by unfold inflate.PAIR_LOOKUPS; rfl
  rw [hPL]
  apply WP.spec_bind (pairs_loop_spec I base inp lit dist f s0 m0 σ b0 rest r0 back bk hbk hback hP hb hsl
    hcap hM ({ start := 0#u32, «end» := 4#u32 }, r0, c, 0#usize)
    ⟨rfl, by simp, by simp, by simp, rfl, rfl, rfl, rfl, by simp; omega, h64,
      s0, m0, R0, hrd, by simp, by simp, fun _ _ => rfl, fun j hj => by simp at hj, hm, rfl, id, fun h => by simp at h⟩)
  rintro ⟨entry, bytes1, hold, bits, at_, tt, stop, floor⟩ hpost
  exact (WP.spec_ok _).mpr hpost

/-- A run of literals, from the pair table when it is in use. -/
theorem literals_run_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 R0 : Nat) (σ : inflate.Inflate) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (hP : σ.pairs.useful = true → PairsOf σ.pairs lit) (hb : Built σ.literals lit .Literals) (hsl : SymLt lit)
    (hrd : RunRd I base inp s0.bits R0 r0) (h56 : 56 ≤ r0.bits.val) (h64 : r0.bits.val < 64)
    (hcap : ∀ c, ocap = some c → s0.out.size + 8 ≤ c + 1) (hroom : r0.to.val + 8 ≤ b0.length)
    (hm : Fuel I m0 s0) :
    inflate.Inflate.literals_run σ b0 r0 ⦃ y => RunPost I ocap base inp lit dist f s0 m0 b0 r0 y ⦄ := by
  cases hu : σ.pairs.useful
  · exact literals_plain_spec I base inp lit dist f s0 m0 R0 σ b0 r0 hu hb hsl hrd h56 h64 hcap hroom hm
  · unfold inflate.Inflate.literals_run
    rw [useful_eq, hu, bind_ok]
    simp only [if_true]
    exact pairs_run_spec I base inp lit dist f s0 m0 R0 σ b0 r0 (hP hu) hb hsl hrd h56 h64 hcap hroom hm

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A match copied a chunk at a time -/

theorem copy_within_eq (w : Slice Std.U8) (a d : Std.Usize) (e : Std.Usize) (he : e.val = a.val + 16)
    (h : d.val + 16 ≤ w.length) (ha : a.val + 16 ≤ w.length) :
    ∃ w', core.slice.Slice.copy_within (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
      core.marker.CopyU8 w { start := a, «end» := e } d = ok w' ∧ w'.length = w.length ∧
      (∀ p, p < d.val → w'.val[p]! = w.val[p]!) ∧
      (∀ p, d.val + 16 ≤ p → w'.val[p]! = w.val[p]!) ∧
      (∀ j, j < 16 → w'.val[d.val + j]! = w.val[a.val + j]!) := by
  unfold core.slice.Slice.copy_within
  simp only [core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, bind_ok]
  have hwl : w.val.length = w.length := rfl
  have hs : startIndex (.Included a) = a.val := rfl
  have he' : endIndex w.length (.Excluded e) = e.val := rfl
  rw [dif_pos (by rw [hs, he']; exact ⟨by omega, by omega, by omega⟩)]
  have he'' : ∀ n, endIndex n (.Excluded e) = e.val := fun _ => rfl
  simp only [he'', hs, he, Nat.add_sub_cancel_left]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Slice.length, Slice.from_val, List.length_append, List.length_take, List.length_drop]
    simp only [Slice.length] at h ha hwl; omega
  · intro p hp
    simp only [Slice.from_val, List.append_assoc]
    have h1 : p < (List.take d.val w.val).length := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h1,
      List.getElem?_take_of_lt hp, ← List.getElem!_eq_getElem?_getD]
  · intro p hp
    simp only [Slice.from_val, List.append_assoc]
    have h1 : (List.take d.val w.val).length = d.val := by simp; omega
    have h2 : (List.take 16 (List.drop a.val w.val)).length = 16 := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
    congr 1; omega
  · intro j hj
    simp only [Slice.from_val, List.append_assoc]
    have h1 : (List.take d.val w.val).length = d.val := by simp; omega
    have h2 : (List.take 16 (List.drop a.val w.val)).length = 16 := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h1,
      List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
    congr 1; omega

/-- The window after chunks up to `at`: the bytes before `d` as they were, and each byte from `d`
to `d + at` the one `d` before it. -/
def ChInv (W0 : List Std.U8) (d count : Nat) (x : Slice Std.U8 × Std.Usize) : Prop :=
  x.1.length = W0.length ∧ x.2.val % 16 = 0 ∧ x.2.val ≤ count + 15 ∧
    (∀ p, p < d → x.1.val[p]! = W0[p]!) ∧
    (∀ p, d ≤ p → p < d + x.2.val → x.1.val[p]! = x.1.val[p - d]!)

theorem chunks_loop_spec (W0 : List Std.U8) (d count : Std.Usize) (hd : 16 ≤ d.val) (hc : count.val ≤ 258)
    (hW : W0.length = d.val + 272) (x : Slice Std.U8 × Std.Usize) (hx : ChInv W0 d.val count.val x) :
    output.copy_chunks_loop d count x.1 x.2 ⦃ w => w.length = W0.length ∧
      (∀ p, p < d.val → w.val[p]! = W0[p]!) ∧
      (∀ p, d.val ≤ p → p < d.val + count.val → w.val[p]! = w.val[p - d.val]!) ⦄ := by
  unfold output.copy_chunks_loop
  apply loop_run _ (fun x : Slice Std.U8 × Std.Usize => count.val + 16 - x.2.val)
    (ChInv W0 d.val count.val) (fun _ (w : Slice Std.U8) => w.length = W0.length ∧
      (∀ p, p < d.val → w.val[p]! = W0[p]!) ∧
      (∀ p, d.val ≤ p → p < d.val + count.val → w.val[p]! = w.val[p - d.val]!)) _ x hx
  rintro ⟨w, a⟩ ⟨hwl, ha16, hac, hpre, hback⟩
  dsimp only at hwl ha16 hac hpre hback
  unfold output.copy_chunks_loop.body
  have hCB : output.CHUNK_BYTES = 16#usize := by unfold output.CHUNK_BYTES; rfl
  rw [hCB]
  dsimp only
  by_cases hlt : a < count
  · rw [if_pos hlt]
    have hlt' : a.val < count.val := hlt
    have ha256 : a.val ≤ 256 := by omega
    step as ⟨e, he⟩
    step as ⟨da, hda⟩
    obtain ⟨w', hw', hw'l, hw'p, hw's, hw'm⟩ := copy_within_eq w a da e he (by rw [hda, hwl, hW]; omega) (by rw [hwl, hW]; omega)
    rw [hw', bind_ok]
    simp only [WP.spec_ok, Steps]
    refine ⟨⟨by rw [hw'l, hwl], by rw [he]; omega, by rw [he]; omega, fun p hp => ?_, fun p hp1 hp2 => ?_⟩,
      by rw [he]; omega, fun y hy => hy⟩
    · rw [hw'p p (by rw [hda]; omega)]; exact hpre p hp
    · rw [he] at hp2
      by_cases hpa : p < d.val + a.val
      · rw [hw'p p (by rw [hda]; omega), hw'p (p - d.val) (by rw [hda]; omega)]
        exact hback p hp1 hpa
      · have := hw'm (p - d.val - a.val) (by omega)
        rw [show da.val + (p - d.val - a.val) = p by rw [hda]; omega,
          show a.val + (p - d.val - a.val) = p - d.val by omega] at this
        rw [this, hw'p (p - d.val) (by rw [hda]; omega)]
  · rw [if_neg hlt]
    have hge' : ¬ a.val < count.val := hlt
    simp only [WP.spec_ok, Steps]
    exact ⟨hwl, hpre, fun p hp1 hp2 => hback p hp1 (by omega)⟩

theorem get_mut_range_spec' {α : Type} [Inhabited α] (s : Slice α) (a b : Std.Usize)
    (h : a.val ≤ b.val ∧ b.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := a, «end» := b }
      ⦃ o back => ∃ sl : Slice α, o = some sl ∧ sl.length = b.val - a.val ∧
        (∀ j < b.val - a.val, sl.val[j]! = s.val[a.val + j]!) ∧
        ∀ t : Slice α, t.length = b.val - a.val → (back (some t)).val = s.val.setSlice! a.val t.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [if_pos (by simp only [UScalar.le_equiv]; exact h)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_, fun j hj => ?_, fun t ht => ?_⟩
  · simp only [Slice.length, Slice.from_val]; rw [List.slice_length]; simp [Slice.length] at h; omega
  · simp only [Slice.from_val]
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    unfold List.slice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · dsimp only; rw [dif_pos ht]; simp

theorem chunked_max_eq : output.CHUNKED_MATCH_MAX_BYTES = ok 272#usize := by
  unfold output.CHUNKED_MATCH_MAX_BYTES core.num.Usize.next_multiple_of
  have h1 : output.MATCH_MAX_BYTES = 258#usize := by unfold output.MATCH_MAX_BYTES; rfl
  have h2 : output.CHUNK_BYTES = 16#usize := by unfold output.CHUNK_BYTES; rfl
  rw [h1, h2]
  simp only [show (16#usize : Std.Usize).val = 16 from rfl, show (258#usize : Std.Usize).val = 258 from rfl]
  rw [if_neg (by decide), if_pos (by scalar_tac)]
  simp only [show (258 % 16 = 0) = False by decide, if_false, show 258 + (16 - 258 % 16) = 272 by decide]
  congr 1; apply UScalar.eq_of_val_eq
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have := System.Platform.numBits_eq; rcases this with h | h <;> simp [UScalarTy.numBits, h]

/-- `copy_chunks` writes a match a chunk at a time: each of its bytes is the one `d` before it,
and nothing below `to` changes. -/
theorem copy_chunks_spec (bytes : Slice Std.U8) (tt d count : Std.Usize) (hd : 16 ≤ d.val)
    (hdt : d.val ≤ tt.val) (hc : count.val ≤ 258) (hl : tt.val + 272 ≤ bytes.length) :
    output.copy_chunks bytes tt d count ⦃ r => r.1.val = tt.val + count.val ∧
      CopyPost bytes.val r.2.val tt.val d.val (tt.val + count.val) ⦄ := by
  have hCB : output.CHUNK_BYTES = 16#usize := by unfold output.CHUNK_BYTES; rfl
  have hMM : output.MATCH_MAX_BYTES = 258#usize := by unfold output.MATCH_MAX_BYTES; rfl
  unfold output.copy_chunks
  rw [hCB, hMM]
  step
  step
  step
  step as ⟨i, hi⟩
  rw [chunked_max_eq, bind_ok]
  step as ⟨i2, hi2⟩
  step with get_mut_range_spec' bytes i i2 ⟨by omega, by omega⟩ as ⟨o, gmb, w, ho, hwl, hwv, hgmb⟩
  subst ho
  simp only [Option.isSome_some, massert_True, bind_ok]
  have hW : w.val.length = d.val + 272 := by show w.length = _; rw [hwl, hi2, hi]; omega
  apply WP.spec_bind (chunks_loop_spec w.val d count hd hc hW (w, 0#usize)
    ⟨rfl, by simp, by simp, fun _ _ => rfl, fun p h1 h2 => by simp at h2; omega⟩)
  rintro w2 ⟨hw2l, hw2p, hw2m⟩
  step as ⟨i3, hi3⟩
  have hbl : bytes.val.length = bytes.length := rfl
  have hw2l' : w2.length = i2.val - i.val := by rw [hw2l]; exact hwl
  have hB := hgmb w2 hw2l'
  refine ⟨hi3, ?_, fun x hx => ?_, fun x hx1 hx2 => ?_⟩
  · rw [hB, List.length_setSlice!]
  · rw [hB]
    by_cases hxi : x < i.val
    · exact List.getElem!_setSlice!_prefix _ _ _ _ hxi
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by have : w2.val.length = w2.length := rfl; omega, by omega⟩,
        hw2p _ (by omega), hwv _ (by omega), show i.val + (x - i.val) = x by omega]
  · rw [hB]
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by have : w2.val.length = w2.length := rfl; omega, by omega⟩,
      List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by have : w2.val.length = w2.length := rfl; omega, by omega⟩,
      hw2m _ (by omega) (by omega), show x - i.val - d.val = x - d.val - i.val by omega]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The fast path's relation -/

/-- The bytes the fast path writes, with `to` in place of the output's `at`. -/
abbrev outAt (bytes : Slice Std.U8) (st tt en : Std.Usize) : output.Output :=
  { bytes := { slice := bytes }, start := st, «at» := tt, «end» := en }

/-- A run of the fast path against the spec's state `s`: the bits, the output below `to`, and
the distances the floor allows. -/
structure FR (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (bytes : Slice Std.U8) (r : inflate.Run) (s : St) : Prop where
  rd : ∃ R, RunRd I base inp s.bits R r
  b64 : r.bits.val < 64
  atl : r.at.val ≤ inp.length
  out : OutRel ocap B E (outAt bytes st r.to en) ⟨BitVec.ofNat _ s.out.size⟩ s.out
  fl : r.floor.val ≤ r.to.val
  far : ∀ d, d ≤ 32768 → (d ≤ r.to.val - r.floor.val ↔ d ≤ s.out.size)
  dz : (r.to.val : Int) - s.out.size = Z

theorem runRd_congr (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R : Nat) (r r' : inflate.Run)
    (h : RunRd I base inp P R r) (hh : r'.hold = r.hold) (hb : r'.bits = r.bits) (ha : r'.at = r.at) :
    RunRd I base inp P R r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hh]; exact h1, by rw [hb]; exact h2, h3, by rw [hb, ha]; exact h4, h5, h6, h7⟩

theorem u64_ofNat_val (n : Nat) (h : n < 2 ^ 64) : (⟨BitVec.ofNat _ n⟩ : Std.U64).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The relation after `k` more bytes, which the spec wrote, and the bits it read. -/
theorem fr_ext (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (b b' : Slice Std.U8) (r r' : inflate.Run) (s s' : St) (k : Nat)
    (h : FR I ocap B E base inp st en Z b r s)
    (hrd : ∃ R, RunRd I base inp s'.bits R r') (hb64 : r'.bits.val < 64) (hatl : r'.at.val ≤ inp.length)
    (hto : r'.to.val = r.to.val + k) (hroom : r.to.val + k ≤ en.val) (hbl : r.to.val + k ≤ b.length) (hfl : r'.floor = r.floor)
    (hsz : s'.out.size = s.out.size + k) (hpreO : ∀ i < s.out.size, s'.out.get! i = s.out.get! i)
    (hlen : b'.length = b.length) (hpre : ∀ i < r.to.val, b'.val[i]! = b.val[i]!)
    (hnew : ∀ j < k, (b'.val[r.to.val + j]!).val = (s'.out.get! (s.out.size + j)).toNat) :
    FR I ocap B E base inp st en Z b' r' s' := by
  have ho := h.out
  have hpr := ho.pr
  have hal := ho.al
  refine ⟨hrd, hb64, hatl, ?_, by rw [hfl, hto]; have := h.fl; omega, fun d hd => ?_,
    by rw [hto, hsz]; have := h.dz; omega⟩
  · have e1 : b'.val.length = b'.length := rfl
    have e2 : b.val.length = b.length := rfl
    have hal' : r.to.val ≤ b.val.length := hal
    have hpr' : s.out.size + (en.val - r.to.val) < 2 ^ 63 := hpr
    have hae : r.to.val ≤ en.val := ho.ae
    apply outRel_ext (outAt b st r.to en) (outAt b' st r'.to en) _ _ s.out s'.out k ho hsz hpreO rfl rfl
      hto hroom (show r'.to.val ≤ b'.val.length by omega)
      (show b'.val.length ≤ max b.val.length en.val by omega) hpre hnew
    rw [u64_ofNat_val s'.out.size (by omega), u64_ofNat_val s.out.size (by omega), hsz]
  · rw [hfl, hto, hsz]
    have hf := h.far
    have := h.fl
    by_cases hdk : d ≤ k
    · constructor <;> intro <;> omega
    · have := hf (d - k) (by omega)
      constructor
      · intro h1; have := this.mp (by omega); omega
      · intro h1; have := this.mpr (by omega); omega

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The spec's side of one fast-path symbol past the literals -/

theorem fuel_pred (I : ByteArray) (m : Nat) (s : St) (hm : Fuel I m s) (hs : s.bits ≤ 8 * I.size) :
    ∃ m', m = m' + 1 := ⟨m - 1, by unfold Fuel at hm; omega⟩

theorem end_step (I : ByteArray) (lit dist : Code) (m : Nat) (f : Unit → M Unit) (s : St) (R u : Nat)
    (hf : find lit (bitsAt I s.bits R) = some (256, u)) (hR : u ≤ R)
    (hin : s.bits + u ≤ 8 * I.size) (hm : Fuel I m s) :
    (codesK lit dist m >>= f) (envOf I ocap) s = f () (envOf I ocap) { s with bits := s.bits + u } := by
  obtain ⟨m', rfl⟩ := fuel_pred I m s hm (by omega)
  rw [codesK_bind_succ, decode_fast lit I s R 256 u hf hR hin]
  rfl

theorem litbad_step (I : ByteArray) (lit dist : Code) (m : Nat) (f : Unit → M Unit) (s : St) (R sym u : Nat)
    (hf : find lit (bitsAt I s.bits R) = some (sym, u)) (hR : u ≤ R) (hsym : 286 ≤ sym)
    (hin : s.bits + u ≤ 8 * I.size) (hm : Fuel I m s) :
    ∃ s', (codesK lit dist m >>= f) (envOf I ocap) s = .error .literalLengthCode s' := by
  obtain ⟨m', rfl⟩ := fuel_pred I m s hm (by omega)
  rw [codesK_bind_succ, decode_fast lit I s R sym u hf hR hin]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos hsym]
  exact ⟨_, rfl⟩

theorem litnone_step (I : ByteArray) (lit dist : Code) (m : Nat) (f : Unit → M Unit) (s : St) (R : Nat)
    (hf : find lit (bitsAt I s.bits R) = none) (hR : max lit.longest 1 ≤ R)
    (hin : s.bits + R ≤ 8 * I.size) (hm : Fuel I m s) :
    ∃ s', (codesK lit dist m >>= f) (envOf I ocap) s = .error .literalLengthCode s' := by
  obtain ⟨m', rfl⟩ := fuel_pred I m s hm (by omega)
  rw [codesK_bind_succ, decode_fast_none lit I s R hf hR hin]
  exact ⟨_, rfl⟩

/-- A length code and its extra bits on the spec's side: what is left is the distance. -/
theorem len_step (I : ByteArray) (lit dist : Code) (m : Nat) (f : Unit → M Unit) (s : St) (R sym u : Nat)
    (hf : find lit (bitsAt I s.bits R) = some (sym, u)) (hR : u ≤ R) (hsym : 257 ≤ sym ∧ sym < 286)
    (hin : s.bits + u + lengthExtra[sym - 257]! ≤ 8 * I.size) (hm : Fuel I m s) :
    ∃ m', 8 * I.size < m' + s.bits + u + lengthExtra[sym - 257]! ∧
      (codesK lit dist m >>= f) (envOf I ocap) s =
      (cmDist (lengthBase[sym - 257]! + bitsAt I (s.bits + u) lengthExtra[sym - 257]!) dist >>= fun _ =>
        codesK lit dist m' >>= f) (envOf I ocap)
        { s with bits := s.bits + u + lengthExtra[sym - 257]! } := by
  have hu := find_pos lit _ _ _ hf
  obtain ⟨m', rfl⟩ := fuel_pred I m s hm (by omega)
  refine ⟨m', by unfold Fuel at hm; omega, ?_⟩
  rw [codesK_bind_succ, decode_fast lit I s R sym u hf hR (by omega)]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [field_bind_ok I _ _ _ (by dsimp only; omega)]

theorem cmDist_none (I : ByteArray) (dist : Code) (len : Nat) (g : Unit → M Unit) (s : St) (R : Nat)
    (hf : find dist (bitsAt I s.bits R) = none) (hR : max dist.longest 1 ≤ R)
    (hin : s.bits + R ≤ 8 * I.size) :
    ∃ s', (cmDist len dist >>= g) (envOf I ocap) s = .error .distanceCode s' := by
  rw [cmDist_bind, decode_fast_none dist I s R hf hR hin]
  exact ⟨_, rfl⟩

theorem cmDist_bad (I : ByteArray) (dist : Code) (len : Nat) (g : Unit → M Unit) (s : St) (R dc u : Nat)
    (hf : find dist (bitsAt I s.bits R) = some (dc, u)) (hR : u ≤ R) (hdc : 30 ≤ dc)
    (hin : s.bits + u ≤ 8 * I.size) :
    ∃ s', (cmDist len dist >>= g) (envOf I ocap) s = .error .distanceCode s' := by
  rw [cmDist_bind, decode_fast dist I s R dc u hf hR hin]
  dsimp only
  rw [if_pos hdc]
  exact ⟨_, rfl⟩

/-- A distance code and its extra bits on the spec's side, then the room check that passes. -/
theorem cmDist_ok (I : ByteArray) (dist : Code) (len : Nat) (g : Unit → M Unit) (s : St) (R dc u : Nat)
    (hf : find dist (bitsAt I s.bits R) = some (dc, u)) (hR : u ≤ R) (hdc : dc < 30)
    (hin : s.bits + u + distanceExtra[dc]! ≤ 8 * I.size) (hc : ∀ k, ocap = some k → s.out.size ≤ k) :
    (cmDist len dist >>= g) (envOf I ocap) s =
      (cmCheck len (distanceBase[dc]! + bitsAt I (s.bits + u) distanceExtra[dc]!) >>= g) (envOf I ocap)
        { s with bits := s.bits + u + distanceExtra[dc]! } := by
  rw [cmDist_bind, decode_fast dist I s R dc u hf hR (by omega)]
  dsimp only
  rw [if_neg (by omega), field_bind_ok I _ _ _ (by dsimp only; omega)]
  exact cmCopy_le I _ _ _ g hc

theorem cmCheck_all (I : ByteArray) (len d : Nat) (g : Unit → M Unit) (s : St) (hd : d ≤ s.out.size)
    (hc : ∀ k, ocap = some k → s.out.size + len ≤ k + 1) :
    (cmCheck len d >>= g) (envOf I ocap) s = g () (envOf I ocap) { s with out := cmOut s.out d len } := by
  rw [cmCheck_ok I _ _ s hd, bind_run, cmLoop_out I d len s hc]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- `fast_symbol` after the literal/length entry's bits are dropped; the code is the same in
both of its branches. -/
def symTail (self : inflate.Inflate) (input : Slice Std.U8) (bytes : Slice Std.U8)
    (run1 : inflate.Run) (entry : Std.U32) :
    Result ((core.result.Result (Option inflate.Mode) Error) × (Slice Std.U8) × inflate.Run) := do
  let b ← huffman.entry_is_literal entry
  if b
  then
    let i1 ← huffman.entry_byte entry
    let bytes1 ← Slice.update bytes run1.to i1
    let i2 ← run1.to + 1#usize
    ok (core.result.Result.Ok none, bytes1, { run1 with «to» := i2 })
  else
    let b1 ← huffman.entry_is_special entry
    if b1
    then
      let b2 ← huffman.entry_ends_block entry
      if b2
      then ok (core.result.Result.Ok (some inflate.Mode.Block), bytes, run1)
      else ok (core.result.Result.Err Error.LiteralLengthCode, bytes, run1)
    else
      let i1 ← huffman.entry_base entry
      let i2 ← huffman.index i1
      let i3 ← huffman.entry_extra entry
      let (i4, run2) ← inflate.Run.take run1 i3
      let i5 ← huffman.index i4
      let length ← i2 + i5
      let i6 ← inflate.DISTANCE_BITS_MAX
      let run3 ←
        if run2.bits < i6
        then inflate.Run.refill run2 input
        else ok run2
      let r ← huffman.Huffman.entry self.distances run3.hold
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let run4 ← inflate.Run.drop_entry run3 val
        let b2 ← huffman.entry_is_special val
        if b2
        then ok (core.result.Result.Err Error.DistanceCode, bytes, run4)
        else
          let i7 ← huffman.entry_base val
          let i8 ← huffman.index i7
          let i9 ← huffman.entry_extra val
          let (i10, run5) ← inflate.Run.take run4 i9
          let i11 ← huffman.index i10
          let distance ← i8 + i11
          let i12 ← run5.to - run5.floor
          if distance > i12
          then
            ok (core.result.Result.Err Error.DistanceTooFarBack, bytes, run5)
          else
            if distance >= output.CHUNK_BYTES
            then
              let (i13, bytes1) ←
                output.copy_chunks bytes run5.to distance length
              ok (core.result.Result.Ok none, bytes1,
                { run5 with «to» := i13 })
            else
              let (i13, bytes1) ←
                output.copy_back bytes run5.to distance length
              ok (core.result.Result.Ok none, bytes1,
                { run5 with «to» := i13 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option inflate.Mode) (core.convert.FromSame Error) residual
        ok (r1, bytes, run3)

theorem fast_symbol_eq (self : inflate.Inflate) (input bytes : Slice Std.U8) (run : inflate.Run)
    (entry : Std.U32) :
    inflate.Inflate.fast_symbol self input bytes run entry = (do
      let i ← huffman.entry_used entry
      if i = 0#u32 then do
        let r ← huffman.Huffman.entry self.literals run.hold
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let run1 ← inflate.Run.drop_entry run val
          symTail self input bytes run1 val
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option inflate.Mode) (core.convert.FromSame Error) residual
          ok (r1, bytes, run)
      else do
        let run1 ← inflate.Run.drop_entry run entry
        symTail self input bytes run1 entry) := by
  rfl

/-- The run an error leaves holds only whole bytes of the chunk, once the first code is read. -/
def ErrRun (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit : Code) (P0 : Nat) (r : inflate.Run) : Prop :=
  Qp I lit base P0 → ∃ P R, RunRd I base inp P R r ∧ 8 * base ≤ P + 7

theorem err_run (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit : Code) (P0 P R : Nat) (r : inflate.Run)
    (hrd : RunRd I base inp P R r) (h : Qp I lit base P0 → 8 * base ≤ P + 7) :
    ErrRun I base inp lit P0 r := fun hq => ⟨P, R, hrd, h hq⟩

/-- A code the spec cannot find takes no bits; then all but seven were read already. -/
theorem qp_none (I : ByteArray) (lit : Code) (base P R : Nat) (hq : Qp I lit base P)
    (hf : find lit (bitsAt I P R) = none) (hR : max lit.longest 1 ≤ R) (h15 : lit.longest ≤ 15) :
    8 * base ≤ P + 7 := by
  rcases hq with h | ⟨sy, v, hv, h⟩
  · exact h
  · have hn := find_bits_none lit I P R hR hf
    have hvl := find_len_le lit _ _ _ hv
    rw [find_bits lit I P 15 (max lit.longest 1) sy v hv (by omega) hvl] at hn
    cases hn

/-- What one symbol of the fast path leaves: a literal or a match, the end of the block, or an
error the spec makes too. -/
def SymPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s : St) (m : Nat) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (y : core.result.Result (Option inflate.Mode) Error × Slice Std.U8 × inflate.Run) : Prop :=
  match y.1 with
  | .Ok none => ∃ s' m', FR I ocap B E base inp st en Z y.2.1 y.2.2 s' ∧ s.bits < s'.bits ∧
      r0.to.val < y.2.2.to.val ∧ y.2.2.to.val ≤ r0.to.val + 258 ∧ y.2.2.stop = r0.stop ∧
      y.2.2.at.val ≤ r0.at.val + 7 ∧ y.2.1.length = b0.length ∧ Fuel I m' s' ∧
      (codesK lit dist m >>= f) (envOf I ocap) s = (codesK lit dist m' >>= f) (envOf I ocap) s' ∧
      (Qp I lit base s.bits → 8 * base ≤ s'.bits + 7)
  | .Ok (some md) => md = .Block ∧ ∃ s', FR I ocap B E base inp st en Z y.2.1 y.2.2 s' ∧
      y.2.2.to = r0.to ∧ y.2.2.stop = r0.stop ∧ y.2.2.at = r0.at ∧ y.2.1.length = b0.length ∧
      s.bits < s'.bits ∧ (codesK lit dist m >>= f) (envOf I ocap) s = f () (envOf I ocap) s' ∧
      (Qp I lit base s.bits → 8 * base ≤ s'.bits + 7)
  | .Err e => (∃ s', (codesK lit dist m >>= f) (envOf I ocap) s = .error (errF e) s') ∧
      y.2.2.to = r0.to ∧ ErrRun I base inp lit s.bits y.2.2

theorem lext_le5 : ∀ i < 29, lengthExtra[i]! ≤ 5 := by decide +kernel
theorem dext_le13 : ∀ i < 30, distanceExtra[i]! ≤ 13 := by decide +kernel

theorem from_res_mode (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Option inflate.Mode)
      (core.convert.FromSame Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

/-- Bits for a distance: a refill when fewer than 28 are held. -/
theorem refill28_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (P R : Nat) (r : inflate.Run)
    (h : RunRd I base inp P R r) (hat : r.at.val + 8 ≤ inp.length) (hb : r.bits.val < 64) :
    (if r.bits < 28#u32 then inflate.Run.refill r inp else ok r) ⦃ r' => ∃ R', RunRd I base inp P R' r' ∧
      28 ≤ r'.bits.val ∧ r'.bits.val < 64 ∧ r.at.val ≤ r'.at.val ∧ r'.at.val ≤ r.at.val + 7 ∧
      r'.to = r.to ∧ r'.stop = r.stop ∧ r'.floor = r.floor ⦄ := by
  split
  · apply WP.spec_mono (refill_spec I base inp P R r h hat hb)
    rintro r' ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨64, h1, by omega, by omega, by omega, by omega, h4, h5, h6⟩
  · rename_i hn
    have : ¬ r.bits.val < 28 := hn
    simp only [WP.spec_ok]
    exact ⟨R, h, by omega, hb, le_refl _, by omega, trivial, trivial, trivial⟩

theorem dbm_eq : inflate.DISTANCE_BITS_MAX = ok 28#u32 := by
  unfold inflate.DISTANCE_BITS_MAX huffman.CODE_BITS_MAX inflate.DISTANCE_EXTRA_BITS_MAX
  rfl

theorem symTail_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s : St) (m R : Nat)
    (b0 : Slice Std.U8) (r0 : inflate.Run) (sym u : Nat)
    (hfr : FR I ocap B E base inp st en Z b0 r0 s) (hrd : RunRd I base inp s.bits R r0)
    (h20 : 20 ≤ r0.bits.val) (hat : r0.at.val + 8 ≤ inp.length)
    (hroom : r0.to.val + 272 ≤ en.val) (hbl : r0.to.val + 272 ≤ b0.length)
    (hlits : Lits σ lit dist) (hf : find lit (bitsAt I s.bits R) = some (sym, u)) (hm : Fuel I m s) :
    (inflate.Run.drop_entry r0 (entryOf .Literals sym u) >>= fun run1 =>
      symTail σ inp b0 run1 (entryOf .Literals sym u)) ⦃ y =>
        SymPost I ocap B E base inp st en Z lit dist f s m b0 r0 y ⦄ := by
  obtain ⟨hbl', hbd, hll, hld, ⟨hsl, hcov⟩, hsd, -⟩ := hlits
  have hsym := hsl _ _ _ hf
  have hu15 : u ≤ 15 := by have := find_len_le lit _ _ _ hf; omega
  have hu1 := find_pos lit _ _ _ hf
  have hle := hrd.le
  have hinb := hrd.inb
  have h64 := hfr.b64
  apply WP.spec_bind (drop_entry_spec I base inp _ _ u r0 _ hrd (by omega)
    (entry_used_entryOf _ _ _ hsym hu15) (fun hold => wrapping_shr_entryOf hold _ _ _ hsym hu15))
  rintro run1 ⟨hrd1, hb1, ha1, ht1, hs1, hf1⟩
  unfold symTail
  rw [entry_is_literal_literals _ _ hsym hu15, bind_ok]
  by_cases hlt : sym < 256
  · rw [if_pos (by simp [hlt]), entry_byte_literals _ _ hlt hu15, bind_ok]
    have hcp := hfr.out.cp
    have hpr := hfr.out.pr
    have hc : ∀ k, ocap = some k → s.out.size ≤ k := fun k hk => by
      have := hcp k hk; simp only [outAt] at this; omega
    have hal := hfr.out.al
    step as ⟨bytes1, hb1v⟩
    step as ⟨i2, hi2⟩
    simp only [WP.spec_ok, SymPost]
    obtain ⟨m', hm', hT⟩ := lit_step (ocap := ocap) I lit dist m f s R sym u hf hlt (by omega) (by omega) hc hm
    have hal' : r0.to.val ≤ b0.val.length := hal
    have hbv : bytes1.val = b0.val.set r0.to.val ⟨BitVec.ofNat _ sym⟩ := by
      rw [hb1v, Slice.set_val_eq, ht1]
    have hbL : bytes1.length = b0.length := by rw [hb1v, Slice.set_length]
    refine ⟨_, m', ?_, show s.bits < s.bits + u by omega, by rw [hi2, ht1]; omega,
      by rw [hi2, ht1]; omega, by rw [hs1], by rw [ha1]; omega, hbL, hm', hT,
      fun hq => qp_step I lit base s.bits (s.bits + u) R sym u hq hf (by omega) hu15 (le_refl _)⟩
    refine fr_ext I base inp st en Z b0 bytes1 r0 _ s _ 1 hfr ⟨R - u, runRd_congr I base inp _ _ run1 _ hrd1 rfl rfl rfl⟩ (by rw [hb1]; omega)
      (by show run1.at.val ≤ _; rw [ha1]; omega) (by show i2.val = _; rw [hi2, ht1]) (by omega) (by omega)
      (by show run1.floor = _; rw [hf1]) (by simp) (fun i hi => ?_) hbL (fun i hi => ?_) (fun j hj => ?_)
    · show (s.out.push _).get! i = _; rw [get!_push, if_neg (by omega)]
    · rw [hbv, getElem!_set_ne _ _ _ _ (by omega)]
    · have hj0 : j = 0 := by omega
      subst hj0
      show _ = ((s.out.push _).get! _).toNat
      rw [hbv, Nat.add_zero, Nat.add_zero, get!_push, if_pos rfl,
        getElem!_set_eq _ _ _ (by have : b0.val.length = b0.length := rfl; omega)]
      show (BitVec.ofNat 8 sym).toNat = (UInt8.ofNat sym).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), UInt8.toNat_ofNat_of_lt' (by omega)]
  · rw [if_neg (by simp [hlt]), entry_is_special_literals _ _ hsym hu15, bind_ok]
    by_cases hsp : sym = 256 ∨ 286 ≤ sym
    · rw [if_pos (by simp [hsp]), entry_ends_block_literals _ _ hsym hu15, bind_ok]
      by_cases h256 : sym = 256
      · rw [if_pos (by simp [h256])]
        subst h256
        simp only [WP.spec_ok, SymPost]
        refine ⟨trivial, { s with bits := s.bits + u }, ?_, ht1, hs1, ha1, trivial, show s.bits < s.bits + u by omega,
          end_step (ocap := ocap) I lit dist m f s R u hf (by omega) (by omega) hm,
          fun hq => qp_step I lit base s.bits (s.bits + u) R 256 u hq hf (by omega) hu15 (le_refl _)⟩
        have hal := hfr.out.al
        have hal' : r0.to.val ≤ b0.length := hal
        exact fr_ext I base inp st en Z b0 b0 r0 run1 s _ 0 hfr ⟨R - u, hrd1⟩ (by rw [hb1]; omega)
          (by rw [ha1]; omega) (by rw [ht1]; rfl) (by omega) (by omega) hf1 rfl (fun _ _ => rfl) rfl
          (fun _ _ => rfl) (fun j hj => absurd hj (by omega))
      · rw [if_neg (by simp [h256])]
        simp only [WP.spec_ok, SymPost]
        exact ⟨litbad_step (ocap := ocap) I lit dist m f s R sym u hf (by omega) (by omega) (by omega) hm, ht1,
          err_run I base inp lit s.bits _ _ run1 hrd1
            (fun hq => qp_step I lit base s.bits (s.bits + u) R sym u hq hf (by omega) hu15 (le_refl _))⟩
    · rw [if_neg (by simp [hsp])]
      have hs' : 257 ≤ sym ∧ sym < 286 := by omega
      have hi29 : sym - 257 < 29 := by omega
      have he5 := lext_le5 _ hi29
      rw [entry_base_literals _ _ hs' hu15, bind_ok]
      step with index_spec as ⟨i2, hi2⟩
      rw [entry_extra_literals _ _ hs' hu15, bind_ok]
      have hev : (⟨BitVec.ofNat _ lengthExtra[sym - 257]!⟩ : Std.U32).val = lengthExtra[sym - 257]! :=
        ofNat_val32 _ (by omega)
      step with run_take_spec I base inp _ _ run1 _ hrd1 (by rw [hev, hb1]; omega) (by rw [hev]; omega)
        as ⟨x, run2, hx1, hrd2, hb2, ha2, ht2, hs2, hf2⟩
      step with index_spec as ⟨i5, hi5⟩
      have hxl := bitsAt_lt I (s.bits + u) lengthExtra[sym - 257]!
      have hlb := lbase_ge _ hi29
      have hlx := lbase_ext _ hi29
      have hp5 : 2 ^ lengthExtra[sym - 257]! ≤ 32 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) he5; simpa using this
      rw [hev] at hx1 hrd2 hb2
      have hi2v : i2.val = lengthBase[sym - 257]! := by
        rw [hi2]; exact ofNat_val32 _ (by have := lbase_lt _ hi29; omega)
      step as ⟨len, hlen⟩
      rw [dbm_eq, bind_ok]
      apply WP.spec_bind (refill28_spec I base inp _ _ run2 hrd2 (by rw [ha2, ha1]; omega) (by rw [hb2, hb1]; omega))
      rintro run3 ⟨R3, hrd3, hb3, hb3', ha3, ha3', ht3, hs3, hf3⟩
      rw [hbd.2.2.1 (by simp) run3.hold, hrd3.held]
      have hinb3 := hrd3.inb
      have hle3 := hrd3.le
      obtain ⟨m', hm', hT⟩ := len_step (ocap := ocap) I lit dist m f s R sym u hf (by omega) hs' (by omega) hm
      have hlenv : len.val = lengthBase[sym - 257]! + bitsAt I (s.bits + u) lengthExtra[sym - 257]! := by
        rw [hlen, hi2v, hi5, hx1]
      rw [← hlenv] at hT
      cases hfd : find dist (bitsAt I (s.bits + u + lengthExtra[sym - 257]!) R3) with
      | none =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, from_res_mode, WP.spec_ok, SymPost]
        rw [hT]
        exact ⟨cmDist_none (ocap := ocap) I dist _ _ { s with bits := s.bits + u + lengthExtra[sym - 257]! } R3
          hfd (by omega) (by omega), by rw [ht3, ht2, ht1],
          err_run I base inp lit s.bits _ _ run3 hrd3
            (fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega))⟩
      | some q =>
        obtain ⟨dc, u2⟩ := q
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hdc32 := hsd _ _ _ hfd
        have hu2 : u2 ≤ 15 := by have := find_len_le dist _ _ _ hfd; omega
        have hu21 := find_pos dist _ _ _ hfd
        apply WP.spec_bind (drop_entry_spec I base inp _ _ u2 run3 _ hrd3 (by omega)
          (entry_used_entryOf _ _ _ (by omega) hu2) (fun hold => wrapping_shr_entryOf hold _ _ _ (by omega) hu2))
        rintro run4 ⟨hrd4, hb4, ha4, ht4, hs4, hf4⟩
        rw [entry_is_special_distances _ _ hdc32 hu2, bind_ok]
        have hcp := hfr.out.cp
        have hc : ∀ k, ocap = some k → s.out.size ≤ k := fun k hk => by have := hcp k hk; simp only [outAt] at this; omega
        by_cases h30 : 30 ≤ dc
        · rw [if_pos (by simp [h30])]
          simp only [WP.spec_ok, SymPost]
          rw [hT]
          exact ⟨cmDist_bad (ocap := ocap) I dist _ _ { s with bits := s.bits + u + lengthExtra[sym - 257]! } R3 dc u2
            hfd (by omega) h30 (by show s.bits + u + lengthExtra[sym - 257]! + u2 ≤ _; omega), by rw [ht4, ht3, ht2, ht1],
            err_run I base inp lit s.bits _ _ run4 hrd4
              (fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega))⟩
        · rw [if_neg (by simp [h30])]
          have hdc : dc < 30 := by omega
          have he13 := dext_le13 _ hdc
          rw [entry_base_distances _ _ hdc hu2, bind_ok]
          step with index_spec as ⟨i8, hi8⟩
          rw [entry_extra_distances _ _ hdc hu2, bind_ok]
          have hev2 : (⟨BitVec.ofNat _ distanceExtra[dc]!⟩ : Std.U32).val = distanceExtra[dc]! :=
            ofNat_val32 _ (by omega)
          step with run_take_spec I base inp _ _ run4 _ hrd4 (by rw [hev2, hb4]; omega) (by rw [hev2]; omega)
            as ⟨y, run5, hy1, hrd5, hb5, ha5, ht5, hs5, hf5⟩
          step with index_spec as ⟨i11, hi11⟩
          rw [hev2] at hy1 hrd5 hb5
          have hdb := dbase_ge _ hdc
          have hdx := dbase_ext _ hdc
          have hyl := bitsAt_lt I (s.bits + u + lengthExtra[sym - 257]! + u2) distanceExtra[dc]!
          have hi8v : i8.val = distanceBase[dc]! := by
            rw [hi8]; exact ofNat_val32 _ (by have := dbase_lt _ hdc; omega)
          step as ⟨dd, hdd⟩
          have hfl := hfr.fl
          step as ⟨i12, hi12⟩
          have htt : run5.to = r0.to := by rw [ht5, ht4, ht3, ht2, ht1]
          have hss : run5.stop = r0.stop := by rw [hs5, hs4, hs3, hs2, hs1]
          have hff : run5.floor = r0.floor := by rw [hf5, hf4, hf3, hf2, hf1]
          have haa : run5.at.val ≤ r0.at.val + 7 := by rw [ha5, ha4]; rw [ha2, ha1] at ha3'; exact ha3'
          rw [htt, hff] at hi12
          have hddv : dd.val = distanceBase[dc]! +
              bitsAt I (s.bits + u + lengthExtra[sym - 257]! + u2) distanceExtra[dc]! := by
            rw [hdd, hi8v, hi11, hy1]
          have hp13 : 2 ^ distanceExtra[dc]! ≤ 8192 := by
            have := Nat.pow_le_pow_right (show 0 < 2 by omega) he13; simpa using this
          have hd32 : dd.val ≤ 32768 := by omega
          have hT2 := cmDist_ok (ocap := ocap) I dist len.val (fun _ => codesK lit dist m' >>= f)
            { s with bits := s.bits + u + lengthExtra[sym - 257]! } R3 dc u2 hfd (by omega) hdc
            (by have := hrd5.inb; show s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]! ≤ _; omega) hc
          rw [hT2, ← hddv] at hT
          have hfar := hfr.far dd.val hd32
          by_cases hgt : dd > i12
          · rw [if_pos hgt]
            simp only [WP.spec_ok, SymPost]
            rw [hT]
            have : s.out.size < dd.val := by
              have h' : ¬ dd.val ≤ r0.to.val - r0.floor.val := by
                have : i12.val < dd.val := hgt; omega
              by_contra hh; exact h' (hfar.mpr (by omega))
            exact ⟨cmCheck_far (ocap := ocap) I len.val dd.val
              (St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!) s.out) this _, htt,
              err_run I base inp lit s.bits _ _ run5 hrd5
                (fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega))⟩
          · rw [if_neg hgt]
            have hdO : dd.val ≤ s.out.size := hfar.mp (by have : ¬ i12.val < dd.val := hgt; omega)
            have hdt : dd.val ≤ r0.to.val := by have : ¬ i12.val < dd.val := hgt; omega
            rw [cmCheck_all (ocap := ocap) I len.val dd.val _
              (St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!) s.out) hdO (fun k hk => by
              have := hcp k hk; simp only [outAt] at this; show s.out.size + len.val ≤ k + 1; omega)] at hT
            have hal := hfr.out.al
            have hal' : r0.to.val ≤ b0.length := hal
            have hlm := hfr.out.lm
            have fin : ∀ (i13 : Std.Usize) (bytes1 : Slice Std.U8), i13.val = r0.to.val + len.val →
                CopyPost b0.val bytes1.val r0.to.val dd.val (r0.to.val + len.val) →
                SymPost I ocap B E base inp st en Z lit dist f s m b0 r0
                  (.Ok none, bytes1, { run5 with «to» := i13 }) := by
              intro i13 bytes1 h13 ⟨hcl, hcpre, hcb⟩
              have hbL : bytes1.length = b0.length := hcl
              simp only [SymPost]
              refine ⟨St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!)
                (cmOut s.out dd.val len.val), m', ?_,
                show s.bits < s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]! by omega,
                by show r0.to.val < i13.val; omega, by show i13.val ≤ _; omega, hss, haa, hbL,
                by show 8 * I.size < m' + (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!); omega, hT,
                fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by dsimp only; omega)⟩
              refine fr_ext I base inp st en Z b0 bytes1 r0 _ s _ len.val hfr
                ⟨_, runRd_congr I base inp _ _ run5 _ hrd5 rfl rfl rfl⟩
                (by show run5.bits.val < 64; rw [hb5, hb4]; omega)
                (by show run5.at.val ≤ _; omega) (by show i13.val = _; exact h13) (by omega) (by omega)
                hff (cmOut_size _ _ _) (fun i hi => cmOut_pre _ _ _ _ hi) hbL (fun i hi => hcpre i hi) ?_
              exact copy_matches (outAt b0 st r0.to en) bytes1.val s.out dd.val len.val (by omega) hdO hdt
                hfr.out.suf (fun x hx => hcpre x hx) hcb
            have hCB : output.CHUNK_BYTES = 16#usize := by unfold output.CHUNK_BYTES; rfl
            rw [hCB]
            by_cases h16 : dd ≥ 16#usize
            · rw [if_pos h16, htt]
              apply WP.spec_bind (copy_chunks_spec b0 r0.to dd len (by have : 16 ≤ dd.val := h16; omega)
                hdt (by omega) (by omega))
              rintro ⟨i13, bytes1⟩ ⟨h13, hcpy⟩
              exact (WP.spec_ok _).mpr (fin i13 bytes1 h13 hcpy)
            · rw [if_neg h16, htt]
              apply WP.spec_bind (copy_back_spec b0 r0.to dd len (by omega) hdt (by omega)
                (by simp only [outAt] at hlm; exact hlm))
              rintro ⟨i13, bytes1⟩ ⟨h13, hcpy⟩
              exact (WP.spec_ok _).mpr (fin i13 bytes1 h13 hcpy)

/-- One symbol of the fast path from its fast-table entry: a literal, the end of the block, a
match, or the spec's own error. -/
theorem fast_symbol_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s : St) (m R : Nat)
    (b0 : Slice Std.U8) (r0 : inflate.Run)
    (hfr : FR I ocap B E base inp st en Z b0 r0 s) (hrd : RunRd I base inp s.bits R r0)
    (h20 : 20 ≤ r0.bits.val) (hat : r0.at.val + 8 ≤ inp.length)
    (hroom : r0.to.val + 272 ≤ en.val) (hbl : r0.to.val + 272 ≤ b0.length)
    (hlits : Lits σ lit dist) (hm : Fuel I m s) :
    inflate.Inflate.fast_symbol σ inp b0 r0 (fastOf lit .Literals r0.hold.val) ⦃ y =>
        SymPost I ocap B E base inp st en Z lit dist f s m b0 r0 y ⦄ := by
  have hlits' := hlits
  obtain ⟨hbl', hbd, hll, hld, ⟨hsl, hcov⟩, hsd, -⟩ := hlits'
  have hle := hrd.le
  have hinb := hrd.inb
  have hheld := hrd.held
  rw [fast_symbol_eq]
  rcases fastOf_cases lit .Literals r0.hold.val with hw | ⟨sym, u, hfd, hu10, he⟩
  · rw [hw, entry_used_walk, bind_ok, if_pos (by decide), hbl'.2.2.1 (by simp) r0.hold, hheld]
    cases hfd : find lit (bitsAt I s.bits R) with
    | none =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, from_res_mode, WP.spec_ok, SymPost]
      exact ⟨litnone_step (ocap := ocap) I lit dist m f s R hfd (by omega) hinb hm, trivial,
        err_run I base inp lit s.bits _ _ r0 hrd (fun hq => qp_none I lit base s.bits R hq hfd (by omega) hll)⟩
    | some q =>
      obtain ⟨sym, u⟩ := q
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      exact symTail_spec I base inp st en Z lit dist f σ s m R b0 r0 sym u hfr hrd h20 hat hroom hbl hlits hfd hm
  · have hsym := hsl _ _ _ hfd
    have hu1 := find_pos lit _ _ _ hfd
    rw [he, entry_used_entryOf _ _ _ hsym (by omega), bind_ok]
    have hne : (⟨BitVec.ofNat _ u⟩ : Std.U32) ≠ 0#u32 := by
      intro h0
      have : (⟨BitVec.ofNat _ u⟩ : Std.U32).val = 0 := by rw [h0]; rfl
      rw [ofNat_val32 _ (by omega)] at this; omega
    rw [if_neg hne]
    rw [hheld] at hfd
    exact symTail_spec I base inp st en Z lit dist f σ s m R b0 r0 sym u hfr hrd h20 hat hroom hbl hlits hfd hm

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A stretch: literal runs and symbols while the output has room for the longest -/

/-- The spec after a stretch's rounds, against the spec at its start `s0`. -/
def StInv (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en stop : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s0 : St) (m0 L : Nat) (r00 : inflate.Run)
    (x : Slice Std.U8 × inflate.Run) : Prop :=
  ∃ s m, FR I ocap B E base inp st en Z x.1 x.2 s ∧ x.2.stop = stop ∧ x.1.length = L ∧
    s0.bits ≤ s.bits ∧ r00.to.val ≤ x.2.to.val ∧ Fuel I m s ∧
    (codesK lit dist m0 >>= f) (envOf I ocap) s0 = (codesK lit dist m >>= f) (envOf I ocap) s ∧
    ((r00.to.val < x.2.to.val ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)) ∨ (s = s0 ∧ x.2 = r00))

def StPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en stop : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s0 : St) (m0 L : Nat) (r00 : inflate.Run)
    (y : core.result.Result (Option inflate.Mode) Error × Slice Std.U8 × inflate.Run) : Prop :=
  match y.1 with
  | .Ok none => StInv I ocap B E base inp st en stop Z lit dist f s0 m0 L r00 (y.2.1, y.2.2) ∧
      (stop.val < y.2.2.to.val ∨ inp.length < y.2.2.at.val + 16)
  | .Ok (some md) => md = .Block ∧ ∃ s, FR I ocap B E base inp st en Z y.2.1 y.2.2 s ∧ y.2.1.length = L ∧
      s0.bits < s.bits ∧ r00.to.val ≤ y.2.2.to.val ∧
      (codesK lit dist m0 >>= f) (envOf I ocap) s0 = f () (envOf I ocap) s ∧
      (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)
  | .Err e => (∃ s', (codesK lit dist m0 >>= f) (envOf I ocap) s0 = .error (errF e) s') ∧
      r00.to.val ≤ y.2.2.to.val ∧ y.2.2.to.val ≤ en.val ∧ ErrRun I base inp lit s0.bits y.2.2

theorem stretch_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en stop : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 L : Nat)
    (r00 : inflate.Run) (hlits : Lits σ lit dist) (hse : stop.val + 280 ≤ en.val)
    (hsl : stop.val + 280 ≤ L) (hinp : inp.length + 16 ≤ Usize.max)
    (x : Slice Std.U8 × inflate.Run) (hx : StInv I ocap B E base inp st en stop Z lit dist f s0 m0 L r00 x) :
    inflate.Inflate.stretch_loop σ inp x.1 x.2 ⦃ y => StPost I ocap B E base inp st en stop Z lit dist f s0 m0 L r00 y ⦄ := by
  have hlits' := hlits
  obtain ⟨hbl', hbd, hll, hld, ⟨hslt, hcov⟩, hsd, hP⟩ := hlits'
  unfold inflate.Inflate.stretch_loop
  apply loop_run _ (fun x : Slice Std.U8 × inflate.Run => en.val + 1 - x.2.to.val)
    (StInv I ocap B E base inp st en stop Z lit dist f s0 m0 L r00)
    (fun _ y => StPost I ocap B E base inp st en stop Z lit dist f s0 m0 L r00 y) _ x hx
  rintro ⟨b, r⟩ hx
  have hx' := hx
  obtain ⟨s, m, hfr, hst, hL, hs0, hto0, hm, hT, hprog⟩ := hx'
  dsimp only at hfr hst hL hs0 hto0 hm hT hprog
  have hqs : Qp I lit base s0.bits → Qp I lit base s.bits := by
    rcases hprog with ⟨-, hq⟩ | ⟨hs, -⟩
    · exact fun h => qp_of _ _ _ _ (hq h)
    · exact fun h => hs ▸ h
  unfold inflate.Inflate.stretch_loop.body
  dsimp only
  by_cases hgt : r.to > r.stop
  · rw [if_pos hgt]
    simp only [WP.spec_ok, Steps, StPost]
    exact ⟨hx, Or.inl (by rw [← hst]; exact hgt)⟩
  rw [if_neg hgt]
  have hle : r.to.val ≤ stop.val := by rw [← hst]; have : ¬ r.stop.val < r.to.val := hgt; omega
  have hatl := hfr.atl
  have hFI : inflate.FAST_INPUT_BYTES = 16#usize := by unfold inflate.FAST_INPUT_BYTES; rfl
  rw [hFI]
  step as ⟨i, hi⟩
  by_cases hgi : i > Slice.len inp
  · rw [if_pos hgi]
    simp only [WP.spec_ok, Steps, StPost]
    refine ⟨hx, Or.inr ?_⟩
    have : inp.length < i.val := hgi
    omega
  rw [if_neg hgi]
  have hai : r.at.val + 16 ≤ inp.length := by have : ¬ inp.length < i.val := hgi; omega
  obtain ⟨R, hrd⟩ := hfr.rd
  have h64 := hfr.b64
  apply WP.spec_bind (refill_spec I base inp _ _ r hrd (by omega) h64)
  rintro r1 ⟨hrd1, hb1, ha1, ht1, hs1, hf1⟩
  have hcp := hfr.out.cp
  have hal := hfr.out.al
  have hae := hfr.out.ae
  apply WP.spec_bind (literals_run_spec (ocap := ocap) I base inp lit dist f s m 64 σ b r1 hP hbl' hslt hrd1
    (by omega) (by omega) (fun c hc => by have := hcp c hc; simp only [outAt] at this hae; omega)
    (by rw [ht1]; omega) hm)
  rintro ⟨entry, b2, r2⟩ ⟨ha2, hs2, hf2, hb2, hL2, hpre2, k, hk8, ht2, ⟨s2, m2, R2, hrd2, hbits2, hsz2,
    hpo2, hslot2, hm2, hT2, hq21, hq22⟩, he0, hne0⟩
  have hfr2 : FR I ocap B E base inp st en Z b2 r2 s2 := by
    refine fr_ext I base inp st en Z b b2 r r2 s s2 k hfr ⟨R2, hrd2⟩ hb2 (by rw [ha2, ha1]; omega)
      (by rw [ht2, ht1]) (by simp only [outAt] at hae; omega) (by omega) (by rw [hf2, hf1]) hsz2 hpo2
      (by rw [hL2]) (fun i hi => by rw [hpre2 i (by rw [ht1]; exact hi)]) (fun j hj => ?_)
    rw [← hslot2 j hj, ht1]
  have hst2 : r2.stop = stop := by rw [hs2, hs1, hst]
  show (if entry = huffman.LITERAL_ENTRY then ok (ControlFlow.cont (b2, r2)) else do
      let (r, bytes2, local3) ← σ.fast_symbol inp b2 r2 entry
      match r with
        | core.result.Result.Ok o =>
          match o with
          | none => ok (ControlFlow.cont (bytes2, local3))
          | some val => ok (ControlFlow.done (r, bytes2, local3))
        | core.result.Result.Err a => ok (ControlFlow.done (r, bytes2, local3))) ⦃ _ ⦄
  have hLE : huffman.LITERAL_ENTRY = 0#u32 := by unfold huffman.LITERAL_ENTRY; rfl
  rw [hLE]
  by_cases he : entry = 0#u32
  · rw [if_pos he]
    have hk1 : 1 ≤ k := he0 he
    simp only [WP.spec_ok, Steps]
    refine ⟨⟨s2, m2, hfr2, hst2, by rw [hL2, hL], by omega, by rw [ht2, ht1]; omega, hm2, by rw [hT, hT2],
      Or.inl ⟨by rw [ht2, ht1]; omega, fun h => hq22 (by omega) (hqs h)⟩⟩, ?_, fun y hy => hy⟩
    have := hfr2.out.ae
    simp only [outAt] at this
    rw [ht2, ht1]; rw [ht2, ht1] at this; omega
  · rw [if_neg he]
    obtain ⟨hent, h20⟩ := hne0 he
    rw [hent]
    have hae2 := hfr2.out.ae
    simp only [outAt] at hae2
    apply WP.spec_bind (fast_symbol_spec (ocap := ocap) I base inp st en Z lit dist f σ s2 m2 R2 b2 r2 hfr2 hrd2 h20
      (by rw [ha2, ha1]; omega) (by rw [ht2, ht1]; omega) (by rw [hL2, hL, ht2, ht1]; omega) hlits hm2)
    rintro ⟨res, b3, r3⟩ hsp
    show (match res with
        | core.result.Result.Ok o =>
          match o with
          | none => ok (ControlFlow.cont (b3, r3))
          | some val => ok (ControlFlow.done (res, b3, r3))
        | core.result.Result.Err a => ok (ControlFlow.done (res, b3, r3))) ⦃ _ ⦄
    rcases res with o | e
    · rcases o with _ | md
      · obtain ⟨s3, m3, hfr3, hb3, ht3, ht3', hs3, ha3, hL3, hm3, hT3, hq3⟩ := hsp
        dsimp only at hfr3 ht3 ht3' hs3 ha3 hL3
        simp only [WP.spec_ok, Steps]
        have hae3 := hfr3.out.ae
        simp only [outAt] at hae3
        rw [ht2, ht1] at ht3
        have e1 : r00.to.val ≤ r3.to.val := by omega
        have e2 : r00.to.val < r3.to.val := by omega
        have e3 : s0.bits ≤ s3.bits := by omega
        have e4 : en.val + 1 - r3.to.val < en.val + 1 - r.to.val := by omega
        exact ⟨⟨s3, m3, hfr3, by rw [hs3, hst2], by rw [hL3, hL2, hL], e3, e1,
          hm3, by rw [hT, hT2, hT3], Or.inl ⟨e2, fun h => hq3 (hq21 (hqs h))⟩⟩, e4, fun y hy => hy⟩
      · obtain ⟨hmd, s3, hfr3, ht3, hs3, ha3, hL3, hb3, hT3, hq3⟩ := hsp
        dsimp only at hfr3 ht3 hs3 ha3 hL3
        simp only [WP.spec_ok, Steps, StPost]
        have e1 : s0.bits < s3.bits := by omega
        refine ⟨hmd, s3, hfr3, by rw [hL3, hL2, hL], e1, by rw [ht3, ht2, ht1]; omega, by rw [hT, hT2, hT3],
          fun h => hq3 (hq21 (hqs h))⟩
    · obtain ⟨⟨s3, hT3⟩, ht3, herr⟩ := hsp
      dsimp only at ht3 herr
      simp only [WP.spec_ok, Steps, StPost]
      exact ⟨⟨s3, by rw [hT, hT2, hT3]⟩, by rw [ht3, ht2, ht1]; omega, by rw [ht3]; omega,
        fun h => herr (hq21 (hqs h))⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The tail: symbols while the output has less room than the longest match -/

/-- `tail_symbol` after the literal/length entry's bits are dropped. -/
def tailTail (self : inflate.Inflate) (input : Slice Std.U8) (bytes : Slice Std.U8)
    (run1 : inflate.Run) («end» : Std.Usize) (entry : Std.U32) :
    Result ((core.result.Result (Option inflate.Tail) Error) × (Slice Std.U8) × inflate.Run) := do
  let b ← huffman.entry_is_literal entry
  if b
  then
    let i1 ← huffman.entry_byte entry
    let bytes1 ← Slice.update bytes run1.to i1
    let i2 ← run1.to + 1#usize
    ok (core.result.Result.Ok none, bytes1, { run1 with «to» := i2 })
  else
    let b1 ← huffman.entry_is_special entry
    if b1
    then
      let b2 ← huffman.entry_ends_block entry
      if b2
      then
        ok (core.result.Result.Ok (some (inflate.Tail.Next
          inflate.Mode.Block)), bytes, run1)
      else ok (core.result.Result.Err Error.LiteralLengthCode, bytes, run1)
    else
      let i1 ← huffman.entry_base entry
      let i2 ← huffman.index i1
      let i3 ← huffman.entry_extra entry
      let (i4, run2) ← inflate.Run.take run1 i3
      let i5 ← huffman.index i4
      let length ← i2 + i5
      let i6 ← inflate.DISTANCE_BITS_MAX
      let run3 ←
        if run2.bits < i6
        then inflate.Run.refill run2 input
        else ok run2
      let r ← huffman.Huffman.entry self.distances run3.hold
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let run4 ← inflate.Run.drop_entry run3 val
        let b2 ← huffman.entry_is_special val
        if b2
        then ok (core.result.Result.Err Error.DistanceCode, bytes, run4)
        else
          let i7 ← huffman.entry_base val
          let i8 ← huffman.index i7
          let i9 ← huffman.entry_extra val
          let (i10, run5) ← inflate.Run.take run4 i9
          let i11 ← huffman.index i10
          let distance ← i8 + i11
          let i12 ← run5.to - run5.floor
          if distance > i12
          then
            ok (core.result.Result.Err Error.DistanceTooFarBack, bytes, run5)
          else
            let i13 ← «end» - run5.to
            let count ← lift (core.cmp.impls.OrdUsize.min length i13)
            let (i14, bytes1) ←
              output.copy_back bytes run5.to distance count
            let i15 ← length - count
            let o ←
              core.bool.Bool.then_some (count < length) (inflate.Tail.Match
                i15 distance)
            ok (core.result.Result.Ok o, bytes1, { run5 with «to» := i14 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option inflate.Tail) (core.convert.FromSame Error) residual
        ok (r1, bytes, run3)

theorem tail_symbol_eq (self : inflate.Inflate) (input bytes : Slice Std.U8) (run : inflate.Run)
    («end» : Std.Usize) (entry : Std.U32) :
    inflate.Inflate.tail_symbol self input bytes run «end» entry = (do
      let i ← huffman.entry_used entry
      if i = 0#u32 then do
        let r ← huffman.Huffman.entry self.literals run.hold
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let run1 ← inflate.Run.drop_entry run val
          tailTail self input bytes run1 «end» val
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option inflate.Tail) (core.convert.FromSame Error) residual
          ok (r1, bytes, run)
      else do
        let run1 ← inflate.Run.drop_entry run entry
        tailTail self input bytes run1 «end» entry) := by
  rfl

theorem from_res_tail (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Option inflate.Tail)
      (core.convert.FromSame Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

/-- What one symbol of the tail leaves: as in a stretch, but a match may stop at the end of
the output, its rest left for the slow path. -/
def TPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s : St) (m : Nat) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (y : core.result.Result (Option inflate.Tail) Error × Slice Std.U8 × inflate.Run) : Prop :=
  match y.1 with
  | .Ok none => ∃ s' m', FR I ocap B E base inp st en Z y.2.1 y.2.2 s' ∧ s.bits < s'.bits ∧
      r0.to.val < y.2.2.to.val ∧ y.2.2.to.val ≤ r0.to.val + 258 ∧ y.2.2.stop = r0.stop ∧
      y.2.2.at.val ≤ r0.at.val + 7 ∧ y.2.1.length = b0.length ∧ Fuel I m' s' ∧
      (codesK lit dist m >>= f) (envOf I ocap) s = (codesK lit dist m' >>= f) (envOf I ocap) s' ∧
      (Qp I lit base s.bits → 8 * base ≤ s'.bits + 7)
  | .Ok (some t) =>
      (t = .Next .Block ∧ ∃ s', FR I ocap B E base inp st en Z y.2.1 y.2.2 s' ∧
        y.2.2.to = r0.to ∧ y.2.2.stop = r0.stop ∧ y.2.2.at = r0.at ∧ y.2.1.length = b0.length ∧
        s.bits < s'.bits ∧ (codesK lit dist m >>= f) (envOf I ocap) s = f () (envOf I ocap) s' ∧
        (Qp I lit base s.bits → 8 * base ≤ s'.bits + 7)) ∨
      (∃ rem d, t = .Match rem d ∧ 1 ≤ rem.val ∧ rem.val ≤ 258 ∧ 1 ≤ d.val ∧ d.val ≤ 32768 ∧
        ∃ s' m', FR I ocap B E base inp st en Z y.2.1 y.2.2 s' ∧ s.bits < s'.bits ∧
        r0.to.val < y.2.2.to.val ∧ y.2.2.to = en ∧ y.2.2.stop = r0.stop ∧
        y.2.2.at.val ≤ r0.at.val + 7 ∧ y.2.1.length = b0.length ∧ Fuel I m' s' ∧ d.val ≤ s'.out.size ∧
        (codesK lit dist m >>= f) (envOf I ocap) s =
          (cmCopy rem.val d.val >>= fun _ => codesK lit dist m' >>= f) (envOf I ocap) s' ∧
        (Qp I lit base s.bits → 8 * base ≤ s'.bits + 7))
  | .Err e => (∃ s', (codesK lit dist m >>= f) (envOf I ocap) s = .error (errF e) s') ∧
      y.2.2.to = r0.to ∧ ErrRun I base inp lit s.bits y.2.2

theorem tailTail_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s : St) (m R : Nat)
    (b0 : Slice Std.U8) (r0 : inflate.Run) (sym u : Nat)
    (hfr : FR I ocap B E base inp st en Z b0 r0 s) (hrd : RunRd I base inp s.bits R r0)
    (h20 : 20 ≤ r0.bits.val) (hat : r0.at.val + 8 ≤ inp.length)
    (hroom : r0.to.val < en.val) (hbl : en.val ≤ b0.length)
    (hlits : Lits σ lit dist) (hf : find lit (bitsAt I s.bits R) = some (sym, u)) (hm : Fuel I m s) :
    (inflate.Run.drop_entry r0 (entryOf .Literals sym u) >>= fun run1 =>
      tailTail σ inp b0 run1 en (entryOf .Literals sym u)) ⦃ y =>
        TPost I ocap B E base inp st en Z lit dist f s m b0 r0 y ⦄ := by
  obtain ⟨hbl', hbd, hll, hld, ⟨hsl, hcov⟩, hsd, -⟩ := hlits
  have hsym := hsl _ _ _ hf
  have hu15 : u ≤ 15 := by have := find_len_le lit _ _ _ hf; omega
  have hu1 := find_pos lit _ _ _ hf
  have hle := hrd.le
  have hinb := hrd.inb
  have h64 := hfr.b64
  apply WP.spec_bind (drop_entry_spec I base inp _ _ u r0 _ hrd (by omega)
    (entry_used_entryOf _ _ _ hsym hu15) (fun hold => wrapping_shr_entryOf hold _ _ _ hsym hu15))
  rintro run1 ⟨hrd1, hb1, ha1, ht1, hs1, hf1⟩
  unfold tailTail
  rw [entry_is_literal_literals _ _ hsym hu15, bind_ok]
  by_cases hlt : sym < 256
  · rw [if_pos (by simp [hlt]), entry_byte_literals _ _ hlt hu15, bind_ok]
    have hcp := hfr.out.cp
    have hpr := hfr.out.pr
    have hc : ∀ k, ocap = some k → s.out.size ≤ k := fun k hk => by
      have := hcp k hk; simp only [outAt] at this; omega
    have hal := hfr.out.al
    step as ⟨bytes1, hb1v⟩
    step as ⟨i2, hi2⟩
    simp only [WP.spec_ok, TPost]
    obtain ⟨m', hm', hT⟩ := lit_step (ocap := ocap) I lit dist m f s R sym u hf hlt (by omega) (by omega) hc hm
    have hal' : r0.to.val ≤ b0.val.length := hal
    have hbv : bytes1.val = b0.val.set r0.to.val ⟨BitVec.ofNat _ sym⟩ := by
      rw [hb1v, Slice.set_val_eq, ht1]
    have hbL : bytes1.length = b0.length := by rw [hb1v, Slice.set_length]
    refine ⟨_, m', ?_, show s.bits < s.bits + u by omega, by rw [hi2, ht1]; omega,
      by rw [hi2, ht1]; omega, by rw [hs1], by rw [ha1]; omega, hbL, hm', hT,
      fun hq => qp_step I lit base s.bits (s.bits + u) R sym u hq hf (by omega) hu15 (le_refl _)⟩
    refine fr_ext I base inp st en Z b0 bytes1 r0 _ s _ 1 hfr ⟨R - u, runRd_congr I base inp _ _ run1 _ hrd1 rfl rfl rfl⟩ (by rw [hb1]; omega)
      (by show run1.at.val ≤ _; rw [ha1]; omega) (by show i2.val = _; rw [hi2, ht1]) (by omega) (by omega)
      (by show run1.floor = _; rw [hf1]) (by simp) (fun i hi => ?_) hbL (fun i hi => ?_) (fun j hj => ?_)
    · show (s.out.push _).get! i = _; rw [get!_push, if_neg (by omega)]
    · rw [hbv, getElem!_set_ne _ _ _ _ (by omega)]
    · have hj0 : j = 0 := by omega
      subst hj0
      show _ = ((s.out.push _).get! _).toNat
      rw [hbv, Nat.add_zero, Nat.add_zero, get!_push, if_pos rfl,
        getElem!_set_eq _ _ _ (by have : b0.val.length = b0.length := rfl; omega)]
      show (BitVec.ofNat 8 sym).toNat = (UInt8.ofNat sym).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), UInt8.toNat_ofNat_of_lt' (by omega)]
  · rw [if_neg (by simp [hlt]), entry_is_special_literals _ _ hsym hu15, bind_ok]
    by_cases hsp : sym = 256 ∨ 286 ≤ sym
    · rw [if_pos (by simp [hsp]), entry_ends_block_literals _ _ hsym hu15, bind_ok]
      by_cases h256 : sym = 256
      · rw [if_pos (by simp [h256])]
        subst h256
        simp only [WP.spec_ok, TPost]
        refine Or.inl ⟨trivial, { s with bits := s.bits + u }, ?_, ht1, hs1, ha1, trivial, show s.bits < s.bits + u by omega,
          end_step (ocap := ocap) I lit dist m f s R u hf (by omega) (by omega) hm,
          fun hq => qp_step I lit base s.bits (s.bits + u) R 256 u hq hf (by omega) hu15 (le_refl _)⟩
        have hal := hfr.out.al
        have hal' : r0.to.val ≤ b0.length := hal
        exact fr_ext I base inp st en Z b0 b0 r0 run1 s _ 0 hfr ⟨R - u, hrd1⟩ (by rw [hb1]; omega)
          (by rw [ha1]; omega) (by rw [ht1]; rfl) (by omega) (by omega) hf1 rfl (fun _ _ => rfl) rfl
          (fun _ _ => rfl) (fun j hj => absurd hj (by omega))
      · rw [if_neg (by simp [h256])]
        simp only [WP.spec_ok, TPost]
        exact ⟨litbad_step (ocap := ocap) I lit dist m f s R sym u hf (by omega) (by omega) (by omega) hm, ht1,
          err_run I base inp lit s.bits _ _ run1 hrd1
            (fun hq => qp_step I lit base s.bits (s.bits + u) R sym u hq hf (by omega) hu15 (le_refl _))⟩
    · rw [if_neg (by simp [hsp])]
      have hs' : 257 ≤ sym ∧ sym < 286 := by omega
      have hi29 : sym - 257 < 29 := by omega
      have he5 := lext_le5 _ hi29
      rw [entry_base_literals _ _ hs' hu15, bind_ok]
      step with index_spec as ⟨i2, hi2⟩
      rw [entry_extra_literals _ _ hs' hu15, bind_ok]
      have hev : (⟨BitVec.ofNat _ lengthExtra[sym - 257]!⟩ : Std.U32).val = lengthExtra[sym - 257]! :=
        ofNat_val32 _ (by omega)
      step with run_take_spec I base inp _ _ run1 _ hrd1 (by rw [hev, hb1]; omega) (by rw [hev]; omega)
        as ⟨x, run2, hx1, hrd2, hb2, ha2, ht2, hs2, hf2⟩
      step with index_spec as ⟨i5, hi5⟩
      have hxl := bitsAt_lt I (s.bits + u) lengthExtra[sym - 257]!
      have hlb := lbase_ge _ hi29
      have hlx := lbase_ext _ hi29
      have hp5 : 2 ^ lengthExtra[sym - 257]! ≤ 32 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) he5; simpa using this
      rw [hev] at hx1 hrd2 hb2
      have hi2v : i2.val = lengthBase[sym - 257]! := by
        rw [hi2]; exact ofNat_val32 _ (by have := lbase_lt _ hi29; omega)
      step as ⟨len, hlen⟩
      rw [dbm_eq, bind_ok]
      apply WP.spec_bind (refill28_spec I base inp _ _ run2 hrd2 (by rw [ha2, ha1]; omega) (by rw [hb2, hb1]; omega))
      rintro run3 ⟨R3, hrd3, hb3, hb3', ha3, ha3', ht3, hs3, hf3⟩
      rw [hbd.2.2.1 (by simp) run3.hold, hrd3.held]
      have hinb3 := hrd3.inb
      have hle3 := hrd3.le
      obtain ⟨m', hm', hT⟩ := len_step (ocap := ocap) I lit dist m f s R sym u hf (by omega) hs' (by omega) hm
      have hlenv : len.val = lengthBase[sym - 257]! + bitsAt I (s.bits + u) lengthExtra[sym - 257]! := by
        rw [hlen, hi2v, hi5, hx1]
      rw [← hlenv] at hT
      cases hfd : find dist (bitsAt I (s.bits + u + lengthExtra[sym - 257]!) R3) with
      | none =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, from_res_tail, WP.spec_ok, TPost]
        rw [hT]
        exact ⟨cmDist_none (ocap := ocap) I dist _ _ { s with bits := s.bits + u + lengthExtra[sym - 257]! } R3
          hfd (by omega) (by omega), by rw [ht3, ht2, ht1],
          err_run I base inp lit s.bits _ _ run3 hrd3
            (fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega))⟩
      | some q =>
        obtain ⟨dc, u2⟩ := q
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hdc32 := hsd _ _ _ hfd
        have hu2 : u2 ≤ 15 := by have := find_len_le dist _ _ _ hfd; omega
        have hu21 := find_pos dist _ _ _ hfd
        apply WP.spec_bind (drop_entry_spec I base inp _ _ u2 run3 _ hrd3 (by omega)
          (entry_used_entryOf _ _ _ (by omega) hu2) (fun hold => wrapping_shr_entryOf hold _ _ _ (by omega) hu2))
        rintro run4 ⟨hrd4, hb4, ha4, ht4, hs4, hf4⟩
        rw [entry_is_special_distances _ _ hdc32 hu2, bind_ok]
        have hcp := hfr.out.cp
        have hc : ∀ k, ocap = some k → s.out.size ≤ k := fun k hk => by have := hcp k hk; simp only [outAt] at this; omega
        by_cases h30 : 30 ≤ dc
        · rw [if_pos (by simp [h30])]
          simp only [WP.spec_ok, TPost]
          rw [hT]
          exact ⟨cmDist_bad (ocap := ocap) I dist _ _ { s with bits := s.bits + u + lengthExtra[sym - 257]! } R3 dc u2
            hfd (by omega) h30 (by show s.bits + u + lengthExtra[sym - 257]! + u2 ≤ _; omega), by rw [ht4, ht3, ht2, ht1],
            err_run I base inp lit s.bits _ _ run4 hrd4
              (fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega))⟩
        · rw [if_neg (by simp [h30])]
          have hdc : dc < 30 := by omega
          have he13 := dext_le13 _ hdc
          rw [entry_base_distances _ _ hdc hu2, bind_ok]
          step with index_spec as ⟨i8, hi8⟩
          rw [entry_extra_distances _ _ hdc hu2, bind_ok]
          have hev2 : (⟨BitVec.ofNat _ distanceExtra[dc]!⟩ : Std.U32).val = distanceExtra[dc]! :=
            ofNat_val32 _ (by omega)
          step with run_take_spec I base inp _ _ run4 _ hrd4 (by rw [hev2, hb4]; omega) (by rw [hev2]; omega)
            as ⟨y, run5, hy1, hrd5, hb5, ha5, ht5, hs5, hf5⟩
          step with index_spec as ⟨i11, hi11⟩
          rw [hev2] at hy1 hrd5 hb5
          have hdb := dbase_ge _ hdc
          have hdx := dbase_ext _ hdc
          have hyl := bitsAt_lt I (s.bits + u + lengthExtra[sym - 257]! + u2) distanceExtra[dc]!
          have hi8v : i8.val = distanceBase[dc]! := by
            rw [hi8]; exact ofNat_val32 _ (by have := dbase_lt _ hdc; omega)
          step as ⟨dd, hdd⟩
          have hfl := hfr.fl
          step as ⟨i12, hi12⟩
          have htt : run5.to = r0.to := by rw [ht5, ht4, ht3, ht2, ht1]
          have hss : run5.stop = r0.stop := by rw [hs5, hs4, hs3, hs2, hs1]
          have hff : run5.floor = r0.floor := by rw [hf5, hf4, hf3, hf2, hf1]
          have haa : run5.at.val ≤ r0.at.val + 7 := by rw [ha5, ha4]; rw [ha2, ha1] at ha3'; exact ha3'
          rw [htt, hff] at hi12
          have hddv : dd.val = distanceBase[dc]! +
              bitsAt I (s.bits + u + lengthExtra[sym - 257]! + u2) distanceExtra[dc]! := by
            rw [hdd, hi8v, hi11, hy1]
          have hp13 : 2 ^ distanceExtra[dc]! ≤ 8192 := by
            have := Nat.pow_le_pow_right (show 0 < 2 by omega) he13; simpa using this
          have hd32 : dd.val ≤ 32768 := by omega
          have hT2 := cmDist_ok (ocap := ocap) I dist len.val (fun _ => codesK lit dist m' >>= f)
            { s with bits := s.bits + u + lengthExtra[sym - 257]! } R3 dc u2 hfd (by omega) hdc
            (by have := hrd5.inb; show s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]! ≤ _; omega) hc
          rw [hT2, ← hddv] at hT
          have hfar := hfr.far dd.val hd32
          by_cases hgt : dd > i12
          · rw [if_pos hgt]
            simp only [WP.spec_ok, TPost]
            rw [hT]
            have : s.out.size < dd.val := by
              have h' : ¬ dd.val ≤ r0.to.val - r0.floor.val := by
                have : i12.val < dd.val := hgt; omega
              by_contra hh; exact h' (hfar.mpr (by omega))
            exact ⟨cmCheck_far (ocap := ocap) I len.val dd.val
              (St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!) s.out) this _, htt,
              err_run I base inp lit s.bits _ _ run5 hrd5
                (fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega))⟩
          · rw [if_neg hgt]
            have hdO : dd.val ≤ s.out.size := hfar.mp (by have : ¬ i12.val < dd.val := hgt; omega)
            have hdt : dd.val ≤ r0.to.val := by have : ¬ i12.val < dd.val := hgt; omega
            rw [cmCheck_ok (ocap := ocap) I len.val dd.val
              (St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!) s.out) hdO] at hT
            have hal := hfr.out.al
            have hal' : r0.to.val ≤ b0.length := hal
            have hlm := hfr.out.lm
            rw [htt]
            step as ⟨i13, hi13⟩
            apply WP.spec_bind (min_usize len i13); intro count hcount
            rw [hi13] at hcount
            have hc1 : 1 ≤ count.val := by rw [hcount]; omega
            have hcl : count.val ≤ len.val := by rw [hcount]; omega
            have hce : r0.to.val + count.val ≤ en.val := by rw [hcount]; omega
            have hcmin : count.val = len.val ∨ count.val = en.val - r0.to.val := by rw [hcount]; omega
            clear hcount
            apply WP.spec_bind (copy_back_spec b0 r0.to dd count (by omega) hdt (by omega)
              (by simp only [outAt] at hlm; exact hlm))
            rintro ⟨i14, bytes1⟩ ⟨h14, hcl', hcpre, hcb⟩
            dsimp only at h14 hcl' hcpre hcb
            show (do
                let i15 ← len - count
                let o ← core.bool.Bool.then_some (decide (count < len)) (inflate.Tail.Match i15 dd)
                ok (core.result.Result.Ok o, bytes1, { run5 with «to» := i14 })) ⦃ _ ⦄
            step as ⟨i15, hi15⟩
            simp only [core.bool.Bool.then_some, bind_ok]
            have hbL : bytes1.length = b0.length := hcl'
            have hT' : (codesK lit dist m >>= f) (envOf I ocap) s =
                (cmLoop i15.val dd.val >>= fun _ => codesK lit dist m' >>= f) (envOf I ocap)
                  (St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!)
                    (cmOut s.out dd.val count.val)) := by
              rw [hT, show len.val = count.val + i15.val by omega,
                cmLoop_add _ _ _ _ _ _ (fun k hk => by
                  have := hcp k hk; simp only [outAt] at this; show s.out.size + count.val ≤ k + 1; omega)]
            have hfr' : FR I ocap B E base inp st en Z bytes1 { run5 with «to» := i14 }
                (St.mk (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!)
                  (cmOut s.out dd.val count.val)) := by
              refine fr_ext I base inp st en Z b0 bytes1 r0 _ s _ count.val hfr
                ⟨_, runRd_congr I base inp _ _ run5 _ hrd5 rfl rfl rfl⟩
                (by show run5.bits.val < 64; rw [hb5, hb4]; omega)
                (by show run5.at.val ≤ _; omega) (by show i14.val = _; exact h14) hce (by omega)
                hff (cmOut_size _ _ _) (fun i hi => cmOut_pre _ _ _ _ hi) hbL (fun i hi => hcpre i hi) ?_
              exact copy_matches (outAt b0 st r0.to en) bytes1.val s.out dd.val count.val (by omega) hdO hdt
                hfr.out.suf (fun x hx => hcpre x hx) hcb
            have hP5 : s.bits < s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]! := by omega
            have hF5 : 8 * I.size < m' + (s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]!) := by omega
            have hQ5 : Qp I lit base s.bits → 8 * base ≤ s.bits + u + lengthExtra[sym - 257]! + u2 + distanceExtra[dc]! + 7 :=
              fun hq => qp_step I lit base s.bits _ R sym u hq hf (by omega) hu15 (by omega)
            by_cases hlt' : count < len
            · rw [if_pos (by simp [hlt'])]
              rw [WP.spec_ok]; unfold TPost; dsimp only
              have hlt'' : count.val < len.val := hlt'
              have hce' : count.val = en.val - r0.to.val := by omega
              refine Or.inr ⟨i15, dd, rfl, by omega, by omega, by omega, hd32, _, m', hfr', hP5,
                by show r0.to.val < i14.val; omega, by show i14 = en; apply UScalar.eq_of_val_eq; rw [h14]; omega,
                hss, haa, hbL, hF5, by show dd.val ≤ (cmOut s.out dd.val count.val).size; rw [cmOut_size]; omega, ?_, ?_⟩
              · rw [hT', cmCopy_of_loop I _ _ _ _ (by show dd.val ≤ (cmOut s.out dd.val count.val).size; rw [cmOut_size]; omega)
                  (by omega)]
              · exact hQ5
            · rw [if_neg (by simp [hlt'])]
              rw [WP.spec_ok]; unfold TPost; dsimp only
              have hz : i15.val = 0 := by have : ¬ count.val < len.val := hlt'; omega
              refine ⟨_, m', hfr', hP5, by show r0.to.val < i14.val; omega, by show i14.val ≤ _; omega,
                hss, haa, hbL, hF5, ?_, hQ5⟩
              rw [hT', hz, bind_run, cmLoop_zero]

/-- One symbol of the tail from its fast-table entry. -/
theorem tail_symbol_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s : St) (m R : Nat)
    (b0 : Slice Std.U8) (r0 : inflate.Run)
    (hfr : FR I ocap B E base inp st en Z b0 r0 s) (hrd : RunRd I base inp s.bits R r0)
    (h20 : 20 ≤ r0.bits.val) (hat : r0.at.val + 8 ≤ inp.length)
    (hroom : r0.to.val < en.val) (hbl : en.val ≤ b0.length)
    (hlits : Lits σ lit dist) (hm : Fuel I m s) :
    inflate.Inflate.tail_symbol σ inp b0 r0 en (fastOf lit .Literals r0.hold.val) ⦃ y =>
        TPost I ocap B E base inp st en Z lit dist f s m b0 r0 y ⦄ := by
  have hlits' := hlits
  obtain ⟨hbl', hbd, hll, hld, ⟨hsl, hcov⟩, hsd, -⟩ := hlits'
  have hle := hrd.le
  have hinb := hrd.inb
  have hheld := hrd.held
  rw [tail_symbol_eq]
  rcases fastOf_cases lit .Literals r0.hold.val with hw | ⟨sym, u, hfd, hu10, he⟩
  · rw [hw, entry_used_walk, bind_ok, if_pos (by decide), hbl'.2.2.1 (by simp) r0.hold, hheld]
    cases hfd : find lit (bitsAt I s.bits R) with
    | none =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, from_res_tail, WP.spec_ok, TPost]
      exact ⟨litnone_step (ocap := ocap) I lit dist m f s R hfd (by omega) hinb hm, trivial,
        err_run I base inp lit s.bits _ _ r0 hrd (fun hq => qp_none I lit base s.bits R hq hfd (by omega) hll)⟩
    | some q =>
      obtain ⟨sym, u⟩ := q
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      exact tailTail_spec I base inp st en Z lit dist f σ s m R b0 r0 sym u hfr hrd h20 hat hroom hbl hlits hfd hm
  · have hsym := hsl _ _ _ hfd
    have hu1 := find_pos lit _ _ _ hfd
    rw [he, entry_used_entryOf _ _ _ hsym (by omega), bind_ok]
    have hne : (⟨BitVec.ofNat _ u⟩ : Std.U32) ≠ 0#u32 := by
      intro h0
      have : (⟨BitVec.ofNat _ u⟩ : Std.U32).val = 0 := by rw [h0]; rfl
      rw [ofNat_val32 _ (by omega)] at this; omega
    rw [if_neg hne]
    rw [hheld] at hfd
    exact tailTail_spec I base inp st en Z lit dist f σ s m R b0 r0 sym u hfr hrd h20 hat hroom hbl hlits hfd hm

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The tail's literal runs -/

def TLInv (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (W count : Nat)
    (x : inflate.Run × Slice Std.U8 × Std.Usize) : Prop :=
  x.2.2.val ≤ count ∧ x.2.1.length = W ∧ x.1.at = r0.at ∧ x.1.stop = r0.stop ∧ x.1.floor = r0.floor ∧
    x.1.to.val = r0.to.val + x.2.2.val ∧ 56 ≤ x.1.bits.val + 10 * x.2.2.val ∧ x.1.bits.val < 64 ∧
    Lits0 I ocap base inp lit dist f s0 m0 x.1 x.2.2.val (fun j => (x.2.1.val[j]!).val)

def TLPost (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (W count : Nat)
    (y : Std.U32 × inflate.Run × Slice Std.U8) : Prop :=
  y.2.1.at = r0.at ∧ y.2.1.stop = r0.stop ∧ y.2.1.floor = r0.floor ∧ y.2.1.bits.val < 64 ∧
    y.2.2.length = W ∧ ∃ k, k ≤ count ∧ y.2.1.to.val = r0.to.val + k ∧
    Lits0 I ocap base inp lit dist f s0 m0 y.2.1 k (fun j => (y.2.2.val[j]!).val) ∧
    (y.1 = 0#u32 → k = count) ∧
    (y.1 ≠ 0#u32 → y.1 = fastOf lit .Literals y.2.1.hold.val ∧ 20 ≤ y.2.1.bits.val)

theorem tail_literals_loop_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (r0 : inflate.Run) (σ : inflate.Inflate)
    (hb : Built σ.literals lit .Literals) (hsl : SymLt lit) (W : Nat) (count : Std.Usize)
    (hc4 : count.val ≤ 4) (hcW : count.val ≤ W)
    (hcap : ∀ c, ocap = some c → s0.out.size + count.val ≤ c + 1) (htoM : r0.to.val + 4 ≤ Usize.max)
    (x : inflate.Run × Slice Std.U8 × Std.Usize)
    (hx : TLInv I ocap base inp lit dist f s0 m0 r0 W count.val x) :
    inflate.Inflate.tail_literals_loop σ x.1 x.2.1 count x.2.2 ⦃ y =>
      TLPost I ocap base inp lit dist f s0 m0 r0 W count.val y ⦄ := by
  unfold inflate.Inflate.tail_literals_loop
  apply loop_run _ (fun x : inflate.Run × Slice Std.U8 × Std.Usize => 4 - x.2.2.val)
    (TLInv I ocap base inp lit dist f s0 m0 r0 W count.val)
    (fun _ y => TLPost I ocap base inp lit dist f s0 m0 r0 W count.val y) _ x hx
  rintro ⟨run, slots, ix⟩ hinv
  obtain ⟨hixc, hW, hat, hst, hfl, hto, hb56, hb64, s, m, R, hrd, hsb, hso, hpre, hsl0, hm, hT, hq1, hq2⟩ := hinv
  dsimp only at hixc hW hat hst hfl hto hb56 hb64 hrd hsb hso hpre hsl0 hm hT
  unfold inflate.Inflate.tail_literals_loop.body
  dsimp only
  have hLE : huffman.LITERAL_ENTRY = 0#u32 := by unfold huffman.LITERAL_ENTRY; rfl
  have hl0 : Lits0 I ocap base inp lit dist f s0 m0 run ix.val (fun j => (slots.val[j]!).val) :=
    ⟨s, m, R, hrd, hsb, hso, hpre, hsl0, hm, hT, hq1, hq2⟩
  by_cases hic : ix = count
  · rw [if_pos hic]
    simp only [WP.spec_ok, Steps, TLPost, hLE]
    exact ⟨hat, hst, hfl, hb64, hW, ix.val, hixc, hto, hl0, fun _ => by rw [hic], fun h => absurd rfl h⟩
  rw [if_neg hic]
  have hic' : ix.val < count.val := by
    have : ix.val ≠ count.val := fun e => hic (UScalar.eq_of_val_eq e)
    omega
  rw [fast_entry_built σ.literals lit hb run.hold, bind_ok]
  have hdone : TLPost I ocap base inp lit dist f s0 m0 r0 W count.val
      (fastOf lit .Literals run.hold.val, run, slots) :=
    ⟨hat, hst, hfl, hb64, hW, ix.val, by omega, hto, hl0, fun h0 => by
      exfalso; exact fastOf_ne_zero lit run.hold.val hsl h0, fun _ => ⟨rfl, show 20 ≤ run.bits.val by omega⟩⟩
  rcases fastOf_cases lit .Literals run.hold.val with hw | ⟨sy, len, hf, hl10, he⟩
  · rw [hw, entry_is_literal_walk, bind_ok]
    simp only [Bool.false_eq_true, if_false, WP.spec_ok, Steps]
    rw [← hw]; exact hdone
  · have hsy := hsl _ _ _ hf
    rw [he, entry_is_literal_literals sy len hsy (by omega), bind_ok]
    by_cases hs256 : sy < 256
    · simp only [hs256, decide_true, if_true]
      have hlu : len ≤ run.bits.val := by omega
      have hR : run.bits.val ≤ R := hrd.le
      have hu1 := find_pos lit _ _ _ hf
      rw [entry_byte_literals sy len hs256 (by omega), bind_ok]
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      have hrd' : RunRd I base inp s.bits R { run with «to» := i1 } :=
        ⟨hrd.held, hrd.le, hrd.R64, hrd.pos, hrd.inb, hrd.fits, hrd.bytes⟩
      apply WP.spec_bind (drop_entry_spec I base inp s.bits R len _ _ hrd' hlu
        (entry_used_entryOf _ sy len hsy (by omega))
        (fun hd => wrapping_shr_entryOf hd _ sy len hsy (by omega)))
      rintro r1 ⟨hrd1, hb1, hat1, hto1, hst1, hfl1⟩
      dsimp only at hb1 hat1 hto1 hst1 hfl1
      step as ⟨ix1, hix1⟩
      simp only [WP.spec_ok, Steps]
      have hfR : find lit (bitsAt I s.bits R) = some (sy, len) := by rw [← hrd.held]; exact hf
      have hin : s.bits + len ≤ 8 * I.size := by have := hrd.inb; omega
      obtain ⟨m', hm', hT'⟩ := lit_step (ocap := ocap) I lit dist m f s R sy len hfR hs256 (by omega) hin
        (fun c hc => by have := hcap c hc; omega) hm
      have haL : a.length = slots.length := by rw [ha, Slice.set_length]
      have g2 : 4 - ix1.val < 4 - ix.val := by omega
      refine ⟨?_, g2, fun y hy => hy⟩
      unfold TLInv; dsimp only
      refine ⟨by omega, by rw [haL, hW], by rw [hat1, hat], by rw [hst1, hst], by rw [hfl1, hfl],
        by rw [hto1, hi1, hix1, hto]; omega, by rw [hb1, hix1]; omega, by rw [hb1]; omega, ?_⟩
      have hq' : Qp I lit base s0.bits → 8 * base ≤ s.bits + len + 7 := fun hq =>
        qp_step I lit base s.bits (s.bits + len) R sy len (hq1 hq) hfR (by omega) (by omega) (le_refl _)
      refine ⟨_, m', R - len, hrd1, by dsimp only; rw [hix1]; omega, ?_, ?_, ?_, hm', hT.trans hT',
        fun hq => qp_of _ _ _ _ (hq' hq), fun _ hq => hq' hq⟩
      · dsimp only; rw [ByteArray.size_push, hso, hix1]; omega
      · intro i hi; dsimp only; rw [get!_push, if_neg (by omega)]; exact hpre i hi
      · intro j hj
        dsimp only
        rw [hix1] at hj
        rw [ha, Slice.set_val_eq, get!_push]
        by_cases hjx : j = ix.val
        · subst hjx
          rw [if_pos (by omega), getElem!_set_eq _ _ _ (by have : slots.val.length = slots.length := rfl; omega)]
          show (BitVec.ofNat 8 sy).toNat = (UInt8.ofNat sy).toNat
          rw [BitVec.toNat_ofNat, UInt8.toNat_ofNat_of_lt' hs256, Nat.mod_eq_of_lt hs256]
        · rw [if_neg (by omega), getElem!_set_ne _ _ _ _ hjx]
          exact hsl0 j (by omega)
    · simp only [hs256, decide_false, Bool.false_eq_true, if_false, WP.spec_ok, Steps]
      rw [← he]; exact hdone

theorem lpr_cast : lift (UScalar.cast .Usize inflate.LITERALS_PER_REFILL) = ok 4#usize := by
  unfold inflate.LITERALS_PER_REFILL
  simp only [lift]
  congr 1
  apply UScalar.eq_of_val_eq
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.cast_val_eq, h]

def TailLitPost (I : ByteArray) (ocap : Option Nat) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 : Nat) (b0 : Slice Std.U8) (r0 : inflate.Run) (en : Nat)
    (y : Std.U32 × Slice Std.U8 × inflate.Run) : Prop :=
  y.2.2.at = r0.at ∧ y.2.2.stop = r0.stop ∧ y.2.2.floor = r0.floor ∧ y.2.2.bits.val < 64 ∧
    y.2.1.length = b0.length ∧ (∀ i < r0.to.val, y.2.1.val[i]! = b0.val[i]!) ∧
    ∃ k, k ≤ min (en - r0.to.val) 4 ∧ y.2.2.to.val = r0.to.val + k ∧
    Lits0 I ocap base inp lit dist f s0 m0 y.2.2 k (fun j => (y.2.1.val[r0.to.val + j]!).val) ∧
    (y.1 = 0#u32 → k = min (en - r0.to.val) 4) ∧
    (y.1 ≠ 0#u32 → y.1 = fastOf lit .Literals y.2.2.hold.val ∧ 20 ≤ y.2.2.bits.val)

theorem tail_literals_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (lit dist : Code)
    (f : Unit → M Unit) (s0 : St) (m0 R0 : Nat) (σ : inflate.Inflate) (b0 : Slice Std.U8) (r0 : inflate.Run)
    (en : Std.Usize) (hb : Built σ.literals lit .Literals) (hsl : SymLt lit)
    (hrd : RunRd I base inp s0.bits R0 r0) (h56 : 56 ≤ r0.bits.val) (h64 : r0.bits.val < 64)
    (hte : r0.to.val ≤ en.val) (hel : en.val ≤ b0.length)
    (hcap : ∀ c, ocap = some c → s0.out.size + (en.val - r0.to.val) ≤ c + 1) (htoM : r0.to.val + 4 ≤ Usize.max)
    (hm : Fuel I m0 s0) :
    inflate.Inflate.tail_literals σ b0 r0 en ⦃ y =>
      TailLitPost I ocap base inp lit dist f s0 m0 b0 r0 en.val y ⦄ := by
  unfold inflate.Inflate.tail_literals
  apply WP.spec_bind (get_mut_range_spec' b0 r0.to en ⟨hte, hel⟩)
  rintro ⟨o, back⟩ ⟨slots, rfl, hsl0, hsv, hback⟩
  rw [lpr_cast]
  show (do
    let i1 ← ok 4#usize
    let count ← lift (core.cmp.impls.OrdUsize.min (Slice.len slots) i1)
    let (i2, run1, slots1) ← σ.tail_literals_loop r0 slots count 0#usize
    ok (i2, back (some slots1), run1)) ⦃ y => TailLitPost I ocap base inp lit dist f s0 m0 b0 r0 en.val y ⦄
  rw [bind_ok]
  apply WP.spec_bind (min_usize (Slice.len slots) 4#usize); intro count hcount
  have hcv : count.val = min (en.val - r0.to.val) 4 := by rw [hcount]; simp [Slice.len, hsl0]
  have hx : TLInv I ocap base inp lit dist f s0 m0 r0 (en.val - r0.to.val) count.val (r0, slots, 0#usize) :=
    ⟨by simp, hsl0, rfl, rfl, rfl, by simp, by simp; omega, h64,
      s0, m0, R0, hrd, by simp, by simp, fun _ _ => rfl, fun j hj => by simp at hj, hm, rfl, id, fun h => by simp at h⟩
  apply WP.spec_bind (tail_literals_loop_spec I base inp lit dist f s0 m0 r0 σ hb hsl (en.val - r0.to.val) count
    (by omega) (by omega) (fun c hc => by have := hcap c hc; omega) htoM _ hx)
  rintro ⟨entry, r1, slots1⟩ ⟨ha1, hs1, hf1, hb1, hW1, k, hk, ht1, hl1, he1, hne1⟩
  dsimp only at ha1 hs1 hf1 hb1 hW1 ht1 hl1 he1 hne1
  refine (WP.spec_ok _).mpr ?_
  have hB := hback slots1 hW1
  have hbl : b0.val.length = b0.length := rfl
  have hW1' : slots1.val.length = en.val - r0.to.val := hW1
  refine ⟨ha1, hs1, hf1, hb1, ?_, fun i hi => ?_, k, by omega, ht1, ?_, fun h => by rw [he1 h, hcv],
    hne1⟩
  · show (back (some slots1)).val.length = b0.val.length
    rw [hB, List.length_setSlice!]
  · rw [hB]; exact List.getElem!_setSlice!_prefix _ _ _ _ hi
  · obtain ⟨s, m, R, hrd', hsb, hso, hpre, hsl', hm', hT, hq1, hq2⟩ := hl1
    refine ⟨s, m, R, hrd', hsb, hso, hpre, fun j hj => ?_, hm', hT, hq1, hq2⟩
    have h1 := hsl' j hj
    dsimp only at h1 ⊢
    rw [← h1, hB, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hW1']; omega, by rw [hbl]; omega⟩]
    congr 2; omega

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The tail's loop -/

def TlInv (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s0 : St) (m0 L : Nat) (r00 : inflate.Run)
    (x : Slice Std.U8 × inflate.Run) : Prop :=
  ∃ s m, FR I ocap B E base inp st en Z x.1 x.2 s ∧ x.1.length = L ∧
    s0.bits ≤ s.bits ∧ r00.to.val ≤ x.2.to.val ∧ Fuel I m s ∧
    (codesK lit dist m0 >>= f) (envOf I ocap) s0 = (codesK lit dist m >>= f) (envOf I ocap) s ∧
    ((r00.to.val < x.2.to.val ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)) ∨ (s = s0 ∧ x.2 = r00))

def TlPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s0 : St) (m0 L : Nat) (r00 : inflate.Run)
    (y : core.result.Result inflate.Tail Error × Slice Std.U8 × inflate.Run) : Prop :=
  match y.1 with
  | .Ok (.Next md) =>
      (md = .Symbol ∧ TlInv I ocap B E base inp st en Z lit dist f s0 m0 L r00 (y.2.1, y.2.2) ∧
        (y.2.2.to = en ∨ inp.length < y.2.2.at.val + 16)) ∨
      (md = .Block ∧ ∃ s, FR I ocap B E base inp st en Z y.2.1 y.2.2 s ∧ y.2.1.length = L ∧
        s0.bits < s.bits ∧ r00.to.val ≤ y.2.2.to.val ∧
        (codesK lit dist m0 >>= f) (envOf I ocap) s0 = f () (envOf I ocap) s ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7))
  | .Ok (.Match rem d) => 1 ≤ rem.val ∧ rem.val ≤ 258 ∧ 1 ≤ d.val ∧ d.val ≤ 32768 ∧
      ∃ s m, FR I ocap B E base inp st en Z y.2.1 y.2.2 s ∧ y.2.1.length = L ∧ s0.bits < s.bits ∧
        r00.to.val < y.2.2.to.val ∧ y.2.2.to = en ∧ Fuel I m s ∧ d.val ≤ s.out.size ∧
        (codesK lit dist m0 >>= f) (envOf I ocap) s0 =
          (cmCopy rem.val d.val >>= fun _ => codesK lit dist m >>= f) (envOf I ocap) s ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)
  | .Err e => (∃ s', (codesK lit dist m0 >>= f) (envOf I ocap) s0 = .error (errF e) s') ∧
      r00.to.val ≤ y.2.2.to.val ∧ y.2.2.to.val ≤ en.val ∧ ErrRun I base inp lit s0.bits y.2.2

theorem from_res_tail' (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual inflate.Tail
      (core.convert.FromSame Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

theorem tail_loop_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 L : Nat)
    (r00 : inflate.Run) (hlits : Lits σ lit dist) (hel : en.val ≤ L) (hinp : inp.length + 16 ≤ Usize.max)
    (x : Slice Std.U8 × inflate.Run) (hx : TlInv I ocap B E base inp st en Z lit dist f s0 m0 L r00 x) :
    inflate.Inflate.tail_loop σ inp x.1 x.2 en ⦃ y => TlPost I ocap B E base inp st en Z lit dist f s0 m0 L r00 y ⦄ := by
  have hlits' := hlits
  obtain ⟨hbl', hbd, hll, hld, ⟨hslt, hcov⟩, hsd, hP⟩ := hlits'
  unfold inflate.Inflate.tail_loop
  apply loop_run _ (fun x : Slice Std.U8 × inflate.Run => en.val + 1 - x.2.to.val)
    (TlInv I ocap B E base inp st en Z lit dist f s0 m0 L r00)
    (fun _ y => TlPost I ocap B E base inp st en Z lit dist f s0 m0 L r00 y) _ x hx
  rintro ⟨b, r⟩ hx
  have hx' := hx
  obtain ⟨s, m, hfr, hL, hs0, hto0, hm, hT, hprog⟩ := hx'
  dsimp only at hfr hL hs0 hto0 hm hT hprog
  have hqs : Qp I lit base s0.bits → Qp I lit base s.bits := by
    rcases hprog with ⟨-, hq⟩ | ⟨hs, -⟩
    · exact fun h => qp_of _ _ _ _ (hq h)
    · exact fun h => hs ▸ h
  unfold inflate.Inflate.tail_loop.body
  dsimp only
  have hae := hfr.out.ae
  simp only [outAt] at hae
  by_cases hlt : r.to < en
  swap
  · rw [if_neg hlt]
    simp only [WP.spec_ok, Steps, TlPost]
    refine Or.inl ⟨trivial, hx, Or.inl ?_⟩
    apply UScalar.eq_of_val_eq; have : ¬ r.to.val < en.val := hlt; omega
  rw [if_pos hlt]
  have hlt' : r.to.val < en.val := hlt
  have hatl := hfr.atl
  have hFI : inflate.FAST_INPUT_BYTES = 16#usize := by unfold inflate.FAST_INPUT_BYTES; rfl
  rw [hFI]
  step as ⟨i, hi⟩
  by_cases hgi : i ≤ Slice.len inp
  swap
  · rw [if_neg hgi]
    simp only [WP.spec_ok, Steps, TlPost]
    refine Or.inl ⟨trivial, hx, Or.inr ?_⟩
    have : ¬ i.val ≤ inp.length := hgi
    omega
  rw [if_pos hgi]
  have hai : r.at.val + 16 ≤ inp.length := by have : i.val ≤ inp.length := hgi; omega
  obtain ⟨R, hrd⟩ := hfr.rd
  have h64 := hfr.b64
  apply WP.spec_bind (refill_spec I base inp _ _ r hrd (by omega) h64)
  rintro r1 ⟨hrd1, hb1, ha1, ht1, hs1, hf1⟩
  have hcp := hfr.out.cp
  have hal := hfr.out.al
  have hem := hfr.out.em
  apply WP.spec_bind (tail_literals_spec (ocap := ocap) I base inp lit dist f s m 64 σ b r1 en hbl' hslt hrd1
    (by omega) (by omega) (by rw [ht1]; omega) (by rw [hL]; exact hel)
    (fun c hc => by have := hcp c hc; simp only [outAt] at this; rw [ht1]; exact this)
    (by rw [ht1]; simp only [outAt] at hem; omega) hm)
  rintro ⟨entry, b2, r2⟩ ⟨ha2, hs2, hf2, hb2, hL2, hpre2, k, hk, ht2, ⟨s2, m2, R2, hrd2, hbits2, hsz2,
    hpo2, hslot2, hm2, hT2, hq21, hq22⟩, he0, hne0⟩
  dsimp only at ha2 hs2 hf2 hb2 hL2 hpre2 ht2 hrd2 hslot2 he0 hne0
  rw [ht1] at hk ht2 he0 hpre2 hslot2
  have hfr2 : FR I ocap B E base inp st en Z b2 r2 s2 := by
    refine fr_ext I base inp st en Z b b2 r r2 s s2 k hfr ⟨R2, hrd2⟩ hb2 (by rw [ha2, ha1]; omega)
      ht2 (by omega) (by rw [hL]; omega) (by rw [hf2, hf1]) hsz2 hpo2
      hL2 (fun i hi => hpre2 i hi) (fun j hj => ?_)
    rw [← hslot2 j hj]
  have hLE : huffman.LITERAL_ENTRY = 0#u32 := by unfold huffman.LITERAL_ENTRY; rfl
  show (if entry = huffman.LITERAL_ENTRY then ok (ControlFlow.cont (b2, r2)) else
      if r2.to = en then ok (ControlFlow.cont (b2, r2)) else do
      let (r, bytes2, run3) ← σ.tail_symbol inp b2 r2 en entry
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none => ok (ControlFlow.cont (bytes2, run3))
        | some tail => ok (ControlFlow.done (core.result.Result.Ok tail, bytes2, run3))
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          inflate.Tail (core.convert.FromSame Error) residual
        ok (ControlFlow.done (r1, bytes2, run3))) ⦃ _ ⦄
  rw [hLE]
  have hae2 := hfr2.out.ae
  simp only [outAt] at hae2
  have hcont : r.to.val < r2.to.val → (ok (ControlFlow.cont (b2, r2)) : Result (ControlFlow _ (core.result.Result inflate.Tail Error × Slice Std.U8 × inflate.Run))) ⦃ c =>
      Steps (TlInv I ocap B E base inp st en Z lit dist f s0 m0 L r00) (fun x => en.val + 1 - x.2.to.val)
        (fun _ y => TlPost I ocap B E base inp st en Z lit dist f s0 m0 L r00 y) (b, r) c ⦄ := by
    intro hgt
    simp only [WP.spec_ok, Steps]
    have e1 : s0.bits ≤ s2.bits := by omega
    have e2 : r00.to.val ≤ r2.to.val := by omega
    have e3 : r00.to.val < r2.to.val := by omega
    have e4 : en.val + 1 - r2.to.val < en.val + 1 - r.to.val := by omega
    exact ⟨⟨s2, m2, hfr2, by rw [hL2, hL], e1, e2, hm2, by rw [hT, hT2],
      Or.inl ⟨e3, fun h => hq22 (by rw [ht2] at hgt; omega) (hqs h)⟩⟩, e4, fun y hy => hy⟩
  by_cases he : entry = 0#u32
  · rw [if_pos he]
    have := he0 he
    exact hcont (by rw [ht2]; rw [this]; omega)
  rw [if_neg he]
  by_cases hte : r2.to = en
  · rw [if_pos hte]
    exact hcont (by rw [hte]; omega)
  rw [if_neg hte]
  have hte' : r2.to.val < en.val := by
    have : r2.to.val ≠ en.val := fun e => hte (UScalar.eq_of_val_eq e)
    omega
  obtain ⟨hent, h20⟩ := hne0 he
  rw [hent]
  apply WP.spec_bind (tail_symbol_spec (ocap := ocap) I base inp st en Z lit dist f σ s2 m2 R2 b2 r2 hfr2 hrd2 h20
    (by rw [ha2, ha1]; omega) hte' (by rw [hL2, hL]; exact hel) hlits hm2)
  rintro ⟨res, b3, r3⟩ hsp
  show (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch res
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none => ok (ControlFlow.cont (b3, r3))
        | some tail => ok (ControlFlow.done (core.result.Result.Ok tail, b3, r3))
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          inflate.Tail (core.convert.FromSame Error) residual
        ok (ControlFlow.done (r1, b3, r3))) ⦃ _ ⦄
  rcases res with o | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases o with _ | t
    · obtain ⟨s3, m3, hfr3, hb3, ht3, ht3', hs3, ha3, hL3, hm3, hT3, hq3⟩ := hsp
      dsimp only at hfr3 ht3 ht3' hs3 ha3 hL3
      simp only [WP.spec_ok, Steps]
      have hae3 := hfr3.out.ae
      simp only [outAt] at hae3
      rw [ht2] at ht3
      have e1 : s0.bits ≤ s3.bits := by omega
      have e2 : r00.to.val ≤ r3.to.val := by omega
      have e3 : r00.to.val < r3.to.val := by omega
      have e4 : en.val + 1 - r3.to.val < en.val + 1 - r.to.val := by omega
      exact ⟨⟨s3, m3, hfr3, by rw [hL3, hL2, hL], e1, e2, hm3, by rw [hT, hT2, hT3],
        Or.inl ⟨e3, fun h => hq3 (hq21 (hqs h))⟩⟩, e4,
        fun y hy => hy⟩
    · simp only [WP.spec_ok, Steps, TlPost]
      rcases hsp with ⟨rfl, s3, hfr3, ht3, hs3, ha3, hL3, hb3, hT3, hq3⟩ | ⟨rem, d, rfl, h1, h2, h3, h4, s3, m3, hfr3,
        hb3, ht3, ht3', hs3, ha3, hL3, hm3, hd3, hT3, hq3⟩
      · dsimp only at hfr3 ht3 hs3 ha3 hL3
        exact Or.inr ⟨rfl, s3, hfr3, by rw [hL3, hL2, hL], by omega, by rw [ht3, ht2]; omega,
          by rw [hT, hT2, hT3], fun h => hq3 (hq21 (hqs h))⟩
      · dsimp only at hfr3 ht3 ht3' hs3 ha3 hL3
        exact ⟨h1, h2, h3, h4, s3, m3, hfr3, by rw [hL3, hL2, hL], by omega, by rw [ht2] at ht3; omega, ht3',
          hm3, hd3, by rw [hT, hT2, hT3], fun h => hq3 (hq21 (hqs h))⟩
  · obtain ⟨⟨s3, hT3⟩, ht3, herr⟩ := hsp
    dsimp only at ht3 herr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_res_tail', WP.spec_ok, Steps, TlPost]
    exact ⟨⟨s3, by rw [hT, hT2, hT3]⟩, by rw [ht3, ht2]; omega, by rw [ht3]; omega,
      fun h => herr (hq21 (hqs h))⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The tail as a mode, and readied bytes -/

/-- Readying keeps the bytes below `to` and grows the buffer no further than its end. -/
theorem fr_resize (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (b b' : Slice Std.U8) (r : inflate.Run) (s : St)
    (h : FR I ocap B E base inp st en Z b r s)
    (hpre : ∀ i < r.to.val, i < b.length → b'.val[i]! = b.val[i]!)
    (hal : r.to.val ≤ b'.length) (hlen : b'.length ≤ max b.length en.val) :
    FR I ocap B E base inp st en Z b' r s := by
  obtain ⟨hrd, hb64, hatl, ho, hfl, hfar, hdz⟩ := h
  refine ⟨hrd, hb64, hatl, ?_, hfl, hfar, hdz⟩
  have hal0 : r.to.val ≤ b.length := ho.al
  have hlm := ho.lm
  have hem := ho.em
  simp only [outAt] at hlm hem
  refine ⟨ho.sa, ho.ae, hal, ho.em, ?_, ho.prod, ho.win, ho.pr, ho.cp, fun x hx hxs => ?_, ho.ab, ho.en, ho.st⟩
  · show b'.length + 16 ≤ Usize.max
    have : b.length + 16 ≤ Usize.max := hlm
    have : en.val + 8192 ≤ Usize.max := hem
    rcases Nat.le_total b.length en.val with hh | hh
    · rw [Nat.max_eq_right hh] at hlen; omega
    · rw [Nat.max_eq_left hh] at hlen; omega
  · have := ho.suf x hx hxs
    show (b'.val[x]!).val = _
    rw [hpre x hx (by have : x < r.to.val := hx; omega)]
    exact this

theorem from_res_mode' (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual inflate.Mode
      (core.convert.FromSame Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

/-- What the tail leaves as a mode: the tail's own result, with a match's rest in the decoder. -/
def TmPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (s0 : St) (m0 L : Nat) (r00 : inflate.Run)
    (σ : inflate.Inflate) (out : output.Output)
    (y : core.result.Result inflate.Mode Error × inflate.Inflate × output.Output ×
      (output.Output → output.Output) × inflate.Run) : Prop :=
  y.2.2.1 = { out with bytes := y.2.2.1.bytes } ∧
  match y.1 with
  | .Ok md => ∃ t, TlPost I ocap B E base inp st en Z lit dist f s0 m0 L r00
        (.Ok t, y.2.2.1.bytes.slice, y.2.2.2.2) ∧
      match t with
      | .Next m => md = m ∧ y.2.1 = σ
      | .Match rem d => md = .Match ∧ y.2.1.length.val = rem.val ∧ y.2.1.distance.val = d.val ∧
          y.2.1 = { σ with length := y.2.1.length, distance := y.2.1.distance }
  | .Err e => TlPost I ocap B E base inp st en Z lit dist f s0 m0 L r00
        (.Err e, y.2.2.1.bytes.slice, y.2.2.2.2) ∧ y.2.1 = σ

theorem u32_try_usize (x : Std.Usize) (h : x.val ≤ 32768) :
    ∃ y : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok y) ∧
      y.val = x.val := by
  obtain ⟨r, hr, h1, -⟩ := ok_of_spec (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
  obtain ⟨y, rfl, hy⟩ := h1 (by simp [U32.max, U32.numBits]; omega)
  exact ⟨y, hr, hy⟩

theorem tail_mode_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat)
    (r00 : inflate.Run) (out : output.Output) (run : inflate.Run)
    (hlits : Lits σ lit dist) (hen : out.end = en) (hel : en.val ≤ out.bytes.length)
    (hinp : inp.length + 16 ≤ Usize.max)
    (hx : TlInv I ocap B E base inp st en Z lit dist f s0 m0 out.bytes.length r00 (out.bytes.slice, run)) :
    inflate.Inflate.tail_mode σ inp out run ⦃ y =>
      TmPost I ocap B E base inp st en Z lit dist f s0 m0 out.bytes.length r00 σ out y ⦄ := by
  obtain ⟨ob, ost, oat, oen⟩ := out
  dsimp only at hen hel hx ⊢
  subst hen
  unfold inflate.Inflate.tail_mode inflate.Inflate.tail
  simp only [alloc.vec.Vec.as_mut_slice, bind_ok]
  apply WP.spec_bind (tail_loop_spec I base inp st oen Z lit dist f σ s0 m0 ob.length r00 hlits
    (by exact hel) hinp (ob.slice, run) hx)
  rintro ⟨r, s1, run1⟩ hpost
  show (do
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (m, self1) ← inflate.Inflate.after_tail σ val
      ok (core.result.Result.Ok m, self1, ({ bytes := { slice := s1 }, start := ost, «at» := oat, «end» := oen } : output.Output),
        fun (out1 : output.Output) => ({ bytes := out1.bytes, start := ost, «at» := oat, «end» := oen } : output.Output), run1)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        inflate.Mode (core.convert.FromSame Error) residual
      ok (r1, σ, ({ bytes := { slice := s1 }, start := ost, «at» := oat, «end» := oen } : output.Output), fun (out1 : output.Output) => ({ bytes := out1.bytes, start := ost, «at» := oat, «end» := oen } : output.Output), run1)) ⦃ _ ⦄
  rcases r with t | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases t with md | ⟨rem, d⟩
    · simp only [inflate.Inflate.after_tail, bind_ok]
      exact (WP.spec_ok _).mpr ⟨rfl, .Next md, hpost, rfl, rfl⟩
    · have hp := hpost
      simp only [TlPost] at hp
      obtain ⟨h1, h2, h3, h4, -⟩ := hp
      obtain ⟨i, hi, hiv⟩ := u32_try_usize rem (by omega)
      obtain ⟨i1, hi1, hi1v⟩ := u32_try_usize d (by omega)
      simp only [inflate.Inflate.after_tail, hi, hi1, bind_ok, core.result.Result.unwrap_or_ok, lift]
      exact (WP.spec_ok _).mpr ⟨rfl, .Match rem d, hpost, rfl, hiv, hi1v, rfl⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_res_mode']
    exact (WP.spec_ok _).mpr ⟨rfl, hpost, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The fast path's loop: stretches while the output has room, then the tail -/

theorem fwm_eq : inflate.FAST_WRITE_MAX_BYTES = ok 280#usize := by
  unfold inflate.FAST_WRITE_MAX_BYTES inflate.PAIR_RUN_MAX_BYTES
  rw [chunked_max_eq, bind_ok]
  have h4 : inflate.PAIR_LOOKUPS = 4#u32 := by unfold inflate.PAIR_LOOKUPS; rfl
  rw [h4]
  simp only [lift, bind_ok]
  have hc : UScalar.cast .Usize (4#u32) = 4#usize := by
    apply UScalar.eq_of_val_eq
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.cast_val_eq, h]
  rw [hc]
  have h8 : (2#usize : Std.Usize) * 4#usize = ok 8#usize := by
    have := UScalar.mul_spec (x := (2#usize : Std.Usize)) (y := 4#usize) (by scalar_tac)
    obtain ⟨z, hz, hzv⟩ := ok_of_spec this
    rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [hzv]; rfl
  rw [h8, bind_ok]
  have := UScalar.add_spec (x := (272#usize : Std.Usize)) (y := 8#usize) (by scalar_tac)
  obtain ⟨z, hz, hzv⟩ := ok_of_spec this
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [hzv]; rfl

/-- The relation does not read the run's stop. -/
theorem fr_stop (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (b : Slice Std.U8) (r : inflate.Run) (s : St) (x : Std.Usize)
    (h : FR I ocap B E base inp st en Z b r s) : FR I ocap B E base inp st en Z b { r with stop := x } s := by
  obtain ⟨⟨R, hR⟩, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨R, runRd_congr I base inp _ _ r _ hR rfl rfl rfl⟩, h1, h2, h3, h4, h5, h6⟩

theorem spec_ite' {α : Type} {c : Prop} [Decidable c] {A B : Result α} {P : α → Prop}
    (h1 : c → A ⦃ P ⦄) (h2 : ¬ c → B ⦃ P ⦄) : (if c then A else B) ⦃ P ⦄ := by
  by_cases h : c
  · rw [if_pos h]; exact h1 h
  · rw [if_neg h]; exact h2 h

/-- The tables in use with the pair table `p`, and the fixed codes' when the block is fixed. -/
def LitsP (σ : inflate.Inflate) (p : huffman.Pairs) (lit dist : Code) : Prop :=
  Lits { σ with pairs := p } lit dist ∧
    (σ.fixed = true → Lits { σ with pairs := p } fixedLiterals fixedDistances)

abbrev FlTup := (alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8) × huffman.Pairs × alloc.vec.Vec Std.U8 ×
  Std.Usize × Std.Usize × Std.Usize × inflate.Run × Option Std.Usize

abbrev FlRes := inflate.Inflate × output.Output × inflate.Run × core.result.Result inflate.Mode Error ×
  (output.Output → output.Output)

def FlInv (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat) (r00 : inflate.Run)
    (x : FlTup) : Prop :=
  x.2.2.2.1 = st ∧ x.2.2.2.2.2.1 = en ∧ LitsP σ x.2.1 lit dist ∧
  ∃ s m, FR I ocap B E base inp st en Z x.2.2.1.slice x.2.2.2.2.2.2.1 s ∧ s0.bits ≤ s.bits ∧
    r00.to.val ≤ x.2.2.2.2.2.2.1.to.val ∧ Fuel I m s ∧
    (codesK lit dist m0 >>= f) (envOf I ocap) s0 = (codesK lit dist m >>= f) (envOf I ocap) s ∧
    ((r00.to.val < x.2.2.2.2.2.2.1.to.val ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)) ∨
      (s = s0 ∧ x.2.2.2.2.2.2.1 = r00))

def FlPost (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat) (r00 : inflate.Run)
    (y : FlRes) : Prop :=
  match y.2.2.2.1 with
  | .Ok md => ∃ p s m, LitsP σ p lit dist ∧ y.2.1.start = st ∧ y.2.1.end = en ∧
      FR I ocap B E base inp st en Z y.2.1.bytes.slice y.2.2.1 s ∧ r00.to.val ≤ y.2.2.1.to.val ∧
      s0.bits ≤ s.bits ∧ Fuel I m s ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7) ∧
      ((md = .Symbol ∧ y.1 = { σ with pairs := p } ∧ r00.to.val < y.2.2.1.to.val ∧
          (codesK lit dist m0 >>= f) (envOf I ocap) s0 = (codesK lit dist m >>= f) (envOf I ocap) s) ∨
        (md = .Block ∧ y.1 = { σ with pairs := p } ∧ s0.bits < s.bits ∧
          (codesK lit dist m0 >>= f) (envOf I ocap) s0 = f () (envOf I ocap) s) ∨
        (md = .Match ∧ y.1 = { σ with pairs := p, length := y.1.length, distance := y.1.distance } ∧
          1 ≤ y.1.length.val ∧ y.1.length.val ≤ 258 ∧ 1 ≤ y.1.distance.val ∧ y.1.distance.val ≤ 32768 ∧
          s0.bits < s.bits ∧ y.1.distance.val ≤ s.out.size ∧
          (codesK lit dist m0 >>= f) (envOf I ocap) s0 =
            (cmCopy y.1.length.val y.1.distance.val >>= fun _ => codesK lit dist m >>= f) (envOf I ocap) s))
  | .Err e => (∃ s', (codesK lit dist m0 >>= f) (envOf I ocap) s0 = .error (errF e) s') ∧
      r00.to.val ≤ y.2.2.1.to.val ∧ y.2.2.1.to.val ≤ en.val ∧ ErrRun I base inp lit s0.bits y.2.2.1 ∧
      y.2.1.start = st ∧ y.2.1.end = en ∧ ∃ p, y.1 = { σ with pairs := p }

/-- The loop state's spec side composes with a stretch's or the tail's, which start at `s`. -/
theorem qp_chain (I : ByteArray) (lit : Code) (base : Nat) (s0 s : St) (r00 run : inflate.Run)
    (hprog : (r00.to.val < run.to.val ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)) ∨
      (s = s0 ∧ run = r00)) :
    Qp I lit base s0.bits → Qp I lit base s.bits := by
  rcases hprog with ⟨-, hq⟩ | ⟨hs, -⟩
  · exact fun h => qp_of _ _ _ _ (hq h)
  · exact fun h => hs ▸ h

/-- The tail's end as the loop's. -/
theorem fl_tail (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat) (r00 : inflate.Run)
    (p : huffman.Pairs) (s : St) (m : Nat) (run : inflate.Run) (out1 : output.Output)
    (hLP : LitsP σ p lit dist) (hs0 : s0.bits ≤ s.bits) (hto0 : r00.to.val ≤ run.to.val)
    (hT : (codesK lit dist m0 >>= f) (envOf I ocap) s0 = (codesK lit dist m >>= f) (envOf I ocap) s)
    (hprog : (r00.to.val < run.to.val ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7)) ∨
      (s = s0 ∧ run = r00))
    (hr0 : r00.at.val = 0) (h16 : 16 ≤ inp.length) (hroom : r00.to.val < en.val)
    (hrun : run.at.val + 16 ≤ inp.length)
    (hst : out1.start = st) (hen : out1.end = en)
    (y : FlRes)
    (hy : TmPost I ocap B E base inp st en Z lit dist f s m out1.bytes.length run { σ with pairs := p } out1
      (y.2.2.2.1, y.1, y.2.1, y.2.2.2.2, y.2.2.1)) :
    FlPost I ocap B E base inp st en Z lit dist f σ s0 m0 r00 y := by
  obtain ⟨σ', out2, run1, res, bk⟩ := y
  have hqs := qp_chain I lit base s0 s r00 run hprog
  obtain ⟨hout2, hres⟩ := hy
  dsimp only at hout2 hres
  have hst2 : out2.start = st := by rw [hout2]; exact hst
  have hen2 : out2.end = en := by rw [hout2]; exact hen
  rcases res with md | e
  · unfold FlPost; dsimp only
    obtain ⟨t, htl, ht⟩ := hres
    rcases t with md' | ⟨rem, d⟩
    · obtain ⟨rfl, rfl⟩ := ht
      simp only [TlPost] at htl
      rcases htl with ⟨rfl, ⟨s1, m1, hfr1, hL1, hs1, hto1, hm1, hT1, hprog1⟩, hend⟩ |
        ⟨rfl, s1, hfr1, hL1, hs1, hto1, hT1, hq1⟩
      · dsimp only at hfr1 hL1 hto1 hprog1 hend
        have hq1 : Qp I lit base s0.bits → 8 * base ≤ s1.bits + 7 := by
          rcases hprog1 with ⟨-, hq⟩ | ⟨rfl, rfl⟩
          · exact fun h => hq (hqs h)
          · rcases hprog with ⟨-, hq⟩ | ⟨rfl, rfl⟩
            · exact hq
            · exfalso
              rcases hend with h | h
              · rw [h] at hroom; omega
              · omega
        have hp1 : r00.to.val < run1.to.val := by
          rcases hprog1 with ⟨h, -⟩ | ⟨rfl, rfl⟩
          · omega
          · rcases hprog with ⟨h, -⟩ | ⟨rfl, rfl⟩
            · exact h
            · exfalso
              rcases hend with h | h
              · rw [h] at hroom; omega
              · omega
        exact ⟨p, s1, m1, hLP, hst2, hen2, hfr1, by omega, by omega, hm1, hq1,
          Or.inl ⟨rfl, rfl, hp1, hT.trans hT1⟩⟩
      · try dsimp only at hfr1 hL1 hto1
        obtain ⟨R1, hR1⟩ := hfr1.rd
        exact ⟨p, s1, s1.bits + 8 * I.size + 1, hLP, hst2, hen2, hfr1, by omega, by omega,
          by unfold Fuel; omega, fun h => hq1 (hqs h), Or.inr (Or.inl ⟨rfl, rfl, by omega, hT.trans hT1⟩)⟩
    · obtain ⟨rfl, hlv, hdv, hσ'⟩ := ht
      simp only [TlPost] at htl
      obtain ⟨h1, h2, h3, h4, s1, m1, hfr1, hL1, hs1, hto1, hte, hm1, hd1, hT1, hq1⟩ := htl
      try dsimp only at hfr1 hL1 hto1 hte
      refine ⟨p, s1, m1, hLP, hst2, hen2, hfr1, by omega, by omega, hm1, fun h => hq1 (hqs h),
        Or.inr (Or.inr ⟨rfl, hσ', by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩)⟩
      rw [hlv, hdv]; exact hT.trans hT1
  · unfold FlPost; dsimp only
    obtain ⟨htl, rfl⟩ := hres
    simp only [TlPost] at htl
    obtain ⟨⟨s', hs'⟩, h1, h2, herr⟩ := htl
    exact ⟨⟨s', hT.trans hs'⟩, by omega, h2, fun h => herr (hqs h), hst2, hen2, p, rfl⟩

theorem as_mut_slice_spec (v : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.as_mut_slice alloc.alloc.Global v ⦃ r =>
      r = (v.slice, fun s => ({ slice := s } : alloc.vec.Vec Std.U8)) ⦄ := by
  simp [alloc.vec.Vec.as_mut_slice]

/-- The pair table, built once `to` passes the point, and the stop the stretch may run to. -/
theorem pairs_step (σ : inflate.Inflate) (lit dist : Code) (p : huffman.Pairs) (pa : Option Std.Usize)
    (run : inflate.Run) (i17 : Std.Usize) (hLP : LitsP σ p lit dist) (hge : run.to.val ≤ i17.val) :
    (match pa with
      | none => ok (p, i17, none)
      | some «at» =>
        if run.to >= «at» then do
          let p2 ← huffman.Pairs.build p σ.literals
          ok (p2, i17, none)
        else do
          let i19 ← lift (core.cmp.impls.OrdUsize.min i17 «at»)
          ok (p, i19, pa)) ⦃ y => LitsP σ y.1 lit dist ∧ run.to.val ≤ y.2.1.val ∧ y.2.1.val ≤ i17.val ⦄ := by
  rcases pa with _ | a
  · exact (WP.spec_ok _).mpr ⟨hLP, hge, le_refl _⟩
  · dsimp only
    apply spec_ite'
    · intro hra
      obtain ⟨hl, hfx⟩ := hLP
      have hb := hl.1
      have hP : ∀ p2 : huffman.Pairs, PairsOf p2 lit → Lits { σ with pairs := p2 } lit dist := by
        intro p2 hp2
        obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hl
        exact ⟨a1, a2, a3, a4, a5, a6, fun _ => hp2⟩
      by_cases hf : σ.fixed = true
      · have hlf := hfx hf
        have hP' : ∀ p2 : huffman.Pairs, PairsOf p2 fixedLiterals →
            Lits { σ with pairs := p2 } fixedLiterals fixedDistances := by
          intro p2 hp2
          obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hlf
          exact ⟨a1, a2, a3, a4, a5, a6, fun _ => hp2⟩
        apply WP.spec_bind (WP.spec_and (pairs_build_spec p σ.literals lit hb)
          (pairs_build_spec p σ.literals fixedLiterals hlf.1))
        rintro p2 ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
        exact (WP.spec_ok _).mpr ⟨⟨hP p2 h1, fun _ => hP' p2 h2⟩, hge, le_refl _⟩
      · apply WP.spec_bind (pairs_build_spec p σ.literals lit hb)
        rintro p2 ⟨-, h1⟩
        exact (WP.spec_ok _).mpr ⟨⟨hP p2 h1, fun h => absurd h hf⟩, hge, le_refl _⟩
    · intro hra
      have hra' : run.to.val < a.val := by
        have : ¬ a.val ≤ run.to.val := hra
        omega
      apply WP.spec_bind (min_usize i17 a)
      intro i19 hi19
      exact (WP.spec_ok _).mpr ⟨hLP, by rw [hi19]; omega, by rw [hi19]; omega⟩

/-- One round of the fast path's loop. -/
theorem fl_body (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat) (r00 : inflate.Run)
    (out : output.Output) (hr0 : r00.at.val = 0) (h16 : 16 ≤ inp.length) (hroom : r00.to.val < en.val)
    (hinp : inp.length + 16 ≤ Usize.max)
    (back : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8) (p : huffman.Pairs) (v : alloc.vec.Vec Std.U8)
    (i9 at0 i10 : Std.Usize) (run : inflate.Run) (pa : Option Std.Usize)
    (hx : FlInv I ocap B E base inp st en Z lit dist f σ s0 m0 r00 (back, p, v, i9, at0, i10, run, pa)) :
    inflate.Inflate.fast_loop.body out σ.wrapper σ.mode σ.hold σ.bits σ.flags σ.last σ.length σ.distance
      σ.check σ.produced σ.block_start σ.after_long σ.counts σ.have σ.lengths σ.fixed σ.literals
      σ.distances inp back p v i9 at0 i10 run pa ⦃ c =>
        Steps (FlInv I ocap B E base inp st en Z lit dist f σ s0 m0 r00)
          (fun x : FlTup => en.val + 1 - x.2.2.2.2.2.2.1.to.val)
          (fun _ y => FlPost I ocap B E base inp st en Z lit dist f σ s0 m0 r00 y)
          (back, p, v, i9, at0, i10, run, pa) c ⦄ := by
  obtain ⟨hst, hen, hLP, s, m, hfr, hs0, hto0, hm, hT, hprog⟩ := hx
  dsimp only at hst hen hLP hfr hs0 hto0 hm hT hprog
  subst hst hen
  have hatl := hfr.atl
  have hae := hfr.out.ae
  have hsa := hfr.out.sa
  have hem := hfr.out.em
  have hal := hfr.out.al
  simp only [outAt] at hae hsa hem hal
  have hqs := qp_chain I lit base s0 s r00 run hprog
  unfold inflate.Inflate.fast_loop.body
  have hFI : inflate.FAST_INPUT_BYTES = 16#usize := by unfold inflate.FAST_INPUT_BYTES; rfl
  rw [hFI]
  step as ⟨i12, hi12⟩
  apply spec_ite'
  · -- too little input for another round
    intro hshort
    have hsh : inp.length < run.at.val + 16 := by
      have : inp.length < i12.val := hshort
      omega
    have hpr : r00.to.val < run.to.val ∧ (Qp I lit base s0.bits → 8 * base ≤ s.bits + 7) := by
      rcases hprog with h | ⟨-, rfl⟩
      · exact h
      · omega
    apply (WP.spec_ok _).mpr
    simp only [Steps]
    show FlPost I ocap B E base inp i9 i10 Z lit dist f σ s0 m0 r00 _
    unfold FlPost; dsimp only
    exact ⟨p, s, m, hLP, rfl, rfl, hfr, hto0, hs0, hm, hpr.2, Or.inl ⟨rfl, rfl, hpr.1, hT⟩⟩
  intro hshort
  have hrun : run.at.val + 16 ≤ inp.length := by
    have : ¬ inp.length < i12.val := hshort
    omega
  step as ⟨i13, hi13⟩
  rw [fwm_eq, bind_ok]
  apply spec_ite'
  · -- the tail: less room than the longest write
    intro hsmall
    have hsm : i13.val < 280 := hsmall
    apply WP.spec_bind (ready_spec ⟨v, i9, run.to, i10⟩ i13 (by show run.to.val + i13.val ≤ i10.val; omega)
      (by exact hsa) (by show i10.val + 4112 ≤ Usize.max; omega))
    rintro ⟨out1, rb⟩ ⟨hs1, ha1, he1, hl1, hp1, -, hlen1⟩
    dsimp only at hs1 ha1 he1 hl1 hp1 hlen1
    have hfr1 : FR I ocap B E base inp i9 i10 Z out1.bytes.slice run s :=
      fr_resize I base inp i9 i10 Z v.slice out1.bytes.slice run s hfr (fun i hi hil => hp1 i hi hil)
        (by show run.to.val ≤ out1.bytes.length; omega) (by exact hlen1)
    apply WP.spec_bind (tail_mode_spec I base inp i9 i10 Z lit dist f { σ with pairs := p } s m run out1 run
      hLP.1 he1 (by omega) hinp ⟨s, m, hfr1, rfl, le_refl _, le_refl _, hm, rfl, Or.inr ⟨rfl, rfl⟩⟩)
    rintro ⟨res, self, out2, tb, run1⟩ htm
    apply (WP.spec_ok _).mpr
    exact fl_tail I base inp i9 i10 Z lit dist f σ s0 m0 r00 p s m run out1 hLP hs0 hto0 hT hprog hr0 h16
      hroom hrun hs1 he1 _ htm
  · -- a stretch
    intro hsmall
    have hsm : 280 ≤ i13.val := by
      have : ¬ i13.val < 280 := hsmall
      omega
    apply WP.spec_bind (ready_spec ⟨v, i9, run.to, i10⟩ 280#usize (by show run.to.val + 280 ≤ i10.val; omega)
      (by exact hsa) (by show i10.val + 4112 ≤ Usize.max; omega))
    rintro ⟨out1, rb⟩ ⟨hs1, ha1, he1, hl1, hp1, -, hlen1⟩
    dsimp only at hs1 ha1 he1 hl1 hp1 hlen1
    have hl1' : run.to.val + 280 ≤ out1.bytes.length := hl1
    have hfr1 : FR I ocap B E base inp i9 i10 Z out1.bytes.slice run s :=
      fr_resize I base inp i9 i10 Z v.slice out1.bytes.slice run s hfr (fun i hi hil => hp1 i hi hil)
        (by show run.to.val ≤ out1.bytes.length; omega) (by exact hlen1)
    apply WP.spec_bind (min_usize out1.end (alloc.vec.Vec.len out1.bytes))
    intro i16 hi16
    have hi16' : i16.val = min i10.val out1.bytes.length := by rw [hi16, he1]; rfl
    clear hi16
    have hi16a : run.to.val + 280 ≤ i16.val := by rw [hi16']; omega
    step as ⟨i17, hi17⟩
    apply WP.spec_bind (pairs_step σ lit dist p pa run i17 hLP (by omega))
    rintro ⟨p1, i18, pa1⟩ ⟨hLP1, hr18, h18⟩
    dsimp only at hLP1 hr18 h18
    apply WP.spec_bind (as_mut_slice_spec out1.bytes)
    rintro ⟨sl, bk⟩ hsl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsl
    have hst : inflate.Inflate.stretch { σ with pairs := p1 } inp out1.bytes.slice { run with stop := i18 } ⦃ y =>
        StPost I ocap B E base inp i9 i10 i18 Z lit dist f s m out1.bytes.length { run with stop := i18 } y ⦄ := by
      unfold inflate.Inflate.stretch
      exact stretch_spec I base inp i9 i10 i18 Z lit dist f { σ with pairs := p1 } s m out1.bytes.length
        { run with stop := i18 } hLP1.1 (by rw [hi16'] at hi17; omega) (by rw [hi16'] at hi17; omega) hinp
        (out1.bytes.slice, { run with stop := i18 })
        ⟨s, m, fr_stop I base inp i9 i10 Z _ run s i18 hfr1, rfl, rfl, le_refl _, le_refl _, hm, rfl,
          Or.inr ⟨rfl, rfl⟩⟩
    apply WP.spec_bind hst
    rintro ⟨r, s1, run1⟩ hsp
    rcases r with o | e
    · rcases o with _ | md
      · obtain ⟨⟨s2, m2, hfr2, hst2, hL2, hs2, hto2, hm2, hT2, hprog2⟩, hend⟩ := hsp
        dsimp only at hfr2 hst2 hL2 hs2 hto2 hm2 hT2 hprog2 hend
        have hpr2 : run.to.val < run1.to.val ∧ (Qp I lit base s.bits → 8 * base ≤ s2.bits + 7) := by
          rcases hprog2 with h | ⟨-, rfl⟩
          · exact h
          · exfalso
            rcases hend with h | h
            · dsimp only at h; omega
            · dsimp only at h; omega
        have hae2 := hfr2.out.ae
        simp only [outAt] at hae2
        apply (WP.spec_ok _).mpr
        refine ⟨⟨hs1, he1, hLP1, s2, m2, hfr2, by omega, show r00.to.val ≤ run1.to.val by omega, hm2,
          hT.trans hT2, Or.inl ⟨show r00.to.val < run1.to.val by omega, fun h => hpr2.2 (hqs h)⟩⟩,
          show i10.val + 1 - run1.to.val < i10.val + 1 - run.to.val by omega, fun y hy => hy⟩
      · obtain ⟨rfl, s2, hfr2, hL2, hs2, hto2, hT2, hq2⟩ := hsp
        dsimp only at hfr2 hL2 hs2 hto2 hT2 hq2
        apply (WP.spec_ok _).mpr
        simp only [Steps]
        show FlPost I ocap B E base inp i9 i10 Z lit dist f σ s0 m0 r00 _
        unfold FlPost; dsimp only
        exact ⟨p1, s2, s2.bits + 8 * I.size + 1, hLP1, hs1, he1, hfr2, by omega, by omega,
          by unfold Fuel; omega, fun h => hq2 (hqs h), Or.inr (Or.inl ⟨rfl, rfl, by omega, hT.trans hT2⟩)⟩
    · obtain ⟨⟨s', hs'⟩, h1, h2, herr⟩ := hsp
      dsimp only at h1 h2 herr
      apply (WP.spec_ok _).mpr
      simp only [Steps]
      show FlPost I ocap B E base inp i9 i10 Z lit dist f σ s0 m0 r00 _
      unfold FlPost; dsimp only
      exact ⟨⟨s', hT.trans hs'⟩, by omega, h2, fun h => herr (hqs h), hs1, he1, p1, rfl⟩

theorem fast_loop_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat) (r00 : inflate.Run)
    (out : output.Output) (hr0 : r00.at.val = 0) (h16 : 16 ≤ inp.length) (hroom : r00.to.val < en.val)
    (hinp : inp.length + 16 ≤ Usize.max)
    (back : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8) (p : huffman.Pairs) (v : alloc.vec.Vec Std.U8)
    (i9 at0 i10 : Std.Usize) (run : inflate.Run) (pa : Option Std.Usize)
    (hx : FlInv I ocap B E base inp st en Z lit dist f σ s0 m0 r00 (back, p, v, i9, at0, i10, run, pa)) :
    inflate.Inflate.fast_loop out back σ.wrapper σ.mode σ.hold σ.bits σ.flags σ.last σ.length σ.distance
      σ.check σ.produced σ.block_start σ.after_long σ.counts σ.have σ.lengths σ.fixed σ.literals
      σ.distances p inp v i9 at0 i10 run pa ⦃ y => FlPost I ocap B E base inp st en Z lit dist f σ s0 m0 r00 y ⦄ := by
  unfold inflate.Inflate.fast_loop
  apply loop_run _ (fun x : FlTup => en.val + 1 - x.2.2.2.2.2.2.1.to.val)
    (FlInv I ocap B E base inp st en Z lit dist f σ s0 m0 r00)
    (fun _ y => FlPost I ocap B E base inp st en Z lit dist f σ s0 m0 r00 y) _ _ hx
  rintro ⟨back1, p1, v1, j9, at1, j10, run1, pa1⟩ hx1
  exact fl_body I base inp st en Z lit dist f σ s0 m0 r00 out hr0 h16 hroom hinp back1 p1 v1 j9 at1 j10 run1 pa1 hx1

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Backward functions that hand the output's bytes back as given -/

theorem bind_eq_ok' {α β : Type} {m : Result α} {k : α → Result β} {x : β} (h : Std.bind m k = ok x) :
    ∃ y, m = ok y ∧ k y = ok x := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k' => simp at h
  | div => simp at h

theorem uncurry_eta' {α β γ : Type} (f : α → β → γ) (x : α × β) : uncurry f x = f x.1 x.2 := by
  cases x; rfl

/-- A backward function that hands the bytes back as given. -/
abbrev BackOK (bk : output.Output → output.Output) : Prop := ∀ o, (bk o).bytes = o.bytes

set_option hygiene false in
/-- Walks a computation that returned `ok x` down to the value it returned, keeping each call's
equation, then closes a goal about the backward function from the calls' own. -/
macro "inv_ok" : tactic => `(tactic| repeat (first
  | ((try dsimp only at h); (try simp only [Result.ok.injEq] at h); subst h; (try simp only [BackSteps]); intro o; simp [*])
  | (split at h)
  | (simp only [uncurry_eta'] at h)
  | (obtain ⟨_, hy, h⟩ := bind_eq_ok' h; (try have := ready_back _ _ _ hy); (try have := push_back _ _ _ hy);
      (try have := copy_back_back _ _ _ _ hy); (try have := extend_back _ _ _ hy);
      (try have := tail_mode_back _ _ _ _ _ hy))))

theorem ready_back (self : output.Output) (n : Std.Usize) (x : output.Output × (output.Output → output.Output))
    (h : output.Output.ready self n = ok x) : BackOK x.2 := by
  unfold output.Output.ready at h
  inv_ok

theorem push_back (self : output.Output) (b : Std.U8) (x : output.Output × (output.Output → output.Output))
    (h : output.Output.push self b = ok x) : BackOK x.2 := by
  unfold output.Output.push at h
  inv_ok

theorem copy_back_back (self : output.Output) (d n : Std.Usize) (x : output.Output × (output.Output → output.Output))
    (h : output.Output.copy_back self d n = ok x) : BackOK x.2 := by
  unfold output.Output.copy_back at h
  inv_ok

theorem extend_back (self : output.Output) (b : Slice Std.U8) (x : output.Output × (output.Output → output.Output))
    (h : output.Output.extend self b = ok x) : BackOK x.2 := by
  unfold output.Output.extend at h
  inv_ok

theorem tail_mode_back (self : inflate.Inflate) (input : Slice Std.U8) (out : output.Output) (run : inflate.Run)
    x (h : inflate.Inflate.tail_mode self input out run = ok x) : BackOK x.2.2.2.1 := by
  unfold inflate.Inflate.tail_mode at h
  inv_ok

theorem literal_back (self : inflate.Inflate) (b : Std.U8) (out : output.Output) x
    (h : inflate.Inflate.literal self b out = ok x) : BackOK x.2.2.2 := by
  unfold inflate.Inflate.literal at h
  inv_ok

theorem copy_bk (self : inflate.Inflate) (input : Slice Std.U8) (out : output.Output) x
    (h : inflate.Inflate.copy self input out = ok x) : BackOK x.2.2.2.2 := by
  unfold inflate.Inflate.copy at h
  inv_ok

theorem copy_match_bk (self : inflate.Inflate) (out : output.Output) x
    (h : inflate.Inflate.copy_match self out = ok x) : BackOK x.2.2.2 := by
  unfold inflate.Inflate.copy_match at h
  inv_ok

/-- A round of the fast loop keeps the backward function the identity on the bytes. -/
def BackSteps {α β : Type} (f : α → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8)
    (g : β → output.Output → output.Output) (c : ControlFlow α β) : Prop :=
  match c with
  | .cont x => ∀ v, f x v = v
  | .done y => BackOK (g y)

theorem fl_body_back (out : output.Output) (w : Wrapper) (m : inflate.Mode) (i : Std.U64)
    (i1 : Std.U32) (i2 : Std.U16) (b : Bool) (i3 i4 i5 : Std.U32) (i6 : Std.U64) (i7 : Std.U32) (b1 : Bool)
    (c : inflate.Counts) (i8 : Std.U16) (a : Array Std.U8 320#usize) (b2 : Bool) (h0 h1 : huffman.Huffman)
    (input : Slice Std.U8) (back : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8) (p : huffman.Pairs)
    (v : alloc.vec.Vec Std.U8) (i9 start i10 : Std.Usize) (run : inflate.Run) (pa : Option Std.Usize)
    (hb : ∀ v, back v = v) x
    (h : inflate.Inflate.fast_loop.body out w m i i1 i2 b i3 i4 i5 i6 i7 b1 c i8 a b2 h0 h1 input back p v i9
      start i10 run pa = ok x) :
    BackSteps (fun x : FlTup => x.1) (fun y : FlRes => y.2.2.2.2) x := by
  unfold inflate.Inflate.fast_loop.body at h
  inv_ok

theorem spec_and_ok {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (hq : ∀ x, m = ok x → Q x) :
    m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨x, hx, hp⟩ := ok_of_spec h
  rw [hx]; exact (WP.spec_ok _).mpr ⟨hp, hq x hx⟩

/-- `fast_loop_spec`, and the loop's backward function hands the bytes back as given. -/
theorem fast_loop_back_spec (I : ByteArray) (base : Nat) (inp : Slice Std.U8) (st en : Std.Usize) (Z : Int)
    (lit dist : Code) (f : Unit → M Unit) (σ : inflate.Inflate) (s0 : St) (m0 : Nat) (r00 : inflate.Run)
    (out : output.Output) (hr0 : r00.at.val = 0) (h16 : 16 ≤ inp.length) (hroom : r00.to.val < en.val)
    (hinp : inp.length + 16 ≤ Usize.max)
    (back : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8) (p : huffman.Pairs) (v : alloc.vec.Vec Std.U8)
    (i9 at0 i10 : Std.Usize) (run : inflate.Run) (pa : Option Std.Usize)
    (hx : FlInv I ocap B E base inp st en Z lit dist f σ s0 m0 r00 (back, p, v, i9, at0, i10, run, pa))
    (hb : ∀ v, back v = v) :
    inflate.Inflate.fast_loop out back σ.wrapper σ.mode σ.hold σ.bits σ.flags σ.last σ.length σ.distance
      σ.check σ.produced σ.block_start σ.after_long σ.counts σ.have σ.lengths σ.fixed σ.literals
      σ.distances p inp v i9 at0 i10 run pa ⦃ y =>
        FlPost I ocap B E base inp st en Z lit dist f σ s0 m0 r00 y ∧ BackOK y.2.2.2.2 ⦄ := by
  unfold inflate.Inflate.fast_loop
  apply loop_run _ (fun x : FlTup => en.val + 1 - x.2.2.2.2.2.2.1.to.val)
    (fun x => FlInv I ocap B E base inp st en Z lit dist f σ s0 m0 r00 x ∧ ∀ v, x.1 v = v)
    (fun _ y => FlPost I ocap B E base inp st en Z lit dist f σ s0 m0 r00 y ∧ BackOK y.2.2.2.2) _ _ ⟨hx, hb⟩
  rintro ⟨back1, p1, v1, j9, at1, j10, run1, pa1⟩ ⟨hx1, hb1⟩
  apply WP.spec_mono (spec_and_ok
    (fl_body I base inp st en Z lit dist f σ s0 m0 r00 out hr0 h16 hroom hinp back1 p1 v1 j9 at1 j10 run1 pa1 hx1)
    (fun c hc => fl_body_back out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ back1 p1 v1 j9 at1 j10 run1 pa1 hb1 c hc))
  rintro c ⟨hS, hB⟩
  cases c with
  | done y => exact ⟨hS, hB⟩
  | cont x' => exact ⟨⟨hS.1, hB⟩, hS.2.1, fun y hy => hy⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The fast path as one step of the decoder -/

/-- Fewer than eight bits are held, or the literal code needs more bits than are held: the slow
path waited inside a code. -/
def LoSym (σ : inflate.Inflate) : Prop :=
  σ.bits.val < 8 ∨ σ.literals.decode σ.hold σ.bits = ok .More

theorem qp_init (I : ByteArray) (P c : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8) (lit dist : Code)
    (hl : Lits σ lit dist) (hrd : Rd I P c σ.hold σ.bits inp) (hlo : LoSym σ) : Qp I lit c P := by
  have hat := hrd.at_
  rcases hlo with h | h
  · left; omega
  · obtain ⟨hb, -, hll, -, ⟨-, hcov⟩, -⟩ := hl
    rw [hb.2.1 σ.hold σ.bits (fun h => by cases h)] at h
    have hD : decodedOf lit σ.hold.val σ.bits.val = .More := by
      simpa using h
    rw [hrd.held, ← bitsAt_mod I P σ.bits.val (σ.bits.val + max lit.longest 1) (by omega), decodedOf_mod,
      bitsAt_mod I P _ _ (by omega)] at hD
    split at hD
    · rename_i sym len hf
      split at hD
      · cases hD
      · rename_i hlt
        have hl15 := find_len_le lit _ _ _ hf
        right
        exact ⟨sym, len, find_bits lit I P _ 15 sym len hf hl15 (by omega), by omega⟩
    · rename_i hf
      split at hD
      · cases hD
      · rename_i hlt
        rcases hcov with h1 | hall
        · left; omega
        · obtain ⟨s', l', h'⟩ := hall (bitsAt I P (max lit.longest 1))
          rw [hf] at h'; cases h'

theorem lits_congr (σ σ' : inflate.Inflate) (lit dist : Code) (h : Lits σ lit dist)
    (hl : σ'.literals = σ.literals) (hd : σ'.distances = σ.distances) (hp : σ'.pairs = σ.pairs) :
    Lits σ' lit dist := by
  unfold Lits at h ⊢; rw [hl, hd, hp]; exact h

theorem usize_try_u64 (x : Std.U64) :
    ∃ r y, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok r ∧
      core.result.Result.unwrap_or r core.num.Usize.MAX = y ∧
      (y.val = x.val ∨ (Usize.max < x.val ∧ y.val = Usize.max)) := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  by_cases hx : x.val ≤ UScalar.max .Usize
  · rw [if_pos hx]
    refine ⟨_, _, rfl, rfl, Or.inl ?_⟩
    simp only [core.result.Result.unwrap_or]
    rw [UScalar.cast_val_eq]
    rw [UScalar.max_USize_eq] at hx
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      rw [Usize.max_def]; simp only [UScalarTy.numBits, Usize.numBits]; have := Nat.two_pow_pos System.Platform.numBits; omega
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg hx]
    refine ⟨_, _, rfl, rfl, Or.inr ⟨by rw [UScalar.max_USize_eq] at hx; omega, ?_⟩⟩
    simp [core.result.Result.unwrap_or, core.num.Usize.MAX]

theorem outRel_prod (o : output.Output) (p p' : Std.U64) (O : ByteArray) (h : OutRel ocap B E o p O)
    (hp : p'.val = O.size) : OutRel ocap B E o p' O :=
  ⟨h.sa, h.ae, h.al, h.em, h.lm, hp, h.win, h.pr, h.cp, h.suf, h.ab, h.en, h.st⟩

theorem sat_sub_val (x y : Std.Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  show (BitVec.ofNat _ (max 0 (x.val - y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  have : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem pairs_at_ok (b : Bool) (a sh : Std.Usize) (h : a.val + 8192 ≤ Usize.max) :
    core.bool.Bool.then inflate.Inflate.fast.closure.Insts.CoreOpsFunctionFnOnceTupleUsize b (a, sh)
      ⦃ _ => True ⦄ := by
  cases b
  · simp [core.bool.Bool.then]
  · simp only [core.bool.Bool.then, if_true]
    apply WP.spec_bind (m := inflate.Inflate.fast.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once (a, sh) ())
      (Pₘ := fun _ => True)
    · unfold inflate.Inflate.fast.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once
      simp only [lift, bind_ok, inflate.PAIRS_AFTER_BYTES]
      have hv := sat_sub_val 8192#usize sh
      have hv' : (core.num.Usize.saturating_sub 8192#usize sh).val ≤ 8192 := by rw [hv]; simp
      have := UScalar.add_spec (x := a) (y := core.num.Usize.saturating_sub 8192#usize sh) (by scalar_tac)
      exact WP.spec_mono this (fun _ _ => trivial)
    · intro _ _; exact (WP.spec_ok _).mpr trivial

/-- On an error, the output a step hands back still ends where the room ends and lies within it. -/
def ErrOut (out : output.Output) (r : core.result.Result inflate.Step Error × inflate.Inflate × Slice Std.U8 ×
    output.Output × (output.Output → output.Output)) : Prop :=
  ∀ e, r.1 = .Err e → r.2.2.2.1.end = out.end ∧ r.2.2.2.1.at.val ≤ out.end.val

theorem after_next (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat) (σ : inflate.Inflate)
    (out : output.Output) (s : St) (md : inflate.Mode) (σ' : inflate.Inflate) (inp' : Slice Std.U8)
    (out' : output.Output) (hmd : md ≠ .Check)
    (H : ∃ s', InvS I ocap B E Kd T C { σ' with mode := md } inp' out' s' ∧
      μ I { σ' with mode := md } out' s' < μ I σ out s) :
    After I ocap B E Kd T C σ out s (.Ok (.Next md)) σ' inp' out' := by
  cases md <;> first | exact absurd rfl hmd | exact H

theorem fast_sim (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s) (hm : σ.mode = .Symbol) (h16 : 16 ≤ inp.length)
    (hroom : out.at.val < out.end.val) (hinp : inp.length + 16 ≤ Usize.max) :
    inflate.Inflate.fast σ inp out ⦃ r =>
      (After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2.1 r.2.2.2.1 ∧ BackOK r.2.2.2.2) ∧ ErrOut out r ⦄ := by
  have hlo : LoSym σ := by
    rcases h.lo with h' | h'
    · exact Or.inl h'
    · simp only [hm] at h'; exact Or.inr h'
  have hmode := h.mode
  simp only [ModeInv, hm] at hmode
  obtain ⟨n, lit, dist, m, hn, hfm, hl, hT⟩ := hmode
  have hrd := h.rd
  have hout := h.out
  have hbits := h.bits
  have hlen := h.len
  have hfits := h.fits
  have hat := hrd.at_
  have hae := hout.ae
  have hem := hout.em
  have hprod := hout.prod
  have hpr := hout.pr
  have hwin := hout.win
  have hq0 : Qp I lit (C - inp.length) s.bits := qp_init I s.bits (C - inp.length) σ inp lit dist hl hrd hlo
  unfold inflate.Inflate.fast
  rw [show massert (σ.bits < core.num.U64.BITS) = ok () from (massert_ok _).mpr (by
    rw [UScalar.lt_equiv]; show σ.bits.val < 64; omega), bind_ok]
  step as ⟨i, hi⟩
  have hi0 : i = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hi, hrd.held, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (bitsAt_lt _ _ _)]; rfl
  rw [show massert (i = 0#u64) = ok () from (massert_ok _).mpr hi0, bind_ok]
  obtain ⟨r, y, hr, hy, hyv⟩ := usize_try_u64 σ.produced
  rw [hr, bind_ok]
  simp only [lift, hy, bind_ok]
  apply WP.spec_bind (show (if σ.after_long = true then ok inflate.PAIRS_AFTER_BYTES
      else inflate.Inflate.block_shown σ) ⦃ _ => True ⦄ by
    split
    · exact (WP.spec_ok _).mpr trivial
    · exact block_shown_spec σ)
  intro shown _
  simp only [huffman.Pairs.impl.due, bind_ok]
  apply WP.spec_bind (pairs_at_ok σ.pairs.due out.at shown (by omega))
  intro pa _
  have hsv := sat_sub_val out.at y
  have hUm : out.at.val ≤ Usize.max := by omega
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  have hFR : FR I ocap B E (C - inp.length) inp out.start out.end ((out.at.val : Int) - s.out.size)
      out.bytes.slice
        { hold := σ.hold, bits := σ.bits, «at» := 0#usize, «to» := out.«at», stop := 0#usize,
          floor := core.num.Usize.saturating_sub out.at y } s := by
    refine ⟨⟨σ.bits.val, ⟨hrd.held, le_refl _, by omega, ?_, ?_, hrd.fits, hrd.bytes⟩⟩, by show σ.bits.val < 64; omega,
      by show (0#usize : Std.Usize).val ≤ _; rw [hz]; omega,
      outRel_prod _ σ.produced _ s.out hout (u64_ofNat_val _ (by omega)),
      by show (core.num.Usize.saturating_sub out.at y).val ≤ out.at.val; rw [hsv]; omega, ?_, rfl⟩
    · show s.bits + σ.bits.val = 8 * (C - inp.length + (0#usize : Std.Usize).val); rw [hz]; omega
    · show s.bits + σ.bits.val ≤ 8 * I.size; omega
    · intro d hd
      show d ≤ out.at.val - (core.num.Usize.saturating_sub out.at y).val ↔ d ≤ s.out.size
      rw [hsv]
      rcases Nat.le_total s.out.size 32768 with hh | hh
      · rw [Nat.min_eq_left hh] at hwin
        rcases hyv with hyv | ⟨h1, h2⟩ <;> constructor <;> intro <;> omega
      · rw [Nat.min_eq_right hh] at hwin
        rcases hyv with hyv | ⟨h1, h2⟩ <;> constructor <;> intro <;> omega
  apply WP.spec_bind (fast_loop_back_spec I (C - inp.length) inp out.start out.end
    ((out.at.val : Int) - s.out.size) lit dist (Aft σ n) σ s m _ out hz h16 hroom hinp (fun v => v)
    σ.pairs out.bytes out.start out.at out.end _ pa
    ⟨rfl, rfl, ⟨hl, h.fixed⟩, s, m, hFR, le_refl _, le_refl _, hfm, rfl, Or.inr ⟨rfl, rfl⟩⟩ (fun _ => rfl))
  rintro ⟨self1, out1, run, res, back⟩ ⟨hfl, hbk⟩
  unfold FlPost at hfl
  have key : out.at.val ≤ run.to.val ∧ run.to.val ≤ out.end.val ∧ self1.produced = σ.produced ∧
      run.bits.val / 8 ≤ run.at.val := by
    rcases res with md | e
    · dsimp only at hfl
      obtain ⟨p, s1, m1, hLP, hst1, hen1, hfr1, hto1, hs1, hm1, hq1, hcase⟩ := hfl
      obtain ⟨R1, hR1⟩ := hfr1.rd
      have hpos := hR1.pos
      have hq := hq1 hq0
      have hae1 := hfr1.out.ae
      simp only [outAt] at hae1
      refine ⟨hto1, hae1, ?_, by omega⟩
      rcases hcase with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1]
    · dsimp only at hfl
      obtain ⟨-, hto1, hte1, herr, -, -, p, rfl⟩ := hfl
      obtain ⟨P, R, hR, hq⟩ := herr hq0
      have hpos := hR.pos
      exact ⟨hto1, hte1, rfl, by omega⟩
  obtain ⟨hk1, hk2, hk3, hk4⟩ := key
  step as ⟨unread, hun⟩
  step as ⟨i2, hi2⟩
  apply WP.spec_bind (u64_try_from_spec i2)
  rintro r1 ⟨x3, rfl, hx3⟩
  simp only [lift, core.result.Result.unwrap_or, bind_ok]
  have hp4 : self1.produced.val + x3.val < 2 ^ 63 := by rw [hk3]; omega
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hi6' : i6.val = run.bits.val % 8 := by omega
  have hi7' : i7.val = 2 ^ i6.val := by
    rw [hi7, Nat.shiftLeft_eq, Nat.one_mul]
    apply Nat.mod_eq_of_lt
    have : 2 ^ i6.val < 2 ^ 8 := Nat.pow_lt_pow_right (by omega) (by omega)
    exact lt_trans this (by simp [U64.size, U64.numBits])
  have hpos7 : 1 ≤ i7.val := by rw [hi7']; exact Nat.one_le_two_pow
  step as ⟨i8, hi8⟩
  try simp only [lift, bind_ok]
  rw [show massert (i6 < 8#u32) = ok () from (massert_ok _).mpr (by
    rw [UScalar.lt_equiv]; show i6.val < 8; omega), bind_ok]
  apply WP.spec_bind (index_spec unread)
  intro i10 hi10
  step as ⟨i11, hi11⟩
  have hmask : (run.hold &&& i8).val = run.hold.val % 2 ^ i6.val := by
    rw [UScalar.val_and, hi8, hi7', Nat.and_two_pow_sub_one_eq_mod]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rcases res with md | e
  · dsimp only at hfl
    obtain ⟨p, s1, m1, hLP, hst1, hen1, hfr1, hto1, hs1, hm1, hq1, hcase⟩ := hfl
    have hatl := hfr1.atl
    obtain ⟨R1, hR1⟩ := hfr1.rd
    have hpos := hR1.pos
    have hq := hq1 hq0
    rw [if_pos (by show i11.val ≤ inp.length; omega)]
    simp only [bind_ok, unwrap_default_some, core.result.Result.map,
      P.Insts.CoreOpsFunctionFnOnceTupleModeStep, P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
      inflate.Step.Next.constructor, bind_tc_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨?_, hbk, fun _ he => by simp at he⟩
    have hsf : self1.fixed = σ.fixed ∧ self1.literals = σ.literals ∧ self1.distances = σ.distances ∧
        self1.pairs = p ∧ self1.last = σ.last ∧ Ck Kd self1 := by
      rcases hcase with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, h.ck⟩
    have hdz := hfr1.dz
    have hinb := hR1.inb
    have hle := hR1.le
    have hdl : (inp.drop i11).length = inp.length - i11.val := by simp [Slice.drop, Slice.length]
    have hdv : (inp.drop i11).val = inp.val.drop i11.val := by simp [Slice.drop]
    obtain ⟨b1, st1, at1, en1⟩ := out1
    dsimp only at hst1 hen1 hfr1
    subst hst1 hen1
    have hcommon : ∀ md' : inflate.Mode,
        ModeInv I ocap T { self1 with hold := run.hold &&& i8, bits := i6, produced := i4, mode := md' } s1 →
        InvS I ocap B E Kd T C { self1 with hold := run.hold &&& i8, bits := i6, produced := i4, mode := md' }
          (inp.drop i11) { bytes := b1, start := out.start, «at» := run.to, «end» := out.end } s1 := by
      intro md' hmi
      refine ⟨by rw [hdl]; omega, hfits, ⟨?_, ?_, by rw [hdl]; omega, fun j hj => ?_⟩, by show i6.val < 32; omega,
        outRel_prod _ _ i4 _ hfr1.out (by rw [hi4, hk3, hx3, hi2, hprod]; omega), fun hf => ?_, hmi,
        Or.inl (by show i6.val < 8; omega), hsf.2.2.2.2.2⟩
      · show s1.bits + i6.val = 8 * (C - (inp.drop i11).length)
        rw [hdl]; omega
      · show (run.hold &&& i8).val = bitsAt I s1.bits i6.val
        rw [hmask, hR1.held, bitsAt_mod I s1.bits i6.val R1 (by omega)]
      · rw [hdl] at hj
        rw [hdv, List.getElem!_drop, hR1.bytes (i11.val + j) (by omega)]
        congr 2; rw [hdl]; omega
      · have hf' : σ.fixed = true := by rw [← hsf.1]; exact hf
        exact lits_congr _ _ _ _ (hLP.2 hf') hsf.2.1 hsf.2.2.1 hsf.2.2.2.1
    have hlits : Lits { self1 with hold := run.hold &&& i8, bits := i6, produced := i4 } lit dist :=
      lits_congr _ _ _ _ hLP.1 hsf.2.1 hsf.2.2.1 hsf.2.2.2.1
    have hμ0 : μ I σ out s = 3 * (8 * I.size - s.bits) + 3 * (out.end.val - out.at.val) := by
      unfold μ; rw [hm]; simp [rank]
    have hFn : Fuel I n s1 := by unfold Fuel at hn ⊢; omega
    rcases hcase with ⟨rfl, hself, hprog, hT1⟩ | ⟨rfl, hself, hprog, hT1⟩ |
      ⟨rfl, hself, hL1, hL2, hD1, hD2, hprog, hdo, hT1⟩
    · subst hself
      refine after_next I T C σ out s _ _ _ _ (by intro h; cases h) ⟨s1, hcommon _ ⟨n, lit, dist, m1, hFn, hm1, hlits,
        hT.trans hT1⟩, ?_⟩
      rw [hμ0]; unfold μ; simp only [rank]; omega
    · subst hself
      refine after_next I T C σ out s _ _ _ _ (by intro h; cases h) ⟨s1, hcommon _ ⟨n, hFn, hT.trans hT1⟩, ?_⟩
      rw [hμ0]; unfold μ; simp only [rank]; omega
    · refine after_next I T C σ out s _ _ _ _ (by intro h; cases h) ⟨s1, hcommon _ ?_, ?_⟩
      · show ∃ n lit dist m, Fuel I n s1 ∧ Fuel I m s1 ∧ Lits _ lit dist ∧ 1 ≤ self1.length.val ∧
          self1.length.val ≤ 258 ∧ 1 ≤ self1.distance.val ∧ self1.distance.val ≤ 32768 ∧ T = _
        refine ⟨n, lit, dist, m1, hFn, hm1, hlits, hL1, hL2, hD1, hD2, ?_⟩
        rw [hT, hT1]
        have hlast := hsf.2.2.2.2
        simp only [Sym, Aft, hlast]
      · rw [hμ0]; unfold μ; simp only [rank]; omega
  · dsimp only at hfl
    obtain ⟨⟨s', hs'⟩, -, hte, -, -, hen1, -⟩ := hfl
    split <;> simp only [bind_ok, unwrap_default_some, core.result.Result.map,
      core.option.Option.unwrap_or_default, Shared0Slice.Insts.CoreDefaultDefault.default, bind_tc_ok] <;>
      exact (WP.spec_ok _).mpr ⟨(show ∃ s', T = .error (errF e) s' from ⟨s', hT.trans hs'⟩), hbk,
        fun _ _ => ⟨hen1, hte⟩⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

set_option maxHeartbeats 1000000 in
theorem copy_match_err (self : inflate.Inflate) (out : output.Output) x
    (h : inflate.Inflate.copy_match self out = ok x) : ∀ e, x.1 = .Err e → x.2.2.1 = out := by
  unfold inflate.Inflate.copy_match at h
  repeat (first
    | ((try dsimp only at h); (try simp only [Result.ok.injEq] at h); subst h; intro e he; first | rfl | cases he)
    | (split at h)
    | (simp only [uncurry_eta'] at h)
    | (obtain ⟨_, hy, h⟩ := bind_eq_ok' h))

/-- One step of the decoder, fast path included: each step keeps the relation and lowers the
measure `μ`, or stops where the specification stops, or waits for input or room. -/
theorem step_spec (I : ByteArray) (T : EStateM.Result Fault St Unit) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St)
    (h : InvS I ocap B E Kd T C σ inp out s)
    (hinp : inp.length + 16 ≤ Usize.max) :
    inflate.Inflate.step σ inp out ⦃ r =>
      After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2.1 r.2.2.2.1 ∧ BackOK r.2.2.2.2 ∧ ErrOut out r ⦄ := by
  have hmode := h.mode
  have hae0 := h.out.ae
  unfold inflate.Inflate.step
  cases hm : σ.mode <;> simp only [ModeInv, hm] at hmode <;> simp only []
  all_goals first
    | exact hmode.elim
    | skip
  case Block =>
    apply WP.spec_bind (block_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case Stored =>
    apply WP.spec_bind (stored_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case Copy =>
    apply WP.spec_bind (spec_and_ok (copy_sim I T C σ inp out s h hm) (fun x hx => copy_bk _ _ _ x hx))
    rintro ⟨r, σ', inp', out', bk⟩ ⟨hA, hB⟩
    exact (WP.spec_ok _).mpr ⟨hA, fun o => hB o, fun _ he => by simp at he⟩
  case Table =>
    apply WP.spec_bind (table_hdr_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case CodeLengthCodes =>
    apply WP.spec_bind (clc_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case CodeLengths =>
    apply WP.spec_bind (cl_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case Symbol =>
    have hsym : inflate.Inflate.symbol σ inp ⦃ r => After I ocap B E Kd T C σ out s r.1 r.2.1 r.2.2 out ⦄ :=
      symbol_sim I T C σ inp out s h hm
    have hF : inflate.FAST_INPUT_BYTES.val = 16 := by unfold inflate.FAST_INPUT_BYTES; rfl
    split
    · rename_i hge
      have hge' : 16 ≤ inp.length := by
        have : inflate.FAST_INPUT_BYTES.val ≤ inp.len.val := hge
        rw [hF] at this; simpa [Slice.len] using this
      have hae := h.out.ae
      apply WP.spec_bind (room_spec out hae)
      intro i1 hi1
      split
      · rename_i hne
        have hlt : out.at.val < out.end.val := by
          have : i1 ≠ 0#usize := by simpa using hne
          have : i1.val ≠ 0 := fun h0 => this (UScalar.eq_of_val_eq (by rw [h0]; rfl))
          omega
        apply WP.spec_bind (fast_sim I T C σ inp out s h hm hge' hlt hinp)
        rintro ⟨r, σ', inp', out', bk⟩ ⟨⟨hA, hB⟩, hC⟩
        exact (WP.spec_ok _).mpr ⟨hA, fun o => hB o, hC⟩
      · apply WP.spec_bind hsym; rintro ⟨r, σ', inp'⟩ hA
        exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
    · apply WP.spec_bind hsym; rintro ⟨r, σ', inp'⟩ hA
      exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case Literal b =>
    apply WP.spec_bind (spec_and_ok (literal_sim I T C σ inp out s b h hm) (fun x hx => literal_back _ _ _ x hx))
    rintro ⟨r, σ', out', bk⟩ ⟨hA, hB⟩
    exact (WP.spec_ok _).mpr ⟨hA, fun o => hB o, fun _ he => by simp at he⟩
  case LengthExtra e =>
    apply WP.spec_bind (lengthExtra_sim I T C σ inp out s e h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case Distance =>
    apply WP.spec_bind (distance_sim I T C σ inp out s h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case DistanceExtra e =>
    apply WP.spec_bind (distanceExtra_sim I T C σ inp out s e h hm); rintro ⟨r, σ', inp'⟩ hA
    exact (WP.spec_ok _).mpr ⟨hA, fun _ => rfl, fun _ _ => ⟨rfl, hae0⟩⟩
  case Match =>
    apply WP.spec_bind (spec_and_ok (match_sim I T C σ inp out s h hm)
      (fun x hx => And.intro (copy_match_bk _ _ x hx) (copy_match_err _ _ x hx)))
    rintro ⟨r, σ', out', bk⟩ ⟨hA, hB, hC⟩
    exact (WP.spec_ok _).mpr ⟨hA, fun o => hB o, fun e he => by rw [hC e he]; exact ⟨rfl, hae0⟩⟩

end inflate_decoder
