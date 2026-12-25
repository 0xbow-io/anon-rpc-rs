/-
One sequence of src/lib.rs's sequences section against RFC 8878 sections 3.1.1.3.2 and 3.1.1.5:
the table words (`Entry::unpack`, `entry`), the bit reads (`Stream::peek`, `Stream::skip`,
`field`, `refill`), the repeat offsets (`distance`), and `decode_sequence`, which reads
`spec.readSequence` and resolves `spec.repeatOffset` whenever the bits it reads lie in the frame.
-/
module
public import ZstdDecoder.Proofs.SeqTables
public import ZstdDecoder.Spec.Sequences
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

theorem u64_le_bytes (x : Std.U64) :
    (core.num.U64.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
  have := core.num.U64.to_le_bytes.step_spec x
  simpa [lift, WP.spec_ok] using this

theorem u64_byte (x : Std.U64) (k : Nat) (hk : k < 8) :
    ((core.num.U64.to_le_bytes x).val[k]!).val = x.val / 2 ^ (8 * k) % 256 := by
  rw [u64_le_bytes]
  have hx := x.hBounds
  repeat rw [BitVec.toLEBytes, if_pos (by omega)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;>
  simp only [List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] <;>
  show BitVec.toNat _ = x.bv.toNat / _ % _ <;>
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;>
  omega

/-- A table word as `Entry::unpack` splits it: the code's Baseline in bits 0..32, the next state's
Baseline in bits 32..48, the state's Number_of_Bits in bits 48..56, the code's extra bits above. -/
def Unpacked (w : Nat) (e : Entry) : Prop :=
  e.base.val = w % 2 ^ 32 ∧ e.next.val = w / 2 ^ 32 % 2 ^ 16 ∧ e.bits.val = w / 2 ^ 48 % 256 ∧
    e.extra.val = w / 2 ^ 56 % 256

theorem unpack_spec (w : Std.U64) : Entry.unpack w ⦃ e => Unpacked w.val e ⦄ := by
  unfold Entry.unpack
  simp only [lift, bind_ok]
  have hl : (core.num.U64.to_le_bytes w).val.length = 8 := (core.num.U64.to_le_bytes w).property
  step as ⟨b4, hb4⟩
  step as ⟨b5, hb5⟩
  step as ⟨b6, hb6⟩
  step as ⟨b7, hb7⟩
  step with low_val as ⟨i, hi⟩
  simp only [WP.spec_ok, Unpacked]
  have e4 := u64_byte w 4 (by omega)
  have e5 := u64_byte w 5 (by omega)
  have e6 := u64_byte w 6 (by omega)
  have e7 := u64_byte w 7 (by omega)
  rw [getElem!_pos _ _ (by omega)] at e4 e5 e6 e7
  have h4 : b4.val = w.val / 2 ^ 32 % 256 := by rw [hb4]; exact e4
  have h5 : b5.val = w.val / 2 ^ 40 % 256 := by rw [hb5]; exact e5
  have h6 : b6.val = w.val / 2 ^ 48 % 256 := by rw [hb6]; exact e6
  have h7 : b7.val = w.val / 2 ^ 56 % 256 := by rw [hb7]; exact e7
  refine ⟨hi, ?_, h6, h7⟩
  have hv : (core.num.U16.from_le_bytes (Array.make 2#usize [b4, b5])).val = b4.val + 256 * b5.val := by
    simp only [core.num.U16.from_le_bytes, UScalar.val, BitVec.toNat_cast]
    rw [fromLEBytes_toNat]
    simp [leBits, Array.make]
  rw [hv, h4, h5]
  have := w.hBounds
  omega

theorem entry_spec (entries : Std.Array Std.U64 2048#usize) (state : Std.U32) :
    entry entries state ⦃ e => Unpacked (entries.val[state.val % 2048]!).val e ⦄ := by
  unfold entry
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .Usize state).val = state.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
  step as ⟨i1, hi1, _⟩
  case hy => simp [STATE_BITS]; rcases System.Platform.numBits_eq with h | h <;> omega
  have hi1v : i1.val = 2048 := by
    rw [hi1, show STATE_BITS.val = 9 by simp [STATE_BITS], Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
  step as ⟨i2, hi2⟩
  have hl : entries.val.length = 2048 := entries.property
  step as ⟨w, hw⟩
  have hi2v : i2.val = state.val % 2048 := by rw [hi2, hc, hi1v]
  have hw' : (entries.val[state.val % 2048]!) = w := by
    rw [getElem!_pos _ _ (by omega), hw]; simp only [hi2v]
  rw [hw']
  exact unpack_spec w

/-- `field` reads the `n` bits just below the first `u` of a window shifted left by `a`. -/
theorem field_spec (B : Std.U64) (Y a : Nat) (hB : B.val = Y * 2 ^ a % 2 ^ 64) (u : Std.U32)
    (n : Std.U8) (hn : n.val ≤ 31) (hu : u.val < 64) (h : a + u.val + n.val ≤ 64) :
    field B u n ⦃ v => v.val = Y / 2 ^ (64 - a - u.val - n.val) % 2 ^ n.val ⦄ := by
  unfold field
  simp only [lift, bind_ok]
  have hn1 : (core.convert.num.FromU32U8.from n).val = n.val := by
    simp [core.convert.num.FromU32U8.from_val_eq]
  step as ⟨i, i_post, _⟩
  step as ⟨i1, i1_post, _⟩
  have h63 : (core.convert.num.FromU32U8.from n).val ≤ (63#u32 : Std.U32).val := by simp; omega
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post, _⟩
  step with low_val as ⟨i5, i5_post⟩
  have hY := top_bits Y (a + u.val) n.val (by omega)
  have hi4 : i4.val = Y / 2 ^ (64 - a - u.val - n.val) % 2 ^ n.val := by
    rw [i4_post, i1_post, i3_post, hn1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 1 + (63 - n.val) = 64 - n.val by omega, i_post,
      hB, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_mul_mod,
      Nat.mul_assoc, ← Nat.pow_add, hY, show 64 - (a + u.val) - n.val = 64 - a - u.val - n.val by omega]
  rw [i5_post, hi4]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- `Stream::peek` never fails, and at a position inside the frame it reads `peek_at`'s window. -/
theorem stream_peek_spec (st : Stream) :
    Stream.peek st ⦃ pk => pk.taken.val = 0 ∧ (64 ≤ st.at.val → st.at.val ≤ 8 * st.frame.length →
      st.at.val + 7 ≤ Usize.max → pk.bits.val =
        spec.le (nats st.frame.val) / 2 ^ (st.at.val + align st.at.val - 64) * 2 ^ align st.at.val
          % 2 ^ 64) ⦄ := by
  unfold Stream.peek
  simp only [lift, bind_ok]
  obtain ⟨hsm, hs32⟩ := usize_size_max
  generalize hw1 : core.num.Usize.wrapping_sub (core.num.Usize.wrapping_add st.at 7#usize) 64#usize = w1
  have hw1b : w1.val ≤ Usize.max := by scalar_tac
  step as ⟨first, hfirst⟩
  have hfb : first.val + 8 ≤ Usize.max := by rw [hfirst]; omega
  have hf0 : 64 ≤ st.at.val → st.at.val + 7 ≤ Usize.max → first.val = (st.at.val + 7 - 64) / 8 := by
    intro h1 h3
    have hwa : (core.num.Usize.wrapping_add st.at 7#usize).val = st.at.val + 7 := by
      rw [core.num.Usize.wrapping_add_val_eq]
      exact Nat.mod_eq_of_lt (by rw [show (7#usize : Std.Usize).val = 7 from rfl]; omega)
    have hws : w1.val = st.at.val + 7 - 64 := by
      rw [← hw1, core.num.Usize.wrapping_sub_val_eq, hwa]
      have : (64#usize : Std.Usize).val = 64 := rfl
      rw [this]
      rw [show st.at.val + 7 + (UScalar.size .Usize - 64) = (st.at.val + 7 - 64) + UScalar.size .Usize by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hfirst, hws]
  step as ⟨i2, hi2⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  have hcl : (8#usize : Std.Usize).val = 8 := rfl
  by_cases hin : first ≤ i2 ∧ i2 ≤ st.frame.length
  · rw [if_pos hin]
    simp only [bind_ok, core.option.Option.map_or,
      Stream.peek.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8U64.call_once,
      core.slice.Slice.first_chunk]
    have hlen : (8#usize : Std.Usize).val ≤ (Slice.from (st.frame.val.slice first.val i2.val)
        (by scalar_tac)).val.length := by
      simp [Slice.from_val, List.slice]; scalar_tac
    rw [dif_pos hlen]
    simp only [bind_ok, core.option.Option.expect]
    simp only [Result.ofOption, bind_ok, core.num.Usize.wrapping_neg]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5, _⟩
    · refine ⟨rfl, fun h1 h2 h3 => ?_⟩
      have hf := hf0 h1 h3
      have hs : i4.val = align st.at.val := by rw [hi4, wrapping_neg_mod8 st.at (by omega)]
      have h8 : 8 * first.val = st.at.val + align st.at.val - 64 := by
        rw [hf]; simp only [align]; omega
      rw [hi5, hs, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
        from_le_bytes_val]
      have hv : ∀ h1 h2, (Array.make 8#usize (List.take 8 (Slice.from
          (st.frame.val.slice first.val i2.val) h1).val) h2).val =
          (st.frame.val.drop first.val).take 8 := by
        intro _ _; simp [Array.make, Slice.from_val, List.slice, hi2]
      rw [hv, le_take, le_drop, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul,
        h8, Nat.mod_mul_mod]
  · rw [if_neg hin]
    simp only [bind_ok, core.option.Option.map_or, core.num.Usize.wrapping_neg]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5, _⟩
    refine ⟨rfl, fun h1 h2 h3 => absurd ⟨by scalar_tac, by have := hf0 h1 h3; scalar_tac⟩ hin⟩

/-- `field` reads the `n` bits below the top `u` of a window. -/
theorem field_val (B : Std.U64) (u : Std.U32) (n : Std.U8) (hn : n.val ≤ 31) (hu : u.val < 64)
    (h : u.val + n.val ≤ 64) :
    field B u n ⦃ v => v.val = B.val / 2 ^ (64 - u.val - n.val) % 2 ^ n.val ⦄ := by
  have := field_spec B B.val 0 (by simp) u n hn hu (by omega)
  simpa using this

/-- Bits below the top `u` of a window `Y` shifted left by `a`. -/
theorem window_bits (Y a u n : Nat) (h : a + u + n ≤ 64) :
    Y * 2 ^ a % 2 ^ 64 / 2 ^ (64 - u - n) % 2 ^ n = Y / 2 ^ (64 - a - u - n) % 2 ^ n := by
  have h1 := top_bits (Y * 2 ^ a % 2 ^ 64) u n (by omega)
  have h2 := top_bits Y (a + u) n (by omega)
  rw [← h1, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add, h2,
    show 64 - (a + u) - n = 64 - a - u - n by omega]

/-- A table word read as a `spec.Cell`. -/
def seqCell (w : Nat) : spec.Cell := ⟨w % 2 ^ 32, w / 2 ^ 56 % 256, w / 2 ^ 48 % 256, w / 2 ^ 32 % 2 ^ 16⟩

def triple (h : Std.Array Std.Usize 3#usize) : Nat × Nat × Nat :=
  ((h.val[0]!).val, (h.val[1]!).val, (h.val[2]!).val)

def Nonzero (h : Std.Array Std.Usize 3#usize) : Prop :=
  (h.val[0]!).val ≠ 0 ∧ (h.val[1]!).val ≠ 0 ∧ (h.val[2]!).val ≠ 0

theorem array3_val {α : Type} [Inhabited α] (h : Std.Array α 3#usize) :
    h.val = [h.val[0]!, h.val[1]!, h.val[2]!] := by
  have hl : h.val.length = 3 := h.property
  match hv : h.val, hl with
  | [a, b, c], _ => simp

/-- Section 3.1.1.5 for an Offset_Value of 2 or 3: `distance` picks the repeated offset. -/
theorem distance_spec (history : Std.Array Std.Usize 3#usize) (value : Std.Usize)
    (literals : Std.U32) (hv : value.val = 2 ∨ value.val = 3) (hn : Nonzero history) :
    distance history value literals ⦃ r =>
      match spec.repeatOffset value.val literals.val (triple history) with
      | some (off, h') => (∃ d : Std.Usize, r.1 = .Ok d ∧ d.val = off) ∧ triple r.2 = h' ∧ Nonzero r.2
      | none => (∃ e, r.1 = .Err e) ∧ r.2 = history ⦄ := by
  obtain ⟨n0, n1, n2⟩ := hn
  unfold distance
  have hl : history.val.length = 3 := history.property
  step as ⟨first, hfirst⟩
  step as ⟨second, hsecond⟩
  step as ⟨third, hthird⟩
  simp only [lift, bind_ok]
  have hb : (core.convert.num.FromUsizeBool.from (literals = 0#u32)).val =
      if literals.val = 0 then 1 else 0 := by
    by_cases h0 : literals.val = 0
    · have : literals = 0#u32 := by scalar_tac
      simp [this, core.convert.num.FromUsizeBool.from]
    · have : literals ≠ 0#u32 := by intro h; apply h0; rw [h]; rfl
      simp [this, core.convert.num.FromUsizeBool.from, h0]
  step as ⟨i1, hi1⟩
  case hmax => rw [hb]; split <;> scalar_tac
  have hf : first.val = (history.val[0]!).val := by rw [hfirst, getElem!_pos _ _ (by omega)]
  have hs : second.val = (history.val[1]!).val := by rw [hsecond, getElem!_pos _ _ (by omega)]
  have ht : third.val = (history.val[2]!).val := by rw [hthird, getElem!_pos _ _ (by omega)]
  have hT : triple history = (first.val, second.val, third.val) := by simp [triple, hf, hs, ht]
  have m0 : first.val ≠ 0 := by rw [hf]; exact n0
  have m1 : second.val ≠ 0 := by rw [hs]; exact n1
  have m2 : third.val ≠ 0 := by rw [ht]; exact n2
  have hw : (core.num.Usize.wrapping_sub first 1#usize).val = first.val - 1 := by
    rw [core.num.Usize.wrapping_sub_val_eq]
    have : (1#usize : Std.Usize).val = 1 := rfl
    have hlt : first.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact first.hBounds
    rw [this, show first.val + (UScalar.size .Usize - 1) = (first.val - 1) + UScalar.size .Usize by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h3 : third ≠ 0#usize := by intro h; apply m2; rw [h]; rfl
  rw [hT]
  by_cases hl0 : literals.val = 0 <;> rcases hv with hv | hv
  · have hi : i1.val = 3 := by rw [hi1, hb]; simp [hl0, hv]
    rw [hi]
    simp [h3, spec.repeatOffset, hv, hl0, triple, Nonzero, Array.make, m0, m1, m2]
  · have hi : i1.val = 4 := by rw [hi1, hb]; simp [hl0, hv]
    rw [hi]
    by_cases h1 : first.val = 1
    · have : core.num.Usize.wrapping_sub first 1#usize = 0#usize := by scalar_tac
      simp [this, spec.repeatOffset, hv, hl0, h1]
    · have : core.num.Usize.wrapping_sub first 1#usize ≠ 0#usize := by
        intro h; have := congrArg UScalar.val h; rw [hw] at this; simp at this; omega
      simp [this, spec.repeatOffset, hv, hl0, h1, triple, Nonzero, Array.make, hw, m0, m1]
      rw [if_neg (by omega)]
      exact ⟨rfl, rfl, by omega⟩
  · have hi : i1.val = 2 := by rw [hi1, hb]; simp [hl0, hv]
    rw [hi]
    simp [spec.repeatOffset, hv, hl0, triple, Nonzero, Array.make, m0, m1, m2]
  · have hi : i1.val = 3 := by rw [hi1, hb]; simp [hl0, hv]
    rw [hi]
    simp [h3, spec.repeatOffset, hv, hl0, triple, Nonzero, Array.make, m0, m1, m2]

theorem peek_val : PEEK.val = 57 := by simp [PEEK]
theorem state_bits_val : STATE_BITS.val = 9 := by simp [STATE_BITS]

/-- The offset word `decode_sequence` reads: `fixed` when `FIXED`, else the state's. -/
def wordO (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (st : Std.Array Std.U32 3#usize) : Nat :=
  if FIXED then fixed.val else (tables.val[(st.val[1]!).val % 2048]!).val

theorem offset_entry_spec (FIXED : Bool) (tables : Std.Array Std.U64 2048#usize) (fixed : Std.U64)
    (st : Std.Array Std.U32 3#usize) :
    (if FIXED then Entry.unpack fixed else do
      let i1 ← Std.Array.index_usize st 1#usize
      entry tables i1) ⦃ e => Unpacked (wordO FIXED tables fixed st) e ⦄ := by
  cases FIXED
  · simp only [Bool.false_eq_true, ite_false, wordO]
    have hl : st.val.length = 3 := st.property
    step as ⟨s1, hs1⟩
    apply WP.spec_mono (entry_spec tables s1)
    intro e he
    rw [hs1, ← getElem!_pos] at he
    exact he
  · simp only [ite_true, wordO]
    exact unpack_spec fixed

/-- `Stream::skip` steps back `n` bits, wrapping. -/
theorem stream_skip_spec (st : Stream) (n : Std.U32) :
    Stream.skip st n ⦃ s => s.frame = st.frame ∧ (s.at.val + n.val) % Usize.size = st.at.val ⦄ := by
  unfold Stream.skip
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨trivial, ?_⟩
  have hc : (UScalar.cast .Usize n).val = n.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
  rw [core.num.Usize.wrapping_sub_val_eq, hc]
  have h1 : st.at.val < Usize.size := by have := st.at.hBounds; scalar_tac
  have h2 : n.val < Usize.size := by have := usize_ge32; scalar_tac
  have hs : UScalar.size .Usize = Usize.size := by
    rw [UScalar.size_def, Usize.size_def]; simp [UScalarTy.Usize_numBits_eq, Usize.numBits]
  rw [hs, Nat.mod_add_mod, show st.at.val + (Usize.size - n.val) + n.val = st.at.val + Usize.size by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h1]

theorem refill_spec (bits : Stream) (extra : Std.U32) :
    refill bits extra ⦃ r => r.1.frame = bits.frame ∧ (r.1.at.val + extra.val) % Usize.size = bits.at.val ∧
      (64 ≤ r.1.at.val → r.1.at.val ≤ 8 * r.1.frame.length → r.1.at.val + 7 ≤ Usize.max →
        r.2.val = spec.le (nats r.1.frame.val) / 2 ^ (r.1.at.val + align r.1.at.val - 64) *
          2 ^ align r.1.at.val % 2 ^ 64) ⦄ := by
  unfold refill
  apply WP.spec_bind (stream_skip_spec bits extra)
  intro s1 ⟨hf, ha⟩
  apply WP.spec_bind (stream_peek_spec s1)
  intro pk ⟨_, hpk2⟩
  simp only [WP.spec_ok]
  exact ⟨hf, ha, hpk2⟩

/-- The window `decode_sequence` reads its last fields from: the first peek's, or, past `PEEK`
bits, a fresh peek `extra` bits further down. -/
theorem window_choice_spec (bits : Stream) (p1 : Peek) (extra i7 : Std.U32) (hx : extra.val ≤ 47)
    (hlle : i7.val ≤ extra.val + 16 + 27)
    (hp1 : 64 ≤ bits.at.val → bits.at.val ≤ 8 * bits.frame.length → bits.at.val + 7 ≤ Usize.max →
      p1.bits.val = spec.le (nats bits.frame.val) / 2 ^ (bits.at.val + align bits.at.val - 64) *
        2 ^ align bits.at.val % 2 ^ 64) :
    (if i7 > PEEK then do
        let (s1, all1) ← refill bits extra
        ok (s1.frame, s1.at, all1, 0#u32)
      else ok (bits.frame, bits.at, p1.bits, extra)) ⦃ r =>
      r.1 = bits.frame ∧ r.2.2.2.val ≤ extra.val ∧ r.2.2.2.val + (i7.val - extra.val) ≤ 57 ∧
      (r.2.1.val + (extra.val - r.2.2.2.val)) % Usize.size = bits.at.val ∧
      (64 + extra.val ≤ bits.at.val → bits.at.val ≤ 8 * bits.frame.length →
        8 * bits.frame.length + 7 ≤ Usize.max →
        r.2.1.val = bits.at.val - (extra.val - r.2.2.2.val) ∧
        r.2.2.1.val = spec.le (nats bits.frame.val) / 2 ^ (r.2.1.val + align r.2.1.val - 64) *
          2 ^ align r.2.1.val % 2 ^ 64) ⦄ := by
  have hpk := peek_val
  split
  · rename_i hgt
    apply WP.spec_bind (refill_spec bits extra)
    rintro ⟨s1, all1⟩ ⟨hf, ha, hpk2⟩
    dsimp only at hf ha hpk2
    show (ok (s1.frame, s1.at, all1, 0#u32) : Result _) ⦃ _ ⦄
    simp only [WP.spec_ok]
    have hgt' : 57 < i7.val := by have : PEEK < i7 := hgt; scalar_tac
    refine ⟨hf, by simp, by simp; omega, by simpa using ha, fun h1 h2 h3 => ?_⟩
    have hsz : extra.val < Usize.size := by have := usize_ge32; scalar_tac
    have hs1 : s1.at.val = bits.at.val - extra.val := by
      have hlt : s1.at.val < Usize.size := by have := s1.at.hBounds; scalar_tac
      have hbl : bits.at.val < Usize.size := by have := bits.at.hBounds; scalar_tac
      rcases Nat.lt_or_ge (s1.at.val + extra.val) Usize.size with hc | hc
      · rw [Nat.mod_eq_of_lt hc] at ha; omega
      · have : (s1.at.val + extra.val) % Usize.size = s1.at.val + extra.val - Usize.size := by
          rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
        omega
    refine ⟨by simp; exact hs1, ?_⟩
    rw [hpk2 (by omega) (by rw [hs1, hf]; omega) (by rw [hs1]; scalar_tac), hf]

  · rename_i hle
    simp only [WP.spec_ok]
    have hle' : i7.val ≤ 57 := by have : ¬ PEEK < i7 := hle; scalar_tac
    refine ⟨trivial, le_refl _, by omega, by simp,
      fun h1 h2 h3 => ⟨by simp, hp1 (by omega) h2 (by omega)⟩⟩

/-- The state updates of `decode_sequence`, read from the window `all` below its first `lengths`
bits: the literals length, match length and offset states, each its next Baseline plus its bits. -/
theorem states_choice_spec (FIXED more : Bool) (states1 : Std.Array Std.U32 3#usize)
    (lengths : Std.U32) (all : Std.U64) (length run offset : Entry)
    (hb : length.bits.val ≤ 9 ∧ run.bits.val ≤ 9 ∧ offset.bits.val ≤ 9)
    (hroom : lengths.val + length.bits.val + run.bits.val + offset.bits.val ≤ 57) :
    (if more then do
        let i11 ← lift (core.convert.num.FromU32U8.from length.bits)
        let after ← lengths + i11
        let i12 ← lift (core.convert.num.FromU32U8.from length.bits)
        let i13 ← lift (core.convert.num.FromU32U8.from run.bits)
        let i14 ← i12 + i13
        let last ← lengths + i14
        let i15 ← lift (core.convert.num.FromU32U16.from length.next)
        let i16 ← field all lengths length.bits
        let i17 ← i15 + i16
        let states3 ← Std.Array.update states1 0#usize i17
        let i18 ← lift (core.convert.num.FromU32U16.from run.next)
        let i19 ← field all after run.bits
        let i20 ← i18 + i19
        let (_, index_mut_back) ← Std.Array.index_mut_usize states3 2#usize
        let states4 ←
          if FIXED
          then ok (index_mut_back i20)
          else
            do
            let i21 ← lift (core.convert.num.FromU32U16.from offset.next)
            let i22 ← field all last offset.bits
            let i23 ← i21 + i22
            let states5 := index_mut_back i20
            Std.Array.update states5 1#usize i23
        let i21 ← lift (core.convert.num.FromU32U8.from offset.bits)
        let used1 ← last + i21
        ok (states4, used1)
      else ok (states1, lengths)) ⦃ r =>
      r.2.val = lengths.val + (if more then length.bits.val + run.bits.val + offset.bits.val else 0) ∧
      (more = false → r.1 = states1) ∧
      (more = true →
        (r.1.val[0]!).val = length.next.val +
          all.val / 2 ^ (64 - lengths.val - length.bits.val) % 2 ^ length.bits.val ∧
        (r.1.val[2]!).val = run.next.val +
          all.val / 2 ^ (64 - (lengths.val + length.bits.val) - run.bits.val) % 2 ^ run.bits.val ∧
        (r.1.val[1]!).val = if FIXED then (states1.val[1]!).val else offset.next.val +
          all.val / 2 ^ (64 - (lengths.val + length.bits.val + run.bits.val) - offset.bits.val) %
            2 ^ offset.bits.val) ⦄ := by
  obtain ⟨hb1, hb2, hb3⟩ := hb
  cases more
  · simp
  · simp only [ite_true, lift, bind_ok]
    have e8 : ∀ x : Std.U8, (core.convert.num.FromU32U8.from x).val = x.val := by
      intro x; simp [core.convert.num.FromU32U8.from_val_eq]
    have e16 : ∀ x : Std.U16, (core.convert.num.FromU32U16.from x).val = x.val := by
      intro x; simp [core.convert.num.FromU32U16.from_val_eq]
    have hn1 := length.next.hBounds
    have hn2 := run.next.hBounds
    have hn3 := offset.next.hBounds
    have hl : states1.val.length = 3 := states1.property
    step as ⟨after, hafter⟩
    step as ⟨i14, hi14⟩
    step as ⟨last, hlast⟩
    step with field_val all lengths length.bits (by omega) (by omega) (by omega) as ⟨i16, hi16⟩
    have h16 : i16.val < 2 ^ 9 := by
      rw [hi16]; exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by norm_num) hb1)
    step as ⟨i17, hi17⟩
    step as ⟨states3, hs3⟩
    step with field_val all after run.bits (by omega) (by rw [hafter, e8]; omega)
      (by rw [hafter, e8]; omega) as ⟨i19, hi19⟩
    have h19 : i19.val < 2 ^ 9 := by
      rw [hi19]; exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by norm_num) hb2)
    step as ⟨i20, hi20⟩
    have hs3l : states3.val.length = 3 := states3.property
    step as ⟨x, back, hx, hback⟩
    subst hback hs3
    have z0 : (0#usize : Std.Usize).val = 0 := rfl
    have z1 : (1#usize : Std.Usize).val = 1 := rfl
    have z2 : (2#usize : Std.Usize).val = 2 := rfl
    have v0 : ((states1.set 0#usize i17).set 2#usize i20).val[0]! = i17 := by
      simp only [Array.set_val_eq, z0, z2]
      rw [getElem!_set_ne_at _ _ _ _ (by simp), getElem!_set_eq_at _ _ _ (by simp <;> omega)]
    have v2 : ((states1.set 0#usize i17).set 2#usize i20).val[2]! = i20 := by
      simp only [Array.set_val_eq, z0, z2]
      rw [getElem!_set_eq_at _ _ _ (by simp <;> omega)]
    have v1 : ((states1.set 0#usize i17).set 2#usize i20).val[1]! = states1.val[1]! := by
      simp only [Array.set_val_eq, z0, z2]
      rw [getElem!_set_ne_at _ _ _ _ (by simp), getElem!_set_ne_at _ _ _ _ (by simp)]
    have hi17v : i17.val = length.next.val +
        all.val / 2 ^ (64 - lengths.val - length.bits.val) % 2 ^ length.bits.val := by
      rw [hi17, e16, hi16]
    have hi20v : i20.val = run.next.val +
        all.val / 2 ^ (64 - (lengths.val + length.bits.val) - run.bits.val) % 2 ^ run.bits.val := by
      rw [hi20, e16, hi19, hafter, e8]
    have hlastv : last.val = lengths.val + length.bits.val + run.bits.val := by
      rw [hlast, hi14, e8, e8]; omega
    cases FIXED
    · simp only [Bool.false_eq_true, ite_false]
      step with field_val all last offset.bits (by omega) (by omega) (by omega) as ⟨i22, hi22⟩
      have h22 : i22.val < 2 ^ 9 := by
        rw [hi22]; exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by norm_num) hb3)
      step as ⟨i23, hi23⟩
      step as ⟨st5, hst5⟩
      step as ⟨used1, hu⟩
      refine ⟨by rw [hu, hlastv, e8]; omega, by simp, ?_⟩
      rw [hst5]
      have w0 : (((states1.set 0#usize i17).set 2#usize i20).set 1#usize i23).val[0]! = i17 := by
        rw [Array.set_val_eq, z1, getElem!_set_ne_at _ _ _ _ (by simp), v0]
      have w2 : (((states1.set 0#usize i17).set 2#usize i20).set 1#usize i23).val[2]! = i20 := by
        rw [Array.set_val_eq, z1, getElem!_set_ne_at _ _ _ _ (by simp), v2]
      have w1 : (((states1.set 0#usize i17).set 2#usize i20).set 1#usize i23).val[1]! = i23 := by
        rw [Array.set_val_eq, z1, getElem!_set_eq_at _ _ _ (by simp <;> omega)]
      rw [w0, w1, w2]
      refine ⟨hi17v, hi20v, ?_⟩
      rw [hi23, e16, hi22, hlastv]
    · simp only [ite_true]
      step as ⟨used1, hu⟩
      refine ⟨by rw [hu, hlastv, e8]; omega, by simp, ?_⟩
      rw [v0, v2, v1]
      exact ⟨hi17v, hi20v, by simp⟩

/-- The end of `decode_sequence`: the offset its Offset_Value stands for (section 3.1.1.5), by
the offset code's extra bits: none for Repeated_Offset1 or 2, one for a repeated offset through
`distance`, more for a new offset. -/
theorem resolve_spec (offset : Entry) (offset_value literal_length match_length : Std.U32)
    (history : Std.Array Std.Usize 3#usize) (bits1 : Stream) (states2 : Std.Array Std.U32 3#usize)
    (hn : Nonzero history) (hx : offset.extra.val ≤ 31)
    (hov : 2 ^ offset.extra.val ≤ offset_value.val ∧ offset_value.val < 2 ^ (offset.extra.val + 1)) :
    (match offset.extra with
      | 0#uscalar => do
        let first ← Std.Array.index_usize history 0#usize
        let second ← Std.Array.index_usize history 1#usize
        let third ← Std.Array.index_usize history 2#usize
        let i11 ←
          core.hint.select_unpredictable (literal_length = 0#u32) second first
        let i12 ←
          core.hint.select_unpredictable (literal_length = 0#u32) first second
        let back ←
          Std.Array.index_usize (Std.Array.make 3#usize [ i11, i12, third ]) 0#usize
        let s1 ← Sequence.new literal_length back match_length
        ok (core.result.Result.Ok s1, bits1, states2,
          Std.Array.make 3#usize [ i11, i12, third ])
      | 1#uscalar => do
        let i11 ← lift (UScalar.cast .Usize offset_value)
        let (r, history1) ← distance history i11 literal_length
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 ← Sequence.new literal_length val match_length
          ok (core.result.Result.Ok s1, bits1, states2, history1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Sequence (core.convert.FromSame Error) residual
          ok (r1, bits1, states2, history1)
      | _ => do
        let i11 ← lift (UScalar.cast .Usize offset_value)
        let back ← i11 - 3#usize
        let i12 ← Std.Array.index_usize history 0#usize
        let i13 ← Std.Array.index_usize history 1#usize
        let s1 ← Sequence.new literal_length back match_length
        ok (core.result.Result.Ok s1, bits1, states2,
          Std.Array.make 3#usize [ back, i12, i13 ])) ⦃ r =>
      r.2.1 = bits1 ∧ r.2.2.1 = states2 ∧ Nonzero r.2.2.2 ∧
      (∀ s, r.1 = .Ok s → s.literals.val = literal_length.val ∧ s.length.val = match_length.val) ∧
      match spec.repeatOffset offset_value.val literal_length.val (triple history) with
      | some (off, h') => (∃ s, r.1 = .Ok s ∧ s.back.val = off) ∧ triple r.2.2.2 = h'
      | none => ∃ e, r.1 = .Err e ⦄ := by
  obtain ⟨n0, n1, n2⟩ := hn
  have hl : history.val.length = 3 := history.property
  have hcast : ∀ x : Std.U32, (UScalar.cast .Usize x).val = x.val := by
    intro x; rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_ge32; scalar_tac)
  have hT : triple history = ((history.val[0]!).val, (history.val[1]!).val, (history.val[2]!).val) := rfl
  have hlit : (literal_length = 0#u32) ↔ literal_length.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; scalar_tac
  have k0 : (history.val[0]'(by omega)).val ≠ 0 := by rwa [getElem!_pos history.val 0 (by omega)] at n0
  have k1 : (history.val[1]'(by omega)).val ≠ 0 := by rwa [getElem!_pos history.val 1 (by omega)] at n1
  have k2 : (history.val[2]'(by omega)).val ≠ 0 := by rwa [getElem!_pos history.val 2 (by omega)] at n2
  split
  · rename_i hc
    have he : offset.extra.val = 0 := by rw [hc]; rfl
    rw [he] at hov
    have hv1 : offset_value.val = 1 := by simp at hov; omega
    step as ⟨first, hfirst⟩
    step as ⟨second, hsecond⟩
    step as ⟨third, hthird⟩
    simp only [core.hint.select_unpredictable, bind_ok]
    have hf : first.val = (history.val[0]!).val := by rw [hfirst, getElem!_pos _ _ (by omega)]
    have hs : second.val = (history.val[1]!).val := by rw [hsecond, getElem!_pos _ _ (by omega)]
    have ht : third.val = (history.val[2]!).val := by rw [hthird, getElem!_pos _ _ (by omega)]
    by_cases hz : literal_length.val = 0
    · have hd : decide (literal_length = 0#u32) = true := by simp [hlit, hz]
      simp only [hd, ite_true]
      step as ⟨back, hback⟩
      unfold Sequence.new
      simp only [lift, bind_ok, WP.spec_ok]
      simp [Nonzero, triple, spec.repeatOffset, hv1, hz, hcast, hback, hf, hs, ht, Array.make, k0, k1, k2]
    · have hd : decide (literal_length = 0#u32) = false := by simp [hlit, hz]
      simp only [hd, Bool.false_eq_true, ite_false]
      step as ⟨back, hback⟩
      unfold Sequence.new
      simp only [lift, bind_ok, WP.spec_ok]
      simp [Nonzero, triple, spec.repeatOffset, hv1, hz, hcast, hback, hf, hs, ht, Array.make, k0, k1, k2]
  · rename_i hc
    have he : offset.extra.val = 1 := by rw [hc]; rfl
    rw [he] at hov
    have hv23 : (UScalar.cast .Usize offset_value).val = 2 ∨ (UScalar.cast .Usize offset_value).val = 3 := by
      rw [hcast]; simp at hov; omega
    simp only [lift, bind_ok]
    apply WP.spec_bind (distance_spec history _ literal_length hv23 ⟨n0, n1, n2⟩)
    rintro ⟨r, h1⟩ hr
    dsimp only at hr
    rw [hcast] at hr
    have hno : ¬ 3 < offset_value.val := by rw [hcast] at hv23; omega
    revert hr
    rcases hro : spec.repeatOffset offset_value.val literal_length.val (triple history) with _ | ⟨off, h'⟩
    · rintro ⟨⟨e, he⟩, hh⟩
      subst he hh
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Nonzero, k0, k1, k2]
    · rintro ⟨⟨d, hd, hdv⟩, hh, hnz⟩
      subst hd
      simp [core.result.Result.Insts.CoreOpsTry.branch, Sequence.new, lift, hcast, hdv, hh, hnz]
  · rename_i h0 h1
    have he : 2 ≤ offset.extra.val := by
      have a0 : offset.extra.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have a1 : offset.extra.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      omega
    have h4 : 4 ≤ offset_value.val := by
      have : 2 ^ 2 ≤ 2 ^ offset.extra.val := Nat.pow_le_pow_right (by norm_num) he
      omega
    simp only [lift, bind_ok]
    step as ⟨back, hback⟩
    step as ⟨i12, hi12⟩
    step as ⟨i13, hi13⟩
    have hf : i12.val = (history.val[0]!).val := by rw [hi12, getElem!_pos _ _ (by omega)]
    have hs : i13.val = (history.val[1]!).val := by rw [hi13, getElem!_pos _ _ (by omega)]
    unfold Sequence.new
    simp only [lift, bind_ok, WP.spec_ok]
    have hb : back.val = offset_value.val - 3 := by rw [hback, hcast]
    simp [Nonzero, triple, spec.repeatOffset, hcast, hb, hf, hs, Array.make, k0, k1,
      show 3 < offset_value.val by omega]
    omega

/-- A read below the top `u` bits of the window `peek` loads at bit `q`: the `n` bits below bit
`q - u` of the frame. -/
theorem win_read (F q u n : Nat) (hq : 64 ≤ q) (h : align q + u + n ≤ 64) :
    F / 2 ^ (q + align q - 64) * 2 ^ align q % 2 ^ 64 / 2 ^ (64 - u - n) % 2 ^ n =
      F / 2 ^ (q - u - n) % 2 ^ n := by
  rw [window_bits _ _ _ _ h, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3; omega

/-- A literals length or match length cell: at most 16 extra bits, at most `STATE_BITS` state
bits, and every value below 2^18. -/
def LengthCell (c : spec.Cell) : Prop := c.extra ≤ 16 ∧ c.bits ≤ 9 ∧ c.base + 2 ^ c.extra ≤ 2 ^ 18

/-- An offset cell: code `c` has Baseline `2^c` and `c` extra bits (section 3.1.1.3.2.1.1),
`c ≤ 31`, and at most `STATE_BITS` state bits. -/
def OffsetCell (c : spec.Cell) : Prop := c.extra ≤ 31 ∧ c.bits ≤ 9 ∧ c.base = 2 ^ c.extra

def states3 (st : Std.Array Std.U32 3#usize) : Nat × Nat × Nat :=
  ((st.val[0]!).val, (st.val[1]!).val, (st.val[2]!).val)

/-- What `decode_sequence` gives for cells `L`, `O`, `M` read at `bits`: always the frame, the
bits used, nonzero repeated offsets, values below their bounds and states inside their cells'
ranges; and at a position with the bits to read, exactly `spec.readSequence` and
`spec.repeatOffset`. -/
def SeqPost (bits : Stream) (L O M : spec.Cell) (st : Std.Array Std.U32 3#usize)
    (history : Std.Array Std.Usize 3#usize) (more : Bool)
    (r : core.result.Result Sequence Error × Stream × Std.Array Std.U32 3#usize ×
      Std.Array Std.Usize 3#usize) : Prop :=
  let R := spec.readSequence (nats bits.frame.val) bits.at.val L O M (states3 st) (!more)
  r.2.1.frame = bits.frame ∧ (r.2.1.at.val + R.used) % Usize.size = bits.at.val ∧
  Nonzero r.2.2.2 ∧
  (∀ s, r.1 = .Ok s → s.literals.val < L.base + 2 ^ L.extra ∧ s.length.val < M.base + 2 ^ M.extra ∧
    s.back.val ≠ 0) ∧
  (more = false → r.2.2.1 = st) ∧
  (more = true →
    L.next ≤ (states3 r.2.2.1).1 ∧ (states3 r.2.2.1).1 < L.next + 2 ^ L.bits ∧
    O.next ≤ (states3 r.2.2.1).2.1 ∧ (states3 r.2.2.1).2.1 < O.next + 2 ^ O.bits ∧
    M.next ≤ (states3 r.2.2.1).2.2 ∧ (states3 r.2.2.1).2.2 < M.next + 2 ^ M.bits) ∧
  (64 + R.used ≤ bits.at.val → bits.at.val ≤ 8 * bits.frame.length →
    8 * bits.frame.length + 7 ≤ Usize.max →
    states3 r.2.2.1 = R.states ∧
    match spec.repeatOffset R.offset R.literals (triple history) with
    | some (off, h') => (∃ s, r.1 = .Ok s ∧ s.literals.val = R.literals ∧ s.back.val = off ∧
        s.length.val = R.length) ∧ triple r.2.2.2 = h'
    | none => ∃ e, r.1 = .Err e)

theorem repeat_ne_zero {ofv ll : Nat} {r : Nat × Nat × Nat} {off : Nat} {h : Nat × Nat × Nat}
    (e : spec.repeatOffset ofv ll r = some (off, h)) : off ≠ 0 := by
  simp only [spec.repeatOffset] at e
  split_ifs at e with h3 hc
  · simp at e; omega
  all_goals (have e' := Option.some.inj e; intro h0; simp_all)

theorem unpacked_cell {w : Nat} {e : Entry} (h : Unpacked w e) :
    (seqCell w).base = e.base.val ∧ (seqCell w).extra = e.extra.val ∧
      (seqCell w).bits = e.bits.val ∧ (seqCell w).next = e.next.val := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [seqCell, h1, h2, h3, h4]

theorem decode_sequence_spec (FIXED : Bool) (bits : Stream) (tables : Std.Array Std.U64 2048#usize)
    (fixed : Std.U64) (states1 : Std.Array Std.U32 3#usize) (history : Std.Array Std.Usize 3#usize)
    (more : Bool)
    (hL : LengthCell (seqCell (tables.val[(states1.val[0]!).val % 2048]!).val))
    (hO : OffsetCell (seqCell (wordO FIXED tables fixed states1)))
    (hM : LengthCell (seqCell (tables.val[(states1.val[2]!).val % 2048]!).val))
    (hF : FIXED = true → (seqCell fixed.val).bits = 0 ∧ (seqCell fixed.val).next = (states1.val[1]!).val)
    (hn : Nonzero history) :
    decode_sequence FIXED bits (tables, fixed) states1 history more ⦃ r =>
      SeqPost bits (seqCell (tables.val[(states1.val[0]!).val % 2048]!).val)
        (seqCell (wordO FIXED tables fixed states1))
        (seqCell (tables.val[(states1.val[2]!).val % 2048]!).val) states1 history more r ⦄ := by
  generalize hwL : (tables.val[(states1.val[0]!).val % 2048]!).val = wL at hL ⊢
  generalize hwO : wordO FIXED tables fixed states1 = wO at hO ⊢
  generalize hwM : (tables.val[(states1.val[2]!).val % 2048]!).val = wM at hM ⊢
  unfold decode_sequence
  have hl1 : states1.val.length = 3 := states1.property
  step as ⟨s0, hs0⟩
  step with entry_spec tables s0 as ⟨length, hlen⟩
  rw [hs0, ← getElem!_pos, hwL] at hlen
  apply WP.spec_bind (offset_entry_spec FIXED tables fixed states1)
  intro offset hoff
  rw [hwO] at hoff
  step as ⟨s2, hs2⟩
  step with entry_spec tables s2 as ⟨run, hrun⟩
  rw [hs2, ← getElem!_pos, hwM] at hrun
  apply WP.spec_bind (stream_peek_spec bits)
  intro p1 ⟨_, hp1⟩
  obtain ⟨cLb, cLe, cLbits, cLn⟩ := unpacked_cell hlen
  obtain ⟨cOb, cOe, cObits, cOn⟩ := unpacked_cell hoff
  obtain ⟨cMb, cMe, cMbits, cMn⟩ := unpacked_cell hrun
  obtain ⟨hLe, hLbits, hLb⟩ := hL
  obtain ⟨hOe, hObits, hOb⟩ := hO
  obtain ⟨hMe, hMbits, hMb⟩ := hM
  simp only [cLb, cLe, cLbits] at hLe hLbits hLb
  simp only [cOb, cOe, cObits] at hOe hObits hOb
  simp only [cMb, cMe, cMbits] at hMe hMbits hMb
  have e8 : ∀ x : Std.U8, (core.convert.num.FromU32U8.from x).val = x.val := by
    intro x; simp [core.convert.num.FromU32U8.from_val_eq]
  simp only [lift, bind_ok]
  step with field_val p1.bits 0#u32 offset.extra (by omega) (by simp) (by simp; omega) as ⟨i2, hi2⟩
  have hi2b : i2.val < 2 ^ offset.extra.val := by rw [hi2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp31 : 2 ^ offset.extra.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hOe
  step as ⟨offset_value, hov⟩
  step with field_val p1.bits (core.convert.num.FromU32U8.from offset.extra) run.extra (by omega)
    (by rw [e8]; omega) (by rw [e8]; omega) as ⟨i3, hi3⟩
  have hi3b : i3.val < 2 ^ run.extra.val := by rw [hi3]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  step as ⟨match_length, hml⟩
  step as ⟨extra, hextra⟩
  step as ⟨i5, hi5⟩
  have hsb := state_bits_val
  have h27 : (3#u32 : Std.U32).val * STATE_BITS.val ≤ U32.max := by rw [hsb]; simp; scalar_tac
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hextrav : extra.val = offset.extra.val + run.extra.val := by rw [hextra, e8, e8]
  have hi7v : i7.val = extra.val + length.extra.val + 27 := by
    rw [hi7, hi5, hi6, e8, state_bits_val]
  step with window_choice_spec bits p1 extra i7 (by omega) (by omega) hp1 as
    ⟨s, i8, all, frm, hsf, hfrm, hroom, hi8, hwin⟩
  step with field_val all frm length.extra (by omega) (by omega) (by omega) as ⟨i9, hi9⟩
  have hi9b : i9.val < 2 ^ length.extra.val := by rw [hi9]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  step as ⟨literal_length, hll⟩
  step as ⟨lengths, hlengths⟩
  have hlv : lengths.val = frm.val + length.extra.val := by rw [hlengths, e8]
  have hC := states_choice_spec FIXED more states1 lengths all length run offset
    ⟨hLbits, hMbits, hObits⟩ (by omega)
  simp only [lift, bind_ok] at hC
  step with hC as ⟨states2, used, hused, hst1, hst2⟩
  step with stream_skip_spec as ⟨bits1, hb1f, hb1a⟩
  have hR := resolve_spec offset offset_value literal_length match_length history bits1 states2 hn hOe
    ⟨by omega, by rw [hov, pow_succ]; omega⟩
  simp only [lift, bind_ok] at hR
  apply WP.spec_mono hR
  rintro r ⟨hr1, hr2, hr3, hr4, hr5⟩
  clear hC hR
  have hal : ∀ q, align q ≤ 7 := fun q => by simp only [align]; omega
  have hSz : bits.at.val < Usize.size := by have := bits.at.hBounds; scalar_tac
  -- the bits used, through both skips
  have hat : ∀ U, U = used.val + (extra.val - frm.val) → (bits1.at.val + U) % Usize.size = bits.at.val := by
    intro U hU
    rw [hU, ← Nat.add_assoc, ← Nat.mod_add_mod, hb1a]
    exact hi8
  have hOn1 : FIXED = true → offset.next.val = (states1.val[1]!).val ∧ offset.bits.val = 0 := by
    intro hfx
    obtain ⟨f1, f2⟩ := hF hfx
    have : wO = fixed.val := by rw [← hwO, wordO, if_pos hfx]
    subst this
    exact ⟨by rw [← cOn, f2], by rw [← cObits, f1]⟩
  have hok : ∀ x : Sequence, r.1 = .Ok x → x.literals.val < length.base.val + 2 ^ length.extra.val ∧
      x.length.val < run.base.val + 2 ^ run.extra.val ∧ x.back.val ≠ 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hr4 x hx
    refine ⟨by rw [h1, hll]; omega, by rw [h2, hml]; omega, ?_⟩
    revert hr5
    rcases hro : spec.repeatOffset offset_value.val literal_length.val (triple history) with _ | ⟨off, h'⟩
    · rintro ⟨e, he⟩; rw [hx] at he; cases he
    · rintro ⟨⟨y, hy, hyb⟩, -⟩
      rw [hx] at hy; cases hy
      rw [hyb]; exact repeat_ne_zero hro
  have hrange : ∀ (q : Nat), 64 ≤ q → ∀ u n, align q + u + n ≤ 64 →
      (spec.le (nats bits.frame.val) / 2 ^ (q + align q - 64) * 2 ^ align q % 2 ^ 64) /
        2 ^ (64 - u - n) % 2 ^ n = spec.le (nats bits.frame.val) / 2 ^ (q - u - n) % 2 ^ n :=
    fun q hq u n h => win_read _ q u n hq h
  have hin : 64 + extra.val + length.extra.val ≤ bits.at.val → bits.at.val ≤ 8 * bits.frame.length →
      8 * bits.frame.length + 7 ≤ Usize.max →
      offset_value.val = offset.base.val + spec.bitsBelow (nats bits.frame.val) bits.at.val offset.extra.val ∧
      match_length.val = run.base.val +
        spec.bitsBelow (nats bits.frame.val) (bits.at.val - offset.extra.val) run.extra.val ∧
      literal_length.val = length.base.val + spec.bitsBelow (nats bits.frame.val)
        (bits.at.val - offset.extra.val - run.extra.val) length.extra.val ∧
      i8.val = bits.at.val - (extra.val - frm.val) ∧
      ∀ u n, u + n ≤ 57 → all.val / 2 ^ (64 - u - n) % 2 ^ n =
        spec.le (nats bits.frame.val) / 2 ^ (i8.val - u - n) % 2 ^ n := by
    intro h1 h2 h3
    have hp := hp1 (by omega) h2 (by omega)
    obtain ⟨hq, hall⟩ := hwin (by omega) h2 h3
    have hq64 : 64 ≤ i8.val := by rw [hq]; omega
    have hrd : ∀ u n, u + n ≤ 57 → all.val / 2 ^ (64 - u - n) % 2 ^ n =
        spec.le (nats bits.frame.val) / 2 ^ (i8.val - u - n) % 2 ^ n := by
      intro u n hun
      rw [hall, hrange _ hq64 u n (by have := hal i8.val; omega)]
    refine ⟨?_, ?_, ?_, hq, hrd⟩
    · rw [hov, hi2, hp, hrange _ (by omega) 0 _ (by have := hal bits.at.val; omega)]
      simp [spec.bitsBelow]
    · rw [hml, hi3, hp, e8, hrange _ (by omega) _ _ (by have := hal bits.at.val; omega)]
      simp only [spec.bitsBelow]
    · rw [hll, hi9, hrd _ _ (by omega)]
      simp only [spec.bitsBelow]
      rw [show i8.val - frm.val - length.extra.val =
        bits.at.val - offset.extra.val - run.extra.val - length.extra.val by omega]
  unfold SeqPost
  simp only [spec.readSequence, cLb, cLe, cLbits, cLn, cOb, cOe, cObits, cOn, cMb, cMe, cMbits, cMn]
  cases more
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, forall_const] at hused hst1 hst2 ⊢
    refine ⟨by rw [hr1, hb1f, hsf], by rw [hr1]; exact hat _ (by rw [hused, hlv, hextrav]; omega), hr3, hok,
      by rw [hr2, hst1], fun h => h.elim, fun h1 h2 h3 => ?_⟩
    obtain ⟨vO, vM, vL, -, -⟩ := hin (by omega) h2 h3
    refine ⟨by rw [hr2, hst1], ?_⟩
    rw [← vO, ← vL, ← vM]
    revert hr5
    generalize spec.repeatOffset offset_value.val literal_length.val (triple history) = X
    rcases X with _ | ⟨off, h'⟩
    · exact id
    · rintro ⟨⟨x, hx, hxb⟩, ht⟩
      obtain ⟨e1, e2⟩ := hr4 x hx
      exact ⟨⟨x, hx, e1, hxb, e2⟩, ht⟩
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, forall_const, Bool.true_eq_false,
      false_implies, IsEmpty.forall_iff] at hused hst1 hst2 ⊢
    obtain ⟨t0, t2, t1⟩ := hst2
    have hs3 : states3 r.2.2.1 = ((states2.val[0]!).val, (states2.val[1]!).val, (states2.val[2]!).val) := by
      rw [hr2]; rfl
    have hm : ∀ a b : Nat, a % 2 ^ b < 2 ^ b := fun a b => Nat.mod_lt _ (Nat.two_pow_pos _)
    have hfix1 : FIXED = true → (states2.val[1]!).val = offset.next.val ∧ offset.bits.val = 0 := by
      intro hfx; rw [t1, if_pos hfx]; exact ⟨(hOn1 hfx).1.symm, (hOn1 hfx).2⟩
    refine ⟨by rw [hr1, hb1f, hsf], by rw [hr1]; exact hat _ (by rw [hused, hlv, hextrav]; omega), hr3, hok,
      trivial, ?_, fun h1 h2 h3 => ?_⟩
    · rw [hs3, t0, t2]
      dsimp only
      refine ⟨by omega, by have := hm (all.val / 2 ^ (64 - lengths.val - length.bits.val)) length.bits.val; omega,
        ?_, ?_, by omega,
        by have := hm (all.val / 2 ^ (64 - (lengths.val + length.bits.val) - run.bits.val)) run.bits.val; omega⟩
      · by_cases hfx : FIXED = true
        · rw [(hfix1 hfx).1]
        · rw [t1, if_neg hfx]; omega
      · by_cases hfx : FIXED = true
        · rw [(hfix1 hfx).1, (hfix1 hfx).2]; simp
        · rw [t1, if_neg hfx]
          have := hm (all.val / 2 ^ (64 - (lengths.val + length.bits.val + run.bits.val) - offset.bits.val))
            offset.bits.val
          omega
    obtain ⟨vO, vM, vL, hq, hrd⟩ := hin (by omega) h2 h3
    refine ⟨?_, ?_⟩
    · rw [hs3, t0, t2, hrd _ _ (by omega), hrd _ _ (by omega)]
      simp only [spec.bitsBelow, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [show i8.val - lengths.val - length.bits.val = bits.at.val - offset.extra.val - run.extra.val -
          length.extra.val - length.bits.val by omega]
      · by_cases hfx : FIXED = true
        · rw [(hfix1 hfx).1, (hfix1 hfx).2]; simp [Nat.mod_one]
        · rw [t1, if_neg hfx, hrd _ _ (by omega)]
          rw [show i8.val - (lengths.val + length.bits.val + run.bits.val) - offset.bits.val =
            bits.at.val - offset.extra.val - run.extra.val - length.extra.val - length.bits.val -
              run.bits.val - offset.bits.val by omega]
      · rw [show i8.val - (lengths.val + length.bits.val) - run.bits.val = bits.at.val - offset.extra.val -
          run.extra.val - length.extra.val - length.bits.val - run.bits.val by omega]
    · rw [← vO, ← vL, ← vM]
      revert hr5
      generalize spec.repeatOffset offset_value.val literal_length.val (triple history) = X
      rcases X with _ | ⟨off, h'⟩
      · exact id
      · rintro ⟨⟨x, hx, hxb⟩, ht⟩
        obtain ⟨e1, e2⟩ := hr4 x hx
        exact ⟨⟨x, hx, e1, hxb, e2⟩, ht⟩

end zstd_decoder
