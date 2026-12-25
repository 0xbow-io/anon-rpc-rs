/-
The backward bit reader `Bits` (src/lib.rs): `peek_at`, `Peek::take`, `Bits::take`, `Bits::skip`
and `Bits::left`, against RFC 8878 section 4.1's bit streams.
-/
module
public import ZstdDecoder.Proofs.Weights
public import ZstdDecoder.Spec.Bits
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section
open Aeneas Aeneas.Std Result

namespace zstd_decoder

theorem le4 (X : BitVec 64) :
    leBits [X.setWidth 8, ((X >>> 8).setWidth 56).setWidth 8,
      ((((X >>> 8).setWidth 56) >>> 8).setWidth 48).setWidth 8,
      ((((((X >>> 8).setWidth 56) >>> 8).setWidth 48) >>> 8).setWidth 40).setWidth 8] =
      X.toNat % 2 ^ 32 := by
  simp only [leBits, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.reducePow]
  have := X.isLt
  omega

/-- `low` keeps the low 32 bits. -/
theorem low_val (x : Std.U64) : low x ⦃ v => v.val = x.val % 2 ^ 32 ⦄ := by
  unfold low
  step*
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat]
  have hm : (Array.make 4#usize [a1, b, c, d] (by simp)).val = [a1, b, c, d] := rfl
  rw [hm]
  have hx : x.bv.toLEBytes = x.bv.setWidth 8 :: ((x.bv >>> 8).setWidth 56).setWidth 8 ::
      ((((x.bv >>> 8).setWidth 56) >>> 8).setWidth 48).setWidth 8 ::
      ((((((x.bv >>> 8).setWidth 56) >>> 8).setWidth 48) >>> 8).setWidth 40).setWidth 8 ::
      BitVec.toLEBytes ((((((((x.bv >>> 8).setWidth 56) >>> 8).setWidth 48) >>> 8).setWidth 40) >>> 8).setWidth 32) := by
    rw [BitVec.toLEBytes, if_pos (by omega)]
    rw [BitVec.toLEBytes, if_pos (by omega)]
    rw [BitVec.toLEBytes, if_pos (by omega)]
    rw [BitVec.toLEBytes, if_pos (by omega)]
  rw [hx] at a_post
  subst a1_post b_post c_post d_post
  simp only [a_post, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.map_nil]
  exact le4 x.bv

/-- A little-endian value splits at byte `k`. -/
theorem le_split (l : List Std.U8) (k : Nat) :
    spec.le (nats l) = spec.le (nats (l.take k)) + 256 ^ k * spec.le (nats (l.drop k)) := by
  induction l generalizing k with
  | nil => simp [spec.le]
  | cons b l ih =>
    cases k with
    | zero => simp [spec.le]
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, nats, List.map_cons, spec.le] at ih ⊢
      rw [ih k, Nat.pow_succ]
      ring

theorem le_drop (l : List Std.U8) (k : Nat) :
    spec.le (nats (l.drop k)) = spec.le (nats l) / 256 ^ k := by
  have hs := le_split l k
  have hlt := le_lt (l.take k)
  have hk : 2 ^ (8 * (l.take k).length) ≤ 256 ^ k := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take]; omega)
  rw [hs, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)),
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem le_take (l : List Std.U8) (k : Nat) :
    spec.le (nats (l.take k)) = spec.le (nats l) % 256 ^ k := by
  have hs := le_split l k
  have hlt := le_lt (l.take k)
  have hk : 2 ^ (8 * (l.take k).length) ≤ 256 ^ k := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take]; omega)
  rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- `word` reads the eight bytes from `first`. -/
theorem word_spec (frame : Slice Std.U8) (first : Std.Usize) (h : first.val + 8 ≤ frame.length) :
    word frame first ⦃ w => w.val = spec.le (nats frame.val) / 2 ^ (8 * first.val) % 2 ^ 64 ⦄ := by
  unfold word
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    show first ≤ frame.length by scalar_tac, ite_true, bind_ok, core.slice.Slice.first_chunk]
  have h8 : (8#usize : Std.Usize).val ≤ (frame.drop first).val.length := by
    simp [Slice.drop]; scalar_tac
  rw [dif_pos h8]
  simp only [bind_ok, WP.spec_ok, from_le_bytes_val]
  have hv : (Array.make 8#usize (List.take (8#usize : Std.Usize).val (frame.drop first).val)
      (by simp; scalar_tac)).val = (frame.val.drop first.val).take 8 := by
    simp [Array.make, Slice.drop]
  rw [hv, le_take, le_drop, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]

theorem usize_size_max : UScalar.size .Usize = Usize.max + 1 ∧ 2 ^ 32 ≤ UScalar.size .Usize := by
  have h1 : 1 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
  have h2 := usize_bits_ge32
  simp only [UScalar.size_def, Usize.max_def, Usize.numBits]
  omega

/-- The shift that aligns bit `at` to a byte: `(-at) % 8`. -/
def align (p : Nat) : Nat := (8 - p % 8) % 8

theorem wrapping_neg_mod8 (x : Std.Usize) (h : 0 < x.val) :
    ((⟨-x.bv⟩ : Std.Usize).val) % 8 = align x.val := by
  have hs := usize_bits_ge32
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have hnb : 3 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> omega
  have h8 : 8 ∣ 2 ^ UScalarTy.Usize.numBits := by
    rw [show 2 ^ UScalarTy.Usize.numBits = 2 ^ 3 * 2 ^ (UScalarTy.Usize.numBits - 3) by
      rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.dvd_mul_right _ _
  obtain ⟨M, hM⟩ := h8
  simp only [UScalar.val, BitVec.toNat_neg, align]
  rw [show x.bv.toNat = x.val from rfl, hM]
  rw [hM] at hx
  rw [Nat.mod_eq_of_lt (show 8 * M - x.val < 8 * M by omega)]
  omega

/-- `peek_at` holds the 64 bits below bit `at`, the lowest `align at` of them zeroed: a whole
eight bytes ending at the byte that holds bit `at - 1`. -/
theorem peek_at_spec (frame : Slice Std.U8) (p : Std.Usize) (h1 : 64 ≤ p.val)
    (h2 : p.val ≤ 8 * frame.length) (h3 : p.val + 7 ≤ Usize.max) :
    peek_at frame p ⦃ w => w.val =
      spec.le (nats frame.val) / 2 ^ (p.val + align p.val - 64) * 2 ^ align p.val % 2 ^ 64 ⦄ := by
  unfold peek_at
  simp only [lift, bind_ok]
  obtain ⟨hsm, hs32⟩ := usize_size_max
  have hwa : (core.num.Usize.wrapping_add p 7#usize).val = p.val + 7 := by
    rw [core.num.Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by rw [show (7#usize : Std.Usize).val = 7 from rfl]; omega)
  have hws : (core.num.Usize.wrapping_sub (core.num.Usize.wrapping_add p 7#usize) 64#usize).val =
      p.val + 7 - 64 := by
    rw [core.num.Usize.wrapping_sub_val_eq, hwa]
    have : (64#usize : Std.Usize).val = 64 := rfl
    rw [this]
    have hs : 64 ≤ UScalar.size .Usize := by omega
    have hs2 : p.val + 7 < UScalar.size .Usize := by omega
    rw [show p.val + 7 + (UScalar.size .Usize - 64) = (p.val + 7 - 64) + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  step
  have hf : first.val = (p.val + 7 - 64) / 8 := by rw [first_post, hws]
  have hw := word_spec frame first (by rw [hf]; omega)
  step with hw
  simp only [core.num.Usize.wrapping_neg, bind_ok]
  step
  have hs : i4.val = align p.val := by rw [i4_post, wrapping_neg_mod8 p (by omega)]
  have hal : align p.val ≤ 7 := by simp only [align]; omega
  step
  have h8 : 8 * first.val = p.val + align p.val - 64 := by rw [hf]; simp only [align]; omega
  rw [w_post, i2_post, hs, Nat.shiftLeft_eq, h8, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_mul_mod]

/-- The top `n` bits of a 64-bit window shifted left by `u`. -/
theorem top_bits (Y u n : Nat) (h : u + n ≤ 64) :
    Y * 2 ^ u % 2 ^ 64 / 2 ^ (64 - n) = Y / 2 ^ (64 - u - n) % 2 ^ n := by
  have e1 : (2 : Nat) ^ 64 = 2 ^ (64 - u) * 2 ^ u := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : (2 : Nat) ^ (64 - n) = 2 ^ (64 - u - n) * 2 ^ u := by rw [← Nat.pow_add]; congr 1; omega
  have e3 : (2 : Nat) ^ (64 - u) = 2 ^ (64 - u - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, Nat.mul_mod_mul_right, e2, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos u), e3,
    Nat.mod_mul_right_div_self]

/-- A peek at bit `p` after `taken` bits: the window of `peek_at` shifted past them. -/
def PeekAt (F p : Nat) (pk : Peek) : Prop :=
  align p + pk.taken.val ≤ 64 ∧
    pk.bits.val = F / 2 ^ (p + align p - 64) * 2 ^ (align p + pk.taken.val) % 2 ^ 64

/-- `Peek::take` reads the next `n` bits below the ones taken, highest first. -/
theorem peek_take_spec (F p : Nat) (pk : Peek) (n : Std.U8) (hn : n.val ≤ 31) (hp : 64 ≤ p)
    (hinv : PeekAt F p pk) (hroom : align p + pk.taken.val + n.val ≤ 64) :
    Peek.take pk n ⦃ r => r.1.val = F / 2 ^ (p - pk.taken.val - n.val) % 2 ^ n.val ∧
      PeekAt F p r.2 ∧ r.2.taken.val = pk.taken.val + n.val ⦄ := by
  obtain ⟨_, hb⟩ := hinv
  unfold Peek.take
  simp only [lift, bind_ok]
  have hn1 : (core.convert.num.FromU32U8.from n).val = n.val := by
    simp [core.convert.num.FromU32U8.from_val_eq]
  step*
  step with low_val
  step*
  have hY := top_bits (F / 2 ^ (p + align p - 64)) (align p + pk.taken.val) n.val (by omega)
  have hi2 : i2.val = F / 2 ^ (p - pk.taken.val - n.val) % 2 ^ n.val := by
    rw [i2_post, i_post, i1_post, hn1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 1 + (63 - n.val) = 64 - n.val by omega, hb, hY,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 3
    omega
  refine ⟨?_, ⟨by rw [i4_post, hn1]; omega, ?_⟩, by rw [i4_post, hn1]⟩
  · rw [value_post, hi2]
    apply Nat.mod_eq_of_lt
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [i3_post, i4_post, hn1, hb, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
      Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]

theorem sat_sub_val (x y : Std.Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have := x.hBounds
  rw [Nat.mod_eq_of_lt (by simp only [UScalar.val] at this; omega)]
  omega

/-- A reader whose position is still inside a frame of addressable size, at or above bit 64. -/
def Reads (b : Bits) : Prop :=
  64 ≤ b.at.val ∧ b.at.val ≤ 8 * b.frame.length ∧ 8 * b.frame.length + 8 ≤ Usize.max

/-- `Bits::peek` starts a peek at the reader's position. -/
theorem bits_peek_spec (b : Bits) (h : Reads b) :
    Bits.peek b ⦃ pk => PeekAt (spec.le (nats b.frame.val)) b.at.val pk ∧ pk.taken.val = 0 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Bits.peek
  step with peek_at_spec b.frame b.at h1 h2 (by omega)
  have hal : align b.at.val ≤ 7 := by simp only [align]; omega
  simp only [PeekAt, WP.spec_ok]
  refine ⟨⟨by simp; omega, ?_⟩, rfl⟩
  rw [i_post]
  simp

/-- `Bits::take` reads the `n` bits below the position, highest first (RFC 8878 section 4.1),
and moves the position down by `n`. -/
theorem bits_take_spec (b : Bits) (n : Std.U8) (hn : n.val ≤ 31) (h : Reads b) :
    Bits.take b n ⦃ r => r.1.val = spec.bitsBelow (nats b.frame.val) b.at.val n.val ∧
      r.2.frame = b.frame ∧ r.2.start = b.start ∧ r.2.at.val = b.at.val - n.val ⦄ := by
  have h1 := h.1
  unfold Bits.take
  step with bits_peek_spec b h
  have hal : align b.at.val ≤ 7 := by simp only [align]; omega
  step with peek_take_spec (spec.le (nats b.frame.val)) b.at.val p n hn h1 p_post
    (by rw [p_post1]; omega)
  simp only [Bits.skip, lift, bind_ok, WP.spec_ok]
  refine ⟨?_, trivial, trivial, ?_⟩
  · rw [value_post, p_post1, spec.bitsBelow]; simp
  · rw [sat_sub_val]
    simp [core.convert.num.FromU32U8.from_val_eq]

/-- RFC 8878 section 4.1: the stream `frame[start..end]` starts at the bit below its last
byte's highest set bit, counted from the frame's start; a stream with no set bit in its last byte,
or no byte at all, is refused. -/
theorem bits_new_spec (frame : Slice Std.U8) (start e : Std.Usize) (h1 : start.val ≤ e.val)
    (h2 : e.val ≤ frame.length) (h8 : 8 ≤ start.val) (hm : 8 * e.val ≤ Usize.max) :
    Bits.new frame start e ⦃ r =>
      match spec.streamTop (nats ((frame.val.drop start.val).take (e.val - start.val))) with
      | none => r = .Err (Error.Invalid (toStr "a zstd stream has no last bit"))
      | some t => ∃ b, r = .Ok b ∧ b.frame = frame ∧ b.start.val = 8 * start.val ∧
          b.at.val = 8 * start.val + t ⦄ := by
  unfold Bits.new
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    show start ≤ e ∧ e ≤ frame.length by constructor <;> scalar_tac, and_self, ite_true, bind_ok,
    core.slice.Slice.last, core.option.OptionShared0T.copied, lift]
  simp only [Slice.from_val, List.slice]
  generalize hL : (frame.val.drop start.val).take (e.val - start.val) = L
  have hlen : L.length = e.val - start.val := by
    have h2' : e.val ≤ frame.val.length := h2
    rw [← hL]; simp; omega
  simp only [spec.streamTop, nats, List.getLast?_map, List.length_map, hlen]
  rcases hlast : L.getLast? with _ | b
  · simp [massert, h8]
  · simp only [Option.map_some, core.option.Option.unwrap_or]
    by_cases hb : b = 0#u8
    · have : b.val = 0 := by rw [hb]; rfl
      simp [massert, h8, hb, this]
    · have hb0 : b.val ≠ 0 := fun h => hb (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [hb, hb0, decide_false, Bool.false_or, ite_false, massert]
      have hne : L ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      have hpos : 0 < e.val - start.val := by rw [← hlen]; exact List.length_pos_iff.mpr hne
      have hbl : b.val < 256 := by have := b.hBounds; simpa using this
      have hlg : Nat.log2 b.val < 8 := (Nat.log2_lt hb0).mpr (by omega)
      have hdec : decide (start ≥ 8#usize) = true := by simp; scalar_tac
      simp only [hdec, ite_true, bind_ok]
      have hlz : (UScalar.cast UScalarTy.Usize (core.num.U8.leading_zeros b)).val = 7 - Nat.log2 b.val := by
        rw [UScalar.cast_val_eq]
        have hbv : b.bv ≠ 0 := fun h => hb0 (by simp [UScalar.val, h])
        have hv : (core.num.U8.leading_zeros b).val = (BitVec.leadingZeros b.bv) % 2 ^ 32 := rfl
        rw [hv, BitVec.leadingZeros, if_neg hbv, ← Nat.log2_eq_log_two,
          show b.bv.toNat = b.val from rfl]
        have := usize_bits_ge32
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      step*
      exact ⟨_, rfl, rfl, by rw [i_post]; ring, by rw [i5_post, i2_post, i1_post, hlz]; omega⟩

/-- `Bytes::stream` takes the next `n` bytes of a block, the rest of `frame`, as one backward
stream: `CUT` when fewer are left, and otherwise the stream `bits_new_spec` gives. -/
theorem stream_spec (self : Bytes) (n : Std.Usize) (frame : Slice Std.U8)
    (hsuf : frame.val.drop (frame.length - self.length) = self.val)
    (h8 : 8 + self.length ≤ frame.length) (hm : 8 * frame.length ≤ Usize.max) :
    Bytes.stream self n frame ⦃ r rest =>
      if self.length < n.val then r = .Err CUT ∧ rest = self
      else rest.val = self.val.drop n.val ∧
        match spec.streamTop (nats (self.val.take n.val)) with
        | none => r = .Err (Error.Invalid (toStr "a zstd stream has no last bit"))
        | some t => ∃ b, r = .Ok b ∧ b.frame = frame ∧
            b.start.val = 8 * (frame.length - self.length) ∧
            b.at.val = 8 * (frame.length - self.length) + t ⦄ := by
  unfold Bytes.stream
  have hsl : self.length ≤ frame.length := by omega
  step as ⟨start, start_post, _⟩
  step
  by_cases hn : n.val ≤ self.val.length
  · obtain ⟨t, ht, -, hrest⟩ := r_post hn
    have hn' : ¬ self.length < n.val := by simp only [Slice.length]; omega
    simp only [ht, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hn', ite_false]
    have hstart : start.val = frame.length - self.length := by rw [start_post]; simp [Slice.len, Slice.length]
    have hfl : frame.length = frame.val.length := rfl
    have hsl' : self.length = self.val.length := rfl
    step as ⟨i2, i2_post⟩
    have hb := bits_new_spec frame start i2 (by omega) (by omega) (by omega) (by omega)
    have hs : (frame.val.drop start.val).take (i2.val - start.val) = self.val.take n.val := by
      rw [hstart, hsuf, i2_post]; congr 1; omega
    rw [hs, hstart] at hb
    step with hb
    exact ⟨hrest, r1_post⟩
  · obtain ⟨hr, hrest⟩ := r_post1 (by omega)
    have hn' : self.length < n.val := by simp only [Slice.length]; omega
    simp only [hr, hrest, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hn', ite_true,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp [core.convert.FromSame.from]

/-- A stream that reaches `Ok`: eight bytes of block before a one-byte stream `0b101`, whose
mark is bit 2, so reading starts at frame bit `8 * 8 + 2`. -/
theorem bits_new_example (frame : Slice Std.U8) (hf : nats frame.val = [0, 0, 0, 0, 0, 0, 0, 0, 5]) :
    Bits.new frame 8#usize 9#usize ⦃ r => ∃ b, r = .Ok b ∧ b.start.val = 64 ∧ b.at.val = 66 ⦄ := by
  have hl : frame.length = 9 := by
    have := congrArg List.length hf; simp [nats] at this; exact this
  have hm : 8 * 9 ≤ Usize.max := by have := usize_size_max; simp only [UScalar.size_def] at this; omega
  apply WP.spec_mono (bits_new_spec frame 8#usize 9#usize (by decide) (by simp [hl]) (by decide)
    (by simpa using hm))
  intro r hr
  have ht : nats ((frame.val.drop (8#usize : Std.Usize).val).take
      ((9#usize : Std.Usize).val - (8#usize : Std.Usize).val)) = [5] := by
    simp only [nats, List.map_take, List.map_drop] at hf ⊢; rw [hf]; rfl
  rw [ht] at hr
  obtain ⟨b, hb, -, h1, h2⟩ := hr
  exact ⟨b, hb, by rw [h1]; rfl, by rw [h2]; rfl⟩

end zstd_decoder
