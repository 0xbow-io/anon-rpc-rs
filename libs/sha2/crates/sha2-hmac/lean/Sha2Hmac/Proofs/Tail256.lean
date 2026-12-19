import Sha2Hmac.Proofs.Chain256
import Sha2Hmac.Proofs.Final256

/-!
# The HMAC-SHA-256 finish from a buffered tail

`sha256.tail_tag` (`src/sha256.rs`) finishes an HMAC whose inner engine holds fewer than 56
buffered bytes. `tailBlock` is the block it compresses into the inner state: the buffered bytes
with `0x80` XORed in at `used`, and the bit length in the last eight bytes. The tag is the outer
state over the padded inner hash (`tailTag`). The portable function writes those bytes into a
copy of the buffer. The aarch64 kernel (`hw.aarch64.sha256.hmac_tail`) builds them in registers:
each group of four words is the buffer's words XOR the words of `MARK` from `64 - used`, which
hold `0x80` at byte `used` and zeros elsewhere, and two lane inserts put the bit length in words
14 and 15; it returns the tag's bytes. `Inst256` proves both equal to `tailTag` on every input, so `tail_tag` is the portable
function, which is what the other targets' proofs rest on.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.C256

/-- Byte `k` of the block the finish compresses. -/
def tailByte (T : List Std.U8) (used : Nat) (bits : Std.U64) (k : Nat) : Std.U8 :=
  if k < 56 then (if k = used then T.getD k 0#u8 ^^^ 128#u8 else T.getD k 0#u8)
  else (core.num.U64.to_be_bytes bits).val.getD (k - 56) 0#u8

/-- The block the finish compresses. -/
def tailBlock (T : List Std.U8) (used : Nat) (bits : Std.U64) : List Std.U8 :=
  (List.range 64).map (tailByte T used bits)

theorem tailBlock_len (T : List Std.U8) (used : Nat) (bits : Std.U64) :
    (tailBlock T used bits).length = 64 := by
  simp only [tailBlock, List.length_map, List.length_range]

theorem tailBlock_getD (T : List Std.U8) (used : Nat) (bits : Std.U64) (k : Nat) (hk : k < 64) :
    (tailBlock T used bits).getD k 0#u8 = tailByte T used bits k := by
  simp only [tailBlock, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

/-- The finish's tag: the outer state over the padded hash of `tailBlock` from the inner state. -/
def tailTag (Si So : Sha256.HashValue) (T : List Std.U8) (used : Nat) (bits : Std.U64) :
    List UInt8 :=
  Model.digest32 (Sha256.compress So (padBlock (Sha256.compress Si (blockOf (tailBlock T used bits)))))

end Sha2Hmac.C256

namespace Sha2Hmac.Hw256

open Arm256 (L)
open C256 (sch hv blockOf padBlock tailByte tailBlock tailBlock_getD tailBlock_len)

/-- Sixteen bytes `f 0` to `f 15` as LD1 and REV32 leave them: four big-endian words. -/
def Rf (f : Nat → Std.U8) : BitVec 128 :=
  lanes32 (be32 (f 0).bv (f 1).bv (f 2).bv (f 3).bv) (be32 (f 4).bv (f 5).bv (f 6).bv (f 7).bv)
    (be32 (f 8).bv (f 9).bv (f 10).bv (f 11).bv) (be32 (f 12).bv (f 13).bv (f 14).bv (f 15).bv)

theorem Rf_congr (f g : Nat → Std.U8) (h : ∀ e, e < 16 → f e = g e) : Rf f = Rf g := by
  simp only [Rf, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide),
    h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide),
    h 14 (by decide), h 15 (by decide)]

theorem xor_be32 (a b c d e f g h : BitVec 8) :
    be32 a b c d ^^^ be32 e f g h = be32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  simp only [be32]
  bits

theorem veor_Rf (f g : Nat → Std.U8) :
    ArmA64.veorq (Rf f) (Rf g) = Rf (fun e => f e ^^^ g e) := by
  simp only [ArmA64.veorq, EOR, Zeros, BitVec.zero_xor, BitVec.and_allOnes, Rf, UScalar.bv_xor]
  rw [BitVec.xor_comm, xor_lanes32, xor_be32, xor_be32, xor_be32, xor_be32]

/-- A block's words `4 i` to `4 i + 3` are bytes `16 i` to `16 i + 15`. -/
theorem Wq_Rf (l : List Std.U8) (hl : 64 ≤ l.length) (i : Nat) (hi : i < 4) :
    Wq (blockOf l) (4 * i) = Rf (fun e => l.getD (16 * i + e) 0#u8) := by
  rw [← L_words l hl i hi]
  simp only [Rf, Nat.add_zero]

/-- Sixteen bytes from offset `o`, loaded, as REV32 leaves them. -/
theorem load16_spec (s : Slice Std.U8) (o : Std.Usize) (ho : o.val + 16 ≤ s.length) :
    hw.aarch64.load16 s o ⦃ r => ArmA64.vrev32q_u8 r = Rf (fun e => s.val.getD (o.val + e) 0#u8) ⦄ := by
  unfold hw.aarch64.load16
  step as ⟨i1, hi1⟩
  step as ⟨s1, hs1, hs1l⟩
  have h : s1.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect, hw.aarch64.load_u8x16, bind_ok, WP.spec_ok, Array.from_val]
  have hg : ∀ e, e < 16 → s1.val.getD e 0#u8 = s.val.getD (o.val + e) 0#u8 := by
    intro e he
    rw [hs1, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩]
  simp only [Rf, vrev32q_u8, vld1q_u8, LD1_8, REV32_lanes8, hg 0 (by decide), hg 1 (by decide),
    hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide), hg 6 (by decide),
    hg 7 (by decide), hg 8 (by decide), hg 9 (by decide), hg 10 (by decide), hg 11 (by decide),
    hg 12 (by decide), hg 13 (by decide), hg 14 (by decide), hg 15 (by decide)]

set_option maxRecDepth 8192 in
/-- `MARK` holds `0x80` at byte 64 and zeros elsewhere. -/
theorem mark_getD (n : Nat) :
    hw.aarch64.MARK.val.getD n 0#u8 = if n = 64 then 128#u8 else 0#u8 := by
  have hM : hw.aarch64.MARK.val =
      List.replicate 64 0#u8 ++ 128#u8 :: List.replicate 63 0#u8 := by
    unfold hw.aarch64.MARK
    rfl
  rw [hM, List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy n 64 with h | h | h
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h), List.getElem?_replicate,
      if_pos h, Option.getD_some, if_neg (by omega)]
  · subst h
    rw [List.getElem?_append_right (by rw [List.length_replicate]), List.length_replicate,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, if_pos rfl]
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
      show n - 64 = (n - 65) + 1 by omega, List.getElem?_cons_succ, List.getElem?_replicate,
      if_neg (show n ≠ 64 by omega)]
    split <;> rfl

theorem xor_zero8 (x : Std.U8) : x ^^^ 0#u8 = x := by
  apply UScalar.eq_of_val_eq
  simp

/-- XORing `MARK` from `64 - used` flips the top bit of byte `used` alone. -/
theorem mark_xor (T : List Std.U8) (used k n : Nat) (hu : used < 56) (hk : k < 56)
    (hn : n = 64 - used + k) :
    T.getD k 0#u8 ^^^ hw.aarch64.MARK.val.getD n 0#u8 =
      if k = used then T.getD k 0#u8 ^^^ 128#u8 else T.getD k 0#u8 := by
  rw [mark_getD]
  by_cases h : k = used
  · simp [h, show n = 64 by omega]
  · simp [h, show n ≠ 64 by omega, xor_zero8]

theorem marked_spec (tail : Slice Std.U8) (ht : tail.length = 64) (a i : Std.Usize)
    (hi : i.val < 4) (ha : a.val ≤ 64) :
    hw.aarch64.sha256.marked tail a i ⦃ r => r = Rf (fun e =>
      tail.val.getD (16 * i.val + e) 0#u8 ^^^
        hw.aarch64.MARK.val.getD (a.val + 16 * i.val + e) 0#u8) ⦄ := by
  unfold hw.aarch64.sha256.marked
  simp only [lift_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hM : (Array.to_slice hw.aarch64.MARK).length = 128 := by
    simp [Slice.length, Array.val_to_slice]
  step with load16_spec (Array.to_slice hw.aarch64.MARK) i2 (by rw [hM]; scalar_tac) as ⟨u, hu⟩
  simp only [generated.vrev32q_u8, generated.vreinterpretq_u32_u8, bind_ok]
  step with words_spec tail ht i hi as ⟨w, hw⟩
  simp only [generated.veorq_u32, WP.spec_ok]
  rw [hu, hw, Wq_Rf tail.val (by scalar_tac) i.val hi, veor_Rf]
  apply Rf_congr
  intro e he
  simp only [Array.val_to_slice, hi2, hi1, Nat.add_assoc]

/-- The block's word `t` for `t < 14`, from the tail and `MARK`. -/
theorem marked_block (tail : List Std.U8) (ht : tail.length = 64) (used : Nat) (bits : Std.U64)
    (hu : used < 56) (a : Nat) (ha : a = 64 - used) (i : Nat) (hi : i < 3) :
    Rf (fun e => tail.getD (16 * i + e) 0#u8 ^^^ hw.aarch64.MARK.val.getD (a + 16 * i + e) 0#u8) =
      Wq (blockOf (tailBlock tail used bits)) (4 * i) := by
  rw [Wq_Rf _ (by rw [tailBlock_len]) i (by omega)]
  apply Rf_congr
  intro e he
  rw [tailBlock_getD _ _ _ _ (by omega),
    mark_xor tail used (16 * i + e) (a + 16 * i + e) hu (by omega) (by omega), tailByte,
    if_pos (show 16 * i + e < 56 by omega)]

/-- The first two words of the last group, from the tail and `MARK`. -/
theorem marked_last (tail : List Std.U8) (used : Nat) (bits : Std.U64) (hu : used < 56) (a : Nat)
    (ha : a = 64 - used) (e : Nat) (he : e < 8) :
    tail.getD (16 * 3 + e) 0#u8 ^^^ hw.aarch64.MARK.val.getD (a + 16 * 3 + e) 0#u8 =
      (tailBlock tail used bits).getD (16 * 3 + e) 0#u8 := by
  rw [tailBlock_getD _ _ _ _ (by omega),
    mark_xor tail used (16 * 3 + e) (a + 16 * 3 + e) hu (by omega) (by omega), tailByte,
    if_pos (show 16 * 3 + e < 56 by omega)]

/-- The eight length bytes as two big-endian words: the high and low halves of `bits`. -/
theorem length_words (bits hi : Std.U64) (hhi : hi.val = bits.val / 2 ^ 32) :
    be32 ((core.num.U64.to_be_bytes bits).val.getD 0 0#u8).bv
        ((core.num.U64.to_be_bytes bits).val.getD 1 0#u8).bv
        ((core.num.U64.to_be_bytes bits).val.getD 2 0#u8).bv
        ((core.num.U64.to_be_bytes bits).val.getD 3 0#u8).bv = (UScalar.cast .U32 hi).bv ∧
      be32 ((core.num.U64.to_be_bytes bits).val.getD 4 0#u8).bv
        ((core.num.U64.to_be_bytes bits).val.getD 5 0#u8).bv
        ((core.num.U64.to_be_bytes bits).val.getD 6 0#u8).bv
        ((core.num.U64.to_be_bytes bits).val.getD 7 0#u8).bv = (UScalar.cast .U32 bits).bv := by
  have hB : ((core.num.U64.to_be_bytes bits).val).map w8 = Model.beBytes 8 bits.val := by
    have h := core.num.U64.to_be_bytes.step_spec bits
    simp only [lift, WP.spec_ok] at h
    rw [h]
    exact be_bytes_w8 bits 8 rfl
  have hl : (core.num.U64.to_be_bytes bits).val.length = 8 := by
    have := congrArg List.length hB
    simpa [C256.beBytes_len] using this
  have hb : ∀ j, j < 8 → w8 ((core.num.U64.to_be_bytes bits).val.getD j 0#u8) =
      UInt8.ofNat (bits.val / 256 ^ (8 - 1 - j)) := by
    intro j hj
    have e1 : w8 ((core.num.U64.to_be_bytes bits).val.getD j 0#u8) =
        (((core.num.U64.to_be_bytes bits).val).map w8)[j]'(by rw [List.length_map]; omega) := by
      rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
    rw [e1]
    simp only [hB, Model.beBytes, List.getElem_map, List.getElem_range]
  have hv := bits.hmax
  have hc32 : ∀ x : Std.U64, (UScalar.cast .U32 x).bv.toNat = x.val % 2 ^ 32 := by
    intro x
    rw [UScalar.bv_toNat, UScalar.cast_val_eq]
    rfl
  constructor
  · rw [be32_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hc32, hhi]
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Model.beNat, List.foldl_cons,
      List.foldl_nil, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      UInt8.toNat_ofNat']
    norm_num
    omega
  · rw [be32_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hc32]
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Model.beNat, List.foldl_cons,
      List.foldl_nil, hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide),
      UInt8.toNat_ofNat']
    norm_num
    omega

theorem last_group (tail : List Std.U8) (used : Nat) (bits hi : Std.U64) (hu : used < 56)
    (hhi : hi.val = bits.val / 2 ^ 32) (a : Nat) (ha : a = 64 - used) :
    vsetq_lane_u32 3 (UScalar.cast .U32 bits).bv
        (vsetq_lane_u32 2 (UScalar.cast .U32 hi).bv
          (Rf (fun e => tail.getD (16 * 3 + e) 0#u8 ^^^
            hw.aarch64.MARK.val.getD (a + 16 * 3 + e) 0#u8))) =
      Wq (blockOf (tailBlock tail used bits)) (4 * 3) := by
  obtain ⟨h0, h1⟩ := length_words bits hi hhi
  rw [Wq_Rf _ (by rw [tailBlock_len]) 3 (by omega)]
  simp only [vsetq_lane_u32, INS, Rf, setElem_lanes32_2, setElem_lanes32_3]
  rw [← h0, ← h1]
  have hm : ∀ e, e < 8 → tail.getD (16 * 3 + e) 0#u8 ^^^
      hw.aarch64.MARK.val.getD (a + 16 * 3 + e) 0#u8 =
        (tailBlock tail used bits).getD (16 * 3 + e) 0#u8 :=
    fun e he => marked_last tail used bits hu a ha e he
  have hl : ∀ e, e < 8 → (tailBlock tail used bits).getD (16 * 3 + (8 + e)) 0#u8 =
      (core.num.U64.to_be_bytes bits).val.getD e 0#u8 := by
    intro e he
    rw [tailBlock_getD _ _ _ _ (by omega), tailByte, if_neg (show ¬ 16 * 3 + (8 + e) < 56 by omega)]
    congr 1
    omega
  rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide), hm 4 (by decide),
    hm 5 (by decide), hm 6 (by decide), hm 7 (by decide)]
  rw [← hl 0 (by decide), ← hl 1 (by decide), ← hl 2 (by decide), ← hl 3 (by decide),
    ← hl 4 (by decide), ← hl 5 (by decide), ← hl 6 (by decide), ← hl 7 (by decide)]

theorem vsetq_ok (L : Std.I32) (n : Nat) (hL : L.val = n) (hn : n ≤ 3) (x : Std.U32)
    (v : uint32x4_t) : generated.vsetq_lane_u32 L x v = ok (vsetq_lane_u32 n x.bv v) := by
  unfold generated.vsetq_lane_u32
  rw [hL, if_pos (by omega)]
  simp

theorem block_minus_8 : sha256.SHA256_BLOCK_LEN - 8#usize = ok 56#usize := by
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  apply eq_ok
  step as ⟨r, hr⟩
  apply UScalar.eq_of_val_eq
  simp [hr, hL]

/-- The kernel compresses `tailBlock` into the inner state and the padded hash into the outer
state, and returns the bytes of the outer hash: the tag. -/
theorem hmac_tail_spec (inner outer : Array Std.U32 8#usize) (tail : Array Std.U8 64#usize)
    (used : Std.Usize) (bits : Std.U64) (hu : used.val < 56) :
    hw.aarch64.sha256.hmac_tail inner outer tail used bits ⦃ r =>
      r.val.map w8 = C256.tailTag (hv inner) (hv outer) tail.val used.val bits ⦄ := by
  have ht : (Array.to_slice tail).length = 64 := by simp [Slice.length, Array.val_to_slice]
  have htv : tail.val.length = 64 := by scalar_tac
  unfold hw.aarch64.sha256.hmac_tail
  step with round_constants_spec as ⟨kv, hk⟩
  apply load_pair_spec
  apply load_pair_spec
  apply load_pair_spec
  rw [tail_pad.1, tail_pad.2]
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  step as ⟨a, ha⟩
  have ha' : a.val = 64 - used.val := by rw [ha, hL]
  step as ⟨h32, hh32, _⟩
  have hhi : h32.val = bits.val / 2 ^ 32 := by
    rw [hh32, Nat.shiftRight_eq_div_pow]
  simp only [lift_eq, bind_ok]
  step with marked_spec (Array.to_slice tail) ht a 3#usize (by decide) (by omega) as ⟨m3, hm3⟩
  simp only [vsetq_ok 2#i32 2 (by scalar_tac) (by decide), vsetq_ok 3#i32 3 (by scalar_tac) (by decide),
    bind_ok]
  step with marked_spec (Array.to_slice tail) ht a 0#usize (by decide) (by omega) as ⟨m0, hm0⟩
  step with marked_spec (Array.to_slice tail) ht a 1#usize (by decide) (by omega) as ⟨m1, hm1⟩
  step with marked_spec (Array.to_slice tail) ht a 2#usize (by decide) (by omega) as ⟨m2, hm2⟩
  simp only [Array.val_to_slice] at hm0 hm1 hm2 hm3
  have e0 : m0 = Wq (blockOf (tailBlock tail.val used.val bits)) 0 := by
    rw [hm0]; exact marked_block tail.val htv used.val bits hu a.val ha' 0 (by decide)
  have e1 : m1 = Wq (blockOf (tailBlock tail.val used.val bits)) 4 := by
    rw [hm1]; exact marked_block tail.val htv used.val bits hu a.val ha' 1 (by decide)
  have e2 : m2 = Wq (blockOf (tailBlock tail.val used.val bits)) 8 := by
    rw [hm2]; exact marked_block tail.val htv used.val bits hu a.val ha' 2 (by decide)
  have e3 : vsetq_lane_u32 3 (U32.bv (UScalar.cast .U32 bits))
      (vsetq_lane_u32 2 (U32.bv (UScalar.cast .U32 h32)) m3) =
        Wq (blockOf (tailBlock tail.val used.val bits)) 12 := by
    rw [hm3]; exact last_group tail.val used.val bits h32 hu hhi a.val ha'
  rw [e3, e0, e1, e2]
  step with compress_regs_spec (hv inner) (blockOf (tailBlock tail.val used.val bits)) kv hk
    as ⟨g0, g1, hg0, hg1⟩
  subst hg0 hg1
  step with compress_regs_pad_spec (hv outer)
    (Sha256.compress (hv inner) (blockOf (tailBlock tail.val used.val bits))) kv hk
    as ⟨o0, o1, ho0, ho1⟩
  subst ho0 ho1
  step with store_spec (Array.repeat 8#usize 0#u32) _ as ⟨w, hw⟩
  step with C256.digest_bytes_spec 32#usize w (by simp) as ⟨r, hr⟩
  rw [hr, hw, List.take_of_length_le (by simp [C256.digest32_len]), C256.tailTag]

/-- With `FEAT_SHA256`, `sha256_hmac_tail` is the kernel. -/
theorem sha256_hmac_tail_spec (inner outer : Array Std.U32 8#usize) (tail : Array Std.U8 64#usize)
    (used : Std.Usize) (bits : Std.U64) (hu : used.val < 56) (hc : cpuHasSha256 = true) :
    hw.aarch64.sha256_hmac_tail inner outer tail used bits ⦃ r =>
      r.val.map w8 = C256.tailTag (hv inner) (hv outer) tail.val used.val bits ⦄ := by
  unfold hw.aarch64.sha256_hmac_tail
  have hlt : used < 56#usize := by scalar_tac
  simp only [hw.aarch64.sha256_available, hc, massert, ↓reduceIte, bind_ok, block_minus_8, hlt]
  exact hmac_tail_spec inner outer tail used bits hu

end Sha2Hmac.Hw256

namespace Sha2Hmac.C256

theorem to_be_bytes_val (bits : Std.U64) :
    (core.num.U64.to_be_bytes bits).val = bits.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
  have h := core.num.U64.to_be_bytes.step_spec bits
  simp only [lift, WP.spec_ok] at h
  exact h

/-- The block the portable function writes: the buffer with byte `used` XORed with `0x80` and
the length in bytes 56 to 63. -/
theorem portable_block (T : List Std.U8) (hT : T.length = 64) (used : Nat) (hu : used < 56)
    (bits : Std.U64) :
    (T.set used (T.getD used 0#u8 ^^^ 128#u8)).setSlice! 56
        (core.num.U64.to_be_bytes bits).val = tailBlock T used bits := by
  have hB : (core.num.U64.to_be_bytes bits).val.length = 8 := by simp
  have hS : ((T.set used (T.getD used 0#u8 ^^^ 128#u8)).setSlice! 56
      (core.num.U64.to_be_bytes bits).val).length = 64 := by
    simp [List.length_setSlice!, hT]
  apply List.ext_getElem (by rw [hS, tailBlock_len])
  intro k h1 h2
  have hk : k < 64 := by rw [hS] at h1; exact h1
  have e := tailBlock_getD T used bits k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
  rw [e, tailByte, ← getElem!_pos ((T.set used (T.getD used 0#u8 ^^^ 128#u8)).setSlice! 56
      (core.num.U64.to_be_bytes bits).val) k h1]
  by_cases h56 : k < 56
  · rw [if_pos h56, List.getElem!_setSlice!_prefix _ _ _ _ h56,
      getElem!_pos (T.set used (T.getD used 0#u8 ^^^ 128#u8)) k (by simp; omega)]
    by_cases hku : k = used
    · subst hku
      rw [if_pos rfl, List.getElem_set_self]
    · rw [if_neg hku, List.getElem_set_ne (Ne.symm hku)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < T.length by omega),
        Option.getD_some]
  · rw [if_neg h56, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩,
      getElem!_pos (core.num.U64.to_be_bytes bits).val (k - 56) (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hB]; omega), Option.getD_some]

end Sha2Hmac.C256
