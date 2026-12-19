import ArmA64.Lanes
import X86_64.Intrinsics

/-!
# The SHA-256 kernel's intrinsics lane by lane

`ArmA64.lanes32 a b c d` is the register with `a` in lane 0 (bits 0 to 31) up to `d` in lane 3.
Each theorem says what one intrinsic computes on registers in that form at the immediates
sha2-hmac's kernel passes, so the kernel's proofs never look below a lane.
-/

namespace X86_64

open ArmA64 (be32 lanes8 lanes32 elem setElem forLoop_four Zeros_lanes32 elem_lanes32_0 elem_lanes32_1
  elem_lanes32_2 elem_lanes32_3 setElem_lanes32_0 setElem_lanes32_1 setElem_lanes32_2
  setElem_lanes32_3 slice_lanes32_0 slice_lanes32_1 slice_lanes32_2 slice_lanes32_3 forLoop_eight
  forLoop_sixteen Zeros_lanes8 setElem_lanes8_0 setElem_lanes8_1 setElem_lanes8_2 setElem_lanes8_3
  setElem_lanes8_4 setElem_lanes8_5 setElem_lanes8_6 setElem_lanes8_7 setElem_lanes8_8
  setElem_lanes8_9 setElem_lanes8_10 setElem_lanes8_11 setElem_lanes8_12 setElem_lanes8_13
  setElem_lanes8_14 setElem_lanes8_15 elem_lanes8_32_0 elem_lanes8_32_1 elem_lanes8_32_2
  elem_lanes8_32_3)

theorem set_epi32_lanes (a b c d : BitVec 32) : _mm_set_epi32 d c b a = lanes32 a b c d := rfl

theorem zero_lanes32 : (0 : BitVec 128) = lanes32 0 0 0 0 := Zeros_lanes32
theorem zero_lanes8 : (0 : BitVec 128) = lanes8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := Zeros_lanes8

theorem add_epi32_lanes (a b c d e f g h : BitVec 32) :
    _mm_add_epi32 (lanes32 a b c d) (lanes32 e f g h) =
      lanes32 (a + e) (b + f) (c + g) (d + h) := by
  simp only [_mm_add_epi32, PADDD, forLoop_four, zero_lanes32, elem_lanes32_0, elem_lanes32_1,
    elem_lanes32_2, elem_lanes32_3, setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2,
    setElem_lanes32_3]

/-- `PSHUFD` with the lane numbers `n0` to `n3` in its immediate. -/
theorem PSHUFD_lanes (src : BitVec 128) (order : Nat) :
    PSHUFD src order = lanes32 (elem src (order % 4) 32) (elem src (order / 4 % 4) 32)
      (elem src (order / 16 % 4) 32) (elem src (order / 64 % 4) 32) := by
  simp only [PSHUFD, forLoop_four, zero_lanes32, setElem_lanes32_0, setElem_lanes32_1,
    setElem_lanes32_2, setElem_lanes32_3, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.reducePow]

theorem shuffle_epi32_0e (a b c d : BitVec 32) :
    _mm_shuffle_epi32 0x0e (lanes32 a b c d) = lanes32 c d a a := by
  simp only [_mm_shuffle_epi32, PSHUFD_lanes, Nat.reduceDiv, Nat.reduceMod, elem_lanes32_0,
    elem_lanes32_2, elem_lanes32_3]

theorem shuffle_epi32_b1 (a b c d : BitVec 32) :
    _mm_shuffle_epi32 0xb1 (lanes32 a b c d) = lanes32 b a d c := by
  simp only [_mm_shuffle_epi32, PSHUFD_lanes, Nat.reduceDiv, Nat.reduceMod, elem_lanes32_0,
    elem_lanes32_1, elem_lanes32_2, elem_lanes32_3]

theorem shuffle_epi32_1b (a b c d : BitVec 32) :
    _mm_shuffle_epi32 0x1b (lanes32 a b c d) = lanes32 d c b a := by
  simp only [_mm_shuffle_epi32, PSHUFD_lanes, Nat.reduceDiv, Nat.reduceMod, elem_lanes32_0,
    elem_lanes32_1, elem_lanes32_2, elem_lanes32_3]

set_option maxRecDepth 4096 in
theorem alignr_epi8_4 (a b c d e f g h : BitVec 32) :
    _mm_alignr_epi8 4 (lanes32 e f g h) (lanes32 a b c d) = lanes32 b c d e := by
  simp only [_mm_alignr_epi8, PALIGNR, Nat.reduceMul]
  bits

set_option maxRecDepth 4096 in
theorem alignr_epi8_8 (a b c d e f g h : BitVec 32) :
    _mm_alignr_epi8 8 (lanes32 e f g h) (lanes32 a b c d) = lanes32 c d e f := by
  simp only [_mm_alignr_epi8, PALIGNR, Nat.reduceMul]
  bits

/-- Two 16-bit words are one lane. -/
theorem blend_epi16_f0 (a b c d e f g h : BitVec 32) :
    _mm_blend_epi16 0xf0 (lanes32 a b c d) (lanes32 e f g h) = lanes32 a b g h := by
  simp only [_mm_blend_epi16, PBLENDW, forLoop_eight, show Nat.testBit 0xf0 0 = false by decide,
    show Nat.testBit 0xf0 1 = false by decide, show Nat.testBit 0xf0 2 = false by decide,
    show Nat.testBit 0xf0 3 = false by decide, show Nat.testBit 0xf0 4 = true by decide,
    show Nat.testBit 0xf0 5 = true by decide, show Nat.testBit 0xf0 6 = true by decide,
    show Nat.testBit 0xf0 7 = true by decide, Bool.false_eq_true, ite_false, ite_true]
  bits

theorem extract_epi32_0 (a b c d : BitVec 32) : _mm_extract_epi32 0 (lanes32 a b c d) = a :=
  elem_lanes32_0 a b c d
theorem extract_epi32_1 (a b c d : BitVec 32) : _mm_extract_epi32 1 (lanes32 a b c d) = b :=
  elem_lanes32_1 a b c d
theorem extract_epi32_2 (a b c d : BitVec 32) : _mm_extract_epi32 2 (lanes32 a b c d) = c :=
  elem_lanes32_2 a b c d
theorem extract_epi32_3 (a b c d : BitVec 32) : _mm_extract_epi32 3 (lanes32 a b c d) = d :=
  elem_lanes32_3 a b c d

/-- `SHA256RNDS2` runs two rounds: the result holds the new `A`, `B`, `E`, `F`, and the new `C`,
`D`, `G`, `H` are the old `A`, `B`, `E`, `F`. -/
theorem sha256rnds2_lanes (A B C D E F G H w0 w1 w2 w3 : BitVec 32) :
    _mm_sha256rnds2_epu32 (lanes32 H G D C) (lanes32 F E B A) (lanes32 w0 w1 w2 w3) =
      let v := ((Rnds.mk A B C D E F G H).next w0).next w1
      lanes32 v.F v.E v.B v.A := by
  simp only [_mm_sha256rnds2_epu32, SHA256RNDS2, slice_lanes32_0, slice_lanes32_1,
    slice_lanes32_2, slice_lanes32_3]
  rfl

theorem sha256msg1_lanes (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    _mm_sha256msg1_epu32 (lanes32 w0 w1 w2 w3) (lanes32 w4 w5 w6 w7) =
      lanes32 (w0 + sigma0 w1) (w1 + sigma0 w2) (w2 + sigma0 w3) (w3 + sigma0 w4) := by
  simp only [_mm_sha256msg1_epu32, SHA256MSG1, slice_lanes32_0, slice_lanes32_1,
    slice_lanes32_2, slice_lanes32_3]
  rfl

theorem sha256msg2_lanes (s0 s1 s2 s3 w12 w13 w14 w15 : BitVec 32) :
    _mm_sha256msg2_epu32 (lanes32 s0 s1 s2 s3) (lanes32 w12 w13 w14 w15) =
      let r0 := s0 + sigma1 w14
      let r1 := s1 + sigma1 w15
      lanes32 r0 r1 (s2 + sigma1 r0) (s3 + sigma1 r1) := by
  simp only [_mm_sha256msg2_epu32, SHA256MSG2, slice_lanes32_0, slice_lanes32_1,
    slice_lanes32_2, slice_lanes32_3]
  rfl

theorem elem_lanes8_0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 0 8 = b0 := by
  bits
theorem elem_lanes8_1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 1 8 = b1 := by
  bits
theorem elem_lanes8_2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 2 8 = b2 := by
  bits
theorem elem_lanes8_3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 3 8 = b3 := by
  bits
theorem elem_lanes8_4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 4 8 = b4 := by
  bits
theorem elem_lanes8_5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 5 8 = b5 := by
  bits
theorem elem_lanes8_6 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 6 8 = b6 := by
  bits
theorem elem_lanes8_7 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 7 8 = b7 := by
  bits
theorem elem_lanes8_8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 8 8 = b8 := by
  bits
theorem elem_lanes8_9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 9 8 = b9 := by
  bits
theorem elem_lanes8_10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 10 8 = b10 := by
  bits
theorem elem_lanes8_11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 11 8 = b11 := by
  bits
theorem elem_lanes8_12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 12 8 = b12 := by
  bits
theorem elem_lanes8_13 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 13 8 = b13 := by
  bits
theorem elem_lanes8_14 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 14 8 = b14 := by
  bits
theorem elem_lanes8_15 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 15 8 = b15 := by
  bits

theorem lanes32_elem (r : BitVec 128) :
    lanes32 (elem r 0 32) (elem r 1 32) (elem r 2 32) (elem r 3 32) = r := by
  bits

/-- `PSHUFB` by the control the kernel loads a block with reverses the octets of each lane. -/
theorem shuffle_epi8_swap (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    _mm_shuffle_epi8 (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
        (_mm_set_epi64x 0x0c0d0e0f08090a0b 0x0405060700010203) =
      lanes32 (be32 b0 b1 b2 b3) (be32 b4 b5 b6 b7) (be32 b8 b9 b10 b11) (be32 b12 b13 b14 b15) := by
  have hi : ∀ i, i < 16 → (_mm_set_epi64x 0x0c0d0e0f08090a0b 0x0405060700010203).getLsbD
      (8 * i + 7) = false := by decide
  have ix : ∀ i, i < 16 → ((_mm_set_epi64x 0x0c0d0e0f08090a0b 0x0405060700010203).extractLsb'
      (8 * i) 4).toNat = 4 * (i / 4) + (3 - i % 4) := by decide
  simp only [_mm_shuffle_epi8, PSHUFB, forLoop_sixteen, zero_lanes8,
    hi 0 (by decide), hi 1 (by decide), hi 2 (by decide), hi 3 (by decide), hi 4 (by decide),
    hi 5 (by decide), hi 6 (by decide), hi 7 (by decide), hi 8 (by decide), hi 9 (by decide),
    hi 10 (by decide), hi 11 (by decide), hi 12 (by decide), hi 13 (by decide), hi 14 (by decide),
    hi 15 (by decide), ix 0 (by decide), ix 1 (by decide), ix 2 (by decide), ix 3 (by decide),
    ix 4 (by decide), ix 5 (by decide), ix 6 (by decide), ix 7 (by decide), ix 8 (by decide),
    ix 9 (by decide), ix 10 (by decide), ix 11 (by decide), ix 12 (by decide), ix 13 (by decide),
    ix 14 (by decide), ix 15 (by decide)]
  simp only [
    Bool.false_eq_true, ite_false, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, elem_lanes8_0, elem_lanes8_1, elem_lanes8_2, elem_lanes8_3, elem_lanes8_4,
    elem_lanes8_5, elem_lanes8_6, elem_lanes8_7, elem_lanes8_8, elem_lanes8_9, elem_lanes8_10,
    elem_lanes8_11, elem_lanes8_12, elem_lanes8_13, elem_lanes8_14, elem_lanes8_15,
    setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3, setElem_lanes8_4,
    setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8, setElem_lanes8_9,
    setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13, setElem_lanes8_14,
    setElem_lanes8_15]
  rw [← lanes32_elem (lanes8 b3 b2 b1 b0 b7 b6 b5 b4 b11 b10 b9 b8 b15 b14 b13 b12), elem_lanes8_32_0,
    elem_lanes8_32_1, elem_lanes8_32_2, elem_lanes8_32_3]
  rfl

end X86_64
