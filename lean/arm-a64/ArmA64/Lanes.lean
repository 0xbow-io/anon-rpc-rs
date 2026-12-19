import ArmA64.Intrinsics

/-!
# The instructions lane by lane

The kernels keep a SHA-256 state as two registers of four 32-bit lanes and a SHA-512 state as
four registers of two 64-bit lanes. `lanes32 a b c d` is the register with `a` in lane 0 (bits 0
to 31) up to `d` in lane 3, and `lanes64 a b` the register with `a` in bits 0 to 63. Each theorem
here says what one instruction model computes on registers in that form, as a function of the
lanes, so the kernel proofs never look below a lane.
-/

namespace ArmA64

/-- The register with 32-bit lanes `a`, `b`, `c`, `d`, lane 0 first. -/
def lanes32 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

/-- The register with 64-bit lanes `a`, `b`, lane 0 first. -/
def lanes64 (a b : BitVec 64) : BitVec 128 := b ++ a

/-- The register with bytes `b0` to `b15`, byte 0 first. -/
def lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) : BitVec 128 :=
  b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++ b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

theorem all_lt_succ {p : Nat → Prop} {n : Nat} :
    (∀ i, i < n + 1 → p i) ↔ (∀ i, i < n → p i) ∧ p n := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · intro ⟨h, hn⟩ i hi
    by_cases e : i = n
    · subst e
      exact hn
    · exact h i (by omega)

theorem all_lt_zero {p : Nat → Prop} : (∀ i, i < 0 → p i) ↔ True := by
  simp

/-- Proves an equation of bit vectors of a fixed width one bit at a time: one conjunct per bit
position, each side's bit rewritten by the `getLsbD` lemmas and then evaluated, every position
being a numeral. -/
macro "bits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  simp only [all_lt_succ, all_lt_zero, true_and]
  simp only [lanes8, lanes32, lanes64, slice, elem, setElem, setSlice, setBits, Zeros, ZeroExtend,
    BitVec.ofNat_eq_ofNat, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight,
      BitVec.getLsbD_rotateLeft]
  simp (disch := decide) only [BitVec.getLsbD_of_ge, Nat.reduceSub, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, decide_true, decide_false,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
    Bool.or_false, Bool.false_or, and_self, and_true]))

/-- The same for widths and positions that are variables: bit `i` of each side by the `getLsbD`
lemmas and the extra rewrites, then a case split on the ranges `i` falls in, each case closed by
arithmetic on the bit positions. -/
syntax "bits_sym" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| bits_sym) => `(tactic| bits_sym [])
  | `(tactic| bits_sym [$extra,*]) => `(tactic| (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [ZeroExtend, Zeros, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight,
      BitVec.getLsbD_rotateLeft]
    try simp only [$extra,*]
    repeat' split
    all_goals try simp (disch := omega) only [decide_eq_true, decide_eq_false,
      BitVec.getLsbD_of_ge, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or]
    all_goals first
      | omega
      | exact congrArg (BitVec.getLsbD _) (by omega)))

/-! ## The ASL shifts as Lean's -/

theorem LSR_eq {N : Nat} (x : BitVec N) (s : Nat) (h : 0 < s) : LSR x s = x >>> s := by
  simp only [LSR, LSR_C, show s ≠ 0 by omega, ↓reduceIte]
  bits_sym

theorem LSL_eq {N : Nat} (x : BitVec N) (s : Nat) (h : 0 < s) : LSL x s = x <<< s := by
  simp only [LSL, LSL_C, show s ≠ 0 by omega, ↓reduceIte]
  bits_sym

theorem ROR_eq {N : Nat} (x : BitVec N) (s : Nat) (h0 : 0 < s) (h : s < N) :
    ROR x s = x.rotateRight s := by
  simp only [ROR, ROR_C, show s ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt h, LSR_eq _ _ h0,
    LSL_eq _ _ (show 0 < N - s by omega)]
  bits_sym [Nat.mod_eq_of_lt h]

theorem ROL_eq {N : Nat} (x : BitVec N) (s : Nat) (h0 : 0 < s) (h : s < N) :
    ROL x s = x.rotateLeft s := by
  simp only [ROL, show s ≠ 0 by omega, ↓reduceIte,
    ROR_eq _ _ (show 0 < N - s by omega) (show N - s < N by omega)]
  bits_sym [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show N - s < N by omega)]

theorem forLoop_two {α : Type} (body : Nat → α → α) (init : α) :
    forLoop 2 body init = body 1 (body 0 init) := rfl

theorem forLoop_four {α : Type} (body : Nat → α → α) (init : α) :
    forLoop 4 body init = body 3 (body 2 (body 1 (body 0 init))) := rfl

/-! ## Lanes of 32 bits -/

theorem Zeros_lanes32 : Zeros 128 = lanes32 0 0 0 0 := by bits

theorem slice_lanes32_0 (a b c d : BitVec 32) : slice (lanes32 a b c d) 31 0 = a := by bits
theorem slice_lanes32_1 (a b c d : BitVec 32) : slice (lanes32 a b c d) 63 32 = b := by bits
theorem slice_lanes32_2 (a b c d : BitVec 32) : slice (lanes32 a b c d) 95 64 = c := by bits
theorem slice_lanes32_3 (a b c d : BitVec 32) : slice (lanes32 a b c d) 127 96 = d := by bits

theorem elem_lanes32_0 (a b c d : BitVec 32) : elem (lanes32 a b c d) 0 32 = a := by bits
theorem elem_lanes32_1 (a b c d : BitVec 32) : elem (lanes32 a b c d) 1 32 = b := by bits
theorem elem_lanes32_2 (a b c d : BitVec 32) : elem (lanes32 a b c d) 2 32 = c := by bits
theorem elem_lanes32_3 (a b c d : BitVec 32) : elem (lanes32 a b c d) 3 32 = d := by bits

theorem setElem_lanes32_0 (a b c d v : BitVec 32) :
    setElem (lanes32 a b c d) 0 32 v = lanes32 v b c d := by bits
theorem setElem_lanes32_1 (a b c d v : BitVec 32) :
    setElem (lanes32 a b c d) 1 32 v = lanes32 a v c d := by bits
theorem setElem_lanes32_2 (a b c d v : BitVec 32) :
    setElem (lanes32 a b c d) 2 32 v = lanes32 a b v d := by bits
theorem setElem_lanes32_3 (a b c d v : BitVec 32) :
    setElem (lanes32 a b c d) 3 32 v = lanes32 a b c v := by bits

theorem setBits_lanes32_3 (a b c d v : BitVec 32) :
    setBits (lanes32 a b c d) 127 96 v = lanes32 a b c v := by bits

set_option maxRecDepth 4096 in
/-- SHA256H's and SHA256H2's `ROL(y :: x, 32)` moves every lane of the pair up one place. -/
theorem ROL_lanes32 (a b c d e f g h : BitVec 32) :
    ROL (N := 256) (lanes32 e f g h ++ lanes32 a b c d) 32 =
      lanes32 d e f g ++ lanes32 h a b c := by
  rw [ROL_eq _ _ (by decide) (by decide)]
  bits

theorem extract_lo (x y : BitVec 128) : (x ++ y).extractLsb' 0 128 = y := by bits
theorem extract_hi (x y : BitVec 128) : (x ++ y).extractLsb' 128 128 = x := by bits

/-- SHA256SU0's and SHA256SU1's `T = operand2[31:0] :: operand1[127:32]`. -/
theorem concat_lanes32 (a b c d e f g h : BitVec 32) :
    (slice (lanes32 e f g h) 31 0 ++ slice (lanes32 a b c d) 127 32 : BitVec 128) =
      lanes32 b c d e := by bits

theorem slice_lanes32_hi (a b c d : BitVec 32) : slice (lanes32 a b c d) 127 64 = d ++ c := by
  bits

theorem slice_lanes32_lo (a b c d : BitVec 32) : slice (lanes32 a b c d) 63 0 = b ++ a := by
  bits

theorem elem_pair_0 (a b : BitVec 32) : elem (b ++ a) 0 32 = a := by bits
theorem elem_pair_1 (a b : BitVec 32) : elem (b ++ a) 1 32 = b := by bits

/-! ## SHA-256 -/

/-- The working variables `a` to `h` of SHA-256, as the instructions hold them. -/
structure Vars32 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32

/-- One iteration of `SHA256hash`'s loop on the working variables, with `kw` the sum of the
round's constant and message word. -/
def Vars32.round (v : Vars32) (kw : BitVec 32) : Vars32 :=
  let t := v.h + SHA256hashSIGMA1 v.e + SHAchoose v.e v.f v.g + kw
  ⟨t + SHA256hashSIGMA0 v.a + SHAmajority v.a v.b v.c, v.a, v.b, v.c, t + v.d, v.e, v.f, v.g⟩

/-- Four rounds with the words `w0` to `w3`. -/
def Vars32.round4 (v : Vars32) (w0 w1 w2 w3 : BitVec 32) : Vars32 :=
  (((v.round w0).round w1).round w2).round w3

theorem SHA256hashStep_lanes (w : BitVec 128) (n : Nat) (v : Vars32) :
    SHA256hashStep w n (lanes32 v.a v.b v.c v.d, lanes32 v.e v.f v.g v.h) =
      let r := v.round (elem w n 32)
      (lanes32 r.a r.b r.c r.d, lanes32 r.e r.f r.g r.h) := by
  simp only [SHA256hashStep, slice_lanes32_0, slice_lanes32_1, slice_lanes32_2, slice_lanes32_3,
    setBits_lanes32_3, ROL_lanes32, extract_lo, extract_hi, Vars32.round]

theorem SHA256hash_lanes (v : Vars32) (w0 w1 w2 w3 : BitVec 32) :
    forLoop 4 (SHA256hashStep (lanes32 w0 w1 w2 w3))
        (lanes32 v.a v.b v.c v.d, lanes32 v.e v.f v.g v.h) =
      let r := v.round4 w0 w1 w2 w3
      (lanes32 r.a r.b r.c r.d, lanes32 r.e r.f r.g r.h) := by
  rw [forLoop_four]
  simp only [SHA256hashStep_lanes, elem_lanes32_0, elem_lanes32_1, elem_lanes32_2,
    elem_lanes32_3, Vars32.round4]

/-- `SHA256H` runs four rounds and returns the new `a`, `b`, `c`, `d`. -/
theorem SHA256H_lanes (v : Vars32) (w0 w1 w2 w3 : BitVec 32) :
    SHA256H (lanes32 v.a v.b v.c v.d) (lanes32 v.e v.f v.g v.h) (lanes32 w0 w1 w2 w3) =
      let r := v.round4 w0 w1 w2 w3
      lanes32 r.a r.b r.c r.d := by
  simp only [SHA256H, SHA256hash, SHA256hash_lanes, ite_true]

/-- `SHA256H2` runs the same four rounds and returns the new `e`, `f`, `g`, `h`. -/
theorem SHA256H2_lanes (v : Vars32) (w0 w1 w2 w3 : BitVec 32) :
    SHA256H2 (lanes32 v.e v.f v.g v.h) (lanes32 v.a v.b v.c v.d) (lanes32 w0 w1 w2 w3) =
      let r := v.round4 w0 w1 w2 w3
      lanes32 r.e r.f r.g r.h := by
  simp only [SHA256H2, SHA256hash, SHA256hash_lanes, Bool.false_eq_true, ite_false]

/-- SHA256SU0's and SHA256SU1's `σ` functions as the pseudocode writes them. -/
def sigma0_32 (x : BitVec 32) : BitVec 32 := ROR x 7 ^^^ ROR x 18 ^^^ LSR x 3
def sigma1_32 (x : BitVec 32) : BitVec 32 := ROR x 17 ^^^ ROR x 19 ^^^ LSR x 10

theorem SHA256SU0_lanes (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    SHA256SU0 (lanes32 w0 w1 w2 w3) (lanes32 w4 w5 w6 w7) =
      lanes32 (sigma0_32 w1 + w0) (sigma0_32 w2 + w1) (sigma0_32 w3 + w2)
        (sigma0_32 w4 + w3) := by
  simp only [SHA256SU0, concat_lanes32, forLoop_four, Zeros_lanes32, elem_lanes32_0,
    elem_lanes32_1, elem_lanes32_2, elem_lanes32_3, setElem_lanes32_0, setElem_lanes32_1,
    setElem_lanes32_2, setElem_lanes32_3, sigma0_32]

/-- SHA256SU1 on SHA256SU0's result `s` finishes four schedule words: each is
`σ1(W[t-2]) + s + W[t-7]`, the last two from the first two. -/
theorem SHA256SU1_lanes (s0 s1 s2 s3 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) :
    SHA256SU1 (lanes32 s0 s1 s2 s3) (lanes32 w8 w9 w10 w11) (lanes32 w12 w13 w14 w15) =
      let r0 := sigma1_32 w14 + s0 + w9
      let r1 := sigma1_32 w15 + s1 + w10
      lanes32 r0 r1 (sigma1_32 r0 + s2 + w11) (sigma1_32 r1 + s3 + w12) := by
  have i0 : 0 + 2 - 2 = 0 := rfl
  have i1 : 1 + 2 - 2 = 1 := rfl
  have i2 : 0 + 2 = 2 := rfl
  have i3 : 1 + 2 = 3 := rfl
  simp only [SHA256SU1, concat_lanes32, slice_lanes32_hi, forLoop_two, Zeros_lanes32,
    elem_pair_0, elem_pair_1, elem_lanes32_0, elem_lanes32_1, elem_lanes32_2, elem_lanes32_3,
    setElem_lanes32_0, setElem_lanes32_1, i0, i1, i2, i3]
  simp only [setElem_lanes32_2, setElem_lanes32_3,
    slice_lanes32_lo, elem_pair_0, elem_pair_1, sigma1_32]

/-! ## Lane-wise addition, extraction, byte reversal -/

theorem ADD32_lanes (a b c d e f g h : BitVec 32) :
    ADD 32 (lanes32 a b c d) (lanes32 e f g h) = lanes32 (a + e) (b + f) (c + g) (d + h) := by
  simp only [ADD, Nat.reduceDiv, forLoop_four, Zeros_lanes32, elem_lanes32_0, elem_lanes32_1,
    elem_lanes32_2, elem_lanes32_3, setElem_lanes32_0, setElem_lanes32_1, setElem_lanes32_2,
    setElem_lanes32_3]

theorem UMOV32_lanes_0 (a b c d : BitVec 32) : UMOV 32 0 (lanes32 a b c d) = a := by
  simp only [UMOV, ZeroExtend, elem_lanes32_0, BitVec.setWidth_eq]
theorem UMOV32_lanes_1 (a b c d : BitVec 32) : UMOV 32 1 (lanes32 a b c d) = b := by
  simp only [UMOV, ZeroExtend, elem_lanes32_1, BitVec.setWidth_eq]
theorem UMOV32_lanes_2 (a b c d : BitVec 32) : UMOV 32 2 (lanes32 a b c d) = c := by
  simp only [UMOV, ZeroExtend, elem_lanes32_2, BitVec.setWidth_eq]
theorem UMOV32_lanes_3 (a b c d : BitVec 32) : UMOV 32 3 (lanes32 a b c d) = d := by
  simp only [UMOV, ZeroExtend, elem_lanes32_3, BitVec.setWidth_eq]

theorem LD1_32 (mem : Nat → BitVec 32) : LD1 32 mem = lanes32 (mem 0) (mem 1) (mem 2) (mem 3) := by
  simp only [LD1, Nat.reduceDiv, forLoop_four, Zeros_lanes32, setElem_lanes32_0,
    setElem_lanes32_1, setElem_lanes32_2, setElem_lanes32_3]

/-! ## Lanes of 64 bits -/

theorem Zeros_lanes64 : Zeros 128 = lanes64 0 0 := by bits

theorem slice_lanes64_0 (a b : BitVec 64) : slice (lanes64 a b) 63 0 = a := by bits
theorem slice_lanes64_1 (a b : BitVec 64) : slice (lanes64 a b) 127 64 = b := by bits
theorem elem_lanes64_0 (a b : BitVec 64) : elem (lanes64 a b) 0 64 = a := by bits
theorem elem_lanes64_1 (a b : BitVec 64) : elem (lanes64 a b) 1 64 = b := by bits

theorem setBits_lanes64_0 (a b v : BitVec 64) : setBits (lanes64 a b) 63 0 v = lanes64 v b := by
  bits
theorem setBits_lanes64_1 (a b v : BitVec 64) :
    setBits (lanes64 a b) 127 64 v = lanes64 a v := by bits
theorem setElem_lanes64_0 (a b v : BitVec 64) : setElem (lanes64 a b) 0 64 v = lanes64 v b := by
  bits
theorem setElem_lanes64_1 (a b v : BitVec 64) : setElem (lanes64 a b) 1 64 v = lanes64 a v := by
  bits

/-- SHA512SU0's `w[127:71]` and `x[63:7]`, and SHA512SU1's `x[127:70]` and `x[63:6]`. -/
theorem slice_lanes64_71 (a b : BitVec 64) : slice (lanes64 a b) 127 71 = slice b 63 7 := by bits
theorem slice_lanes64_70 (a b : BitVec 64) : slice (lanes64 a b) 127 70 = slice b 63 6 := by bits
theorem slice_lanes64_7 (a b : BitVec 64) : slice (lanes64 a b) 63 7 = slice a 63 7 := by bits
theorem slice_lanes64_6 (a b : BitVec 64) : slice (lanes64 a b) 63 6 = slice a 63 6 := by bits

/-- SHA512H's and SHA512H2's `Σ` functions and SHA512SU0's and SHA512SU1's `σ` functions as the
pseudocode writes them. -/
def Sigma0_64 (x : BitVec 64) : BitVec 64 := ROR x 28 ^^^ ROR x 34 ^^^ ROR x 39
def Sigma1_64 (x : BitVec 64) : BitVec 64 := ROR x 14 ^^^ ROR x 18 ^^^ ROR x 41
def sigma0_64 (x : BitVec 64) : BitVec 64 := ROR x 1 ^^^ ROR x 8 ^^^ (0#7 ++ slice x 63 7)
def sigma1_64 (x : BitVec 64) : BitVec 64 := ROR x 19 ^^^ ROR x 61 ^^^ (0#6 ++ slice x 63 6)

/-- `SHA512H`: the two `T1` values of a pair of rounds, the earlier round's in lane 1. -/
theorem SHA512H_lanes (w0 w1 x0 x1 y0 y1 : BitVec 64) :
    SHA512H (lanes64 w0 w1) (lanes64 x0 x1) (lanes64 y0 y1) =
      let hi := ((y1 &&& x0) ^^^ (~~~y1 &&& x1)) + Sigma1_64 y1 + w1
      let tmp := hi + y0
      lanes64 (((tmp &&& y1) ^^^ (~~~tmp &&& x0)) + Sigma1_64 tmp + w0) hi := by
  simp only [SHA512H, Zeros_lanes64, slice_lanes64_0, slice_lanes64_1, setBits_lanes64_0,
    setBits_lanes64_1, Sigma1_64]

/-- `SHA512H2`: the two new `a` values of a pair of rounds, the earlier round's in lane 1. -/
theorem SHA512H2_lanes (w0 w1 x0 x1 y0 y1 : BitVec 64) :
    SHA512H2 (lanes64 w0 w1) (lanes64 x0 x1) (lanes64 y0 y1) =
      let hi := SHAmajority x0 y1 y0 + Sigma0_64 y0 + w1
      lanes64 (SHAmajority hi y0 y1 + Sigma0_64 hi + w0) hi := by
  simp only [SHA512H2, Zeros_lanes64, slice_lanes64_0, slice_lanes64_1, setBits_lanes64_0,
    setBits_lanes64_1, Sigma0_64]

theorem SHA512SU0_lanes (w0 w1 x0 x1 : BitVec 64) :
    SHA512SU0 (lanes64 w0 w1) (lanes64 x0 x1) = lanes64 (w0 + sigma0_64 w1) (w1 + sigma0_64 x0) := by
  simp only [SHA512SU0, Zeros_lanes64, slice_lanes64_0, slice_lanes64_1, slice_lanes64_71,
    slice_lanes64_7, setBits_lanes64_0, setBits_lanes64_1, sigma0_64]

theorem SHA512SU1_lanes (w0 w1 x0 x1 y0 y1 : BitVec 64) :
    SHA512SU1 (lanes64 w0 w1) (lanes64 x0 x1) (lanes64 y0 y1) =
      lanes64 (w0 + sigma1_64 x0 + y0) (w1 + sigma1_64 x1 + y1) := by
  simp only [SHA512SU1, Zeros_lanes64, slice_lanes64_0, slice_lanes64_1, slice_lanes64_70,
    slice_lanes64_6, setBits_lanes64_0, setBits_lanes64_1, sigma1_64]

theorem EXT_lanes64 (a b c d : BitVec 64) :
    EXT (lanes64 a b) (lanes64 c d) (1 * 8) = lanes64 b c := by
  simp only [EXT]
  bits

theorem ADD64_lanes (a b c d : BitVec 64) :
    ADD 64 (lanes64 a b) (lanes64 c d) = lanes64 (a + c) (b + d) := by
  simp only [ADD, Nat.reduceDiv, forLoop_two, Zeros_lanes64, elem_lanes64_0, elem_lanes64_1,
    setElem_lanes64_0, setElem_lanes64_1]

theorem UMOV64_lanes_0 (a b : BitVec 64) : UMOV 64 0 (lanes64 a b) = a := by
  simp only [UMOV, ZeroExtend, elem_lanes64_0, BitVec.setWidth_eq]
theorem UMOV64_lanes_1 (a b : BitVec 64) : UMOV 64 1 (lanes64 a b) = b := by
  simp only [UMOV, ZeroExtend, elem_lanes64_1, BitVec.setWidth_eq]

theorem LD1_64 (mem : Nat → BitVec 64) : LD1 64 mem = lanes64 (mem 0) (mem 1) := by
  simp only [LD1, Nat.reduceDiv, forLoop_two, Zeros_lanes64, setElem_lanes64_0, setElem_lanes64_1]

/-! ## Bytes: LD1, REV32, REV64 -/

theorem forLoop_eight {α : Type} (body : Nat → α → α) (init : α) :
    forLoop 8 body init =
      body 7 (body 6 (body 5 (body 4 (body 3 (body 2 (body 1 (body 0 init))))))) := rfl

theorem forLoop_sixteen {α : Type} (body : Nat → α → α) (init : α) :
    forLoop 16 body init =
      body 15 (body 14 (body 13 (body 12 (body 11 (body 10 (body 9 (body 8
        (body 7 (body 6 (body 5 (body 4 (body 3 (body 2 (body 1 (body 0 init))))))))))))))) :=
  rfl

theorem Zeros_lanes8 : Zeros 128 = lanes8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by bits
theorem setElem_lanes8_0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 0 8 v =
      lanes8 v b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 1 8 v =
      lanes8 b0 v b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 2 8 v =
      lanes8 b0 b1 v b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 3 8 v =
      lanes8 b0 b1 b2 v b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 4 8 v =
      lanes8 b0 b1 b2 b3 v b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 5 8 v =
      lanes8 b0 b1 b2 b3 b4 v b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_6 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 6 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 v b7 b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_7 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 7 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 v b8 b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 8 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 v b9 b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 9 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 v b10 b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 10 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 v b11 b12 b13 b14 b15 := by bits
theorem setElem_lanes8_11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 11 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 v b12 b13 b14 b15 := by bits
theorem setElem_lanes8_12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 12 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 v b13 b14 b15 := by bits
theorem setElem_lanes8_13 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 13 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 v b14 b15 := by bits
theorem setElem_lanes8_14 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 14 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 v b15 := by bits
theorem setElem_lanes8_15 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 v : BitVec 8) :
    setElem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 15 8 v =
      lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 v := by bits
theorem LD1_8 (mem : Nat → BitVec 8) :
    LD1 8 mem = lanes8 (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5) (mem 6) (mem 7) (mem 8)
      (mem 9) (mem 10) (mem 11) (mem 12) (mem 13) (mem 14) (mem 15) := by
  simp only [LD1, Nat.reduceDiv, forLoop_sixteen, Zeros_lanes8, setElem_lanes8_0, setElem_lanes8_1, setElem_lanes8_2, setElem_lanes8_3, setElem_lanes8_4, setElem_lanes8_5, setElem_lanes8_6, setElem_lanes8_7, setElem_lanes8_8, setElem_lanes8_9, setElem_lanes8_10, setElem_lanes8_11, setElem_lanes8_12, setElem_lanes8_13, setElem_lanes8_14, setElem_lanes8_15]
theorem elem_lanes8_32_0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 0 32 =
      b3 ++ b2 ++ b1 ++ b0 := by bits
theorem elem_lanes8_32_1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 1 32 =
      b7 ++ b6 ++ b5 ++ b4 := by bits
theorem elem_lanes8_32_2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 2 32 =
      b11 ++ b10 ++ b9 ++ b8 := by bits
theorem elem_lanes8_32_3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 3 32 =
      b15 ++ b14 ++ b13 ++ b12 := by bits
theorem elem_lanes8_64_0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 0 64 =
      b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by bits
theorem elem_lanes8_64_1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    elem (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) 1 64 =
      b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 := by bits
/-- Four bytes as the big-endian 32-bit word, the most significant byte first. -/
def be32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 := b0 ++ b1 ++ b2 ++ b3

/-- Eight bytes as the big-endian 64-bit word, the most significant byte first. -/
def be64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

theorem Reverse_32_8 (b0 b1 b2 b3 : BitVec 8) :
    Reverse (N := 32) (b3 ++ b2 ++ b1 ++ b0) 8 = be32 b0 b1 b2 b3 := by
  simp only [Reverse, Nat.reduceDiv, forLoop_four, be32]
  bits

theorem Reverse_64_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Reverse (N := 64) (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) 8 =
      be64 b0 b1 b2 b3 b4 b5 b6 b7 := by
  simp only [Reverse, Nat.reduceDiv, forLoop_eight, be64]
  bits

theorem REV32_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8):
    REV32 8 (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes32 (be32 b0 b1 b2 b3) (be32 b4 b5 b6 b7) (be32 b8 b9 b10 b11) (be32 b12 b13 b14 b15) := by
  simp only [REV32, REV, Nat.reduceDiv, forLoop_four, Zeros_lanes32, elem_lanes8_32_0,
    elem_lanes8_32_1, elem_lanes8_32_2, elem_lanes8_32_3, Reverse_32_8, setElem_lanes32_0,
    setElem_lanes32_1, setElem_lanes32_2, setElem_lanes32_3]

theorem REV64_lanes8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8):
    REV64 8 (lanes8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      lanes64 (be64 b0 b1 b2 b3 b4 b5 b6 b7) (be64 b8 b9 b10 b11 b12 b13 b14 b15) := by
  simp only [REV64, REV, Nat.reduceDiv, forLoop_two, Zeros_lanes64, elem_lanes8_64_0,
    elem_lanes8_64_1, Reverse_64_8, setElem_lanes64_0, setElem_lanes64_1]

/-! ## The SHA-3 instructions and lane moves on lanes of 64 bits -/

theorem xor_lanes64 (a0 a1 b0 b1 : BitVec 64) :
    lanes64 a0 a1 ^^^ lanes64 b0 b1 = lanes64 (a0 ^^^ b0) (a1 ^^^ b1) := by bits

theorem EOR_lanes64 (a0 a1 b0 b1 : BitVec 64) :
    EOR (lanes64 a0 a1) (lanes64 b0 b1) = lanes64 (a0 ^^^ b0) (a1 ^^^ b1) := by
  simp only [EOR, Zeros, BitVec.zero_xor, BitVec.and_allOnes]
  rw [BitVec.xor_comm, xor_lanes64]

theorem EOR3_lanes64 (n0 n1 m0 m1 a0 a1 : BitVec 64) :
    EOR3 (lanes64 n0 n1) (lanes64 m0 m1) (lanes64 a0 a1) =
      lanes64 (n0 ^^^ m0 ^^^ a0) (n1 ^^^ m1 ^^^ a1) := by
  simp only [EOR3, xor_lanes64]

theorem RAX1_lanes64 (n0 n1 m0 m1 : BitVec 64) :
    RAX1 (lanes64 n0 n1) (lanes64 m0 m1) = lanes64 (n0 ^^^ ROL m0 1) (n1 ^^^ ROL m1 1) := by
  simp only [RAX1, slice_lanes64_0, slice_lanes64_1]
  exact xor_lanes64 n0 n1 (ROL m0 1) (ROL m1 1)

theorem XAR_lanes64 (n0 n1 m0 m1 : BitVec 64) (imm6 : Nat) :
    XAR (lanes64 n0 n1) (lanes64 m0 m1) imm6 =
      lanes64 (ROR (n0 ^^^ m0) imm6) (ROR (n1 ^^^ m1) imm6) := by
  simp only [XAR, xor_lanes64, slice_lanes64_0, slice_lanes64_1]
  rfl

theorem BCAX_lanes64 (n0 n1 m0 m1 a0 a1 : BitVec 64) :
    BCAX (lanes64 n0 n1) (lanes64 m0 m1) (lanes64 a0 a1) =
      lanes64 (n0 ^^^ (m0 &&& ~~~a0)) (n1 ^^^ (m1 &&& ~~~a1)) := by
  simp only [BCAX]
  bits

theorem DUP64_lanes (v : BitVec 64) : DUP 64 v = lanes64 v v := by
  simp only [DUP, Nat.reduceDiv, forLoop_two, Zeros_lanes64, setElem_lanes64_0,
    setElem_lanes64_1]

theorem INS64_lanes_0 (a b v : BitVec 64) : INS 64 0 (lanes64 a b) v = lanes64 v b := by
  simp only [INS, setElem_lanes64_0]

theorem INS64_lanes_1 (a b v : BitVec 64) : INS 64 1 (lanes64 a b) v = lanes64 a v := by
  simp only [INS, setElem_lanes64_1]

theorem BIC_lanes64 (n0 n1 m0 m1 : BitVec 64) :
    BIC (lanes64 n0 n1) (lanes64 m0 m1) = lanes64 (n0 &&& ~~~m0) (n1 &&& ~~~m1) := by
  simp only [BIC]
  bits

theorem forLoop_one {α : Type} (body : Nat → α → α) (init : α) :
    forLoop 1 body init = body 0 init := rfl

theorem ZIP1_lanes64 (n0 n1 m0 m1 : BitVec 64) :
    ZIP1 64 (lanes64 n0 n1) (lanes64 m0 m1) = lanes64 n0 m0 := by
  simp only [ZIP1, ZIP, Nat.reduceDiv, forLoop_one, Nat.reduceMul, Nat.reduceAdd, Zeros_lanes64,
    elem_lanes64_0, setElem_lanes64_0, setElem_lanes64_1]

theorem ZIP2_lanes64 (n0 n1 m0 m1 : BitVec 64) :
    ZIP2 64 (lanes64 n0 n1) (lanes64 m0 m1) = lanes64 n1 m1 := by
  simp only [ZIP2, ZIP, Nat.reduceDiv, forLoop_one, Nat.reduceMul, Nat.reduceAdd, Zeros_lanes64,
    elem_lanes64_1, setElem_lanes64_0, setElem_lanes64_1]

theorem SHL_lanes64 (n0 n1 : BitVec 64) (shift : Nat) :
    SHL 64 shift (lanes64 n0 n1) = lanes64 (LSL n0 shift) (LSL n1 shift) := by
  simp only [SHL, Nat.reduceDiv, forLoop_two, Zeros_lanes64, elem_lanes64_0, elem_lanes64_1,
    setElem_lanes64_0, setElem_lanes64_1]

theorem SRI_lanes64 (d0 d1 n0 n1 : BitVec 64) (shift : Nat) :
    SRI 64 shift (lanes64 d0 d1) (lanes64 n0 n1) =
      let mask := LSR (BitVec.allOnes 64) shift
      lanes64 ((d0 &&& ~~~mask) ||| LSR n0 shift) ((d1 &&& ~~~mask) ||| LSR n1 shift) := by
  simp only [SRI, Nat.reduceDiv, forLoop_two, Zeros_lanes64, elem_lanes64_0, elem_lanes64_1,
    setElem_lanes64_0, setElem_lanes64_1]

/-- A rotation as the kernels build it without `FEAT_SHA3`: `SRI #(64 - r)` of `SHL #r` of a lane
into the same lane. -/
theorem LSL_SRI_rotate (x : BitVec 64) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    (LSL x r &&& ~~~LSR (BitVec.allOnes 64) (64 - r)) ||| LSR x (64 - r) = ROL x r := by
  rw [LSL_eq _ _ h0, LSR_eq _ _ (by omega), LSR_eq _ _ (by omega), ROL_eq _ _ h0 h]
  bits_sym [Nat.mod_eq_of_lt h]

theorem SHL_SRI_lanes64 (n0 n1 : BitVec 64) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    SRI 64 (64 - r) (SHL 64 r (lanes64 n0 n1)) (lanes64 n0 n1) = lanes64 (ROL n0 r) (ROL n1 r) := by
  simp only [SHL_lanes64, SRI_lanes64, LSL_SRI_rotate _ _ h0 h]

theorem vcreate_u64_eq (a : BitVec 64) : vcreate_u64 a = a := by
  simp only [vcreate_u64, Zeros_lanes64, INS64_lanes_0, elem_lanes64_0]

theorem ZeroExtend_lanes64 (a : BitVec 64) : ZeroExtend 128 a = lanes64 a 0 := by bits

theorem DUPScalar64_lanes_0 (a b : BitVec 64) : DUPScalar 64 0 (lanes64 a b) = lanes64 a 0 := by
  simp only [DUPScalar, forLoop_one, elem_lanes64_0, ZeroExtend_lanes64]
  bits

theorem INSElement64_lanes_1_0 (a b c d : BitVec 64) :
    INSElement 64 1 0 (lanes64 a b) (lanes64 c d) = lanes64 a c := by
  simp only [INSElement, elem_lanes64_0, setElem_lanes64_1]

theorem vcombine_u64_lanes (low high : BitVec 64) : vcombine_u64 low high = lanes64 low high := by
  simp only [vcombine_u64, ZeroExtend_lanes64, DUPScalar64_lanes_0, INSElement64_lanes_1_0]

end ArmA64
