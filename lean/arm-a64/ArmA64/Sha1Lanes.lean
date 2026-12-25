import ArmA64.Sha1
import ArmA64.Lanes

/-!
# The SHA-1 instructions lane by lane

The FEAT_SHA1 kernel keeps SHA-1's working variables `a` to `d` in the four 32-bit lanes of one
register (`lanes32 a b c d`, `a` in lane 0) and `e` in an `S` register, and the message schedule
four words to a register. Each theorem here says what one instruction model computes on registers
in that form, as a function of the lanes, as `ArmA64.Lanes` does for SHA-2.
-/

namespace ArmA64

theorem setBits_lanes32_0 (a b c d v : BitVec 32) :
    setBits (lanes32 a b c d) 31 0 v = lanes32 v b c d := by bits
theorem setBits_lanes32_1 (a b c d v : BitVec 32) :
    setBits (lanes32 a b c d) 63 32 v = lanes32 a v c d := by bits
theorem setBits_lanes32_2 (a b c d v : BitVec 32) :
    setBits (lanes32 a b c d) 95 64 v = lanes32 a b v d := by bits

set_option maxRecDepth 4096 in
/-- The `ROL(Y :: X, 32)` of `SHA1C`, `SHA1P` and `SHA1M` moves `X`'s lanes up one place, `Y`
into lane 0, and lane 3 out to the top. -/
theorem ROL_lanes32_160 (y a b c d : BitVec 32) :
    ROL (N := 160) (y ++ lanes32 a b c d) 32 = d ++ lanes32 y a b c := by
  rw [ROL_eq _ _ (by decide) (by decide)]
  bits

theorem extract_lo_160 (d : BitVec 32) (x : BitVec 128) : (d ++ x).extractLsb' 0 128 = x := by
  bits
theorem extract_hi_160 (d : BitVec 32) (x : BitVec 128) : (d ++ x).extractLsb' 128 32 = d := by
  bits

/-- SHA-1's working variables `a` to `e`, as the instructions hold them. -/
structure Vars5 where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32

/-- One iteration of `SHA1hash`'s loop on the working variables, with function `f` and `w` the
sum of the round's message word and constant. -/
def Vars5.round (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (v : Vars5)
    (w : BitVec 32) : Vars5 :=
  ⟨v.e + ROL v.a 5 + f v.b v.c v.d + w, v.a, ROL v.b 30, v.c, v.d⟩

/-- Four rounds with the words `w0` to `w3`. -/
def Vars5.round4 (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (v : Vars5)
    (w0 w1 w2 w3 : BitVec 32) : Vars5 :=
  ((((v.round f w0).round f w1).round f w2).round f w3)

theorem SHA1hashStep_lanes (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (w : BitVec 128)
    (n : Nat) (v : Vars5) :
    SHA1hashStep f w n (lanes32 v.a v.b v.c v.d, v.e) =
      let r := v.round f (elem w n 32)
      (lanes32 r.a r.b r.c r.d, r.e) := by
  simp only [SHA1hashStep, slice_lanes32_0, slice_lanes32_1, slice_lanes32_2, slice_lanes32_3,
    setBits_lanes32_1, ROL_lanes32_160, extract_lo_160, extract_hi_160, Vars5.round]

theorem SHA1hash_lanes (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (v : Vars5)
    (w0 w1 w2 w3 : BitVec 32) :
    SHA1hash f (lanes32 v.a v.b v.c v.d) v.e (lanes32 w0 w1 w2 w3) =
      let r := v.round4 f w0 w1 w2 w3
      lanes32 r.a r.b r.c r.d := by
  simp only [SHA1hash, forLoop_four, SHA1hashStep_lanes, elem_lanes32_0, elem_lanes32_1,
    elem_lanes32_2, elem_lanes32_3, Vars5.round4]

/-- `SHA1C` runs four rounds with `SHAchoose` and returns the new `a`, `b`, `c`, `d`. -/
theorem SHA1C_lanes (v : Vars5) (w0 w1 w2 w3 : BitVec 32) :
    SHA1C (lanes32 v.a v.b v.c v.d) v.e (lanes32 w0 w1 w2 w3) =
      let r := v.round4 SHAchoose w0 w1 w2 w3
      lanes32 r.a r.b r.c r.d := SHA1hash_lanes _ v w0 w1 w2 w3

/-- `SHA1P` runs four rounds with `SHAparity`. -/
theorem SHA1P_lanes (v : Vars5) (w0 w1 w2 w3 : BitVec 32) :
    SHA1P (lanes32 v.a v.b v.c v.d) v.e (lanes32 w0 w1 w2 w3) =
      let r := v.round4 SHAparity w0 w1 w2 w3
      lanes32 r.a r.b r.c r.d := SHA1hash_lanes _ v w0 w1 w2 w3

/-- `SHA1M` runs four rounds with `SHAmajority{32}`. -/
theorem SHA1M_lanes (v : Vars5) (w0 w1 w2 w3 : BitVec 32) :
    SHA1M (lanes32 v.a v.b v.c v.d) v.e (lanes32 w0 w1 w2 w3) =
      let r := v.round4 SHAmajority w0 w1 w2 w3
      lanes32 r.a r.b r.c r.d := SHA1hash_lanes _ v w0 w1 w2 w3

/-- `SHA1H` of `a` is the `e` that four rounds leave, whatever the function and words. -/
theorem SHA1H_round4 (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (v : Vars5)
    (w0 w1 w2 w3 : BitVec 32) : SHA1H v.a = (v.round4 f w0 w1 w2 w3).e := rfl

/-- `SHA1SU0`: `W[t-14] ⊕ W[t-16] ⊕ W[t-8]` for four `t`, the XOR of three schedule registers. -/
theorem SHA1SU0_lanes (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 32) :
    SHA1SU0 (lanes32 w0 w1 w2 w3) (lanes32 w4 w5 w6 w7) (lanes32 w8 w9 w10 w11) =
      lanes32 (w2 ^^^ w0 ^^^ w8) (w3 ^^^ w1 ^^^ w9) (w4 ^^^ w2 ^^^ w10) (w5 ^^^ w3 ^^^ w11) := by
  simp only [SHA1SU0]
  bits

theorem LSR_lanes32_32 (a b c d : BitVec 32) : LSR (lanes32 a b c d) 32 = lanes32 b c d 0 := by
  rw [LSR_eq _ _ (by decide)]
  bits

theorem xor_lanes32 (a b c d e f g h : BitVec 32) :
    lanes32 a b c d ^^^ lanes32 e f g h = lanes32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  bits

/-- `SHA1SU1` on SHA1SU0's result `t` and the newest four words: `ROL(t ⊕ W[t-3], 1)` for each
lane, lane 3's `W[t-3]` being lane 0's result, which the pseudocode adds as `ROL(T[31:0], 2)`. -/
theorem SHA1SU1_lanes (t0 t1 t2 t3 w12 w13 w14 w15 : BitVec 32) :
    SHA1SU1 (lanes32 t0 t1 t2 t3) (lanes32 w12 w13 w14 w15) =
      lanes32 (ROL (t0 ^^^ w13) 1) (ROL (t1 ^^^ w14) 1) (ROL (t2 ^^^ w15) 1)
        (ROL (t3 ^^^ 0) 1 ^^^ ROL (t0 ^^^ w13) 2) := by
  simp only [SHA1SU1, LSR_lanes32_32, xor_lanes32, slice_lanes32_0, slice_lanes32_1,
    slice_lanes32_2, slice_lanes32_3, Zeros_lanes32, setBits_lanes32_0, setBits_lanes32_1,
    setBits_lanes32_2, setBits_lanes32_3]

theorem DUP32_lanes (v : BitVec 32) : DUP 32 v = lanes32 v v v v := by
  simp only [DUP, Nat.reduceDiv, forLoop_four, Zeros_lanes32, setElem_lanes32_0,
    setElem_lanes32_1, setElem_lanes32_2, setElem_lanes32_3]

end ArmA64
