import AesGcm.Funs
import AesGcm.Proofs.BitslicedSbox
import Aead.Spec.Aes
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

/-- Word `b` of a sliced state. -/
def word (q : Array Std.U64 8#usize) (b : Nat) : BitVec 64 := (q.val[b]!).bv

theorem swap_move_spec (a b mask : Std.U64) (s : Std.U32) (hs : s.val < 64) :
    aes.bitsliced.swap_move a b mask s ⦃ r =>
      r.1.bv = a.bv ^^^ ((((a.bv >>> s.val) ^^^ b.bv) &&& mask.bv) <<< s.val) ∧
      r.2.bv = b.bv ^^^ (((a.bv >>> s.val) ^^^ b.bv) &&& mask.bv) ⦄ := by
  unfold aes.bitsliced.swap_move
  step*
  simp [*]


theorem swap_lo (a b mask : BitVec 64) (s : Nat)
    (hm : ∀ p < 64, mask.getLsbD p = decide (p / s % 2 = 0)) (p : Nat) (hp : p < 64) :
    (b ^^^ (((a >>> s) ^^^ b) &&& mask)).getLsbD p =
      if p / s % 2 = 0 then a.getLsbD (p + s) else b.getLsbD p := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm p hp]
  by_cases h : p / s % 2 = 0
  · simp only [h, decide_true, Bool.and_true, ↓reduceIte, Nat.add_comm s p]
    cases a.getLsbD (p + s) <;> cases b.getLsbD p <;> rfl
  · simp [h]

theorem swap_hi (a b mask : BitVec 64) (s : Nat) (hs : s = 1 ∨ s = 2 ∨ s = 4)
    (hm : ∀ p < 64, mask.getLsbD p = decide (p / s % 2 = 0)) (p : Nat) (hp : p < 64) :
    (a ^^^ ((((a >>> s) ^^^ b) &&& mask) <<< s)).getLsbD p =
      if p / s % 2 = 1 then b.getLsbD (p - s) else a.getLsbD p := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hp, decide_true, Bool.true_and]
  by_cases h : p / s % 2 = 1
  · have h1 : ¬ p < s := by rcases hs with rfl | rfl | rfl <;> omega
    have h2 : (p - s) / s % 2 = 0 := by rcases hs with rfl | rfl | rfl <;> omega
    have h3 : s + (p - s) = p := by omega
    simp only [h, h1, decide_false, Bool.not_false, Bool.true_and, hm (p - s) (by omega), h2,
      decide_true, Bool.and_true, h3, ↓reduceIte]
    cases a.getLsbD p <;> cases b.getLsbD (p - s) <;> rfl
  · by_cases h1 : p < s
    · simp [h, h1]
    · have h2 : ¬ (p - s) / s % 2 = 0 := by rcases hs with rfl | rfl | rfl <;> omega
      simp [h, h1, hm (p - s) (by omega), h2]

theorem mask1 : ∀ p < 64, (6148914691236517205#64).getLsbD p = decide (p / 1 % 2 = 0) := by decide
theorem mask2 : ∀ p < 64, (3689348814741910323#64).getLsbD p = decide (p / 2 % 2 = 0) := by decide
theorem mask4 : ∀ p < 64, (1085102592571150095#64).getLsbD p = decide (p / 4 % 2 = 0) := by decide


theorem swap_move_bits (a b mask : Std.U64) (s : Std.U32) (j : Nat) (hs : s.val = j)
    (hj : j = 1 ∨ j = 2 ∨ j = 4) (hm : ∀ p < 64, mask.bv.getLsbD p = decide (p / j % 2 = 0)) :
    aes.bitsliced.swap_move a b mask s ⦃ r =>
      (∀ p < 64, r.1.bv.getLsbD p =
        if p / j % 2 = 1 then b.bv.getLsbD (p - j) else a.bv.getLsbD p) ∧
      (∀ p < 64, r.2.bv.getLsbD p =
        if p / j % 2 = 0 then a.bv.getLsbD (p + j) else b.bv.getLsbD p) ⦄ := by
  apply WP.spec_mono (swap_move_spec a b mask s (by rcases hj with h | h | h <;> omega))
  rintro ⟨r1, r2⟩ ⟨h1, h2⟩
  subst hs
  exact ⟨fun p hp => by rw [h1]; exact swap_hi _ _ _ _ hj hm p hp,
    fun p hp => by rw [h2]; exact swap_lo _ _ _ _ hm p hp⟩

theorem arr8 {α : Type} [Inhabited α] (q : Array α 8#usize) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, q = Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7] := by
  refine ⟨q.val[0]!, q.val[1]!, q.val[2]!, q.val[3]!, q.val[4]!, q.val[5]!, q.val[6]!,
    q.val[7]!, ?_⟩
  apply Std.Array.ext
  have h := q.property
  simp only [Array.make_val]
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.length_cons, List.length_nil] at h2
  interval_cases i <;> simp [getElem!_pos, h]

section L8
variable {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α)
theorem l8!_0 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][0]! = a0 := rfl
theorem l8_0 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][0]'h = a0 := rfl
theorem l8!_1 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][1]! = a1 := rfl
theorem l8_1 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][1]'h = a1 := rfl
theorem l8!_2 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][2]! = a2 := rfl
theorem l8_2 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][2]'h = a2 := rfl
theorem l8!_3 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][3]! = a3 := rfl
theorem l8_3 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][3]'h = a3 := rfl
theorem l8!_4 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][4]! = a4 := rfl
theorem l8_4 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][4]'h = a4 := rfl
theorem l8!_5 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][5]! = a5 := rfl
theorem l8_5 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][5]'h = a5 := rfl
theorem l8!_6 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][6]! = a6 := rfl
theorem l8_6 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][6]'h = a6 := rfl
theorem l8!_7 [Inhabited α] : [a0, a1, a2, a3, a4, a5, a6, a7][7]! = a7 := rfl
theorem l8_7 (h) : [a0, a1, a2, a3, a4, a5, a6, a7][7]'h = a7 := rfl
end L8

theorem word_make (l : List Std.U64) (h : l.length = (8#usize).val) (b : Nat) :
    word (Array.make 8#usize l h) b = (l[b]!).bv := by
  simp [word]

/-- `ortho` transposes the 8×8 bit matrix of each octet position: bit `8s + i` of word `b` is
bit `8s + b` of word `i` before. -/
theorem ortho_spec (q : Array Std.U64 8#usize) :
    aes.bitsliced.ortho q ⦃ r => ∀ b < 8, ∀ p < 64,
      (word r b).getLsbD p = (word q (p % 8)).getLsbD (8 * (p / 8) + b) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := arr8 q
  unfold aes.bitsliced.ortho
  have m1 : ∀ p < 64, (6148914691236517205#u64).bv.getLsbD p = decide (p / 1 % 2 = 0) := by decide
  have m2 : ∀ p < 64, (3689348814741910323#u64).bv.getLsbD p = decide (p / 2 % 2 = 0) := by decide
  have m4 : ∀ p < 64, (1085102592571150095#u64).bv.getLsbD p = decide (p / 4 % 2 = 0) := by decide
  step*
  step with swap_move_bits _ _ _ 1#u32 1 (by simp) (by simp) m1 as ⟨q01, q11, h01, h11⟩
  step with swap_move_bits _ _ _ 1#u32 1 (by simp) (by simp) m1 as ⟨q21, q31, h21, h31⟩
  step with swap_move_bits _ _ _ 1#u32 1 (by simp) (by simp) m1 as ⟨q41, q51, h41, h51⟩
  step with swap_move_bits _ _ _ 1#u32 1 (by simp) (by simp) m1 as ⟨q61, q71, h61, h71⟩
  step with swap_move_bits _ _ _ 2#u32 2 (by simp) (by simp) m2 as ⟨q02, q22, h02, h22⟩
  step with swap_move_bits _ _ _ 2#u32 2 (by simp) (by simp) m2 as ⟨q12, q32, h12, h32⟩
  step with swap_move_bits _ _ _ 2#u32 2 (by simp) (by simp) m2 as ⟨q42, q62, h42, h62⟩
  step with swap_move_bits _ _ _ 2#u32 2 (by simp) (by simp) m2 as ⟨q52, q72, h52, h72⟩
  step with swap_move_bits _ _ _ 4#u32 4 (by simp) (by simp) m4 as ⟨q03, q43, h03, h43⟩
  step with swap_move_bits _ _ _ 4#u32 4 (by simp) (by simp) m4 as ⟨q13, q53, h13, h53⟩
  step with swap_move_bits _ _ _ 4#u32 4 (by simp) (by simp) m4 as ⟨q23, q63, h23, h63⟩
  step with swap_move_bits _ _ _ 4#u32 4 (by simp) (by simp) m4 as ⟨q33, q73, h33, h73⟩
  intro b hb p hp
  simp only [word_make]
  simp only [Array.make_val] at q0_post q1_post q2_post q3_post q4_post q5_post q6_post q7_post
  simp only [l8_0, l8_1, l8_2, l8_3, l8_4, l8_5, l8_6, l8_7] at q0_post q1_post q2_post q3_post q4_post q5_post q6_post q7_post
  subst q0_post q1_post q2_post q3_post q4_post q5_post q6_post q7_post
  interval_cases b <;> interval_cases p <;>
    simp (config := {decide := true}) only [l8!_0, l8!_1, l8!_2, l8!_3, l8!_4, l8!_5, l8!_6, l8!_7,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte, h03, h13, h23, h33, h43, h53, h63, h73, h02, h12, h22, h32, h42, h52, h62, h72,
      h01, h11, h21, h31, h41, h51, h61, h71]


/-- `spread` puts octet `j` of a 32-bit word at bits `16j` to `16j + 7`. -/
@[step] theorem spread_spec (x : Std.U32) :
    aes.bitsliced.spread x ⦃ r => ∀ p < 64,
      r.bv.getLsbD p = (decide (p % 16 < 8) && x.bv.getLsbD (8 * (p / 16) + p % 16)) ⦄ := by
  unfold aes.bitsliced.spread
  simp only [lift]
  step*
  intro p hp
  interval_cases p <;> simp [*]

/-- `gather` reads the octets at bits `0`, `16`, `32` and `48` back into a 32-bit word. -/
@[step] theorem gather_spec (x : Std.U64) :
    aes.bitsliced.gather x ⦃ r => ∀ p < 32, r.bv.getLsbD p = x.bv.getLsbD (16 * (p / 8) + p % 8) ⦄ := by
  unfold aes.bitsliced.gather aes.bitsliced.low32
  step*
  intro p hp
  interval_cases p <;> simp [*, UScalar.cast_bv_eq]

theorem getLsbD_fromLEBytes (l : List (BitVec 8)) (j : Nat) :
    (BitVec.fromLEBytes l).getLsbD j = (l[j / 8]!).getLsbD (j % 8) := by
  have := BitVec.fromLEBytes_getElem! l j
  simpa [BitVec.getElem!_eq_testBit_toNat, BitVec.getLsbD, Byte.testBit] using this

theorem from_le_bytes_bit (a : Array Std.U8 4#usize) (p : Nat) :
    (core.num.U32.from_le_bytes a).bv.getLsbD p = (a.val[p / 8]!).bv.getLsbD (p % 8) := by
  simp only [core.num.U32.from_le_bytes]
  show (BitVec.cast (by simp) (BitVec.fromLEBytes (List.map Std.U8.bv a.val)) : BitVec 32).getLsbD p = _
  rw [BitVec.getLsbD_cast, getLsbD_fromLEBytes, map_getElem! Std.U8.bv (by rfl)]

/-- `le32` reads four octets of a block as a little-endian word. -/
@[step] theorem le32_spec (bytes : Array Std.U8 16#usize) (at' : Std.Usize) (h : at'.val + 4 ≤ 16) :
    aes.bitsliced.le32 bytes at' ⦃ r => ∀ p < 32,
      r.bv.getLsbD p = (bytes.val[at'.val + p / 8]!).bv.getLsbD (p % 8) ⦄ := by
  unfold aes.bitsliced.le32
  step*
  intro p hp
  have hl : s2.val.length = (4#usize).val := by
    have := s1_post1
    rw [s2_post]; simp only [Slice.length] at this; rw [this, i_post]; simp
  rw [from_le_bytes_bit, to_slice_mut_back_post, Array.from_slice_val _ _ hl, s2_post, s1_post,
    List.getElem!_slice _ _ _ _ (by simp [Array.to_slice, i_post]; omega)]
  simp [Array.to_slice]

end AesGcm.Bitsliced