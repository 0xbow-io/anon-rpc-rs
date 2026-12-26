/-
The pieces of `src/wide.rs` that work on eight words at a time: the value of an eight-word array,
`step` (eight products of one word, added to an eight-word accumulator) and `chain` (the same
with two carry chains held across calls).
-/
import EccField.Proofs.Public

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

theorem val_eight (a : Array Std.U64 8#usize) :
    val a = (a.val.getD 0 0#u64).val + 2^64 * (a.val.getD 1 0#u64).val
      + 2^128 * (a.val.getD 2 0#u64).val + 2^192 * (a.val.getD 3 0#u64).val
      + 2^256 * (a.val.getD 4 0#u64).val + 2^320 * (a.val.getD 5 0#u64).val
      + 2^384 * (a.val.getD 6 0#u64).val + 2^448 * (a.val.getD 7 0#u64).val := by
  unfold val
  simp only [show (8#usize).val = 8 by rfl, limbSum_succ, limbSum_zero]
  ring

theorem val_make8 (x0 x1 x2 x3 x4 x5 x6 x7 : Std.U64)
    (h : [x0, x1, x2, x3, x4, x5, x6, x7].length = (8#usize).val) :
    val (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val
        + 2^320 * x5.val + 2^384 * x6.val + 2^448 * x7.val := by
  rw [val_eight]
  simp [Array.make]

/-- A limb read by index, as `step` states it, is the limb `val` counts. -/
theorem read_limb8 (a : Array Std.U64 8#usize) (k : Nat) (hk : k < 8) (v : Std.U64)
    (h : v = a.val[k]'(by simp; omega)) : v.val = (a.val.getD k 0#u64).val := by
  rw [h, getElem_eq_getD]

/-- The top word of `step`'s accumulator does not wrap: everything it adds up is below
`2^576`. -/
theorem wide_step_top (A W X D O T : Nat) (hA : A < 2^512) (hW : W < 2^64) (hX : X < 2^64)
    (hD : D < 2^512) (h : O + 2^512 * T = A + W + X * D) : T < 2^64 := by
  have hXD : X * D ≤ (2^64 - 1) * (2^512 - 1) := Nat.mul_le_mul (by omega) (by omega)
  by_contra hc
  have : 2^512 * 2^64 ≤ 2^512 * T := Nat.mul_le_mul_left _ (by omega)
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- **`step`**: one word `x` times eight digits `d`, plus the word `w` and the accumulator, as
the word that leaves and the accumulator one word up. -/
theorem wide_step_spec (acc : Array Std.U64 8#usize) (w x : Std.U64) (d : Array Std.U64 8#usize) :
    wide.step acc w x d ⦃ r => r.1.val + 2^64 * val r.2 = val acc + w.val + x.val * val d ⦄ := by
  unfold wide.step
  step as ⟨i0, h_i0⟩
  step as ⟨l0, h0, e0⟩
  step as ⟨i1, h_i1⟩
  step as ⟨l1, h1, e1⟩
  step as ⟨i2, h_i2⟩
  step as ⟨l2, h2, e2⟩
  step as ⟨i3, h_i3⟩
  step as ⟨l3, h3, e3⟩
  step as ⟨i4, h_i4⟩
  step as ⟨l4, h4, e4⟩
  step as ⟨i5, h_i5⟩
  step as ⟨l5, h5, e5⟩
  step as ⟨i6, h_i6⟩
  step as ⟨l6, h6, e6⟩
  step as ⟨i7, h_i7⟩
  step as ⟨l7, h7, e7⟩
  step as ⟨a0, h_a0⟩
  step as ⟨s0, c0, f0, b0⟩
  step as ⟨a1, h_a1⟩
  step as ⟨s1, c1, f1, b1⟩
  step as ⟨a2, h_a2⟩
  step as ⟨s2, c2, f2, b2⟩
  step as ⟨a3, h_a3⟩
  step as ⟨s3, c3, f3, b3⟩
  step as ⟨a4, h_a4⟩
  step as ⟨s4, c4, f4, b4⟩
  step as ⟨a5, h_a5⟩
  step as ⟨s5, c5, f5, b5⟩
  step as ⟨a6, h_a6⟩
  step as ⟨s6, c6, f6, b6⟩
  step as ⟨a7, h_a7⟩
  step as ⟨s7, s8, f7, b7⟩
  step as ⟨out, k0, g0, d0⟩
  step as ⟨n0, k1, g1, d1⟩
  step as ⟨n1, k2, g2, d2⟩
  step as ⟨n2, k3, g3, d3⟩
  step as ⟨n3, k4, g4, d4⟩
  step as ⟨n4, k5, g5, d5⟩
  step as ⟨n5, k6, g6, d6⟩
  step as ⟨n6, k7, g7, d7⟩
  have r0 := read_limb8 d 0 (by decide) i0 h_i0
  have r1 := read_limb8 d 1 (by decide) i1 h_i1
  have r2 := read_limb8 d 2 (by decide) i2 h_i2
  have r3 := read_limb8 d 3 (by decide) i3 h_i3
  have r4 := read_limb8 d 4 (by decide) i4 h_i4
  have r5 := read_limb8 d 5 (by decide) i5 h_i5
  have r6 := read_limb8 d 6 (by decide) i6 h_i6
  have r7 := read_limb8 d 7 (by decide) i7 h_i7
  have q0 := read_limb8 acc 0 (by decide) a0 h_a0
  have q1 := read_limb8 acc 1 (by decide) a1 h_a1
  have q2 := read_limb8 acc 2 (by decide) a2 h_a2
  have q3 := read_limb8 acc 3 (by decide) a3 h_a3
  have q4 := read_limb8 acc 4 (by decide) a4 h_a4
  have q5 := read_limb8 acc 5 (by decide) a5 h_a5
  have q6 := read_limb8 acc 6 (by decide) a6 h_a6
  have q7 := read_limb8 acc 7 (by decide) a7 h_a7
  have vd := val_eight d
  have va := val_eight acc
  rw [← r0, ← r1, ← r2, ← r3, ← r4, ← r5, ← r6, ← r7] at vd
  rw [← q0, ← q1, ← q2, ← q3, ← q4, ← q5, ← q6, ← q7] at va
  have whole : out.val + 2^64 * (n0.val + 2^64 * n1.val + 2^128 * n2.val + 2^192 * n3.val
      + 2^256 * n4.val + 2^320 * n5.val + 2^384 * n6.val)
      + 2^512 * (s8.val + h7.val + k7.val) = val acc + w.val + x.val * val d := by
    rw [va, vd]
    simp only [add_zero, zero_add] at e0 e1 e2 e3 e4 e5 e6 e7 f0 g0
    zify at e0 e1 e2 e3 e4 e5 e6 e7 f0 f1 f2 f3 f4 f5 f6 f7 g0 g1 g2 g3 g4 g5 g6 g7 ⊢
    linear_combination f0 + (2:ℤ)^64 * f1 + (2:ℤ)^128 * f2 + (2:ℤ)^192 * f3 + (2:ℤ)^256 * f4
      + (2:ℤ)^320 * f5 + (2:ℤ)^384 * f6 + (2:ℤ)^448 * f7 + g0 + (2:ℤ)^64 * g1
      + (2:ℤ)^128 * g2 + (2:ℤ)^192 * g3 + (2:ℤ)^256 * g4 + (2:ℤ)^320 * g5 + (2:ℤ)^384 * g6
      + (2:ℤ)^448 * g7 + e0 + (2:ℤ)^64 * e1 + (2:ℤ)^128 * e2 + (2:ℤ)^192 * e3
      + (2:ℤ)^256 * e4 + (2:ℤ)^320 * e5 + (2:ℤ)^384 * e6 + (2:ℤ)^448 * e7
  have hacc := val_lt acc
  have hd := val_lt d
  simp only [show (8#usize).val = 8 by rfl] at hacc hd
  have top := wide_step_top _ _ _ _ _ _ hacc (u64_lt w) (u64_lt x) hd whole
  step as ⟨t1, ht1⟩
  step as ⟨t2, ht2⟩
  rw [val_make8]
  rw [← whole, ht2, ht1]
  ring

/-- The value of the `n` words of `l` from index `lo` on, low word first. -/
def words (l : List Std.U64) (lo n : Nat) : Nat := limbSum (l.drop lo) n

theorem words_getD (l : List Std.U64) (lo j : Nat) :
    (l.drop lo).getD j 0#u64 = l.getD (lo + j) 0#u64 := by
  simp [List.getD_eq_getElem?_getD]

end ecc_field
