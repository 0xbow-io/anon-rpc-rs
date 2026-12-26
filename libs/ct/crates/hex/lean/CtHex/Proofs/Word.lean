/-
The word helpers of the constant-time loops, proven on the extracted code: `load_word` reads eight
bytes as one little-endian word, and `byte_of` takes byte `i` back out of it, so byte `i` of a
loaded word is input byte `at + i`. `barrier_byte` keeps the low byte of its argument.
-/
import CtHex.Proofs.Encode

open Aeneas Aeneas.Std Result

namespace ct_hex

/-- Eight bytes as a little-endian word. -/
def le8 (b : Nat → Nat) : Nat :=
  b 0 + b 1 * 256 + b 2 * 65536 + b 3 * 16777216 + b 4 * 4294967296 + b 5 * 1099511627776 +
    b 6 * 281474976710656 + b 7 * 72057594037927936

@[step] theorem load_word_spec (bytes : Slice Std.U8) (at' : Std.Usize)
    (h : at'.val + 8 ≤ bytes.length) :
    kernel.load_word bytes at' ⦃ w => w.val = le8 (fun j => bytes.val[at'.val + j]!.val) ⦄ := by
  unfold kernel.load_word
  simp only [kernel.WORD]
  step*
  have hw : ∀ j (hj : j < word.val.length), word.val[j] = bytes.val[at'.val + j]! := by
    intro j hj
    have hj' : at'.val + j < bytes.val.length := by scalar_tac
    simp only [word_post, List.slice, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos bytes.val _ hj']
  simp only [hw] at i1_post i3_post i7_post i11_post i15_post i19_post i23_post i27_post
  have hu : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
  simp only [hu, Nat.shiftLeft_eq] at *
  have hb : ∀ k : Nat, (bytes.val[k]! : Std.U8).val < 256 := fun k => by
    have := (bytes.val[k]! : Std.U8).hBounds; scalar_tac
  have h0 := hb (at'.val + 0); have h1 := hb (at'.val + 1); have h2 := hb (at'.val + 2)
  have h3 := hb (at'.val + 3); have h4 := hb (at'.val + 4); have h5 := hb (at'.val + 5)
  have h6 := hb (at'.val + 6); have h7 := hb (at'.val + 7)
  subst_vars
  simp only [le8]
  omega

/-- Byte `i` of a little-endian word is the `i`th of its eight bytes. -/
theorem le8_byte (b : Nat → Nat) (hb : ∀ j, b j < 256) (i : Nat) (hi : i < 8) :
    (le8 b >>> (8 * i)) % 256 = b i := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  rw [Nat.shiftRight_eq_div_pow]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [le8]; omega

theorem and_255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

@[step] theorem byte_of_spec (word : Std.U64) (index : Std.Usize) (hi : index.val < 8) :
    kernel.byte_of word index ⦃ r => r.val = (word.val >>> (8 * index.val)) % 256 ⦄ := by
  unfold kernel.byte_of ct_choice.barrier.hide
  step*

@[step] theorem barrier_byte_spec (w : Std.U32) :
    kernel.barrier_byte w ⦃ r => r.val = w.val % 256 ⦄ := by
  unfold kernel.barrier_byte
  step*

end ct_hex
