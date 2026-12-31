/-
The Internet checksum's folds, proven on the extracted code. `halves` adds a word's two 32-bit
halves, `fold32` folds a 64-bit total to at most 2^32, and `fold` folds it to 16 bits, each with
the end-around carry, so each keeps the total's residue modulo 0xffff and keeps a non-zero total
non-zero. `verifies` therefore holds exactly for a non-zero total divisible by 0xffff: one's
complement 0xffff, the value of a correct checksum.
-/
import Tcpip.Funs

open Aeneas Aeneas.Std Result

namespace tcpip

theorem and_mask32 (x : Nat) : x &&& 4294967295 = x % 4294967296 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

theorem and_mask16 (x : Nat) : x &&& 65535 = x % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod x 16

theorem carry16 (x : Nat) : (x % 65536 + x / 65536) % 65535 = x % 65535 := by omega

theorem carry32 (x : Nat) : (x % 4294967296 + x / 4294967296) % 65535 = x % 65535 := by omega

theorem mask32_val : (4294967295#u64).val = 4294967295 := rfl

theorem mask16_val : (65535#u64).val = 65535 := rfl

@[step] theorem halves_spec (value : Std.U64) :
    checksum.halves value ⦃ r =>
      r.val = value.val / 4294967296 + value.val % 4294967296 ∧
      r.val % 65535 = value.val % 65535 ⦄ := by
  unfold checksum.halves
  have hv : value.val < 2 ^ 64 := by scalar_tac
  step*

@[step] theorem fold32_spec (total : Std.U64) :
    checksum.fold32 total ⦃ r =>
      r.val ≤ 4294967296 ∧ r.val % 65535 = total.val % 65535 ∧ (r.val = 0 ↔ total.val = 0) ⦄ := by
  unfold checksum.fold32
  have hv : total.val < 2 ^ 64 := by scalar_tac
  step*
  simp only [Nat.shiftRight_eq_div_pow, UScalar.val_and, mask32_val, and_mask32] at *
  refine ⟨by omega, by omega, by omega⟩

@[step] theorem fold_spec (total : Std.U64) :
    checksum.fold total ⦃ r =>
      r.val ≤ 65535 ∧ r.val % 65535 = total.val % 65535 ∧ (r.val = 0 ↔ total.val = 0) ⦄ := by
  unfold checksum.fold
  step*
  simp only [Nat.shiftRight_eq_div_pow, UScalar.val_and, mask16_val, and_mask16, UScalar.cast_val_eq, UScalarTy.U16_numBits_eq, Nat.reducePow] at *
  have h1 : once.val % 65535 = wide.val % 65535 := by rw [once_post, i_post, i1_post, carry16]
  have h2 : twice.val % 65535 = once.val % 65535 := by rw [twice_post, i2_post, i3_post, carry16]
  have h3 : thrice.val % 65535 = twice.val % 65535 := by
    rw [thrice_post, i4_post, i5_post, carry16]
  have b1 : once.val ≤ 131071 := by omega
  have b2 : twice.val ≤ 65536 := by omega
  have b3 : thrice.val ≤ 65535 := by omega
  have e6 : i6.val = thrice.val := by omega
  have z1 : once.val = 0 ↔ wide.val = 0 := by omega
  have z2 : twice.val = 0 ↔ once.val = 0 := by omega
  have z3 : thrice.val = 0 ↔ twice.val = 0 := by omega
  refine ⟨by omega, by omega, by omega⟩

/-- A total verifies exactly when it is non-zero and divisible by 0xffff. -/
theorem verifies_spec (total : Std.U64) :
    checksum.verifies total ⦃ r => r = decide (total.val ≠ 0 ∧ total.val % 65535 = 0) ⦄ := by
  unfold checksum.verifies
  step*

end tcpip
