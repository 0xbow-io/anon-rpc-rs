/-
SEC 1 v2.0 §2.3.7 and §2.3.8 are inverse: an integer below `256^n` written as `n` octets reads
back as itself.
-/
import Ecc.Spec.Bytes
import Mathlib.Tactic

open Ecc.Spec

namespace ecc_field

theorem integerToOctets_succ (x n : Nat) :
    integerToOctets x (n + 1) = integerToOctets (x / 256) n ++ [UInt8.ofNat (x % 256)] := by
  unfold integerToOctets
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show n + 1 - 1 - i = (n - 1 - i) + 1 by omega]
  · simp

theorem octetsToInteger_append_one (M : Bytes) (b : UInt8) :
    octetsToInteger (M ++ [b]) = 256 * octetsToInteger M + b.toNat := by
  simp [octetsToInteger]

theorem octetsToInteger_integerToOctets (n : Nat) :
    ∀ x < 256 ^ n, octetsToInteger (integerToOctets x n) = x := by
  induction n with
  | zero => intro x hx; simp at hx; subst hx; rfl
  | succ n ih =>
    intro x hx
    rw [integerToOctets_succ, octetsToInteger_append_one, ih (x / 256) (by
      rw [Nat.pow_succ] at hx; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx))]
    have : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    rw [this]
    exact Nat.div_add_mod x 256

end ecc_field
