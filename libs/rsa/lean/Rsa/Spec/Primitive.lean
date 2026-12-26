import Rsa.Spec.Key

/-!
# The verification primitive RSAVP1 (RFC 8017 section 5.2.2)

The exponentiation is plain `Nat` arithmetic. `powMod` computes `b ^ e mod n` by square and
multiply, because `s ^ e` itself has `e · modBits` bits (2^45 for a 4,096-bit modulus and
`e = 2^33 - 1`); `powMod_eq` proves it equal to `b ^ e % n`, so the spec states the same value
section 5.2.2 writes.
-/

namespace Rsa.Spec

/-- `b ^ e mod n` by binary exponentiation: `b ^ e = (b ^ 2) ^ ⌊e / 2⌋ · b ^ (e mod 2)`. -/
def powMod (b e n : Nat) : Nat :=
  if e = 0 then 1 % n
  else
    let r := powMod (b * b % n) (e / 2) n
    if e % 2 = 1 then b % n * r % n else r
termination_by e
decreasing_by omega

theorem powMod_eq (b e n : Nat) : powMod b e n = b ^ e % n := by
  induction e using Nat.strongRecOn generalizing b with
  | ind e ih =>
    unfold powMod
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ite_false]
      rw [ih (e / 2) (by omega)]
      have hsq : (b * b % n) ^ (e / 2) % n = b ^ (2 * (e / 2)) % n := by
        rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      rw [hsq]
      have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases h1 : e % 2 = 1
      · simp only [h1, ite_true]
        have he : b ^ e = b * b ^ (2 * (e / 2)) := by
          conv => lhs; rw [hsplit, h1, Nat.pow_succ, Nat.mul_comm]
        rw [he, Nat.mul_mod b (b ^ (2 * (e / 2))) n]
      · simp only [h1, ite_false]
        have he : b ^ e = b ^ (2 * (e / 2)) := by
          conv => lhs; rw [hsplit]
          rw [show e % 2 = 0 by omega, Nat.add_zero]
        rw [he]

/-- `RSAVP1((n, e), s)` (section 5.2.2). Step 1: if the signature representative `s` is not
between 0 and `n - 1`, output "signature representative out of range" (`none`) and stop.
Step 2: `m = s^e mod n`. Step 3: output `m`. -/
def rsavp1 (K : PublicKey) (s : Nat) : Option Nat :=
  if s < K.n then some (powMod s K.e K.n) else none

end Rsa.Spec
