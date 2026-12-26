import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum.Prime

/-!
# Pratt certificates

Lucas's test (Mathlib's `lucas_primality`) with the factors of `N − 1` listed: `N` is prime when
some `a` has `a^(N−1) ≡ 1 (mod N)` and `a^((N−1)/q) ≢ 1` for each prime `q` of the list, and the
list's product is `N − 1`. Each power is `powMod`, binary exponentiation over bits, so the kernel
checks a certificate of a 384-bit prime with a few thousand multiplications of literals. The
curve crates' packages state their primes with it.
-/

namespace EccField.Pratt

/-- `acc b^e mod m` by binary exponentiation over at most `fuel` bits of `e`. -/
def powModAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- The exponent bits `powMod` covers. -/
def fuelBits : Nat := 1024

/-- `b^e mod m`, for `e < 2^fuelBits`. -/
def powMod (m b e : Nat) : Nat := powModAux m fuelBits (b % m) e (1 % m)

theorem powModAux_mod (m : Nat) :
    ∀ fuel b e acc, e < 2 ^ fuel → powModAux m fuel b e acc % m = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e acc he; simp at he; subst he; simp [powModAux]
  | succ fuel ih =>
    intro b e acc he
    unfold powModAux
    by_cases h0 : e = 0
    · simp [h0]
    · rw [ite_eq_right h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [h, ite_eq_right (by omega), pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul ((Nat.mod_modEq _ _).pow _)
      · rw [h, ite_eq_left rfl, pow_one]
        have : acc * ((b * b) ^ (e / 2) * b) = acc * b * (b * b) ^ (e / 2) := by ring
        rw [this]
        exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)

theorem powMod_eq (m b e : Nat) (he : e < 2 ^ fuelBits) : powMod m b e % m = b ^ e % m := by
  unfold powMod
  rw [powModAux_mod m _ _ _ _ he, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
    one_mul]

/-- The checks of a certificate that the kernel evaluates: the product of the factors, Fermat's
congruence and one power per factor. -/
def lucasChecks (n a : Nat) (factors : List Nat) : Bool :=
  2 ≤ n && n < 2 ^ fuelBits && factors.prod == n - 1 && powMod n a (n - 1) % n == 1 &&
    factors.all fun q => powMod n a ((n - 1) / q) % n != 1

/-- Lucas's test with `N − 1` factored into the primes `factors`. -/
theorem prime_of_lucas (n a : Nat) (factors : List Nat) (hprime : ∀ q ∈ factors, q.Prime)
    (hcheck : lucasChecks n a factors = true) : n.Prime := by
  simp only [lucasChecks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hcheck
  obtain ⟨⟨⟨⟨h2, hbits⟩, hprod⟩, hfermat⟩, hord⟩ := hcheck
  have hcast : ∀ e, e < 2 ^ fuelBits → ((a : ZMod n) ^ e = 1 ↔ powMod n a e % n = 1) := by
    intro e he
    rw [powMod_eq n a e he, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.one_mod_eq_one.mpr (by omega)]
  apply lucas_primality n (a : ZMod n)
  · exact (hcast _ (by omega)).mpr hfermat
  · intro q hq hdvd
    have hmem : q ∈ factors := by
      rw [← hprod] at hdvd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hq)).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).mp hqr]
    rw [ne_eq, hcast _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact hord q hmem

end EccField.Pratt
