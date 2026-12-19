import XwingMlkem.Spec.Bytes

/-!
# ML-KEM constants, parameter sets and the ring `ℤ_q`

FIPS 203 §2.4.1, §2.4.4 and §8 (Tables 2 and 3).
-/

namespace XwingMlkem.Spec.MlKem

open XwingMlkem.Spec

/-- FIPS 203 §8: `n = 256`, the degree bound of the polynomials. -/
def n : Nat := 256

/-- FIPS 203 §8: the prime modulus `q = 3329 = 2⁸ · 13 + 1`. -/
abbrev q : Nat := 3329

instance : NeZero q := ⟨by decide⟩

/-- FIPS 203 §2.4.1: integers modulo `q`. Assignment to a variable in `ℤ_q` reduces modulo `q`,
which is `Fin`'s arithmetic. -/
abbrev Zq := Fin q

/-- The integer `x mod q` as an element of `ℤ_q`. -/
def toZq (x : Nat) : Zq := ⟨x % q, Nat.mod_lt _ (by decide)⟩

/-- The integer `x mod 2^d` as an element of `ℤ_{2^d}`. -/
def toZ2d (d x : Nat) : Fin (2 ^ d) := ⟨x % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩

instance (d : Nat) : NeZero (2 ^ d) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos d)⟩

/-- FIPS 203 §2.4.4: an element of `R_q` or of `T_q`, represented by its 256 coefficients in
`ℤ_q`. -/
abbrev Poly := Vector Zq 256

/-- FIPS 203 §8, Table 2: the parameters that vary between parameter sets. -/
structure ParamSet where
  /-- The module dimension. -/
  k : Nat
  /-- The CBD parameter of `s`, `e` and `y`. -/
  η₁ : Nat
  /-- The CBD parameter of `e₁` and `e₂`. -/
  η₂ : Nat
  /-- The compression width of `u`. -/
  du : Nat
  /-- The compression width of `v`. -/
  dv : Nat
  deriving Repr, DecidableEq

/-- FIPS 203 §8, Table 2: ML-KEM-512. -/
def MLKEM512 : ParamSet := { k := 2, η₁ := 3, η₂ := 2, du := 10, dv := 4 }

/-- FIPS 203 §8, Table 2: ML-KEM-768. -/
def MLKEM768 : ParamSet := { k := 3, η₁ := 2, η₂ := 2, du := 10, dv := 4 }

/-- FIPS 203 §8, Table 2: ML-KEM-1024. -/
def MLKEM1024 : ParamSet := { k := 4, η₁ := 2, η₂ := 2, du := 11, dv := 5 }

/-- FIPS 203 Algorithm 16, Table 3: the encapsulation key has `384k + 32` bytes. -/
def ParamSet.ekLen (p : ParamSet) : Nat := 384 * p.k + 32

/-- FIPS 203 Algorithm 16, Table 3: the decapsulation key has `768k + 96` bytes. -/
def ParamSet.dkLen (p : ParamSet) : Nat := 768 * p.k + 96

/-- FIPS 203 Algorithm 14, Table 3: the ciphertext has `32(d_u k + d_v)` bytes. -/
def ParamSet.ctLen (p : ParamSet) : Nat := 32 * (p.du * p.k + p.dv)

end XwingMlkem.Spec.MlKem
