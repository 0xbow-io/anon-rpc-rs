import Keccak.Spec.Bits

/-!
# The state array (FIPS 202 section 3.1)

A Keccak-p state of width `b = 25·w`, `w = 2^ℓ`, is a string `S` of `b` bits, viewed as the
array `A[x, y, z]` with `0 ≤ x, y < 5` and `0 ≤ z < w`. Section 3.1.2 converts between the two
by `A[x, y, z] = S[w(5y + x) + z]`, so this file stores the string and reads the array through
that formula: both conversions of section 3.1.2 are the identity here.
-/

namespace Keccak.Spec

/-- The lane size `w = 2^ℓ` (FIPS 202 Table 1). -/
def w (ℓ : Nat) : Nat := 2 ^ ℓ

/-- The width `b = 25·w` (FIPS 202 Table 1). -/
def b (ℓ : Nat) : Nat := 25 * w ℓ

theorem w_pos (ℓ : Nat) : 0 < w ℓ := Nat.two_pow_pos ℓ

/-- `w` for the seven widths of FIPS 202 Table 1 as literals. The compiled vector runner
evaluates `w` for every bit it reads, and the runtime computes both `2 ^ ℓ` and `1 <<< ℓ` through
GMP; `w_eq_wTable` lets the compiler use the table while the definition stays the text's. -/
def wTable : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | ℓ => 2 ^ ℓ

@[csimp] theorem w_eq_wTable : @w = @wTable := by
  funext ℓ
  match ℓ with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

/-- A state of width `b(ℓ)`: the string `S` of FIPS 202 section 3.1.2. -/
abbrev StateArray (ℓ : Nat) := Vector Bool (b ℓ)

/-- A plane-sized array `C[x, z]` or `D[x, z]` (FIPS 202 Algorithm 1), stored at `w·x + z`. -/
abbrev Plane (ℓ : Nat) := Vector Bool (5 * w ℓ)

namespace StateArray

theorem index_lt {ℓ : Nat} (x y : Fin 5) (z : Fin (w ℓ)) :
    w ℓ * (5 * y.val + x.val) + z.val < b ℓ := by
  have h1 : 5 * y.val + x.val ≤ 24 := by omega
  have h2 := Nat.mul_le_mul_left (w ℓ) h1
  have h3 := z.isLt
  unfold b
  omega

/-- `A[x, y, z] = S[w(5y + x) + z]` (FIPS 202 section 3.1.2). -/
def get {ℓ : Nat} (A : StateArray ℓ) (x y : Fin 5) (z : Fin (w ℓ)) : Bool :=
  A[w ℓ * (5 * y.val + x.val) + z.val]'(index_lt x y z)

/-- The state whose bit `A[x, y, z]` is `f x y z`. Position `i = w(5y + x) + z` of the string has
`z = i mod w`, `x = ⌊i / w⌋ mod 5` and `y = ⌊i / w⌋ / 5`. -/
def ofFn {ℓ : Nat} (f : Fin 5 → Fin 5 → Fin (w ℓ) → Bool) : StateArray ℓ :=
  Vector.ofFn fun i =>
    have hw := w_pos ℓ
    have hy : i.val / w ℓ < 25 := (Nat.div_lt_iff_lt_mul hw).2 (by have := i.isLt; unfold b at this; omega)
    f ⟨i.val / w ℓ % 5, by omega⟩ ⟨i.val / w ℓ / 5, by omega⟩ ⟨i.val % w ℓ, Nat.mod_lt _ hw⟩

end StateArray

namespace Plane

theorem index_lt {ℓ : Nat} (x : Fin 5) (z : Fin (w ℓ)) : w ℓ * x.val + z.val < 5 * w ℓ := by
  have h1 := Nat.mul_le_mul_left (w ℓ) (Nat.le_of_lt_succ x.isLt)
  have h2 := z.isLt
  omega

/-- `C[x, z]`, stored at `w·x + z`. -/
def get {ℓ : Nat} (C : Plane ℓ) (x : Fin 5) (z : Fin (w ℓ)) : Bool :=
  C[w ℓ * x.val + z.val]'(index_lt x z)

/-- The plane whose bit `C[x, z]` is `f x z`. -/
def ofFn {ℓ : Nat} (f : Fin 5 → Fin (w ℓ) → Bool) : Plane ℓ :=
  Vector.ofFn fun i =>
    have hw := w_pos ℓ
    have hx : i.val / w ℓ < 5 := (Nat.div_lt_iff_lt_mul hw).2 (by have := i.isLt; omega)
    f ⟨i.val / w ℓ, hx⟩ ⟨i.val % w ℓ, Nat.mod_lt _ hw⟩

end Plane

/-- `(z - k) mod w`, the lane index arithmetic of FIPS 202 Algorithms 1 and 2. -/
def zSub {ℓ : Nat} (z : Fin (w ℓ)) (k : Nat) : Fin (w ℓ) :=
  ⟨(z.val + (w ℓ - k % w ℓ)) % w ℓ, Nat.mod_lt _ (w_pos ℓ)⟩

end Keccak.Spec
