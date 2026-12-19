/-!
# ML-DSA constants, parameter sets and notation

FIPS 204 §2.3 (`bitlen`, `mod`, `mod±`, `‖·‖∞`), §2.4.1 (the rings `ℤ_q`, `R` and `R_q`) and §4
(Tables 1 and 2).
-/

namespace MlDsa.Spec

/-- FIPS 204 §2.3: a byte string, first byte first. -/
abbrev Bytes := List UInt8

/-- FIPS 204 §2.3: a bit string, bit `y[i]` at index `i`. -/
abbrev Bits := Array Bool

/-- `B[a : b]`: the bytes at indices `a` to `b − 1`, the pieces into which FIPS 204 splits an
encoding (for example Algorithm 23 line 1). -/
def slice (B : Bytes) (a b : Nat) : Bytes :=
  (B.drop a).take (b - a)

/-- FIPS 204 Table 1: the modulus `q = 8380417 = 2²³ − 2¹³ + 1`. -/
abbrev q : Nat := 8380417

instance : NeZero q := ⟨by decide⟩

/-- FIPS 204 Table 1: `ζ = 1753`, a 512th root of unity in `ℤ_q`. -/
def ζ : Nat := 1753

/-- FIPS 204 Table 1: `d = 13`, the number of bits dropped from `t`. -/
def d : Nat := 13

/-- FIPS 204 §2.4.1: integers modulo `q`. Assignment to a variable in `ℤ_q` reduces modulo `q`,
which is `Fin`'s arithmetic. -/
abbrev Zq := Fin q

/-- FIPS 204 §2.4.1: an integer is "typecast" to `ℤ_q` by taking its congruence class. -/
def toZq (x : Int) : Zq :=
  ⟨(x % q).toNat, by
    have h₁ : x % (q : Int) < q := Int.emod_lt_of_pos x (by decide)
    have h₂ : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by decide)
    omega⟩

/-- FIPS 204 §2.3 `bitlen a`: the number of binary digits of a positive integer `a`
(`bitlen 32 = 6`, `bitlen 31 = 5`). -/
def bitlen (a : Nat) : Nat := Nat.log2 a + 1

/-- FIPS 204 §2.3 `m mod α`: the unique `m'` with `0 ≤ m' < α` congruent to `m`. -/
def modNat (m : Int) (α : Nat) : Int := m % α

/-- FIPS 204 §2.3 `m mod± α`: the unique `m'` with `−⌈α/2⌉ < m' ≤ ⌊α/2⌋` congruent to `m`
modulo `α`. -/
def modPM (m : Int) (α : Nat) : Int :=
  let r := m % (α : Int)
  if r > ((α / 2 : Nat) : Int) then r - α else r

/-- FIPS 204 §2.3 `‖w‖∞` for `w ∈ ℤ_q`: `|w mod± q|`. -/
def normZq (w : Zq) : Nat := (modPM w.val q).natAbs

/-- FIPS 204 §2.4.1: an element of `R_q = ℤ_q[X]/(X²⁵⁶ + 1)`, or of `T_q`, by its 256
coefficients. -/
abbrev Poly := Vector Zq 256

/-- FIPS 204 §2.4.1: an element of `R = ℤ[X]/(X²⁵⁶ + 1)` by its 256 integer coefficients; the
encodings of §7.1 and §7.2 act on these. -/
abbrev IntPoly := Vector Int 256

/-- FIPS 204 §2.4.2: a vector of polynomials, entry `v[i]` at index `i`. -/
abbrev PolyVec := Array Poly

/-- A vector of polynomials in `R`. -/
abbrev IntPolyVec := Array IntPoly

/-- FIPS 204 §2.4.2: a `k × ℓ` matrix of polynomials, entry `A[i, j]` at row `i`, column `j`. -/
abbrev PolyMat := Array (Array Poly)

/-- FIPS 204 §2.4.1: the coefficients of a polynomial in `R`, each typecast to `ℤ_q`. -/
def IntPoly.toPoly (w : IntPoly) : Poly := w.map toZq

/-- FIPS 204 §2.3 `‖w‖∞` for `w ∈ R_q`: the largest `‖w_i‖∞`. -/
def Poly.norm (w : Poly) : Nat := w.foldl (fun m x => max m (normZq x)) 0

/-- FIPS 204 §2.3 `‖w‖∞` for `w ∈ R`: the largest `|w_i|`. -/
def IntPoly.norm (w : IntPoly) : Nat := w.foldl (fun m x => max m x.natAbs) 0

/-- FIPS 204 §2.3 `‖𝐰‖∞` for a vector over `R_q`: the largest `‖w[i]‖∞`. -/
def PolyVec.norm (w : PolyVec) : Nat := w.foldl (fun m p => max m p.norm) 0

/-- FIPS 204 §2.3 `‖𝐰‖∞` for a vector over `R`. -/
def IntPolyVec.norm (w : IntPolyVec) : Nat := w.foldl (fun m p => max m p.norm) 0

/-- FIPS 204 §4, Table 1: the parameters that vary between parameter sets. `λ` is spelled
`lam` because `λ` is Lean syntax. -/
structure ParamSet where
  /-- The parameter set's name, as Table 1 heads its column. -/
  name : String
  /-- `τ`, the number of `±1` coefficients of the challenge `c`. -/
  τ : Nat
  /-- `λ`, the collision strength of `c̃` in bits. -/
  lam : Nat
  /-- `γ₁`, the coefficient range of `y`. -/
  γ₁ : Nat
  /-- `γ₂`, the low-order rounding range. -/
  γ₂ : Nat
  /-- `k`, the number of rows of `A`. -/
  k : Nat
  /-- `ℓ`, the number of columns of `A`. -/
  ℓ : Nat
  /-- `η`, the private key range. -/
  η : Nat
  /-- `ω`, the largest number of `1`s in the hint `h`. -/
  ω : Nat
  deriving Repr, DecidableEq, Inhabited

/-- FIPS 204 Table 1: `β = τ · η`. -/
def ParamSet.β (P : ParamSet) : Nat := P.τ * P.η

/-- FIPS 204 Table 1: ML-DSA-44. -/
def MLDSA44 : ParamSet :=
  { name := "ML-DSA-44", τ := 39, lam := 128, γ₁ := 2 ^ 17, γ₂ := (q - 1) / 88, k := 4, ℓ := 4,
    η := 2, ω := 80 }

/-- FIPS 204 Table 1: ML-DSA-65. -/
def MLDSA65 : ParamSet :=
  { name := "ML-DSA-65", τ := 49, lam := 192, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, k := 6, ℓ := 5,
    η := 4, ω := 55 }

/-- FIPS 204 Table 1: ML-DSA-87. -/
def MLDSA87 : ParamSet :=
  { name := "ML-DSA-87", τ := 60, lam := 256, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, k := 8, ℓ := 7,
    η := 2, ω := 75 }

/-- FIPS 204 Algorithms 1, 3 and 6: the public key has `32 + 32k(bitlen(q − 1) − d)` bytes
(Table 2). -/
def ParamSet.pkLen (P : ParamSet) : Nat := 32 + 32 * P.k * (bitlen (q - 1) - d)

/-- FIPS 204 Algorithms 2 and 6: the private key has
`32 + 32 + 64 + 32((ℓ + k) · bitlen(2η) + dk)` bytes (Table 2). -/
def ParamSet.skLen (P : ParamSet) : Nat :=
  32 + 32 + 64 + 32 * ((P.ℓ + P.k) * bitlen (2 * P.η) + d * P.k)

/-- FIPS 204 Algorithms 2, 3 and 7: the signature has
`λ/4 + ℓ · 32 · (1 + bitlen(γ₁ − 1)) + ω + k` bytes (Table 2). -/
def ParamSet.sigLen (P : ParamSet) : Nat :=
  P.lam / 4 + P.ℓ * 32 * (1 + bitlen (P.γ₁ - 1)) + P.ω + P.k

end MlDsa.Spec
