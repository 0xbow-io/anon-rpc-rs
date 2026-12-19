import XwingMlkem.Spec.MlKem.Params

/-!
# The number-theoretic transform

FIPS 203 §4.3: NTT, NTT⁻¹, MultiplyNTTs and BaseCaseMultiply, and the arithmetic of §2.4.5 and
§2.4.7 on polynomials, vectors and matrices.
-/

namespace XwingMlkem.Spec.MlKem

/-- FIPS 203 §4.3: `ζ = 17`, a primitive 256-th root of unity modulo `q`. -/
def ζ : Nat := 17

/-- FIPS 203 §2.3 BitRev7(r): if `r = r₀ + 2r₁ + ⋯ + 64r₆`, then
`BitRev7(r) = r₆ + 2r₅ + ⋯ + 64r₀`. -/
def BitRev7 (r : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => 2 * acc + (r / 2 ^ i) % 2) 0

/-- `ζ^e mod q` as an element of `ℤ_q`. -/
def zetaPow (e : Nat) : Zq := toZq (ζ ^ e)

/-- FIPS 203 Algorithm 9 NTT(f): the NTT representation `f̂ ∈ T_q` of `f ∈ R_q`. The outer loop
runs `len = 128, 64, …, 2`, that is `len = 128 / 2^l` for `l = 0, …, 6`, and the
middle loop `start = 0, 2·len, 4·len, …` below 256. -/
def NTT (f : Poly) : Poly := Id.run do
  let mut fHat := f
  let mut i := 1
  for l in [0:7] do
    let len := 128 / 2 ^ l
    for s in [0:256 / (2 * len)] do
      let start := 2 * len * s
      let zeta := zetaPow (BitRev7 i)
      i := i + 1
      for j in [start:start + len] do
        let t := zeta * fHat[j + len]!
        fHat := fHat.set! (j + len) (fHat[j]! - t)
        fHat := fHat.set! j (fHat[j]! + t)
  return fHat

/-- FIPS 203 Algorithm 10 NTT⁻¹(f̂): the polynomial `f ∈ R_q` whose NTT representation is `f̂`.
The outer loop runs `len = 2, 4, …, 128`, that is `len = 2^(l+1)` for `l = 0, …, 6`, and the
middle loop `start = 0, 2·len, 4·len, …` below 256. -/
def NTTInv (fHat : Poly) : Poly := Id.run do
  let mut f := fHat
  let mut i := 127
  for l in [0:7] do
    let len := 2 ^ (l + 1)
    for s in [0:256 / (2 * len)] do
      let start := 2 * len * s
      let zeta := zetaPow (BitRev7 i)
      i := i - 1
      for j in [start:start + len] do
        let t := f[j]!
        f := f.set! j (t + f[j + len]!)
        f := f.set! (j + len) (zeta * (f[j + len]! - t))
  return f.map (· * toZq 3303)

/-- FIPS 203 Algorithm 12 BaseCaseMultiply(a₀, a₁, b₀, b₁, γ): the product of `a₀ + a₁X` and
`b₀ + b₁X` modulo `X² − γ`. -/
def BaseCaseMultiply (a₀ a₁ b₀ b₁ γ : Zq) : Zq × Zq :=
  let c₀ := a₀ * b₀ + a₁ * b₁ * γ
  let c₁ := a₀ * b₁ + a₁ * b₀
  (c₀, c₁)

/-- FIPS 203 Algorithm 11 MultiplyNTTs(f̂, ĝ): the product `f̂ ×_{T_q} ĝ`, coordinate by
coordinate with `γ = ζ^(2·BitRev7(i)+1)`. -/
def MultiplyNTTs (fHat gHat : Poly) : Poly := Id.run do
  let mut hHat : Poly := Vector.replicate 256 0
  for i in [0:128] do
    let (c₀, c₁) := BaseCaseMultiply fHat[2 * i]! fHat[2 * i + 1]! gHat[2 * i]! gHat[2 * i + 1]!
      (zetaPow (2 * BitRev7 i + 1))
    hHat := hHat.set! (2 * i) c₀
    hHat := hHat.set! (2 * i + 1) c₁
  return hHat

/-- FIPS 203 (2.3): coordinate-wise addition of coefficient arrays. -/
def polyAdd (f g : Poly) : Poly := Vector.zipWith (· + ·) f g

/-- Coordinate-wise subtraction of coefficient arrays, as in Algorithm 15 line 6. -/
def polySub (f g : Poly) : Poly := Vector.zipWith (· - ·) f g

/-- FIPS 203 §2.4.6: a vector of `k` elements of `R_q` or `T_q`, entry `v[i]` at index `i`. -/
abbrev PolyVec := Array Poly

/-- FIPS 203 §2.4.6: a `k × k` matrix, entry `A[i, j]` at row `i`, column `j`. -/
abbrev PolyMat := Array (Array Poly)

/-- The zero polynomial. -/
def polyZero : Poly := Vector.replicate 256 0

/-- FIPS 203 (2.11) and (2.3): coordinate-wise addition of two vectors. -/
def vecAdd (u v : PolyVec) : PolyVec := (u.zip v).map fun (a, b) => polyAdd a b

/-- FIPS 203 (2.12) `Â ∘ û`: `w[i] = Σ_j Â[i, j] ×_{T_q} û[j]`. -/
def matMulVec (k : Nat) (AHat : PolyMat) (uHat : PolyVec) : PolyVec :=
  (Array.range k).map fun i =>
    (List.range k).foldl (fun acc j => polyAdd acc (MultiplyNTTs AHat[i]![j]! uHat[j]!)) polyZero

/-- FIPS 203 (2.13) `Âᵀ ∘ û`: `y[i] = Σ_j Â[j, i] ×_{T_q} û[j]`. -/
def matTMulVec (k : Nat) (AHat : PolyMat) (uHat : PolyVec) : PolyVec :=
  (Array.range k).map fun i =>
    (List.range k).foldl (fun acc j => polyAdd acc (MultiplyNTTs AHat[j]![i]! uHat[j]!)) polyZero

/-- FIPS 203 (2.14) `ûᵀ ∘ v̂`: `z = Σ_j û[j] ×_{T_q} v̂[j]`. -/
def dot (k : Nat) (uHat vHat : PolyVec) : Poly :=
  (List.range k).foldl (fun acc j => polyAdd acc (MultiplyNTTs uHat[j]! vHat[j]!)) polyZero

end XwingMlkem.Spec.MlKem
