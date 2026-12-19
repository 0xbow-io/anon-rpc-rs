import MlDsa.Spec.Conversion

/-!
# The number-theoretic transform and arithmetic under it

FIPS 204 §7.5 (Algorithms 41 to 43, with Appendix B's `zetas`) and §7.6 (Algorithms 44 to 48).
-/

namespace MlDsa.Spec

/-- FIPS 204 Algorithm 43 BitRev8(m): the byte whose 8-bit binary expansion is that of `m`
reversed. -/
def BitRev8 (m : Nat) : Nat := Id.run do
  let b := IntegerToBits m 8
  let mut brev : Bits := Array.replicate 8 false
  for i in [0:8] do
    brev := brev.set! i b[7 - i]!
  return BitsToInteger brev 8

/-- FIPS 204 §7.5 and Appendix B: `zetas[k] = ζ^BitRev8(k) mod q`. Appendix B tabulates
`zetas[0..255]`; the vectors compare this definition with that table. -/
def zetas (k : Nat) : Zq := ⟨ζ ^ BitRev8 k % q, Nat.mod_lt _ (by decide)⟩

/-- FIPS 204 Algorithm 41 NTT(w): the NTT representation `ŵ ∈ T_q` of `w ∈ R_q`. The outer loop
runs `len = 128, 64, …, 1`, that is `len = 128 / 2^l` for `l = 0, …, 7`, and the middle loop
`start = 0, 2·len, 4·len, …` below 256. Arithmetic in `ℤ_q` is each line's `mod q`. -/
def NTT (w : Poly) : Poly := Id.run do
  let mut wHat := w
  let mut m := 0
  for l in [0:8] do
    let len := 128 / 2 ^ l
    for s in [0:256 / (2 * len)] do
      let start := 2 * len * s
      m := m + 1
      let z := zetas m
      for j in [start:start + len] do
        let t := z * wHat[j + len]!
        wHat := wHat.set! (j + len) (wHat[j]! - t)
        wHat := wHat.set! j (wHat[j]! + t)
  return wHat

/-- FIPS 204 Algorithm 42 NTT⁻¹(ŵ): the polynomial `w ∈ R_q` with `NTT(w) = ŵ`. The outer loop
runs `len = 1, 2, …, 128`, that is `len = 2^l` for `l = 0, …, 7`; line 21's
`f = 8347681 = 256⁻¹ mod q`. -/
def NTTInv (wHat : Poly) : Poly := Id.run do
  let mut w := wHat
  let mut m := 256
  for l in [0:8] do
    let len := 2 ^ l
    for s in [0:256 / (2 * len)] do
      let start := 2 * len * s
      m := m - 1
      let z := 0 - zetas m
      for j in [start:start + len] do
        let t := w[j]!
        w := w.set! j (t + w[j + len]!)
        w := w.set! (j + len) (t - w[j + len]!)
        w := w.set! (j + len) (z * w[j + len]!)
  let f : Zq := 8347681
  return w.map (f * ·)

/-- FIPS 204 Algorithm 44 AddNTT(â, b̂): the sum in `T_q`, entry by entry. Also the sum in
`R_q`, coefficient by coefficient (§2.4.1). -/
def AddNTT (aHat bHat : Poly) : Poly := Vector.zipWith (· + ·) aHat bHat

/-- Subtraction in `T_q` or `R_q`, coefficient by coefficient, as Algorithm 8 line 9 and
Algorithm 7 line 21 use it. -/
def SubNTT (aHat bHat : Poly) : Poly := Vector.zipWith (· - ·) aHat bHat

/-- FIPS 204 Algorithm 45 MultiplyNTT(â, b̂): the product `â ∘ b̂` in `T_q`, entry by entry. -/
def MultiplyNTT (aHat bHat : Poly) : Poly := Vector.zipWith (· * ·) aHat bHat

/-- The zero element of `R_q` or `T_q`. -/
def polyZero : Poly := Vector.replicate 256 0

/-- FIPS 204 Algorithm 46 AddVectorNTT(v̂, ŵ): the sum of two vectors over `T_q`. -/
def AddVectorNTT (vHat wHat : PolyVec) : PolyVec := (vHat.zip wHat).map fun (a, b) => AddNTT a b

/-- Subtraction of two vectors over `T_q` or `R_q`, entry by entry. -/
def SubVectorNTT (vHat wHat : PolyVec) : PolyVec := (vHat.zip wHat).map fun (a, b) => SubNTT a b

/-- FIPS 204 Algorithm 47 ScalarVectorNTT(ĉ, v̂): the product `ĉ ∘ v̂` of a scalar and a vector
over `T_q`. -/
def ScalarVectorNTT (cHat : Poly) (vHat : PolyVec) : PolyVec := vHat.map (MultiplyNTT cHat)

/-- FIPS 204 Algorithm 48 MatrixVectorNTT(M̂, v̂): the product `M̂ ∘ v̂` of a `k × ℓ` matrix and a
length-`ℓ` vector over `T_q`. -/
def MatrixVectorNTT (k ℓ : Nat) (MHat : PolyMat) (vHat : PolyVec) : PolyVec := Id.run do
  let mut wHat : PolyVec := Array.replicate k polyZero
  for i in [0:k] do
    for j in [0:ℓ] do
      wHat := wHat.set! i (AddNTT wHat[i]! (MultiplyNTT MHat[i]![j]! vHat[j]!))
  return wHat

/-- NTT applied to each entry of a vector, as FIPS 204 writes `NTT(𝐬₁)` for vectors (§2.4.2). -/
def NTTVec (v : PolyVec) : PolyVec := v.map NTT

/-- NTT⁻¹ applied to each entry of a vector. -/
def NTTInvVec (vHat : PolyVec) : PolyVec := vHat.map NTTInv

end MlDsa.Spec
