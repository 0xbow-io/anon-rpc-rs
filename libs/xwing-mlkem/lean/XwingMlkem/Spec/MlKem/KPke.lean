import XwingMlkem.Spec.MlKem.Hash
import XwingMlkem.Spec.MlKem.Ntt
import XwingMlkem.Spec.MlKem.Sample

/-!
# K-PKE

FIPS 203 §5: the component public-key encryption scheme K-PKE, which §5 says is not approved on
its own and serves only as subroutines of ML-KEM. Its algorithms do no input checking.

The algorithms that expand the matrix `Â` return `Option`, because SampleNTT's loop is unbounded
(`Sample.lean`); every input yields `some` in practice.
-/

namespace XwingMlkem.Spec.MlKem

open XwingMlkem.Spec

/-- FIPS 203 §2.4.8 (2.17): ByteDecode₁₂ applied to each 384-byte block of `B`, for `k` blocks. -/
def ByteDecode12Vec (k : Nat) (B : Bytes) : PolyVec :=
  (Array.range k).map fun i => ByteDecode12 (slice B (384 * i) (384 * (i + 1)))

/-- FIPS 203 §2.4.8: ByteEncode₁₂ applied to each entry of a vector, the results concatenated. -/
def ByteEncode12Vec (v : PolyVec) : Bytes :=
  v.toList.flatMap (ByteEncode 12)

/-- FIPS 203 Algorithm 13 K-PKE.KeyGen(d): an encryption key of `384k + 32` bytes and a
decryption key of `384k` bytes from 32 bytes of randomness. -/
def KPKE.KeyGen (P : ParamSet) (d : Bytes) : Option (Bytes × Bytes) := do
  let (ρ, σ) := G (d ++ [byte P.k])
  let mut N := 0
  let mut Â : PolyMat := #[]
  for i in [0:P.k] do
    let mut row : Array Poly := #[]
    for j in [0:P.k] do
      row := row.push (← SampleNTT XOF (ρ ++ [byte j, byte i]))
    Â := Â.push row
  let mut s : PolyVec := #[]
  for _ in [0:P.k] do
    s := s.push (SamplePolyCBD P.η₁ (PRF P.η₁ σ (byte N)))
    N := N + 1
  let mut e : PolyVec := #[]
  for _ in [0:P.k] do
    e := e.push (SamplePolyCBD P.η₁ (PRF P.η₁ σ (byte N)))
    N := N + 1
  let ŝ := s.map NTT
  let ê := e.map NTT
  let tHat := vecAdd (matMulVec P.k Â ŝ) ê
  let ekPKE := ByteEncode12Vec tHat ++ ρ
  let dkPKE := ByteEncode12Vec ŝ
  return (ekPKE, dkPKE)

/-- FIPS 203 Algorithm 14 K-PKE.Encrypt(ek_PKE, m, r): encrypts the 32-byte message `m` under
`ek_PKE` with the 32-byte randomness `r` into a ciphertext of `32(d_u k + d_v)` bytes. -/
def KPKE.Encrypt (P : ParamSet) (ekPKE m r : Bytes) : Option Bytes := do
  let mut N := 0
  let tHat := ByteDecode12Vec P.k (slice ekPKE 0 (384 * P.k))
  let ρ := slice ekPKE (384 * P.k) (384 * P.k + 32)
  let mut Â : PolyMat := #[]
  for i in [0:P.k] do
    let mut row : Array Poly := #[]
    for j in [0:P.k] do
      row := row.push (← SampleNTT XOF (ρ ++ [byte j, byte i]))
    Â := Â.push row
  let mut y : PolyVec := #[]
  for _ in [0:P.k] do
    y := y.push (SamplePolyCBD P.η₁ (PRF P.η₁ r (byte N)))
    N := N + 1
  let mut e₁ : PolyVec := #[]
  for _ in [0:P.k] do
    e₁ := e₁.push (SamplePolyCBD P.η₂ (PRF P.η₂ r (byte N)))
    N := N + 1
  let e₂ := SamplePolyCBD P.η₂ (PRF P.η₂ r (byte N))
  let ŷ := y.map NTT
  let u := vecAdd ((matTMulVec P.k Â ŷ).map NTTInv) e₁
  let μ := (ByteDecode 1 m).map (Decompress 1)
  let v := polyAdd (polyAdd (NTTInv (dot P.k tHat ŷ)) e₂) μ
  let c₁ := u.toList.flatMap fun uᵢ => ByteEncode P.du (uᵢ.map (Compress P.du))
  let c₂ := ByteEncode P.dv (v.map (Compress P.dv))
  return c₁ ++ c₂

/-- FIPS 203 Algorithm 15 K-PKE.Decrypt(dk_PKE, c): recovers the 32-byte message from a
ciphertext. -/
def KPKE.Decrypt (P : ParamSet) (dkPKE c : Bytes) : Bytes :=
  let c₁ := slice c 0 (32 * P.du * P.k)
  let c₂ := slice c (32 * P.du * P.k) (32 * (P.du * P.k + P.dv))
  let u' : PolyVec := (Array.range P.k).map fun i =>
    (ByteDecode P.du (slice c₁ (32 * P.du * i) (32 * P.du * (i + 1)))).map (Decompress P.du)
  let v' := (ByteDecode P.dv c₂).map (Decompress P.dv)
  let ŝ := ByteDecode12Vec P.k dkPKE
  let w := polySub v' (NTTInv (dot P.k ŝ (u'.map NTT)))
  ByteEncode 1 (w.map (Compress 1))

end XwingMlkem.Spec.MlKem
