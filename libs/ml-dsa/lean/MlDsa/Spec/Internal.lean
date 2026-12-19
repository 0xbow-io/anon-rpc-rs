import MlDsa.Spec.Ntt
import MlDsa.Spec.Sample

/-!
# The internal functions

FIPS 204 §6: ML-DSA.KeyGen_internal, ML-DSA.Sign_internal and ML-DSA.Verify_internal
(Algorithms 6 to 8). Messages are byte strings (see `MlDsa.Spec.Hash`). `none` is a sampling
loop that never ends (see `MlDsa.Spec.Sample`), or an input outside the algorithm's stated type,
such as a seed that is not 32 bytes. `Verify_internalWith` takes Appendix C's limits on the
sampling loops: `Verify_internal` is it under `Bounds.fips204`, and ml-dsa-verify implements it
under `Bounds.profile`.
-/

namespace MlDsa.Spec

/-- A vector over `R` typecast to `R_q`, coefficient by coefficient (§2.4.1). -/
def IntPolyVec.toPolyVec (v : IntPolyVec) : PolyVec := v.map IntPoly.toPoly

/-- FIPS 204 Algorithm 6 ML-DSA.KeyGen_internal(ξ): the public key and private key from a 32-byte
seed. Line 1's single-byte encodings of `k` and `ℓ` separate the parameter sets. -/
def KeyGen_internal (P : ParamSet) (ξ : Bytes) : Option (Bytes × Bytes) := do
  if ξ.length ≠ 32 then none
  let seed := H (ξ ++ IntegerToBytes P.k 1 ++ IntegerToBytes P.ℓ 1) 128
  let ρ := slice seed 0 32
  let ρ' := slice seed 32 96
  let K := slice seed 96 128
  let AHat ← ExpandA P ρ
  let (s₁, s₂) ← ExpandS P ρ'
  let t := AddVectorNTT
    (NTTInvVec (MatrixVectorNTT P.k P.ℓ AHat (NTTVec s₁.toPolyVec))) s₂.toPolyVec
  let (t₁, t₀) := Power2RoundVec t
  let pk := pkEncode P ρ t₁
  let tr := H pk 64
  let sk := skEncode P ρ K tr s₁ s₂ t₀
  return (pk, sk)

/-- FIPS 204 Algorithm 7, lines 10 to 32: the rejection sampling loop from counter `κ`. Each pass
draws a mask `𝐲`, commits to `𝐰₁ = HighBits(𝐀𝐲)`, derives the challenge `c` from
`c̃ = H(μ‖w1Encode(𝐰₁), λ/4)`, and returns the encoded signature unless line 23 or line 28
rejects, in which case the next pass starts at `κ + ℓ`. A rejected pass's values are not returned
or kept: each pass recomputes everything from `ρ''` and `κ`. -/
def Sign_internal.loop (P : ParamSet) (AHat : PolyMat) (s1Hat s2Hat t0Hat : PolyVec)
    (μ ρ'' : Bytes) (κ : Nat) : Option Bytes :=
  let y := ExpandMask P ρ'' κ
  let w := NTTInvVec (MatrixVectorNTT P.k P.ℓ AHat (NTTVec y.toPolyVec))
  let w₁ := HighBitsVec P.γ₂ w
  let cTilde := H (μ ++ w1Encode P w₁) (P.lam / 4)
  match SampleInBall P cTilde with
  | none => none
  | some c =>
    let cHat := NTT c.toPoly
    let cs₁ := NTTInvVec (ScalarVectorNTT cHat s1Hat)
    let cs₂ := NTTInvVec (ScalarVectorNTT cHat s2Hat)
    let z := AddVectorNTT y.toPolyVec cs₁
    let r₀ := LowBitsVec P.γ₂ (SubVectorNTT w cs₂)
    if z.norm ≥ P.γ₁ - P.β ∨ r₀.norm ≥ P.γ₂ - P.β then
      Sign_internal.loop P AHat s1Hat s2Hat t0Hat μ ρ'' (κ + P.ℓ)
    else
      let ct₀ := NTTInvVec (ScalarVectorNTT cHat t0Hat)
      let h := MakeHintVec P.γ₂ (ct₀.map fun p => p.map (0 - ·))
        (AddVectorNTT (SubVectorNTT w cs₂) ct₀)
      if ct₀.norm ≥ P.γ₂ ∨ h.ones > P.ω then
        Sign_internal.loop P AHat s1Hat s2Hat t0Hat μ ρ'' (κ + P.ℓ)
      else
        some (sigEncode P cTilde (z.map fun p => p.map fun x => modPM x.val q) h)
partial_fixpoint

/-- FIPS 204 Algorithm 7 ML-DSA.Sign_internal(sk, M', rnd): the signature of the formatted
message `M'` under the private key `sk`, with the 32-byte per-message randomness `rnd` (all zeros
for deterministic signing). The loop is unbounded (Appendix C). -/
def Sign_internal (P : ParamSet) (sk M' rnd : Bytes) : Option Bytes := do
  if sk.length ≠ P.skLen ∨ rnd.length ≠ 32 then none
  let (ρ, K, tr, s₁, s₂, t₀) := skDecode P sk
  let s1Hat := NTTVec s₁.toPolyVec
  let s2Hat := NTTVec s₂.toPolyVec
  let t0Hat := NTTVec t₀.toPolyVec
  let AHat ← ExpandA P ρ
  let μ := H (tr ++ M') 64
  let ρ'' := H (K ++ rnd ++ μ) 64
  Sign_internal.loop P AHat s1Hat s2Hat t0Hat μ ρ'' 0

/-- FIPS 204 Algorithm 8 ML-DSA.Verify_internal(pk, M', σ) under `b`: whether `σ` is a valid
signature of the formatted message `M'` under `pk`, or `SamplingBound.reached` if ExpandA or
SampleInBall would draw past a limit of `b`. A public key or signature of any other length than
Table 2's is refused with `false`, as §3.6.2 and §6.3 require of an implementation that accepts
other lengths. Line 3 returns `false` when HintBitUnpack rejects the hint.

ml-dsa-verify tests line 13's bound on `z` before it samples, where this follows FIPS 204's
order, so on a signature whose `z` is out of range and whose sampling reaches a limit of
`Bounds.profile` the crate refuses with `ZTooLarge` and this gives `SamplingBound.reached`. Both
refuse; finding such an input means finding a seed whose sampling reaches the limit, which
happens with probability `2⁻²⁵⁶` or less. -/
def Verify_internalWith (b : Bounds) (P : ParamSet) (pk M' σ : Bytes) : Sampled Bool := do
  if pk.length ≠ P.pkLen ∨ σ.length ≠ P.sigLen then return false
  let (ρ, t₁) := pkDecode P pk
  let (cTilde, z, h) := sigDecode P σ
  match h with
  | none => return false
  | some h =>
    let AHat ← ExpandAWith b P ρ
    let tr := H pk 64
    let μ := H (tr ++ M') 64
    let c ← SampleInBallWith b P cTilde
    let t1Scaled : PolyVec := t₁.map fun p => p.map fun x => toZq (x * 2 ^ d)
    let wApprox := NTTInvVec (SubVectorNTT
      (MatrixVectorNTT P.k P.ℓ AHat (NTTVec z.toPolyVec))
      (ScalarVectorNTT (NTT c.toPoly) (NTTVec t1Scaled)))
    let w₁' := UseHintVec P.γ₂ h wApprox
    let cTilde' := H (μ ++ w1Encode P w₁') (P.lam / 4)
    return decide (z.norm < P.γ₁ - P.β) && cTilde == cTilde'

/-- FIPS 204 Algorithm 8 ML-DSA.Verify_internal(pk, M', σ), unbounded. -/
def Verify_internal (P : ParamSet) (pk M' σ : Bytes) : Option Bool :=
  (Verify_internalWith Bounds.fips204 P pk M' σ).unbounded

end MlDsa.Spec
