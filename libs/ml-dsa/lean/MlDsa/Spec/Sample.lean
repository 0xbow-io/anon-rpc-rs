import MlDsa.Spec.Hash
import MlDsa.Spec.Encode

/-!
# Pseudorandom sampling

FIPS 204 §7.3, Algorithms 29 to 34.

The loops of SampleInBall, RejNTTPoly and RejBoundedPoly are unbounded, as Appendix C asks
("Implementations should not bound the number of iterations in these loops"), so each is a
`partial_fixpoint` in `Option`: `none` would mean the XOF never yields what the loop waits for,
and a terminating run returns `some`.

Appendix C lets an implementation bound them anyway, at no less than Table 3's limits, which a
correct implementation reaches with probability about `2⁻²⁵⁶` or less. Reaching a limit must give
the same result however it was reached. `Bounds` states the two limits verification's loops can
take, on the bytes each draws from its XOF: `Bounds.fips204` leaves both out, and
`Bounds.profile` is ml-dsa-verify's. A loop that would draw past its limit returns
`SamplingBound.reached` instead, as ml-dsa-verify returns `Refusal::SamplingBound`.
-/

namespace MlDsa.Spec

/-! ## Appendix C's limits -/

/-- Limits on the XOF output bytes of verification's two sampling loops, each `none` for FIPS
204's unbounded loop:
* `rejNTTPolyBytes`: G's output RejNTTPoly reads, three bytes a candidate coefficient.
* `sampleInBallBytes`: H's output SampleInBall reads, its eight sign bytes included. -/
structure Bounds where
  rejNTTPolyBytes : Option Nat
  sampleInBallBytes : Option Nat

/-- FIPS 204's algorithms, with neither limit. -/
def Bounds.fips204 : Bounds := ⟨none, none⟩

/-- Appendix C, Table 3's lowest allowed limit on RejNTTPoly's output from G: 894 bytes. -/
def Bounds.table3RejNTTPolyBytes : Nat := 894

/-- Appendix C, Table 3's lowest allowed limit on RejNTTPoly's iterations: 298. -/
def Bounds.table3RejNTTPolyIterations : Nat := 298

/-- Appendix C, Table 3's lowest allowed limit on SampleInBall's output from H: 221 bytes, its
eight sign bytes included. -/
def Bounds.table3SampleInBallBytes : Nat := 221

/-- ml-dsa-verify's limits: six SHAKE128 blocks of 168 bytes for RejNTTPoly, 336 candidates of
three bytes, and two SHAKE256 blocks of 136 bytes for SampleInBall. -/
def Bounds.profile : Bounds := ⟨some (6 * 168), some (2 * 136)⟩

/-- Whether each limit of `b` is at least Table 3's, as Appendix C requires. -/
def Bounds.meetsTable3 (b : Bounds) : Bool :=
  (b.rejNTTPolyBytes.all fun n =>
    n ≥ Bounds.table3RejNTTPolyBytes && n / 3 ≥ Bounds.table3RejNTTPolyIterations) &&
  b.sampleInBallBytes.all (· ≥ Bounds.table3SampleInBallBytes)

/-- A sampling loop would draw past its limit in `Bounds`. -/
inductive SamplingBound where
  | reached
  deriving DecidableEq, Repr

/-- A computation that may reach a limit: `none` is a loop that never ends, as in the unbounded
specification, and `some (.error .reached)` a limit reached. -/
abbrev Sampled (α : Type) := ExceptT SamplingBound Option α

/-- A computation under `Bounds.fips204`, where no limit can be reached, in the unbounded
specification's `Option`. -/
def Sampled.unbounded {α : Type} (x : Sampled α) : Option α :=
  x.run.bind Except.toOption

/-- `n` more bytes of XOF output against `left` bytes left, `none` for no limit: the bytes left
after them, or `SamplingBound.reached` if fewer than `n` are left. -/
def spend (left : Option Nat) (n : Nat) : Except SamplingBound (Option Nat) :=
  match left with
  | none => .ok none
  | some m => if n ≤ m then .ok (some (m - n)) else .error .reached

/-! ## The sampling algorithms -/

/-- FIPS 204 Algorithm 29, lines 7 to 10: squeeze one byte `j` from H, again while `j > i`, with
`left` bytes of H left. -/
def SampleInBall.draw (left : Option Nat) (ctx : XofCtx) (i : Nat) :
    Option (Except SamplingBound (Option Nat × XofCtx × Nat)) :=
  match spend left 1 with
  | .error e => some (.error e)
  | .ok left =>
    let (ctx, s) := Hx.Squeeze ctx 1
    let j := s[0]!.toNat
    if j > i then SampleInBall.draw left ctx i else some (.ok (left, ctx, j))
partial_fixpoint

/-- FIPS 204 Algorithm 29 SampleInBall(ρ) under `b`: a polynomial with coefficients in
`{−1, 0, 1}` and exactly `τ` nonzero, from a seed `ρ` of `λ/4` bytes, by a Fisher-Yates shuffle
on H's output. The first eight output bytes give the signs. -/
def SampleInBallWith (b : Bounds) (P : ParamSet) (ρ : Bytes) : Sampled IntPoly := do
  let mut c : IntPoly := Vector.replicate 256 0
  let ctx := Hx.Init
  let ctx := Hx.Absorb ctx ρ
  let mut left ← ExceptT.mk (some (spend b.sampleInBallBytes 8))
  let (ctx, s) := Hx.Squeeze ctx 8
  let h := BytesToBits s
  let mut ctx := ctx
  for i in [256 - P.τ:256] do
    let (left', ctx', j) ← ExceptT.mk (SampleInBall.draw left ctx i)
    left := left'
    ctx := ctx'
    c := c.set! i c[j]!
    c := c.set! j (if h[i + P.τ - 256]! then -1 else 1)
  return c

/-- FIPS 204 Algorithm 29 SampleInBall(ρ), unbounded. -/
def SampleInBall (P : ParamSet) (ρ : Bytes) : Option IntPoly :=
  (SampleInBallWith Bounds.fips204 P ρ).unbounded

/-- FIPS 204 Algorithm 30, lines 4 to 10: squeeze three bytes from G and keep the coefficient
CoeffFromThreeBytes makes of them, until 256 are kept, with `left` bytes of G left. -/
def RejNTTPoly.loop (left : Option Nat) (ctx : XofCtx) (j : Nat) (aHat : Poly) :
    Option (Except SamplingBound Poly) :=
  if j < 256 then
    match spend left 3 with
    | .error e => some (.error e)
    | .ok left =>
      let (ctx, s) := Gx.Squeeze ctx 3
      match CoeffFromThreeBytes s[0]! s[1]! s[2]! with
      | some x => RejNTTPoly.loop left ctx (j + 1) (aHat.set! j x)
      | none => RejNTTPoly.loop left ctx j aHat
  else
    some (.ok aHat)
partial_fixpoint

/-- FIPS 204 Algorithm 30 RejNTTPoly(ρ) under `b`: an element of `T_q` from a 34-byte seed, by
rejection sampling on G's output. -/
def RejNTTPolyWith (b : Bounds) (ρ : Bytes) : Sampled Poly :=
  let ctx := Gx.Init
  let ctx := Gx.Absorb ctx ρ
  ExceptT.mk (RejNTTPoly.loop b.rejNTTPolyBytes ctx 0 (Vector.replicate 256 0))

/-- FIPS 204 Algorithm 30 RejNTTPoly(ρ), unbounded. -/
def RejNTTPoly (ρ : Bytes) : Option Poly :=
  (RejNTTPolyWith Bounds.fips204 ρ).unbounded

/-- FIPS 204 Algorithm 31, lines 4 to 16: squeeze one byte `z` from H and keep the coefficients
CoeffFromHalfByte makes of `z mod 16` and then `⌊z/16⌋`, until 256 are kept. -/
def RejBoundedPoly.loop (η : Nat) (ctx : XofCtx) (j : Nat) (a : IntPoly) : Option IntPoly :=
  if j < 256 then
    let (ctx, s) := Hx.Squeeze ctx 1
    let z := s[0]!.toNat
    let z₀ := CoeffFromHalfByte η (z % 16)
    let z₁ := CoeffFromHalfByte η (z / 16)
    let (a, j) := match z₀ with
      | some x => (a.set! j x, j + 1)
      | none => (a, j)
    let (a, j) := match z₁ with
      | some x => if j < 256 then (a.set! j x, j + 1) else (a, j)
      | none => (a, j)
    RejBoundedPoly.loop η ctx j a
  else
    some a
partial_fixpoint

/-- FIPS 204 Algorithm 31 RejBoundedPoly(ρ): a polynomial with coefficients in `[−η, η]` from a
66-byte seed, by rejection sampling on H's output. -/
def RejBoundedPoly (η : Nat) (ρ : Bytes) : Option IntPoly :=
  let ctx := Hx.Init
  let ctx := Hx.Absorb ctx ρ
  RejBoundedPoly.loop η ctx 0 (Vector.replicate 256 0)

/-- FIPS 204 Algorithm 32 ExpandA(ρ) under `b`: the `k × ℓ` matrix `Â` over `T_q`, entry
`Â[r, s]` from the seed `ρ‖IntegerToBytes(s, 1)‖IntegerToBytes(r, 1)`. -/
def ExpandAWith (b : Bounds) (P : ParamSet) (ρ : Bytes) : Sampled PolyMat := do
  let mut AHat : PolyMat := #[]
  for r in [0:P.k] do
    let mut row : PolyVec := #[]
    for s in [0:P.ℓ] do
      let ρ' := ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1
      row := row.push (← RejNTTPolyWith b ρ')
    AHat := AHat.push row
  return AHat

/-- FIPS 204 Algorithm 32 ExpandA(ρ), unbounded. -/
def ExpandA (P : ParamSet) (ρ : Bytes) : Option PolyMat :=
  (ExpandAWith Bounds.fips204 P ρ).unbounded

/-- FIPS 204 Algorithm 33 ExpandS(ρ): `𝐬₁ ∈ Rˡ` and `𝐬₂ ∈ Rᵏ` with coefficients in `[−η, η]`,
from a 64-byte seed and the two-byte indices `r` and `r + ℓ`. -/
def ExpandS (P : ParamSet) (ρ : Bytes) : Option (IntPolyVec × IntPolyVec) := do
  let mut s₁ : IntPolyVec := #[]
  for r in [0:P.ℓ] do
    s₁ := s₁.push (← RejBoundedPoly P.η (ρ ++ IntegerToBytes r 2))
  let mut s₂ : IntPolyVec := #[]
  for r in [0:P.k] do
    s₂ := s₂.push (← RejBoundedPoly P.η (ρ ++ IntegerToBytes (r + P.ℓ) 2))
  return (s₁, s₂)

/-- FIPS 204 Algorithm 34 ExpandMask(ρ, μ): `𝐲 ∈ Rˡ` with coefficients in `[−γ₁ + 1, γ₁]`, each
`y[r]` BitUnpack of `32c` bytes of H on `ρ‖IntegerToBytes(μ + r, 2)`, `c = 1 + bitlen(γ₁ − 1)`.
FIPS 204 names the counter `μ`; Algorithm 7 passes its `κ`. -/
def ExpandMask (P : ParamSet) (ρ : Bytes) (μ : Nat) : IntPolyVec :=
  let c := 1 + bitlen (P.γ₁ - 1)
  (Array.range P.ℓ).map fun r =>
    let ρ' := ρ ++ IntegerToBytes (μ + r) 2
    let v := H ρ' (32 * c)
    BitUnpack v (P.γ₁ - 1) P.γ₁

end MlDsa.Spec
