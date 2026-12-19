import XwingMlkem.Spec.MlKem.Encode

/-!
# Sampling

FIPS 203 §4.2.2: SampleNTT and SamplePolyCBD.
-/

namespace XwingMlkem.Spec.MlKem

open XwingMlkem.Spec

/-- FIPS 203 §4.1: the incremental XOF API of SP 800-185 that SampleNTT calls, `XOF.Init`,
`XOF.Absorb` and `XOF.Squeeze`, with lengths in bytes. `Hash.lean` instantiates it with
SHAKE128; SampleNTT is stated over the API so that the loop below reads like Algorithm 7. -/
structure XofApi where
  /-- The XOF context. -/
  Ctx : Type
  /-- `XOF.Init()`. -/
  init : Ctx
  /-- `XOF.Absorb(ctx, str)`. -/
  absorb : Ctx → Bytes → Ctx
  /-- `XOF.Squeeze(ctx, ℓ)`: the next `ℓ` output bytes and the updated context. -/
  squeeze : Ctx → Nat → Ctx × Bytes

/-- FIPS 203 Algorithm 7, lines 4 to 16: the rejection loop. Each pass squeezes three bytes and
keeps each of their two 12-bit halves that is below `q`.

The loop is unbounded, as Appendix B asks ("Implementations should not bound this loop, if at
all possible"), so it is a `partial_fixpoint` in `Option`: `none` would mean the XOF never
yields 256 coefficients below `q`, and a terminating run returns `some â`. -/
def SampleNTT.loop (X : XofApi) (ctx : X.Ctx) (j : Nat) (â : Poly) : Option Poly :=
  if j < 256 then
    let (ctx, C) := X.squeeze ctx 3
    let d₁ := C[0]!.toNat + 256 * (C[1]!.toNat % 16)
    let d₂ := C[1]!.toNat / 16 + 16 * C[2]!.toNat
    let (â, j) := if d₁ < q then (â.set! j (toZq d₁), j + 1) else (â, j)
    let (â, j) := if d₂ < q ∧ j < 256 then (â.set! j (toZq d₂), j + 1) else (â, j)
    SampleNTT.loop X ctx j â
  else
    some â
partial_fixpoint

/-- FIPS 203 Algorithm 7 SampleNTT(B): a pseudorandom element of `T_q` from the 34-byte input
`B = ρ‖j‖i`, by rejection sampling on the XOF's output. -/
def SampleNTT (X : XofApi) (B : Bytes) : Option Poly :=
  let ctx := X.init
  let ctx := X.absorb ctx B
  SampleNTT.loop X ctx 0 (Vector.replicate 256 0)

/-- FIPS 203 Algorithm 8 SamplePolyCBD_η(B): a polynomial with coefficients from the centered
binomial distribution `D_η`, from `64η` bytes. -/
def SamplePolyCBD (η : Nat) (B : Bytes) : Poly :=
  let b := BytesToBits B
  Vector.ofFn fun i =>
    let x := (List.range η).foldl (fun acc j => acc + b[2 * i.val * η + j]!.toNat) 0
    let y := (List.range η).foldl (fun acc j => acc + b[2 * i.val * η + η + j]!.toNat) 0
    toZq x - toZq y

end XwingMlkem.Spec.MlKem
