import XwingMlkem.Spec.Keccak
import XwingMlkem.Spec.MlKem.Sample

/-!
# The hash functions and XOF of ML-KEM

FIPS 203 §4.1: PRF, H, J, G and XOF, each one instantiation of a FIPS 202 function.
-/

namespace XwingMlkem.Spec.MlKem

open XwingMlkem.Spec

/-- FIPS 203 (4.3) `PRF_η(s, b) := SHAKE256(s‖b, 8 · 64 · η)`, for `η ∈ {2, 3}`, a 32-byte `s`
and one byte `b`. -/
def PRF (η : Nat) (s : Bytes) (b : UInt8) : Bytes := SHAKE256 (s ++ [b]) (64 * η)

/-- FIPS 203 (4.4) `H(s) := SHA3-256(s)`. -/
def H (s : Bytes) : Bytes := SHA3_256 s

/-- FIPS 203 (4.4) `J(s) := SHAKE256(s, 8 · 32)`. -/
def J (s : Bytes) : Bytes := SHAKE256 s 32

/-- FIPS 203 (4.5) `G(c) := SHA3-512(c)`, split into its two 32-byte halves `(a, b)`. -/
def G (c : Bytes) : Bytes × Bytes :=
  let ab := SHA3_512 c
  (ab.take 32, ab.drop 32)

/-- The context of the SHAKE128 XOF: the absorbed input, the output squeezed so far, and a
prefix of the output stream computed ahead of it. -/
structure ShakeCtx where
  input : Bytes
  pos : Nat
  stream : Bytes

/-- The output stream length computed ahead: three SHAKE128 blocks of 168 bytes, which nearly
every SampleNTT run stays within. A longer squeeze recomputes a longer prefix. -/
def shakeAhead : Nat := 3 * 168

/-- FIPS 203 §4.1 `XOF.Init`, `XOF.Absorb` and `XOF.Squeeze`, which are SHAKE128's incremental
API. By (4.6), absorbing `str₁, …, str_m` and then squeezing `b₁, …, b_ℓ` bytes yields
`SHAKE128(str₁‖…‖str_m, 8b₁ + … + 8b_ℓ)` split into those lengths, so a squeeze returns the next
bytes of the single-call output, and an XOF's longer output extends its shorter one (FIPS 202
§6.2), which is what lets `stream` be computed ahead. ML-KEM absorbs once, before squeezing. -/
def XOF : XofApi where
  Ctx := ShakeCtx
  init := { input := [], pos := 0, stream := [] }
  absorb ctx str := { ctx with input := ctx.input ++ str, stream := [] }
  squeeze ctx ℓ :=
    let need := ctx.pos + ℓ
    let stream :=
      if need ≤ ctx.stream.length then ctx.stream
      else SHAKE128 ctx.input (max need (max (2 * ctx.stream.length) shakeAhead))
    ({ ctx with pos := need, stream }, slice stream ctx.pos need)

end XwingMlkem.Spec.MlKem
