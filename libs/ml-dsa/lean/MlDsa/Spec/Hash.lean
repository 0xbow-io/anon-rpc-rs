import MlDsa.Spec.Params
import Keccak.Spec.Bytes
import Sha2.Spec.Bytes

/-!
# The hash functions H and G

FIPS 204 §3.7: `H` is SHAKE256 and `G` is SHAKE128, from the Keccak library's FIPS 202
specification (`libs/keccak/lean`), with output lengths in bytes, together with the incremental
Init, Absorb and Squeeze API of SP 800-185 that FIPS 204 uses for the sampling loops.

FIPS 204 lets SHAKE256 take a bit string so that a message need not be a whole number of bytes.
This specification takes messages as byte strings; §3.7's equivalence
`SHAKE256(str, 8ℓ) = SHAKE256(BytesToBits(str), 8ℓ)` makes the two agree on them.
-/

namespace MlDsa.Spec

/-- The Keccak specification's byte string of a byte list. -/
def toByteArray (B : Bytes) : ByteArray := ⟨B.toArray⟩

/-- FIPS 202 §6.2 SHAKE256 with `ℓ` output bytes, `SHAKE256(M, 8ℓ)`. -/
def SHAKE256 (M : Bytes) (ℓ : Nat) : Bytes :=
  (Keccak.Spec.Bytes.shake256 (toByteArray M) ℓ).data.toList

/-- FIPS 202 §6.2 SHAKE128 with `ℓ` output bytes, `SHAKE128(M, 8ℓ)`. -/
def SHAKE128 (M : Bytes) (ℓ : Nat) : Bytes :=
  (Keccak.Spec.Bytes.shake128 (toByteArray M) ℓ).data.toList

/-- FIPS 202 §6.1 SHA3-224: 28 bytes. -/
def SHA3_224 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.sha3_224 (toByteArray M)).data.toList

/-- FIPS 202 §6.1 SHA3-256: 32 bytes. -/
def SHA3_256 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.sha3_256 (toByteArray M)).data.toList

/-- FIPS 202 §6.1 SHA3-384: 48 bytes. -/
def SHA3_384 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.sha3_384 (toByteArray M)).data.toList

/-- FIPS 202 §6.1 SHA3-512: 64 bytes. -/
def SHA3_512 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.sha3_512 (toByteArray M)).data.toList

/-- FIPS 180-4 §6.2 SHA-256, from the SHA-2 library's specification (`libs/sha2/lean`): 32 bytes. -/
def SHA256 (M : Bytes) : Bytes := (Sha2.Spec.Bytes.sha256 (toByteArray M)).data.toList

/-- FIPS 180-4 §6.4 SHA-512, from the SHA-2 library's specification: 64 bytes. -/
def SHA512 (M : Bytes) : Bytes := (Sha2.Spec.Bytes.sha512 (toByteArray M)).data.toList

/-- FIPS 180-4 §6.3 SHA-224, from the SHA-2 library's specification: 28 bytes. -/
def SHA224 (M : Bytes) : Bytes := (Sha2.Spec.Bytes.sha224 (toByteArray M)).data.toList

/-- FIPS 180-4 §6.5 SHA-384, from the SHA-2 library's specification: 48 bytes. -/
def SHA384 (M : Bytes) : Bytes := (Sha2.Spec.Bytes.sha384 (toByteArray M)).data.toList

/-- FIPS 180-4 §6.6 SHA-512/224, from the SHA-2 library's specification: 28 bytes. -/
def SHA512_224 (M : Bytes) : Bytes := (Sha2.Spec.Bytes.sha512_224 (toByteArray M)).data.toList

/-- FIPS 180-4 §6.7 SHA-512/256, from the SHA-2 library's specification: 32 bytes. -/
def SHA512_256 (M : Bytes) : Bytes := (Sha2.Spec.Bytes.sha512_256 (toByteArray M)).data.toList

/-- FIPS 204 §3.7 item 1: `H(str, ℓ) = SHAKE256(str, 8ℓ)`. -/
def H (str : Bytes) (ℓ : Nat) : Bytes := SHAKE256 str ℓ

/-- FIPS 204 §3.7 item 2: `G(str, ℓ) = SHAKE128(str, 8ℓ)`. -/
def G (str : Bytes) (ℓ : Nat) : Bytes := SHAKE128 str ℓ

/-- The context of an incremental SHAKE: the absorbed input, the number of bytes squeezed so far,
and a prefix of the output stream computed ahead of them. -/
structure XofCtx where
  /-- The concatenation of every absorbed string. -/
  input : Bytes
  /-- The number of output bytes already squeezed. -/
  pos : Nat
  /-- A prefix of `SHAKE(input, ·)`, at least `pos` bytes long once anything is squeezed. -/
  stream : Array UInt8

/-- An incremental XOF: SP 800-185's Init, Absorb and Squeeze over a one-shot XOF `f`, where
`f str ℓ` is the first `ℓ` output bytes. FIPS 204 §3.7 states that absorbing
`str₁, …, str_m` and then squeezing `b₁, …, b_k` bytes yields `f(str₁‖…‖str_m, b₁ + … + b_k)`
split into those lengths, so a squeeze returns the next bytes of the single-call output. An XOF's
longer output extends its shorter one (FIPS 202 §6.2), which lets `stream` be computed `ahead`
bytes at a time; FIPS 204 never absorbs after squeezing. -/
structure Xof where
  /-- The one-shot XOF, `ℓ` output bytes. -/
  f : Bytes → Nat → Bytes
  /-- How many output bytes to compute on the first squeeze. -/
  ahead : Nat

/-- SP 800-185 `Init()`: the empty context. -/
def Xof.Init (_ : Xof) : XofCtx := { input := [], pos := 0, stream := #[] }

/-- SP 800-185 `Absorb(ctx, str)`. -/
def Xof.Absorb (_ : Xof) (ctx : XofCtx) (str : Bytes) : XofCtx :=
  { ctx with input := ctx.input ++ str, stream := #[] }

/-- SP 800-185 `Squeeze(ctx, 8ℓ)`: the next `ℓ` output bytes and the updated context. A squeeze
past the computed prefix recomputes a prefix at least twice as long. -/
def Xof.Squeeze (X : Xof) (ctx : XofCtx) (ℓ : Nat) : XofCtx × Bytes :=
  let need := ctx.pos + ℓ
  let stream :=
    if need ≤ ctx.stream.size then ctx.stream
    else (X.f ctx.input (max need (max (2 * ctx.stream.size) X.ahead))).toArray
  ({ ctx with pos := need, stream }, (stream.extract ctx.pos need).toList)

/-- FIPS 204 §3.7 items 3, 5 and 7: `H.Init`, `H.Absorb` and `H.Squeeze`, SHAKE256's incremental
API. Two 136-byte blocks are computed ahead: RejBoundedPoly needs about 137 bytes for `η = 2`
and 228 for `η = 4`, and SampleInBall about 8 + τ. -/
def Hx : Xof := { f := SHAKE256, ahead := 2 * 136 }

/-- FIPS 204 §3.7 items 4, 6 and 8: `G.Init`, `G.Absorb` and `G.Squeeze`, SHAKE128's incremental
API. Five 168-byte blocks are computed ahead: RejNTTPoly needs at least 768 bytes. -/
def Gx : Xof := { f := SHAKE128, ahead := 5 * 168 }

end MlDsa.Spec
