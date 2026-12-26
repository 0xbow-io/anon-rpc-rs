import XwingMlkem.Spec.MlKem.Params

/-!
# Conversion and compression

FIPS 203 §4.2.1: BitsToBytes, BytesToBits, Compress, Decompress, ByteEncode and ByteDecode.
-/

namespace XwingMlkem.Spec.MlKem

open XwingMlkem.Spec

/-- FIPS 203 §2.3 `⌈a/b⌋` for integers `a ≥ 0` and `b > 0`: the nearest integer to `a/b`, with
`y + 1/2` rounding to `y + 1`. Computed exactly as `⌊(2a + b) / 2b⌋`, because §3.3 forbids
floating point. -/
def roundDiv (a b : Nat) : Nat := (2 * a + b) / (2 * b)

/-- FIPS 203 Algorithm 3 BitsToBytes(b): converts a bit array of length `8ℓ` into `ℓ` bytes, each
group of eight bits little-endian. -/
def BitsToBytes (b : Array Bool) : Bytes := Id.run do
  let ℓ := b.size / 8
  let mut B : Array Nat := Array.replicate ℓ 0
  for i in [0:8 * ℓ] do
    B := B.modify (i / 8) (· + b[i]!.toNat * 2 ^ (i % 8))
  return B.toList.map byte

/-- FIPS 203 Algorithm 4 BytesToBits(B): the inverse of BitsToBytes. -/
def BytesToBits (B : Bytes) : Array Bool := Id.run do
  let ℓ := B.length
  let mut C : Array Nat := (B.map UInt8.toNat).toArray
  let mut b : Array Bool := Array.replicate (8 * ℓ) false
  for i in [0:ℓ] do
    for j in [0:8] do
      b := b.set! (8 * i + j) (C[i]! % 2 == 1)
      C := C.set! i (C[i]! / 2)
  return b

/-- FIPS 203 (4.7) `Compress_d : ℤ_q → ℤ_{2^d}`, `x ↦ ⌈(2^d/q) · x⌋ mod 2^d`, for `d < 12`. -/
def Compress (d : Nat) (x : Zq) : Fin (2 ^ d) :=
  toZ2d d (roundDiv (2 ^ d * x.val) q)

/-- FIPS 203 (4.8) `Decompress_d : ℤ_{2^d} → ℤ_q`, `y ↦ ⌈(q/2^d) · y⌋`, for `d < 12`. -/
def Decompress (d : Nat) (y : Fin (2 ^ d)) : Zq :=
  toZq (roundDiv (q * y.val) (2 ^ d))

/-- FIPS 203 Algorithm 5 ByteEncode_d(F): encodes 256 integers modulo `m` into `32d` bytes, for
`1 ≤ d ≤ 12`, where `m = 2^d` if `d < 12` and `m = q` if `d = 12`. -/
def ByteEncode (d : Nat) {m : Nat} (F : Vector (Fin m) 256) : Bytes := Id.run do
  let mut b : Array Bool := Array.replicate (256 * d) false
  for h : i in [0:256] do
    let mut a := (F[i]'(Membership.get_elem_helper h rfl)).val
    for j in [0:d] do
      b := b.set! (i * d + j) (a % 2 == 1)
      a := (a - (a % 2)) / 2
  return BitsToBytes b

/-- FIPS 203 Algorithm 6 ByteDecode_d(B) with its modulus `m` explicit: decodes `32d` bytes into
256 integers, each the `d`-bit segment `Σ b[i·d + j] · 2^j` reduced modulo `m`. -/
def ByteDecodeMod (d m : Nat) [NeZero m] (B : Bytes) : Vector (Fin m) 256 :=
  let b := BytesToBits B
  Vector.ofFn fun i =>
    let s := (List.range d).foldl (fun acc j => acc + b[i.val * d + j]!.toNat * 2 ^ j) 0
    ⟨s % m, Nat.mod_lt _ (Nat.pos_of_neZero m)⟩

/-- FIPS 203 Algorithm 6 ByteDecode_d(B) for `1 ≤ d ≤ 11`, where `m = 2^d`. -/
def ByteDecode (d : Nat) (B : Bytes) : Vector (Fin (2 ^ d)) 256 :=
  ByteDecodeMod d (2 ^ d) B

/-- FIPS 203 Algorithm 6 ByteDecode_12(B), where `m = q`: each 12-bit segment is reduced modulo
`q`, so this direction is not one-to-one (§4.2.1). -/
def ByteDecode12 (B : Bytes) : Vector Zq 256 :=
  ByteDecodeMod 12 q B

end XwingMlkem.Spec.MlKem
