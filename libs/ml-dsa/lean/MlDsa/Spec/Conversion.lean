import MlDsa.Spec.Params

/-!
# Conversion between bits, bytes and integers

FIPS 204 §7.1, Algorithms 9 to 13.
-/

namespace MlDsa.Spec

/-- FIPS 204 Algorithm 9 IntegerToBits(x, α): the base-2 representation of `x mod 2^α`,
least significant bit first. -/
def IntegerToBits (x α : Nat) : Bits := Id.run do
  let mut x' := x
  let mut y : Bits := Array.replicate α false
  for i in [0:α] do
    y := y.set! i (x' % 2 == 1)
    x' := x' / 2
  return y

/-- FIPS 204 Algorithm 10 BitsToInteger(y, α): the integer whose base-2 representation, least
significant bit first, is the `α`-bit string `y`. -/
def BitsToInteger (y : Bits) (α : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [1:α + 1] do
    x := 2 * x + (y[α - i]!).toNat
  return x

/-- FIPS 204 Algorithm 11 IntegerToBytes(x, α): the base-256 representation of `x mod 256^α`,
least significant byte first. -/
def IntegerToBytes (x α : Nat) : Bytes := Id.run do
  let mut x' := x
  let mut y : Array UInt8 := Array.replicate α 0
  for i in [0:α] do
    y := y.set! i (UInt8.ofNat (x' % 256))
    x' := x' / 256
  return y.toList

/-- FIPS 204 Algorithm 12 BitsToBytes(y): a bit string of length `α` as `⌈α/8⌉` bytes, each
group of eight bits least significant first. -/
def BitsToBytes (y : Bits) : Bytes := Id.run do
  let α := y.size
  let mut z : Array Nat := Array.replicate ((α + 7) / 8) 0
  for i in [0:α] do
    z := z.modify (i / 8) (· + (y[i]!).toNat * 2 ^ (i % 8))
  return z.toList.map UInt8.ofNat

/-- FIPS 204 Algorithm 13 BytesToBits(z): a byte string of length `α` as `8α` bits, each byte
least significant bit first. -/
def BytesToBits (z : Bytes) : Bits := Id.run do
  let α := z.length
  let mut z' : Array Nat := (z.map UInt8.toNat).toArray
  let mut y : Bits := Array.replicate (8 * α) false
  for i in [0:α] do
    for j in [0:8] do
      y := y.set! (8 * i + j) (z'[i]! % 2 == 1)
      z' := z'.set! i (z'[i]! / 2)
  return y

end MlDsa.Spec
