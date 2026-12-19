/-!
# Bit strings, words and integers (FIPS 180-4 section 3.1)

A message is a bit string of any length `ℓ`, so the spec works on bit strings and reads bytes in
only at the byte interface (`Sha2.Spec.Bytes`). Element `i` of a `Bits` is the string's `i`-th
bit from the left. Section 3.1 item 2 fixes the "big-endian" convention: the most significant bit
of a word is its left-most bit, and a byte string's bits are its bytes' bits, each byte most
significant bit first (the hex convention of item 1).
-/

namespace Sha2.Spec

/-- A bit string; element `i` is the `i`-th bit from the left. -/
abbrev Bits := Array Bool

namespace Bits

/-- The string of `n` zero bits. -/
def zeros (n : Nat) : Bits := Array.replicate n false

/-- The `w`-bit binary representation of the integer `x`, most significant bit first
(section 3.1 item 3): the bits of `x mod 2^w`. -/
def ofNat (w x : Nat) : Bits := Array.ofFn (n := w) fun i => x.testBit (w - 1 - i.val)

/-- The integer a bit string represents, its left-most bit most significant (section 3.1 items 2
and 3). -/
def toNat (b : Bits) : Nat := b.foldl (fun acc x => 2 * acc + if x then 1 else 0) 0

/-- The bits of a byte string, each byte's most significant bit first (section 3.1 items 1
and 2). -/
def ofBytes (M : ByteArray) : Bits :=
  Array.ofFn (n := 8 * M.size) fun i => (M.get! (i.val / 8)).toNat.testBit (7 - i.val % 8)

/-- The bytes of a bit string whose length is a multiple of 8: byte `j` is bits `8j` to `8j + 7`,
most significant first. -/
def toBytes (b : Bits) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := b.size / 8) fun j =>
    UInt8.ofNat (toNat (b.extract (8 * j.val) (8 * j.val + 8)))

/-- The left-most `t` bits of `b` (section 7, "selecting an appropriate number of the leftmost
bits"). -/
def leftmost (t : Nat) (b : Bits) : Bits := b.extract 0 t

end Bits

end Sha2.Spec
