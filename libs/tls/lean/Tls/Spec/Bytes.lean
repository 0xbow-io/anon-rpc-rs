/-!
# Byte strings and numbers (RFC 9846 section 3.3)

Byte strings are `ByteArray`, the type of the first-party SHA-2 and AEAD specifications. The
elliptic-curve and ML-KEM specifications use `List UInt8`; `toList` and `ofList` cross between the
two at the key-share boundary.
-/

namespace Tls.Spec

/-- `n` zero bytes; RFC 9846 section 7.1's "0", "a string of Hash.length bytes set to zero", when
`n` is `Hash.length`. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Section 3.3: "Basic numeric data types ... are multi-byte numbers ... in network byte (big-endian)
order". The low `width` bytes of `x`, most significant first. -/
def uintBytes (width x : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => UInt8.ofNat (x / 256 ^ (width - 1 - i))⟩

/-- Section 3.3's `uint8`. -/
def u8 (x : Nat) : ByteArray := uintBytes 1 x

/-- Section 3.3's `uint16`. -/
def u16 (x : Nat) : ByteArray := uintBytes 2 x

/-- Section 3.3's `uint24`. -/
def u24 (x : Nat) : ByteArray := uintBytes 3 x

/-- Section 3.3's `uint32`. -/
def u32 (x : Nat) : ByteArray := uintBytes 4 x

/-- The big-endian number a byte string encodes (section 3.3). -/
def bytesToNat (b : ByteArray) : Nat := b.foldl (fun acc x => 256 * acc + x.toNat) 0

/-- The bytes of an ASCII string; the labels of section 7.1 "are all ASCII strings and do not
include a trailing NUL byte". -/
def ascii (s : String) : ByteArray := ⟨(s.toList.map fun c => UInt8.ofNat c.toNat).toArray⟩

/-- The bytewise exclusive-or of two byte strings of the same length (section 5.3's XOR). -/
def xorBytes (a b : ByteArray) : ByteArray := ⟨Array.zipWith (· ^^^ ·) a.data b.data⟩

/-- The concatenation of a list of byte strings. -/
def concatAll (bs : List ByteArray) : ByteArray := bs.foldl (· ++ ·) ByteArray.empty

/-- Byte-string equality by contents. -/
def bytesEq (a b : ByteArray) : Bool := a.data == b.data

/-- Whether every byte is zero (RFC 9846 section 7.4.2's all-zero check). -/
def allZero (b : ByteArray) : Bool := b.data.all (· == 0)

/-- The bytes `b[start : start + len]`, clipped to `b`. -/
def sliceLen (b : ByteArray) (start len : Nat) : ByteArray := b.extract start (start + len)

/-- A `List UInt8` byte string as a `ByteArray`. -/
def ofList (l : List UInt8) : ByteArray := ⟨l.toArray⟩

end Tls.Spec
