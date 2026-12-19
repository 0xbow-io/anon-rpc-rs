import Sha2

/-!
# The specification on byte lists

The Rust works on bytes and words, the specification (`libs/sha2/lean`) on bit strings. This
file restates the specification's preprocessing on lists of bytes: the big-endian words of a
block, the padding of sections 5.1.1 and 5.1.2 as bytes, and the digest as bytes. `SpecBytes`
proves each byte-list hash equal to the specification's, so the proofs about the Rust relate it
to these definitions and the specification's `compress` alone.
-/

namespace Sha2Hmac.Model

open Sha2.Spec

/-- The `w` bytes of `x mod 256^w`, most significant first (FIPS 180-4 section 3.1 item 2). -/
def beBytes (w x : Nat) : List UInt8 :=
  (List.range w).map fun i => UInt8.ofNat (x / 256 ^ (w - 1 - i))

/-- The integer a byte list represents, its first byte most significant. -/
def beNat (l : List UInt8) : Nat := l.foldl (fun acc b => 256 * acc + b.toNat) 0

/-- The big-endian 32-bit word in bytes `i` to `i + 3` of `l`. -/
def word32 (l : List UInt8) (i : Nat) : UInt32 := UInt32.ofNat (beNat ((l.drop i).take 4))

/-- The big-endian 64-bit word in bytes `i` to `i + 7` of `l`. -/
def word64 (l : List UInt8) (i : Nat) : UInt64 := UInt64.ofNat (beNat ((l.drop i).take 8))

/-- Block `i` of `l` as section 5.2.1 parses it: bytes `64 i` to `64 i + 63` as sixteen words. -/
def block32 (l : List UInt8) (i : Nat) : Block32 :=
  Vector.ofFn fun j => word32 l (64 * i + 4 * j.val)

/-- Block `i` of `l` as section 5.2.2 parses it: bytes `128 i` to `128 i + 127` as sixteen
words. -/
def block64 (l : List UInt8) (i : Nat) : Block64 :=
  Vector.ofFn fun j => word64 l (128 * i + 8 * j.val)

/-- The whole 64-byte blocks of `l`, in order. -/
def blocks32 (l : List UInt8) : List Block32 := (List.range (l.length / 64)).map (block32 l)

/-- The whole 128-byte blocks of `l`, in order. -/
def blocks64 (l : List UInt8) : List Block64 :=
  (List.range (l.length / 128)).map (block64 l)

/-- The zero bytes section 5.1.1 puts after the `0x80` byte of an `n`-byte message: the least
`k` with `n + 1 + k ≡ 56 (mod 64)`. -/
def padZeros256 (n : Nat) : Nat := (119 - n % 64) % 64

/-- The zero bytes section 5.1.2 puts after the `0x80` byte of an `n`-byte message: the least
`k` with `n + 1 + k ≡ 112 (mod 128)`. -/
def padZeros512 (n : Nat) : Nat := (239 - n % 128) % 128

/-- Section 5.1.1's padding of an `n`-byte message, in bytes: the bit "1" and seven zero bits,
`padZeros256 n` zero bytes, and the bit length `8 n` in 64 bits. -/
def pad256 (n : Nat) : List UInt8 := 0x80 :: (List.replicate (padZeros256 n) 0 ++ beBytes 8 (8 * n))

/-- Section 5.1.2's padding of an `n`-byte message, in bytes: the bit "1" and seven zero bits,
`padZeros512 n` zero bytes, and the bit length `8 n` in 128 bits. -/
def pad512 (n : Nat) : List UInt8 :=
  0x80 :: (List.replicate (padZeros512 n) 0 ++ beBytes 16 (8 * n))

/-- The bytes of a SHA-224 or SHA-256 hash value, each word big-endian. -/
def digest32 (H : Sha256.HashValue) : List UInt8 := H.toList.flatMap fun x => beBytes 4 x.toNat

/-- The bytes of a SHA-512 family hash value, each word big-endian. -/
def digest64 (H : Sha512.HashValue) : List UInt8 := H.toList.flatMap fun x => beBytes 8 x.toNat

/-- Section 6.2.2 from `H0` over the padded byte message `l`. -/
def hash256 (H0 : Sha256.HashValue) (l : List UInt8) : Sha256.HashValue :=
  (blocks32 (l ++ pad256 l.length)).foldl Sha256.compress H0

/-- Section 6.4.2 from `H0` over the padded byte message `l`. -/
def hash512 (H0 : Sha512.HashValue) (l : List UInt8) : Sha512.HashValue :=
  (blocks64 (l ++ pad512 l.length)).foldl Sha512.compress H0

/-- A byte list as the specification's byte string. -/
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

theorem xorBytes_bytes (a b : List UInt8) :
    xorBytes (bytes a) (bytes b) = bytes (List.zipWith (· ^^^ ·) a b) := by
  simp [xorBytes, bytes, List.zipWith_toArray]

end Sha2Hmac.Model
