import Sha2.Spec.Sha256
import Sha2.Spec.Sha512

/-!
# The hashes on byte strings

Byte strings are the messages HMAC, HKDF, MGF1 and FIPS 205 hash. A byte string's bits are its
bytes', each most significant bit first (FIPS 180-4 section 3.1), so each function here is the
bit-string function of `Sha256` or `Sha512` read through `Bits.ofBytes` and `Bits.toBytes`.
-/

namespace Sha2.Spec.Bytes

open Sha2.Spec

/-- SHA-224 (FIPS 180-4 section 6.3) of a byte string: 28 bytes. -/
def sha224 (M : ByteArray) : ByteArray := Bits.toBytes (Sha256.sha224 (Bits.ofBytes M))

/-- SHA-256 (FIPS 180-4 section 6.2) of a byte string: 32 bytes. -/
def sha256 (M : ByteArray) : ByteArray := Bits.toBytes (Sha256.sha256 (Bits.ofBytes M))

/-- SHA-384 (FIPS 180-4 section 6.5) of a byte string: 48 bytes. -/
def sha384 (M : ByteArray) : ByteArray := Bits.toBytes (Sha512.sha384 (Bits.ofBytes M))

/-- SHA-512 (FIPS 180-4 section 6.4) of a byte string: 64 bytes. -/
def sha512 (M : ByteArray) : ByteArray := Bits.toBytes (Sha512.sha512 (Bits.ofBytes M))

/-- SHA-512/224 (FIPS 180-4 section 6.6) of a byte string: 28 bytes. -/
def sha512_224 (M : ByteArray) : ByteArray := Bits.toBytes (Sha512.sha512_224 (Bits.ofBytes M))

/-- SHA-512/256 (FIPS 180-4 section 6.7) of a byte string: 32 bytes. -/
def sha512_256 (M : ByteArray) : ByteArray := Bits.toBytes (Sha512.sha512_256 (Bits.ofBytes M))

/-- The SHA-256 compression function (`Sha256.compress`, FIPS 180-4 section 6.2.2 steps 1 to 4)
on bytes: `state` is the 32 bytes `H_0 || … || H_7` and `block` the 64-byte block, both read as
big-endian words (section 3.1); the result is the 32 bytes of the new hash value. Inputs of
other sizes are outside this definition. -/
def sha256Compress (state block : ByteArray) : ByteArray :=
  let S := Bits.ofBytes state
  let B := Bits.ofBytes block
  Bits.toBytes (Sha256.HashValue.toBits
    (Sha256.compress (Vector.ofFn fun j => Bits.word32 S j.val)
      (Vector.ofFn fun j => Bits.word32 B j.val)))

/-- The SHA-512 compression function (`Sha512.compress`, FIPS 180-4 section 6.4.2 steps 1 to 4)
on bytes: `state` is the 64 bytes `H_0 || … || H_7` and `block` the 128-byte block, both read as
big-endian words (section 3.1); the result is the 64 bytes of the new hash value. Inputs of
other sizes are outside this definition. -/
def sha512Compress (state block : ByteArray) : ByteArray :=
  let S := Bits.ofBytes state
  let B := Bits.ofBytes block
  Bits.toBytes (Sha512.HashValue.toBits
    (Sha512.compress (Vector.ofFn fun j => Bits.word64 S j.val)
      (Vector.ofFn fun j => Bits.word64 B j.val)))

end Sha2.Spec.Bytes
