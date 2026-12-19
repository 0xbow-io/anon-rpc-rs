/-!
# Adler-32 and CRC-32

Adler-32 as RFC 1950 section 9 defines it, and the CRC-32 of RFC 1952 section 8, one bit at a
time with the reflected polynomial `0xedb88320`.
-/

namespace Inflate.Spec

/-- RFC 1950's Adler-32 of `bytes`: the sum of the bytes plus one, and the sum of those sums,
each modulo 65521. -/
def adler32 (bytes : ByteArray) : Nat :=
  let (low, high) := bytes.foldl (fun (low, high) byte =>
    let low := (low + byte.toNat) % 65521
    (low, (high + low) % 65521)) (1, 0)
  high * 65536 + low

/-- One byte of RFC 1952's CRC-32 register. -/
def crcByte (register : UInt32) (byte : UInt8) : UInt32 := Id.run do
  let mut register := register ^^^ byte.toUInt32
  for _ in [0:8] do
    register := if register &&& 1 == 1 then (register >>> 1) ^^^ 0xedb88320 else register >>> 1
  return register

/-- RFC 1952's CRC-32 of `bytes`. -/
def crc32 (bytes : ByteArray) : Nat :=
  (bytes.foldl crcByte 0xffffffff ^^^ 0xffffffff).toNat

end Inflate.Spec
