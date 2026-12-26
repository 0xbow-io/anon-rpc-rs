import Keccak.Spec.Sha3

/-!
# Byte-oriented SHA-3 and SHAKE (FIPS 202 Appendix B)

Callers that work on byte strings, as FIPS 203 and FIPS 205 do, convert with Appendix B.1's
`h2b` and `b2h`: a message of `m` bytes is the bit string `h2b(M, 8m)`, and an output of `8ℓ` bits
is the `ℓ` bytes `b2h(Z)`.
-/

namespace Keccak.Spec.Bytes

/-- The bit string of a byte string (FIPS 202 Algorithm 10 with `n = 8m`). -/
def toBits (M : ByteArray) : Bits := h2b M (8 * M.size)

/-- The byte string of a bit string (FIPS 202 Algorithm 11). -/
def ofBits (S : Bits) : ByteArray := b2h S

/-- SHA3-224 on bytes: 28 bytes. -/
def sha3_224 (M : ByteArray) : ByteArray := ofBits (Spec.sha3_224 (toBits M))

/-- SHA3-256 on bytes: 32 bytes. -/
def sha3_256 (M : ByteArray) : ByteArray := ofBits (Spec.sha3_256 (toBits M))

/-- SHA3-384 on bytes: 48 bytes. -/
def sha3_384 (M : ByteArray) : ByteArray := ofBits (Spec.sha3_384 (toBits M))

/-- SHA3-512 on bytes: 64 bytes. -/
def sha3_512 (M : ByteArray) : ByteArray := ofBits (Spec.sha3_512 (toBits M))

/-- SHAKE128 on bytes with an output of `outLen` bytes, `SHAKE128(M, 8·outLen)`. -/
def shake128 (M : ByteArray) (outLen : Nat) : ByteArray :=
  ofBits (Spec.shake128 (toBits M) (8 * outLen))

/-- SHAKE256 on bytes with an output of `outLen` bytes, `SHAKE256(M, 8·outLen)`. -/
def shake256 (M : ByteArray) (outLen : Nat) : ByteArray :=
  ofBits (Spec.shake256 (toBits M) (8 * outLen))

end Keccak.Spec.Bytes
