import Keccak.SpongeLanes

/-!
# Keccak-256 as Ethereum uses it

Ethereum's `KEC` is the Keccak submission's Keccak-256 (The Keccak reference, version 3.0, and the
SHA-3 round 3 submission): the sponge on Keccak-f[1600] with `c = 512`, padded by pad10*1 alone.
FIPS 202 later appended the suffix `01` for SHA3-256, so the two differ. On byte strings the
submission's first padding bit is bit 0 of the byte after the message, which is why byte-oriented
code calls this "the 0x01 domain byte", against SHA3-256's 0x06.

`Keccak.SpongeLanes` is imported, not only `Keccak.Spec.Sponge`, so that the calls to `keccakC`
here compile to its lane form `keccakCL`, while the definitions and proofs keep `keccakC`.
-/

namespace Keccak.Spec

/-- Keccak-256 of the Keccak submission, in FIPS 202's terms `KECCAK[512](M, 256)`
(FIPS 202 section 5.2 with no suffix). -/
def keccak256 (M : Bits) : Bits := keccakC 512 M 256

/-- Keccak-256 on bytes: 32 bytes, through FIPS 202 Appendix B.1's conversions. -/
def Bytes.keccak256 (M : ByteArray) : ByteArray :=
  b2h (Spec.keccak256 (h2b M (8 * M.size)))

end Keccak.Spec
