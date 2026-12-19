import Keccak.SpongeLanes

/-!
# The SHA-3 hash functions and the SHAKE extendable-output functions (FIPS 202 section 6)

The suffixes `01` and `1111` are bit strings appended in order, so `M || 01` appends a 0 and then
a 1.

`Keccak.SpongeLanes` is imported, not only `Keccak.Spec.Sponge`, so that the calls to `keccakC`
here compile to its lane form `keccakCL`, while the definitions and proofs keep `keccakC`.
-/

namespace Keccak.Spec

/-- `SHA3-224(M) = KECCAK[448](M || 01, 224)` (FIPS 202 section 6.1). -/
def sha3_224 (M : Bits) : Bits := keccakC 448 (M ++ #[false, true]) 224

/-- `SHA3-256(M) = KECCAK[512](M || 01, 256)` (FIPS 202 section 6.1). -/
def sha3_256 (M : Bits) : Bits := keccakC 512 (M ++ #[false, true]) 256

/-- `SHA3-384(M) = KECCAK[768](M || 01, 384)` (FIPS 202 section 6.1). -/
def sha3_384 (M : Bits) : Bits := keccakC 768 (M ++ #[false, true]) 384

/-- `SHA3-512(M) = KECCAK[1024](M || 01, 512)` (FIPS 202 section 6.1). -/
def sha3_512 (M : Bits) : Bits := keccakC 1024 (M ++ #[false, true]) 512

/-- `SHAKE128(M, d) = KECCAK[256](M || 1111, d)` (FIPS 202 section 6.2). -/
def shake128 (M : Bits) (d : Nat) : Bits := keccakC 256 (M ++ #[true, true, true, true]) d

/-- `SHAKE256(M, d) = KECCAK[512](M || 1111, d)` (FIPS 202 section 6.2). -/
def shake256 (M : Bits) (d : Nat) : Bits := keccakC 512 (M ++ #[true, true, true, true]) d

end Keccak.Spec
