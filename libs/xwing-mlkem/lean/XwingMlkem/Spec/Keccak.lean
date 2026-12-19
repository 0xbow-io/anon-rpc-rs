import XwingMlkem.Spec.Bytes
import Keccak.Spec.Bytes

/-!
# SHA-3 and SHAKE on byte lists

FIPS 202 §6.1 and §6.2, from the Keccak library's specification (`libs/keccak/lean`), on this
package's `Bytes`. Output lengths are in bytes; FIPS 203 §4.1 and the drafts state them in bits,
as `8 · ℓ`.
-/

namespace XwingMlkem.Spec

/-- The Keccak specification's byte string of a byte list. -/
def toByteArray (B : Bytes) : ByteArray := ⟨B.toArray⟩

/-- FIPS 202 §6.1 SHA3-256: 32 bytes. -/
def SHA3_256 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.sha3_256 (toByteArray M)).data.toList

/-- FIPS 202 §6.1 SHA3-512: 64 bytes. -/
def SHA3_512 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.sha3_512 (toByteArray M)).data.toList

/-- FIPS 202 §6.2 SHAKE128 with `ℓ` output bytes, `SHAKE128(M, 8ℓ)`. -/
def SHAKE128 (M : Bytes) (ℓ : Nat) : Bytes :=
  (Keccak.Spec.Bytes.shake128 (toByteArray M) ℓ).data.toList

/-- FIPS 202 §6.2 SHAKE256 with `ℓ` output bytes, `SHAKE256(M, 8ℓ)`. -/
def SHAKE256 (M : Bytes) (ℓ : Nat) : Bytes :=
  (Keccak.Spec.Bytes.shake256 (toByteArray M) ℓ).data.toList

end XwingMlkem.Spec
