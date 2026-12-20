import Sha1.Spec
import Sha2Hmac.Proofs.SpecBytes

/-!
# The specification on byte strings

The specification hashes bit strings; the proofs about the Rust work on byte lists through
sha2-hmac's model of section 5.1.1's padding and section 5.2.1's parsing
(`Sha2Hmac.Model.pad256` and `Sha2Hmac.Model.blocks32`, which that padding and parsing share
with SHA-256). This file proves the byte-level SHA-1 and compression function of the
specification (`Sha1.Spec.Bytes`) equal to the byte-list ones, for every length. FIPS 180-4
bounds the message below `2^64` bits, but both sides reduce the length field modulo `2^64`, so
the equations need no bound.
-/

namespace Sha1.SpecBytes

open Sha2.Spec Sha2Hmac.Model Sha2Hmac.SpecBytes

/-- The bytes of a SHA-1 hash value, each word big-endian. -/
def digest (H : Spec.HashValue) : List UInt8 := H.toList.flatMap fun x => beBytes 4 x.toNat

/-- Section 6.1.2 from `H^(0)` over the padded byte message `l`. -/
def hash (l : List UInt8) : Spec.HashValue :=
  (blocks32 (l ++ pad256 l.length)).foldl Spec.compress Spec.H0

theorem toBits_eq (H : Spec.HashValue) : H.toBits = Bits.ofBytes (bytes (digest H)) := by
  rw [Spec.HashValue.toBits, ← Array.foldl_toList, foldl_ofWord32, Array.empty_append]
  rfl

theorem finalHash_eq (l : List UInt8) : Spec.finalHash (Bits.ofBytes (bytes l)) = hash l := by
  rw [Spec.finalHash, pad512_ofBytes, parse512_ofBytes]
  simp [Spec.hashBlocks, hash]

theorem sha1_eq (l : List UInt8) : Spec.Bytes.sha1 (bytes l) = bytes (digest (hash l)) := by
  rw [Spec.Bytes.sha1, Spec.sha1, finalHash_eq, toBits_eq, toBytes_ofBytes]

theorem state_ofBytes (H : Spec.HashValue) :
    (Vector.ofFn fun j : Fin 5 => Bits.word32 (Bits.ofBytes (bytes (digest H))) j.val) = H := by
  ext j hj
  simp only [Vector.getElem_ofFn, word32_ofBytes, word32, digest]
  rw [take_drop_flatMap (fun x : UInt32 => beBytes 4 x.toNat) 4 (by simp [beBytes]) _ _
    (by simpa using hj), beNat_beBytes, show 8 * 4 = 32 from rfl,
    Nat.mod_eq_of_lt (UInt32.toNat_lt _), UInt32.ofNat_toNat]
  simp

theorem sha1Compress_eq (H : Spec.HashValue) (l : List UInt8) :
    Spec.Bytes.sha1Compress (bytes (digest H)) (bytes l) =
      bytes (digest (Spec.compress H (block32 l 0))) := by
  simp only [Spec.Bytes.sha1Compress, state_ofBytes, block32_ofBytes, toBits_eq, toBytes_ofBytes]

end Sha1.SpecBytes
