import AesGcm.Proofs.Armv8Decrypt
import AesGcm.Proofs.GhashHash

/-!
# `Aes128Dec` on aarch64 with `aes` is FIPS 197's inverse cipher

`DecKeyed d K` says that `d` holds the equivalent inverse cipher's round keys of AES-128 for the
key `K` (FIPS 197 section 5.3.5), on a CPU that has the AES instructions. `Aes128Dec::new(key)`
establishes it (`dec_new_spec`), and `decrypt` then returns `INVCIPHER(in, 10,
KEYEXPANSION(K))`, equation 5.1's inverse (`decrypt_spec`). The aarch64 build has no portable
fallback (`Inverse::detect` is `Inverse::armv8`), and `expand`, `invert` and `decrypt_one`
assert `FEAT_AES`, so `new` needs `cpuHasAes = true`.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Cgo.Host

open Aead.Spec AesGcm.Armv8 AesGcm.Armv8Dec AesGcm.AesKey AesGcm.Bitsliced

/-- `d` holds the inverse cipher's round keys of AES-128 for the key `K`, on a CPU that has the
AES instructions. -/
def DecKeyed (d : aes_gcm.block.Aes128Dec) (K : Vector UInt8 16) : Prop :=
  cpuHasAes = true ∧ ∃ a, d = aes_gcm.block.Inverse.Armv8 a ∧
    ∀ j ≤ 10, sv (a.val[j]!) = eqKey (Aes.keyExpansion 4 10 (toBytes K)) 10 j

theorem keyBytes_blk (key : Std.Array Std.U8 16#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (GhashHash.blk key) := by
  apply ByteArray.ext
  simp [keyBytes, GhashHash.blk, Std.Array.to_slice]
  rfl

/-- `Aes128Dec::new(key)` keys the inverse cipher with `key`. -/
theorem dec_new_spec (hcpu : cpuHasAes = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.block.Aes128Dec.new key ⦃ d => DecKeyed d (GhashHash.blk key) ⦄ := by
  unfold aes_gcm.block.Aes128Dec.new aes_gcm.block.Inverse.detect
  step with inverse_armv8_spec key hcpu as ⟨d, a, hd, ha⟩
  exact ⟨hcpu, a, hd, by rw [← keyBytes_blk]; exact ha⟩

/-- FIPS 197 equation 5.1's inverse: `decrypt(octets)` returns `INVCIPHER(octets, 10,
KEYEXPANSION(K))`. -/
theorem decrypt_spec (d : aes_gcm.block.Aes128Dec) (K : Vector UInt8 16) (h : DecKeyed d K)
    (octets : Std.Array Std.U8 16#usize) :
    aes_gcm.block.Aes128Dec.decrypt d octets ⦃ r =>
      GhashHash.blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (GhashHash.blk octets) ⦄ := by
  obtain ⟨hcpu, a, rfl, ha⟩ := h
  unfold aes_gcm.block.Aes128Dec.decrypt
  simp only [lift, bind_ok, rounds_eq]
  have hl : (10#usize : Std.Usize).val < (Std.Array.to_slice a).length := by
    simp [Std.Array.to_slice]
  step with decrypt_one_spec (Std.Array.to_slice a) 10#usize
    (Aes.keyExpansion 4 10 (toBytes K)) hcpu (Or.inl rfl) hl
    (fun j hj => by simpa [Std.Array.to_slice] using ha j hj) octets as ⟨r, hr⟩
  exact hr

end AesGcm.Cgo.Host
