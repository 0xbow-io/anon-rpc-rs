import AesGcm.Proofs.ClmulSoft
import AesGcm.Proofs.GhashHash

/-!
# The portable GHASH, closed

`ClmulSoft` proves the soft backend's carry-less product and `GhashHash` proves the hash loop
from that product, so the portable key's hash is SP 800-38D section 7.1 step 5's `S` with no
hypothesis left.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GhashPortable

open Aead.Spec AesGcm.Clmul AesGcm.GhashHash

/-- The soft backend's `Key::new` then `clmul` return the 256-bit carry-less product. -/
theorem clmulSpec : ClmulSpec := by
  apply clmulSpec_of_eq
  intro x h key heq
  have hk := ClmulSoft.Key_new_spec h
  rw [heq, WP.spec_ok] at hk
  have hc := ClmulSoft.clmul_spec x key h.val hk
  apply WP.spec_mono hc
  rintro r ⟨hr1, hr2⟩
  rw [hr1, hr2]
  exact Nat.div_add_mod' _ _

/-- SP 800-38D sections 6.4 and 7.1 step 5: `Key::new(H, Portable)` then `hash(A, C, lengths)`,
with `lengths = [len(A)]_64 || [len(C)]_64` in bits, returns `S = GHASH_H(A || 0^v || C || 0^u ||
[len(A)]_64 || [len(C)]_64)`. -/
theorem portable_hash_spec (hb : Array Std.U8 16#usize) (aad ct : Slice Std.U8)
    (lengths : Array Std.U8 16#usize)
    (hlen : u8s lengths.val =
      (numToBeBytes (8 * aad.length) 8 ++ numToBeBytes (8 * ct.length) 8).data.toList) :
    (do let k ← ghash.Key.new hb ghash.Backend.Portable; ghash.Key.hash k aad ct lengths)
      ⦃ out => Aead.Spec.Gcm.S (blk hb) (bytesOf aad.val) (bytesOf ct.val) = some (blk out) ⦄ := by
  step with key_new_spec clmulSpec hb as ⟨k, hk⟩
  exact hash_spec k (blk hb) hk aad ct lengths hlen

end AesGcm.GhashPortable
