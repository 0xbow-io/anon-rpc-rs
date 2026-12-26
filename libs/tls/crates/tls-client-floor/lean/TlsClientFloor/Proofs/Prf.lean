import TlsClientFloor.Proofs.Hash
import TlsClient.Proofs.Prf

/-!
# The TLS 1.2 PRF

The floor's `PrfProvider` runs tls-client's `prf::prf` on its own hash, so RFC 5246 section 5's
`P_hash` holds of it (`PrfLaw`) once a clone of the floor's hash has absorbed what the original has
(`CloneLaw`), which sha2-hmac's theorems give.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.PrfP

/-- A clone of the floor's transcript hash has absorbed what the original has. -/
theorem clone_law {E : Type} (e : Entropy E) : CloneLaw (floor e) HashAbs := by
  intro alg m h hm
  obtain ⟨h1, h2⟩ := hm
  change hash.Hash.Insts.CoreCloneClone.clone h ⦃ h' => HashAbs alg m h' ⦄
  unfold hash.Hash.Insts.CoreCloneClone.clone
  cases alg <;> cases h <;> simp only at h2
  · apply WP.spec_bind (Sha2Hmac.C256.lawful256.clone m _ h2)
    intro s hs
    exact (WP.spec_ok _).mpr ⟨h1, hs⟩
  · apply WP.spec_bind (Sha2Hmac.C512.lawful_sha384.clone m _ h2)
    intro s hs
    exact (WP.spec_ok _).mpr ⟨h1, hs⟩

/-- **The floor's `PrfLaw`.** Its `prf` writes RFC 5246 section 5's `P_hash(secret, label + seed)`
on SHA-256 or SHA-384 for every input within the client's bounds. -/
theorem prf_law {E : Type} (e : Entropy E) (p : Floor E) : PrfLaw (floorPrf e) p :=
  default_law (floorPrf e) p (fun _ _ _ _ _ => rfl) (hash_law e p) (clone_law e)

end TlsClientFloor
