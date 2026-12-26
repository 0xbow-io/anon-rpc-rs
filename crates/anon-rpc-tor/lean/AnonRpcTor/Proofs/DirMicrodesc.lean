import AnonRpcTor.Proofs.DirVerify
import Sha2Hmac.Proofs.Hash256

/-!
# Microdescriptor digests

dir-spec computing-microdescriptors.md: "A microdescriptor is identified by the SHA256 hash of
its concatenated elements"; consensus-formats.md item `m` (microdescriptor hashes) carries that
digest. `microdesc_digest` is SHA-256 (FIPS 180-4, through `Sha2Hmac`'s proved `sha256`) of the
microdescriptor's text.
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Dir

/-- `microdesc_digest` returns the SHA-256 of the text's bytes. -/
theorem microdesc_digest_spec (text : Str) :
    dir.microdesc.microdesc_digest text ⦃ r =>
      Sha2Hmac.Model.bytes (r.val.map Sha2Hmac.w8) =
        Sha2.Spec.Bytes.sha256 (Sha2Hmac.Model.bytes (text.val.map Sha2Hmac.w8)) ⦄ := by
  unfold dir.microdesc.microdesc_digest
  rw [as_bytes_bind]
  exact Sha2Hmac.C256.sha256_spec text

end AnonRpcTor.Proofs.Dir
