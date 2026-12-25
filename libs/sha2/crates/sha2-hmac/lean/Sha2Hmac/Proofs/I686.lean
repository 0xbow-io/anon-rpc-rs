import Sha2Hmac.Proofs.Targets
import Sha2Hmac.I686.Funs

/-!
# The i686 build

Android's 32-bit x86 has no SHA-2 backend: its compressions are the portable ones, with the form of
`Ch` that wasm32 compiles, so every function equals the host's except the flags that choose the
paired loops, which are always off here, and the trait instances that hold them.
-/

open Aeneas Aeneas.Std Result

open Sha2Hmac

namespace sha2_hmac.i686

carry_portable

theorem sha256.compress.host_eq : @sha256.compress = @sha2_hmac.sha256.compress := by
  rw [Sha2Hmac.C256.compress_eq, ← sha256.compress_portable.host_eq]
  funext state data
  simp only [sha256.compress, bind_wipe_frames]

theorem sha512.compress.host_eq : @sha512.compress = @sha2_hmac.sha512.compress := by
  rw [Sha2Hmac.C512.compress_eq, ← sha512.compress_portable.host_eq]
  funext state data
  simp only [sha512.compress, bind_wipe_frames]

carry_pairs

carry_tail

carry from sha2_hmac except sha256.pair_available, sha512.pair_instructions

carry_hashes

end sha2_hmac.i686
