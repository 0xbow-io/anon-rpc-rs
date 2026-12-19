import Sha2Hmac.Proofs.Targets
import Sha2Hmac.Proofs.X86Hw256

/-!
# The x86_64 build

SHA-256 compresses through the SHA extensions when the CPU check finds them, and through the
portable code otherwise; SHA-512 has the portable code alone. Both give the host's compression on
every input, whichever the check picks, so every function equals the host's except the flags that
choose the paired loops, which are always off here, and the trait instances that hold them.
-/

open Aeneas Aeneas.Std Result
open Sha2Hmac

namespace sha2_hmac.x86

carry_portable

theorem sha256.compress.host_eq : @sha256.compress = @sha2_hmac.sha256.compress := by
  rw [C256.compress_eq]
  funext state data
  unfold sha256.compress
  simp only [hw.x86.sha256_available, bind_ok, bind_wipe_frames]
  split
  · rename_i hc
    by_cases hn : data.length % 64 = 0
    · exact C256.eq_of_spec (X86Hw256.sha256_compress_spec state data hn hc)
        (C256.compress_portable_spec state data hn)
    · rw [C256.compress_portable_partial state data hn]
      unfold hw.x86.sha256_compress
      rw [sha256.SHA256_BLOCK_LEN.host_eq]
      simp [hw.x86.sha256_available, hc, C256.not_whole data hn, massert]
  · rw [sha256.compress_portable.host_eq]

theorem sha512.compress.host_eq : @sha512.compress = @sha2_hmac.sha512.compress := by
  rw [C512.compress_eq, ← sha512.compress_portable.host_eq]
  funext state data
  simp only [sha512.compress, bind_wipe_frames]

carry_pairs

carry_chain

carry from sha2_hmac except sha256.pair_available, sha512.pair_instructions

carry_hashes

end sha2_hmac.x86
