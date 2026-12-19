import Sha2Hmac.Proofs.Simd256
import Sha2Hmac.Proofs.Simd512

/-!
# The wasm32 build with `simd128`

Its compressions are the vector ones, and they give the host's compression on every input. Every
function equals the host's except the flags that choose the paired loops, which are always on
here, and the trait instances that hold them. A paired loop compresses its two blocks in turn.
-/

open Aeneas Aeneas.Std Result
open Sha2Hmac

namespace sha2_hmac.simd128

theorem sha256.compress.host_eq : @sha256.compress = @sha2_hmac.sha256.compress := by
  rw [C256.compress_eq]
  funext state data
  unfold sha256.compress
  simp only [hw.wasm32.sha256_available, bind_ok, ite_true, bind_wipe_frames]
  by_cases hn : data.length % 64 = 0
  · exact C256.eq_of_spec (Simd256.sha256_compress_spec state data hn)
      (C256.compress_portable_spec state data hn)
  · rw [C256.compress_portable_partial state data hn]
    unfold hw.wasm32.sha256_compress
    rw [sha256.SHA256_BLOCK_LEN.host_eq]
    simp [C256.not_whole data hn, massert]

/-- `compress_words` takes the vector compression of the sixteen words, which is the host's. -/
theorem sha256.compress_words.host_eq :
    @sha256.compress_words = @sha2_hmac.sha256.compress_words := by
  funext state w
  refine C256.eq_of_spec
    (H := Sha2.Spec.Sha256.compress (C256.hv state) (C256.wb w)) ?_ (C256.compress_words_spec state w)
  unfold sha256.compress_words
  simp only [hw.wasm32.sha256_available, bind_ok, ite_true, hw.wasm32.sha256_compress_words]
  exact Simd256.compress_words_spec state w

theorem sha512.compress.host_eq : @sha512.compress = @sha2_hmac.sha512.compress := by
  rw [C512.compress_eq]
  funext state data
  unfold sha512.compress
  simp only [hw.wasm32.sha512_available, bind_ok, ite_true, bind_wipe_frames]
  by_cases hn : data.length % 128 = 0
  · exact C512.eq_of_spec (Simd512.sha512_compress_spec state data hn)
      (C512.compress_portable_spec state data hn)
  · rw [C512.compress_portable_partial state data hn]
    unfold hw.wasm32.sha512_compress
    rw [sha512.SHA512_BLOCK_LEN.host_eq]
    simp [C512.not_whole data hn, massert]

carry_pairs

carry_chain

carry from sha2_hmac except sha256.pair_available, sha512.pair_available,
  sha512.pair_instructions

attribute [local simp] hw.wasm32.sha256_available hw.wasm32.sha512_available

carry_hashes

end sha2_hmac.simd128
