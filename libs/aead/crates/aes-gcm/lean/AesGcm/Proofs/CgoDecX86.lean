import AesGcm.Proofs.X86DecSliced
import AesGcm.Proofs.X86Decrypt
import AesGcm.Proofs.X86Aes

/-!
# `Aes128Dec` on x86_64 against FIPS 197's inverse cipher

`Inverse::detect` keeps the equivalent inverse cipher's AES-NI round keys when the CPU has AES-NI
(section 5.3.5), and the bitsliced schedule of `KEYEXPANSION(key)` otherwise (section 5.2).
`Aes128Dec::decrypt` returns `INVCIPHER(in, 10, KEYEXPANSION(K))`, equation 5.1's inverse, on
either.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Cgo.X86

open Aead.Spec AesGcm.GhashHash

/-- `d` decrypts under the AES-128 key `K`, on either backend. -/
def DecKeyed (d : x86.block.Aes128Dec) (K : Vector UInt8 16) : Prop :=
  (∃ s, d = x86.block.Inverse.Portable s ∧ DecX86.SlicedDecKeyed s K) ∨
    ∃ a, d = x86.block.Inverse.AesNi a ∧ DecX86.AesNiDecKeyed a K

theorem dec_new_spec (key : Std.Array Std.U8 16#usize) :
    x86.block.Aes128Dec.new key ⦃ d => DecKeyed d (blk key) ⦄ := by
  unfold x86.block.Aes128Dec.new x86.block.Inverse.detect
  step with AesGcm.X86.aes_detect_spec as ⟨b, hb⟩
  cases b with
  | Portable =>
    simp only [lift, bind_ok]
    step with DecX86.sliced_schedule_dec_spec key as ⟨s, hs⟩
    exact Or.inl ⟨s, rfl, hs⟩
  | AesNi =>
    simp only
    step with DecX86.inverse_aes_ni_spec (hb rfl) key as ⟨d, a, hd, ha⟩
    exact Or.inr ⟨a, hd, ha⟩

/-- FIPS 197 equation 5.1's inverse: `INVCIPHER(in, 10, KEYEXPANSION(K))`. -/
theorem decrypt_spec (d : x86.block.Aes128Dec) (K : Vector UInt8 16) (h : DecKeyed d K)
    (octets : Std.Array Std.U8 16#usize) :
    x86.block.Aes128Dec.decrypt d octets ⦃ r =>
      blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (blk octets) ⦄ := by
  rcases h with ⟨s, rfl, hs⟩ | ⟨a, rfl, ha⟩
  · unfold x86.block.Aes128Dec.decrypt
    simp only
    exact DecX86.decrypt_sliced_spec s K hs octets
  · exact DecX86.aesni_decrypt_spec a K ha octets

end AesGcm.Cgo.X86
