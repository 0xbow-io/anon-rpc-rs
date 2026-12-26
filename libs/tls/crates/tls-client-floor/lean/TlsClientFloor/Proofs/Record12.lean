import TlsClientFloor.Proofs.Record
import TlsClient.Proofs.Protect12

/-!
# The record AEADs for TLS 1.2

The floor's record keys are RFC 5288's AES-GCM and RFC 7905's ChaCha20-Poly1305 on a TLS 1.2
record's lengths (RFC 5246 section 6.2.3.3), by the theorems that give `KeyLaw`: `KeyLaw12` holds
for `Floor<E>`.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.MessageP TlsClient.CodecP TlsClient.Protect12P

theorem keyRep12 {E : Type} (e : Entropy E) {s : Tls.Spec.CipherSuite}
    {a : Tls.Spec.Tls12.RecordAead} {key : ByteArray} {k : record.Key} (h : Ciphers s key k)
    (ha : s.aead = a.aead) : KeyRep12 (floor e).RecordKeyInst a key k where
  seals n aad buf tag hA hP := by
    rw [← ha]
    exact (keyRepAt e h).seals n aad buf tag (by omega) (by omega)
  opens n aad buf hA h16 hP := by
    rw [← ha]
    exact (keyRepAt e h).opens n aad buf (by omega) h16 (by omega)

/-- **The floor's `KeyLaw12`.** Each record key that `record_key` returns computes RFC 5288's
AEAD_AES_128_GCM or AEAD_AES_256_GCM, or RFC 7905's AEAD_CHACHA20_POLY1305, under the key it was
given, as a TLS 1.2 record uses it. -/
theorem key_law12 {E : Type} (e : Entropy E) (p : Floor E) : KeyLaw12 (floor e) p where
  key a key hk := by
    change record.Key.new a key ⦃ _ ⦄
    have done : ∀ {s : Tls.Spec.CipherSuite} {x : ByteArray} {k : record.Key}, Ciphers s x k →
        s.aead = (specAead a).aead → ∀ y : ByteArray, x = y →
        ∀ j, (core.result.Result.Ok k : core.result.Result record.Key Unit) = .Ok j →
          KeyRep12 (floor e).RecordKeyInst (specAead a) y j := by
      intro s x k h hs y hy j hj
      cases hj; subst hy; exact keyRep12 e h hs
    cases a <;> unfold record.Key.new <;> simp only
    · step with array_spec 16#usize key hk as ⟨r, a, hr, ha⟩
      subst hr
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step with aes128_ciphers a as ⟨g, hg⟩
      exact done hg rfl _ (by rw [ha])
    · step with array_spec 32#usize key hk as ⟨r, a, hr, ha⟩
      subst hr
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step with aes256_ciphers a as ⟨g, hg⟩
      exact done hg rfl _ (by rw [ha])
    · step with array_spec 32#usize key hk as ⟨r, a, hr, ha⟩
      subst hr
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step with chacha_ciphers a as ⟨g, hg⟩
      exact done hg rfl _ (by rw [ha])

end TlsClientFloor
