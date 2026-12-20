/-
`src/ecdsa.rs`'s low-`s` form (EIP-2, BIP 146): `is_low_s`, `normalize_s`, the recovery
identifier's change with it, and verification that refuses a high `s`. Each signature
`(r, s)` and its other form `(r, n − s)` verify alike (`verifyDigest_neg_s`), which is why a
protocol that needs one form per signature picks the low one.
-/
import EccK256.Proofs.Verify
import Ecc.Spec.Evm

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

theorem is_low_s_eq (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (h : SigOf sig σ) :
    ecdsa.Signature.is_low_s sig ⦃ b => b = Evm.isLowS σ ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := h
  unfold ecdsa.Signature.is_low_s
  step with to_canonicalS sig.s s hs as ⟨v, hv⟩
  step with is_high_spec v as ⟨c, hc, hci⟩
  step with to_bool_spec' c as ⟨b, hb⟩
  rw [hv] at hci
  unfold Evm.isLowS Evm.halfN
  rw [hb]
  by_cases h : c.val = 0
  · have : ¬ Secp256k1.n / 2 < s.val := fun h' => hci.mpr h' h
    simp [h]; omega
  · have := hci.mp h
    simp [h]; omega

theorem neg_val_nonzero {s : Secp256k1.Fn} (h : s ≠ 0) : (-s).val = Secp256k1.n - s.val := by
  rw [_root_.ecc_field.fp_neg_val]
  have := val_ne_zero.mp h
  have := s.isLt
  exact Nat.mod_eq_of_lt (by omega)

/-- **`normalize_s` is the low-`s` form**: `(r, n − s)` for `s > n/2`, else the signature. -/
theorem normalize_s_spec (sig : ecdsa.Signature) (σ : Ecdsa.Signature) (v : Nat)
    (h : SigOf sig σ) :
    ecdsa.Signature.normalize_s sig ⦃ r => SigOf r (Evm.normalizeS σ v).1 ∧
      Evm.isLowS (Evm.normalizeS σ v).1 = true ⦄ := by
  obtain ⟨r, s, hr, hs, hr0, hs0, rfl⟩ := h
  unfold ecdsa.Signature.normalize_s
  step with to_canonicalS sig.s s hs as ⟨w, hw⟩
  step with is_high_spec w as ⟨c, hc, hci⟩
  step with negS sig.s s hs as ⟨f, hf⟩
  step with selectS sig.s f s (-s) hs hf c hc as ⟨f1, hf1⟩
  rw [hw] at hci
  have hsn := val_ne_zero.mp hs0
  have hlt := s.isLt
  unfold Evm.normalizeS Evm.isLowS Evm.halfN
  by_cases hh : c.val = 0
  · have hle : ¬ s.val > Secp256k1.n / 2 := fun h' => hci.mpr h' hh
    rw [ite_eq_left hh] at hf1
    simp only [hle, ite_false]
    exact ⟨⟨r, s, hr, hf1, hr0, hs0, rfl⟩, by simp; omega⟩
  · have hgt : s.val > Secp256k1.n / 2 := hci.mp hh
    rw [ite_eq_right hh] at hf1
    simp only [hgt, ite_true]
    have hnv := neg_val_nonzero hs0
    refine ⟨⟨r, -s, hr, hf1, hr0, ?_, by rw [hnv]⟩, by simp; omega⟩
    rw [val_ne_zero, hnv]; omega

/-- **`verify_prehash_low_s` refuses a high `s` and otherwise returns `verify_prehash`'s
verdict**, for every key on the curve, digest and signature. -/
theorem verify_prehash_low_s_spec (key : keys.PublicKey) (digest : Array Std.U8 32#usize)
    (sig : ecdsa.Signature) (Q : Point Secp256k1.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    ecdsa.verify_prehash_low_s key digest sig ⦃ r => r =
      if Evm.isLowS σ = false then .Err Error.InvalidSignature
      else if Ecdsa.verifyDigest Secp256k1.curve Q (octs digest) σ
        then .Ok () else .Err Error.VerificationFailed ⦄ := by
  unfold ecdsa.verify_prehash_low_s
  step with is_low_s_eq sig σ hsig as ⟨b, hb⟩
  subst hb
  cases h : Evm.isLowS σ
  · simp
  · simp only [ite_true]
    apply spec_mono (verify_prehash_spec key digest sig Q σ hkey hQ hsig)
    intro r hr
    rw [hr]; simp

end ecc_k256
