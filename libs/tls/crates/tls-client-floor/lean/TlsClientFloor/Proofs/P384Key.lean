import EccP384.Proofs.Ecdh
import EccP384.Proofs.Sec1
import EccP384.Proofs.Verify

/-!
# P-384 private keys

`SecretKey::from_bytes` accepts the integers in `[1, n − 1]`, and `public_key` is `d G`: the two
functions of ecc-p384 that key generation calls besides ECDH itself.
-/

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace TlsClientFloor.P384KeyP

open ecc_p384

/-- **`SecretKey::from_bytes` accepts exactly the integers in `[1, n − 1]`.** -/
theorem secret_key_from_bytes_spec (bytes : Array Std.U8 48#usize) :
    ecdh.SecretKey.from_bytes bytes ⦃ r => ∀ key, r = .Ok key → ∃ d : P384.Fn, d ≠ 0 ∧
      ReprS key.scalar d ∧ d.val = octetsToInteger (octs bytes) ⦄ := by
  unfold ecdh.SecretKey.from_bytes
  step with guard_set_spec
  step as ⟨s, hs⟩
  step with from_be_bytesS s (by rw [hs]; simp [Array.to_slice]) as ⟨scalar, below, hbm, hbi, hk⟩
  rw [hs, toBytes_to_slice] at hbi hk
  generalize octetsToInteger (octs bytes) = v at hbi hk ⊢
  step with is_zeroS scalar _ hk as ⟨c, hc, hci⟩
  step with _root_.ecc_field.choice_complement_spec c hc as ⟨c1, hc1, hc1i⟩
  step with _root_.ecc_field.choice_and_spec below c1 hbm hc1 as ⟨c2, hc2, hc2i⟩
  step with to_bool_spec' c2 as ⟨b, hb⟩
  by_cases h : c2.val ≠ 0
  · rw [if_pos (by rw [hb]; simpa using h), WP.spec_ok]
    obtain ⟨h1, h2⟩ := hc2i.mp h
    have hlt := hbi.mp h1
    rw [if_pos hlt] at hci hk
    intro key hkey
    cases hkey
    refine ⟨_, fun h0 => ?_, hk, ofNat_val hlt⟩
    exact h2 (hc1i.mpr (hci.mpr h0))
  · rw [if_neg (by rw [hb]; simpa using h), WP.spec_ok]
    intro key hkey; cases hkey

/-- **`SecretKey::public_key` is `d G`** for the key's scalar `d`, and its assertion holds. -/
theorem public_key_spec (key : ecdh.SecretKey) (d : P384.Fn) (hk : ReprS key.scalar d)
    (hd0 : d ≠ 0) :
    ecdh.SecretKey.public_key key ⦃ pk =>
      AffRepr pk.point (P384.curve.smul d.val P384.curve.g) ⦄ := by
  unfold ecdh.SecretKey.public_key
  have hR := smul_ne_infinity onC_g EccP384.Order.g_ne_infinity
    (Nat.pos_of_ne_zero (val_ne_zero.mp hd0)) d.isLt
  step with guard_set_spec
  step with mul_base_spec key.scalar d hk as ⟨pp, hpp⟩
  generalize P384.curve.smul d.val P384.curve.g = P at hpp hR ⊢
  step with to_affine_spec hpp as ⟨x, y, idm, hidm, hm⟩
  cases P with
  | infinity => exact absurd rfl hR
  | affine px py =>
  obtain ⟨h0, hx, hy⟩ := hm
  step with to_bool_spec' idm as ⟨b, hb⟩
  have : b = false := by rw [hb]; simpa using h0
  subst this
  unfold sec1.AffinePoint.from_coordinates_unchecked
  step*
  exact ⟨hx, hy⟩

end TlsClientFloor.P384KeyP
