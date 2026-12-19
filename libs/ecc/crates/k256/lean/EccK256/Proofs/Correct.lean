/-
A signature FIPS 186-5 §6.4.1 gives verifies under §6.4.2, in the specification: the check before
release in `src/ecdsa.rs` never rejects a signature computed without a fault.
-/
import EccK256.Proofs.Card
import Ecc.Spec.Ecdsa

open Ecc.Spec EccK256.Group

namespace EccK256.Curve

theorem invMod_mul {a : Nat} (h0 : a ≠ 0) (hlt : a < Secp256k1.n) :
    ((Ecdsa.invMod Secp256k1.n a : Nat) : ZMod Secp256k1.n) * (a : ZMod Secp256k1.n) = 1 := by
  have := Fact.mk EccK256.Primes.n_prime
  have h : Ecdsa.invMod Secp256k1.n a = (Fp.inv (⟨a, hlt⟩ : Secp256k1.Fn)).val := by
    unfold Ecdsa.invMod
    rw [Nat.mod_eq_of_lt hlt]
    rfl
  rw [h, _root_.ecc_field.fp_inv_val EccK256.Primes.n_prime (by decide), ZMod.natCast_mod,
    Nat.cast_pow]
  have ha : (a : ZMod Secp256k1.n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
  rw [← pow_succ]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- **Every signature the specification's signing gives verifies under `d G`.** -/
theorem verify_sign {d k : Nat} {H : Bytes} {σ : Ecdsa.Signature}
    (h : Ecdsa.signDigestWith Secp256k1.curve d k H = some σ) :
    Ecdsa.verifyDigest Secp256k1.curve (Secp256k1.curve.smul d Secp256k1.curve.g) H σ = true := by
  unfold Ecdsa.signDigestWith at h
  split at h
  · cases h
  rename_i hdk
  change ¬ (d = 0 ∨ d ≥ Secp256k1.n ∨ k = 0 ∨ k ≥ Secp256k1.n) at hdk
  simp only [not_or, not_le, ge_iff_le] at hdk
  obtain ⟨hd0, hdn, hk0, hkn⟩ := hdk
  dsimp only at h
  cases hR : Secp256k1.curve.smul k Secp256k1.curve.g with
  | infinity => rw [hR] at h; cases h
  | affine xR yR =>
  rw [hR] at h
  dsimp only at h
  split at h
  · cases h
  rename_i hrs
  cases h
  set e := Ecdsa.bitsToInt Secp256k1.curve.n H with he
  change ¬ (xR.toInteger % Secp256k1.n = 0 ∨
    Ecdsa.invMod Secp256k1.n k * (e + xR.toInteger % Secp256k1.n * d) % Secp256k1.n = 0) at hrs
  change Ecdsa.verifyDigest Secp256k1.curve (Secp256k1.curve.smul d Secp256k1.curve.g) H
    ⟨xR.toInteger % Secp256k1.n,
      Ecdsa.invMod Secp256k1.n k * (e + xR.toInteger % Secp256k1.n * d) % Secp256k1.n⟩ = true
  simp only [not_or] at hrs
  obtain ⟨hr0, hs0⟩ := hrs
  set r := xR.toInteger % Secp256k1.n with hr
  set s := Ecdsa.invMod Secp256k1.n k * (e + r * d) % Secp256k1.n with hs
  have hrn : r < Secp256k1.n := Nat.mod_lt _ (by decide)
  have hsn : s < Secp256k1.n := Nat.mod_lt _ (by decide)
  unfold Ecdsa.verifyDigest
  dsimp only
  rw [ite_eq_right (show ¬ (r = 0 ∨ r ≥ Secp256k1.curve.n ∨ s = 0 ∨ s ≥ Secp256k1.curve.n) by
    change ¬ (r = 0 ∨ r ≥ Secp256k1.n ∨ s = 0 ∨ s ≥ Secp256k1.n); omega)]
  have hQ := onC_smul onC_g d
  have hadd : Secp256k1.curve.add
      (Secp256k1.curve.smul (Ecdsa.bitsToInt Secp256k1.curve.n H * Ecdsa.invMod Secp256k1.curve.n s %
        Secp256k1.curve.n) Secp256k1.curve.g)
      (Secp256k1.curve.smul (r * Ecdsa.invMod Secp256k1.curve.n s % Secp256k1.curve.n)
        (Secp256k1.curve.smul d Secp256k1.curve.g)) = Secp256k1.curve.smul k Secp256k1.curve.g := by
    change Secp256k1.curve.add
      (Secp256k1.curve.smul (e * Ecdsa.invMod Secp256k1.n s % Secp256k1.n) Secp256k1.curve.g)
      (Secp256k1.curve.smul (r * Ecdsa.invMod Secp256k1.n s % Secp256k1.n)
        (Secp256k1.curve.smul d Secp256k1.curve.g)) = Secp256k1.curve.smul k Secp256k1.curve.g
    apply ι_inj (onCurve_add (onC_smul onC_g _) (onC_smul hQ _)) (onC_smul onC_g _)
    rw [ι_add (onC_smul onC_g _) (onC_smul hQ _), ι_smul onC_g, ι_smul hQ, ι_smul onC_g,
      ι_smul onC_g, smul_smul, ← add_smul, nsmul_eq_nsmul_iff_modEq, ιg_order,
      ← ZMod.natCast_eq_natCast_iff]
    have hks := invMod_mul hk0 hkn
    have hws := invMod_mul hs0 hsn
    have hsv : ((s : Nat) : ZMod Secp256k1.n) =
        (Ecdsa.invMod Secp256k1.n k : Nat) * (e + r * d) := by
      rw [hs, ZMod.natCast_mod]; push_cast; ring
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    push_cast
    rw [hsv] at hws
    linear_combination (k : ZMod Secp256k1.n) * hws -
      ((Ecdsa.invMod Secp256k1.n s : Nat) : ZMod Secp256k1.n) * (e + r * d) * hks
  rw [hadd, hR]
  exact beq_self_eq_true _

end EccK256.Curve
