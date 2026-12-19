/-
The point `R` that verification and recovery compute, under the change from `s` to `n − s`:
`R` becomes `−R`, so the two signatures `(r, s)` and `(r, n − s)` verify alike and their recovery
identifiers differ in the parity bit. A signature that FIPS 186-5 §6.4.1 gives has `R = k G`.
-/
import EccK256.Proofs.Correct
import Ecc.Spec.Evm

open Ecc.Spec EccK256.Group

namespace EccK256.Curve

/-- FIPS 186-5 §6.4.2 steps 3 to 6: the point verification takes `r` from. -/
def rPoint (Q : Point Secp256k1.curve.F) (H : Bytes) (σ : Ecdsa.Signature) :
    Point Secp256k1.curve.F :=
  Secp256k1.curve.add
    (Secp256k1.curve.smul (Ecdsa.bitsToInt Secp256k1.n H * Ecdsa.invMod Secp256k1.n σ.s %
      Secp256k1.n) Secp256k1.curve.g)
    (Secp256k1.curve.smul (σ.r * Ecdsa.invMod Secp256k1.n σ.s % Secp256k1.n) Q)

theorem onC_rPoint {Q : Point Secp256k1.curve.F} (hQ : OnC Q) (H : Bytes) (σ : Ecdsa.Signature) :
    OnC (rPoint Q H σ) := onCurve_add (onC_smul onC_g _) (onC_smul hQ _)

/-- Multiples agree where the factors agree modulo `n`. -/
theorem nsmul_congr {P : Point Secp256k1.curve.F} (hP : OnC P) {a b : Nat}
    (h : (a : ZMod Secp256k1.n) = b) : a • ι P = b • ι P := by
  have h0 : Secp256k1.n • ι P = 0 := by
    rw [← card_E]; exact card_nsmul_eq_zero'
  have hm := (ZMod.natCast_eq_natCast_iff' a b Secp256k1.n).mp h
  rw [← Nat.div_add_mod a Secp256k1.n, ← Nat.div_add_mod b Secp256k1.n, hm, add_smul, add_smul,
    mul_comm, mul_comm _ (b / _), mul_nsmul', mul_nsmul', h0, nsmul_zero, nsmul_zero]

theorem ι_rPoint {Q : Point Secp256k1.curve.F} (hQ : OnC Q) (H : Bytes) (σ : Ecdsa.Signature) :
    ι (rPoint Q H σ) = (Ecdsa.bitsToInt Secp256k1.n H * Ecdsa.invMod Secp256k1.n σ.s) •
      ι Secp256k1.curve.g + (σ.r * Ecdsa.invMod Secp256k1.n σ.s) • ι Q := by
  unfold rPoint
  rw [ι_add (onC_smul onC_g _) (onC_smul hQ _), ι_smul onC_g, ι_smul hQ,
    nsmul_congr onC_g (ZMod.natCast_mod _ _), nsmul_congr hQ (ZMod.natCast_mod _ _)]

/-- `(n − s)⁻¹ = −s⁻¹`. -/
theorem invMod_neg {s : Nat} (h0 : s ≠ 0) (hlt : s < Secp256k1.n) :
    ((Ecdsa.invMod Secp256k1.n (Secp256k1.n - s) : Nat) : ZMod Secp256k1.n) =
      -((Ecdsa.invMod Secp256k1.n s : Nat) : ZMod Secp256k1.n) := by
  have h1 := invMod_mul h0 hlt
  have h2 := invMod_mul (a := Secp256k1.n - s) (by omega) (by omega)
  rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub] at h2
  generalize ((Ecdsa.invMod Secp256k1.n (Secp256k1.n - s) : Nat) : ZMod Secp256k1.n) = a at *
  generalize ((Ecdsa.invMod Secp256k1.n s : Nat) : ZMod Secp256k1.n) = b at *
  linear_combination (-a) * h1 - b * h2

/-- **`R` for `(r, n − s)` is `−R`.** -/
theorem rPoint_neg {Q : Point Secp256k1.curve.F} (hQ : OnC Q) (H : Bytes) {r s : Nat}
    (h0 : s ≠ 0) (hlt : s < Secp256k1.n) :
    rPoint Q H ⟨r, Secp256k1.n - s⟩ = Secp256k1.curve.neg (rPoint Q H ⟨r, s⟩) := by
  apply ι_inj (onC_rPoint hQ _ _) (onCurve_neg (onC_rPoint hQ _ _))
  rw [ι_neg (onC_rPoint hQ _ _), ι_rPoint hQ, ι_rPoint hQ]
  simp only
  rw [eq_neg_iff_add_eq_zero, add_add_add_comm, ← add_smul, ← add_smul]
  have hz (P : Point Secp256k1.curve.F) (hP : OnC P) (a : Nat) (ha : (a : ZMod Secp256k1.n) = 0) :
      a • ι P = 0 := by
    rw [nsmul_congr hP (b := 0) (by rw [ha, Nat.cast_zero]), zero_nsmul]
  rw [hz _ onC_g _ (by push_cast; rw [invMod_neg h0 hlt]; ring),
    hz _ hQ _ (by push_cast; rw [invMod_neg h0 hlt]; ring), add_zero]

theorem verifyDigest_eq (Q : Point Secp256k1.curve.F) (H : Bytes) (σ : Ecdsa.Signature) :
    Ecdsa.verifyDigest Secp256k1.curve Q H σ =
      if σ.r = 0 ∨ σ.r ≥ Secp256k1.n ∨ σ.s = 0 ∨ σ.s ≥ Secp256k1.n then false
      else match rPoint Q H σ with
        | .infinity => false
        | .affine xR _ => σ.r == xR.toInteger % Secp256k1.n := by
  unfold Ecdsa.verifyDigest
  by_cases h : σ.r = 0 ∨ σ.r ≥ Secp256k1.n ∨ σ.s = 0 ∨ σ.s ≥ Secp256k1.n
  · rw [ite_eq_left h]; exact ite_eq_left h
  · rw [ite_eq_right h]
    refine (ite_eq_right h).trans ?_
    have hR : rPoint Q H σ = Secp256k1.curve.add
        (Secp256k1.curve.smul (Ecdsa.bitsToInt Secp256k1.curve.n H *
          Ecdsa.invMod Secp256k1.curve.n σ.s % Secp256k1.curve.n) Secp256k1.curve.g)
        (Secp256k1.curve.smul (σ.r * Ecdsa.invMod Secp256k1.curve.n σ.s % Secp256k1.curve.n) Q) :=
      rfl
    dsimp only
    rw [← hR]
    cases rPoint Q H σ <;> rfl

/-- **`(r, s)` and `(r, n − s)` verify alike** under every key on the curve. -/
theorem verifyDigest_neg_s {Q : Point Secp256k1.curve.F} (hQ : OnC Q) (H : Bytes) {r s : Nat}
    (h0 : s ≠ 0) (hlt : s < Secp256k1.n) :
    Ecdsa.verifyDigest Secp256k1.curve Q H ⟨r, Secp256k1.n - s⟩ =
      Ecdsa.verifyDigest Secp256k1.curve Q H ⟨r, s⟩ := by
  rw [verifyDigest_eq, verifyDigest_eq, rPoint_neg hQ H h0 hlt]
  simp only
  by_cases hr : r = 0 ∨ r ≥ Secp256k1.n
  · rw [ite_eq_left (by tauto), ite_eq_left (by tauto)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    cases rPoint Q H ⟨r, s⟩ <;> rfl

/-- A point of the curve has `y ≠ 0`. -/
theorem y_ne_zero {x y : Secp256k1.curve.F} (h : OnC (.affine x y)) : y.val ≠ 0 := by
  intro h0
  have hy : toZ y = 0 := by unfold toZ; rw [h0, Nat.cast_zero]
  have := (onCurve_iff _).mp h
  simp only [mapP, OnK] at this
  rw [hy] at this
  exact no_root (toZ x) (by linear_combination -this)

theorem neg_parity {x y : Secp256k1.curve.F} (h : OnC (.affine x y)) :
    (-y : Secp256k1.curve.F).val % 2 = 1 - y.val % 2 := by
  have h0 := y_ne_zero h
  have hlt : y.val < Secp256k1.p := y.isLt
  have hodd := p_odd
  have hv : (-y : Secp256k1.curve.F).val = Secp256k1.p - y.val := by
    show (Secp256k1.p - y.val) % Secp256k1.p = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [hv]; omega

/-- **The signature of FIPS 186-5 §6.4.1 has `R = k G`**, with `r` its `x` modulo `n`. -/
theorem rPoint_sign {d k : Nat} {H : Bytes} {σ : Ecdsa.Signature}
    (h : Ecdsa.signDigestWith Secp256k1.curve d k H = some σ) :
    (σ.r ≠ 0 ∧ σ.r < Secp256k1.n ∧ σ.s ≠ 0 ∧ σ.s < Secp256k1.n) ∧ ∃ x y,
      Secp256k1.curve.smul k Secp256k1.curve.g = .affine x y ∧ σ.r = x.val % Secp256k1.n ∧
      rPoint (Secp256k1.curve.smul d Secp256k1.curve.g) H σ = .affine x y := by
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
  simp only [not_or] at hrs
  obtain ⟨hr0, hs0⟩ := hrs
  refine ⟨⟨hr0, Nat.mod_lt _ (by decide), hs0, Nat.mod_lt _ (by decide)⟩, xR, yR, rfl, rfl, ?_⟩
  rw [← hR]
  have hQ := onC_smul onC_g d
  apply ι_inj (onC_rPoint hQ _ _) (onC_smul onC_g _)
  rw [ι_rPoint hQ, ι_smul onC_g, ι_smul onC_g, smul_smul, ← add_smul]
  apply nsmul_congr onC_g
  have hks := invMod_mul hk0 hkn
  have hws := invMod_mul hs0 (Nat.mod_lt _ (by decide))
  change ((e * Ecdsa.invMod Secp256k1.n (Ecdsa.invMod Secp256k1.n k *
    (e + xR.toInteger % Secp256k1.n * d) % Secp256k1.n) + xR.toInteger % Secp256k1.n *
      Ecdsa.invMod Secp256k1.n (Ecdsa.invMod Secp256k1.n k *
        (e + xR.toInteger % Secp256k1.n * d) % Secp256k1.n) * d : Nat) : ZMod Secp256k1.n) = k
  generalize Ecdsa.invMod Secp256k1.n (Ecdsa.invMod Secp256k1.n k *
    (e + xR.toInteger % Secp256k1.n * d) % Secp256k1.n) = w at *
  generalize xR.toInteger % Secp256k1.n = r at *
  rw [ZMod.natCast_mod] at hws
  push_cast at hws ⊢
  linear_combination (k : ZMod Secp256k1.n) * hws - (w : ZMod Secp256k1.n) * (e + r * d) * hks

end EccK256.Curve
