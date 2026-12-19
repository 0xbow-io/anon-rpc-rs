/-
`src/keys.rs` against the specification. `PublicKey::from_sec1` is SEC 1 decoding with
SP 800-56A's public-key validation, and `E(F_p)` has prime order, so partial validation is full
validation.
-/
import EccK256.Proofs.Sec1
import EccK256.Proofs.Card

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

/-! ## Public keys -/

/-- The code's public-key result for an optional point of the specification: an error exactly
where the specification has none. -/
def PkRes (r : core.result.Result keys.PublicKey Error) : Option (Point Secp256k1.curve.F) → Prop
  | none => ∃ e, r = .Err e
  | some P => ∃ pk, r = .Ok pk ∧ AffRepr pk.point P

/-- Partial validation accepts every affine point of the curve, unchanged. -/
theorem partial_of_onCurve {x y : Secp256k1.curve.F} (h : OnC (.affine x y)) :
    Secp256k1.curve.partialPublicKeyValidation (Point.toCandidate (.affine x y)) =
      some (.affine x y) := by
  unfold Curve.partialPublicKeyValidation Point.toCandidate Fp.toInteger
  dsimp only
  rw [dite_eq_left x.isLt, dite_eq_left y.isLt]
  have h' : Secp256k1.curve.satisfiesEquation ⟨x.val, x.isLt⟩ ⟨y.val, y.isLt⟩ = true := h
  rw [ite_eq_left h']

/-- Every point partial validation accepts lies on the curve. -/
theorem onCurve_of_partial {Q : Point Nat} {P : Point Secp256k1.curve.F}
    (h : Secp256k1.curve.partialPublicKeyValidation Q = some P) : OnC P := by
  unfold Curve.partialPublicKeyValidation at h
  split at h
  · cases h
  · split_ifs at h with hx hy hs
    cases h
    exact hs

/-- Every point of the curve is in the subgroup the base point generates, because `E(F_p)` has `n`
points: step 4 of full validation accepts what partial validation accepts. -/
theorem full_eq_partial (Q : Point Nat) :
    Secp256k1.curve.fullPublicKeyValidation Q = Secp256k1.curve.partialPublicKeyValidation Q := by
  unfold Curve.fullPublicKeyValidation
  cases h : Secp256k1.curve.partialPublicKeyValidation Q with
  | none => rfl
  | some P =>
    simp only
    rw [ite_eq_left (n_smul (onCurve_of_partial h))]

/-- **`PublicKey::from_sec1` is SEC 1 v2.0 §2.3.4 decoding followed by SP 800-56A Rev. 3
§5.6.2.3.4 partial validation**: an error exactly where either fails, and otherwise the key for
the validated point. `full_eq_partial` makes it §5.6.2.3.3's full validation too. -/
theorem public_key_from_sec1_spec (bytes : Slice Std.U8) :
    keys.PublicKey.from_sec1 bytes ⦃ r =>
      PkRes r ((Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes bytes)).bind fun P =>
        Secp256k1.curve.partialPublicKeyValidation P.toCandidate) ⦄ := by
  unfold keys.PublicKey.from_sec1
  apply spec_bind (from_sec1_spec bytes)
  intro r hr
  cases hD : Secp256k1.curve.decodePoint? (_root_.ecc_field.toBytes bytes) with
  | none =>
    rw [hD] at hr
    obtain ⟨e, rfl⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, Option.bind_none]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl⟩
  | some P =>
    rw [hD] at hr
    have hon := decodePoint_onCurve hD
    obtain ⟨q, rfl, hq⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_some]
    cases q with
    | Identity =>
      cases hq
      rw [WP.spec_ok]
      exact ⟨_, rfl⟩
    | Affine ap =>
      cases P with
      | infinity => exact absurd hq (by simp [PointOf, AffRepr])
      | affine x y =>
        rw [WP.spec_ok, partial_of_onCurve hon]
        exact ⟨_, rfl, hq⟩

/-- A validated key stands for a point of the curve, so verification and ECDH's theorems apply to it. -/
theorem pkRes_onCurve {r : core.result.Result keys.PublicKey Error} {Q : Point Nat}
    {pk : keys.PublicKey} (h : PkRes r (Secp256k1.curve.partialPublicKeyValidation Q))
    (hr : r = .Ok pk) :
    ∃ x y, ReprB pk.point.x x ∧ ReprB pk.point.y y ∧ OnC (.affine x y) := by
  cases hV : Secp256k1.curve.partialPublicKeyValidation Q with
  | none => rw [hV] at h; obtain ⟨e, he⟩ := h; rw [hr] at he; cases he
  | some P =>
    rw [hV] at h
    obtain ⟨pk', hpk, hap⟩ := h
    rw [hr] at hpk
    cases hpk
    cases P with
    | infinity => exact absurd hap (by simp [AffRepr])
    | affine x y => exact ⟨x, y, hap.1, hap.2, onCurve_of_partial hV⟩

end ecc_k256
