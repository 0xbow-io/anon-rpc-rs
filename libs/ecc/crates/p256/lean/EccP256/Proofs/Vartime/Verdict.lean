/-
The variable-time verifier against the constant-time one: on every key on the curve, every digest
and every signature in range, `vartime::verify_prehash` returns what `ecdsa::verify_prehash`
returns, since `verify_prehash_spec` gives both the specification's verdict (FIPS 186-5 §6.4.2).
So the verdict a caller reaches through the variable-time verifier, `vartime.verdict`, meets the
theorem `verify_der_spec` proves for the constant-time verdict.
-/
import EccP256.Proofs.Verify
import EccP256.Proofs.Vartime.Verify

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve

namespace ecc_p256.vartime

private theorem returns {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- **The variable-time and constant-time verifiers return the same result** for every key on the
curve, every digest and every signature in range. -/
theorem verify_prehash_eq (key : keys.PublicKey) (digest : Slice Std.U8)
    (sig : ecdsa.Signature) (Q : Point P256.curve.F) (σ : Ecdsa.Signature)
    (hkey : AffRepr key.point Q) (hQ : OnC Q) (hsig : SigOf sig σ) :
    vartime.verify_prehash key digest sig = ecdsa.verify_prehash key digest sig := by
  obtain ⟨a, ha, rfl⟩ := returns (verify_prehash_spec key digest sig Q σ hkey hQ hsig)
  obtain ⟨b, hb, rfl⟩ := returns (ecc_p256.verify_prehash_spec key digest sig Q σ hkey hQ hsig)
  rw [ha, hb]

/-- `ecc_p256.verdict` through the variable-time verifier: the public key read from its SEC 1
octets, the signature from `decode`, and whether the signature verifies. -/
def verdict (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error)) : Result Bool := do
  let pk ← keys.PublicKey.from_sec1 key
  match pk with
  | core.result.Result.Err _ => ok false
  | core.result.Result.Ok pk =>
    let sig ← decode
    match sig with
    | core.result.Result.Err _ => ok false
    | core.result.Result.Ok sig =>
      let verified ← vartime.verify_prehash pk digest sig
      match verified with
      | core.result.Result.Err _ => ok false
      | core.result.Result.Ok _ => ok true

/-- **The verdict through the variable-time verifier is the constant-time verdict** for every
public key octets and digest, and every decoder that returns only signatures in range. -/
theorem verdict_eq (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (hdecode : decode ⦃ r => ∀ sig, r = .Ok sig → ∃ σ, SigOf sig σ ⦄) :
    verdict key digest decode = ecc_p256.verdict key digest decode := by
  obtain ⟨d, hd, hds⟩ := returns hdecode
  obtain ⟨p, hp, hps⟩ := returns (public_key_from_sec1_spec key)
  unfold verdict ecc_p256.verdict
  rw [hp]
  simp only [bind_ok]
  cases hV : (P256.curve.decodePoint? (_root_.ecc_field.toBytes key)).bind fun P =>
      P256.curve.partialPublicKeyValidation P.toCandidate with
  | none =>
    rw [hV] at hps
    obtain ⟨e, rfl⟩ := hps
    rfl
  | some Q =>
    rw [hV] at hps
    obtain ⟨pk, rfl, hpk⟩ := hps
    have hQ : OnC Q := by
      rw [Option.bind_eq_some_iff] at hV
      obtain ⟨P, _, hP⟩ := hV
      exact onCurve_of_partial hP
    simp only
    rw [hd]
    simp only [bind_ok]
    cases d with
    | Err e => rfl
    | Ok sig =>
      obtain ⟨σ, hσ⟩ := hds sig rfl
      simp only
      rw [verify_prehash_eq pk digest sig Q σ hpk hQ hσ]
      congr 1

/-- **The verdict through the variable-time verifier is the specification's**, under the
hypothesis `ecc_p256.verdict_spec` takes on the decoder. -/
theorem verdict_spec (key digest : Slice Std.U8)
    (decode : Result (core.result.Result ecdsa.Signature Error))
    (decoded : Option Ecdsa.Signature)
    (hdecode : decode ⦃ r => match r with
      | .Ok sig => ∃ σ, decoded = some σ ∧ SigOf sig σ
      | .Err _ => ∀ σ, decoded = some σ → ¬ InRange σ ⦄) :
    verdict key digest decode ⦃ b => b = specVerdict (_root_.ecc_field.toBytes key)
      (_root_.ecc_field.toBytes digest) decoded ⦄ := by
  rw [verdict_eq key digest decode (spec_mono hdecode (by
    rintro r hr sig rfl
    obtain ⟨σ, -, hσ⟩ := hr
    exact ⟨σ, hσ⟩))]
  exact ecc_p256.verdict_spec key digest decode decoded hdecode

/-- **ECDSA verification on P-256 through the variable-time verifier returns the specification's
verdict for all public key octets, every digest and every signature octets read as DER**: the
statement of `ecc_p256.verify_der_spec`. -/
theorem verify_der_spec (key digest sig : Slice Std.U8) :
    verdict key digest (ecdsa.Signature.from_der sig) ⦃ b => b =
      specVerdict (_root_.ecc_field.toBytes key) (_root_.ecc_field.toBytes digest)
        (Der.decodeSignature? (_root_.ecc_field.toBytes sig)) ⦄ := by
  apply verdict_spec
  apply spec_mono (from_der_spec sig)
  intro r hr
  cases r with
  | Ok sig => exact hr
  | Err e => exact hr.2

end ecc_p256.vartime
