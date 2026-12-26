/-
The crate's two public verification paths, from the encoded public key to the answer, are FIPS
204's: for every public key, message, context and signature, of any length.

The specification side is ML-DSA.Verify and HashML-DSA.Verify under `Bounds.profile`, the crate's
FIPS 204 Appendix C limits on the sampling loops. The last two conjuncts relate it to the
unbounded algorithms: the crate accepts only signatures FIPS 204 accepts, and refuses one that FIPS
204 accepts only where sampling reaches a limit.
-/
import MlDsaVerify.Proofs.Verify
import MlDsaVerify.Proofs.Unbounded

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- `VerifyingKey::decode(set, pk)` and then `check`, `false` where either refuses. -/
def accepts (ps : params.ParameterSet) (pk : Slice Std.U8)
    (check : verify.VerifyingKey → Result (core.result.Result Unit error.Refusal)) :
    Result Bool := do
  let d ← verify.VerifyingKey.decode ps pk
  match d with
  | .Ok key =>
    let r ← check key
    match r with
    | .Ok _ => ok true
    | .Err _ => ok false
  | .Err _ => ok false

/-- The answer `b` is the limited specification `s`'s, and the unbounded `u`'s unless a limit was
reached. -/
def Agrees (s : MlDsa.Spec.Sampled Bool) (u : Option Bool) (b : Bool) : Prop :=
  (b = true ↔ s = pure true) ∧ (b = true → u = some true) ∧
    (b = false → u = some true → s = throw .reached)

theorem sampled_ne {a b : MlDsa.Spec.Sampled Bool} (h : a.run ≠ b.run) : a ≠ b :=
  fun e => h (congrArg ExceptT.run e)

theorem agrees_true (s : MlDsa.Spec.Sampled Bool) (u : Option Bool) (h : s = pure true)
    (hu : ∀ v, s = pure v → u = some v) : Agrees s u true :=
  ⟨by simp [h], fun _ => hu true h, by simp⟩

theorem agrees_false (s : MlDsa.Spec.Sampled Bool) (u : Option Bool)
    (h : s = pure false ∨ s = throw .reached) (hu : ∀ v, s = pure v → u = some v) :
    Agrees s u false := by
  have h1 : s ≠ pure true := by
    rcases h with rfl | rfl
    · exact sampled_ne (by simp)
    · exact sampled_ne (by simp [throw, throwThe, MonadExceptOf.throw])
  refine ⟨⟨by simp, fun e => absurd e h1⟩, by simp, fun _ hut => ?_⟩
  rcases h with h | h
  · rw [hu false h] at hut; simp at hut
  · exact h

theorem agrees_outcome (r : core.result.Result Unit error.Refusal) (s : MlDsa.Spec.Sampled Bool)
    (u : Option Bool) (h : Outcome r s) (hu : ∀ v, s = pure v → u = some v) :
    (match (generalizing := false) r with | .Ok _ => ok true | .Err _ => ok false : Result Bool) ⦃ b => Agrees s u b ⦄ := by
  cases r with
  | Ok _ => rw [WP.spec_ok]; exact agrees_true s u h hu
  | Err e =>
    rw [WP.spec_ok]
    apply agrees_false s u _ hu
    cases e <;> simp only [Outcome] at h
    all_goals first
      | exact .inl h
      | exact .inr h
      | exact h

theorem tau_le (ps : params.ParameterSet) : (psSpec ps).τ ≤ 256 := by
  have hg := good ps
  have := hg.tau64
  rw [hg.m.2.2.1] at this; omega

/-- **`ml-dsa-verify` is FIPS 204's ML-DSA.Verify.** Decoding a public key and verifying a
signature never panics, and answers as Algorithm 3 does, for every input. -/
theorem verify_correct (ps : params.ParameterSet) (pk message context signature : Slice Std.U8) :
    accepts ps pk (fun key => verify.VerifyingKey.verify key message context signature) ⦃ b =>
      Agrees
        (VerifyWith Bounds.profile (psSpec ps) (bytesOf pk.val) (bytesOf message.val)
          (bytesOf signature.val) (bytesOf context.val))
        (Verify (psSpec ps) (bytesOf pk.val) (bytesOf message.val) (bytesOf signature.val)
          (bytesOf context.val)) b ⦄ := by
  have hu := verify_unbounded Bounds.profile (psSpec ps) (bytesOf pk.val) (bytesOf message.val)
    (bytesOf signature.val) (bytesOf context.val) (tau_le ps)
  have hlong : (bytesOf context.val).length > 255 → Agrees
      (VerifyWith Bounds.profile (psSpec ps) (bytesOf pk.val) (bytesOf message.val)
        (bytesOf signature.val) (bytesOf context.val))
      (Verify (psSpec ps) (bytesOf pk.val) (bytesOf message.val) (bytesOf signature.val)
        (bytesOf context.val)) false := by
    intro hc
    simp only [Verify, VerifyWith, hc, ite_true]
    refine ⟨⟨by simp, fun e => absurd (congrArg ExceptT.run e) (by simp)⟩, by simp, fun _ h => ?_⟩
    simp [MlDsa.Spec.Sampled.unbounded] at h
  unfold accepts
  step with decode_spec ps pk as ⟨d, hd⟩
  by_cases hl : pk.val.length = (psSpec ps).pkLen
  · simp only [hl, ite_true] at hd
    obtain ⟨key, rfl, hK⟩ := hd
    dsimp only
    step with verify_outcome (psSpec ps) (bytesOf pk.val) key hK message context signature
      as ⟨r, hr⟩
    by_cases hc : context.val.length > 255
    · simp only [hc, ite_true] at hr
      subst hr
      rw [WP.spec_ok]
      exact hlong (by rw [bytesOf_length]; exact hc)
    · simp only [hc, ite_false] at hr
      exact agrees_outcome r _ _ hr hu
  · simp only [hl, ite_false] at hd
    subst hd
    rw [WP.spec_ok]
    by_cases hc : (bytesOf context.val).length > 255
    · exact hlong hc
    · apply agrees_false _ _ (.inl _) hu
      have : (bytesOf pk.val).length ≠ (psSpec ps).pkLen := by rw [bytesOf_length]; exact hl
      simp only [VerifyWith, hc, ite_false, verify_internal_mu, muVerify, this, ne_eq,
        not_false_eq_true, true_or, ite_true]

/-- **`ml-dsa-verify` is FIPS 204's HashML-DSA.Verify**, with each of its twelve pre-hash functions:
it never panics, and answers as Algorithm 5 does, for every input. -/
theorem verify_prehash_correct (ps : params.ParameterSet) (ph : prehash.PreHash)
    (pk message context signature : Slice Std.U8) :
    accepts ps pk
      (fun key => verify.VerifyingKey.verify_prehash key ph message context signature) ⦃ b =>
      Agrees
        (HashVerifyWith Bounds.profile (psSpec ps) (bytesOf pk.val) (bytesOf message.val)
          (bytesOf signature.val) (bytesOf context.val) (phSpec ph))
        (HashVerify (psSpec ps) (bytesOf pk.val) (bytesOf message.val) (bytesOf signature.val)
          (bytesOf context.val) (phSpec ph)) b ⦄ := by
  have hu := hashVerify_unbounded Bounds.profile (psSpec ps) (bytesOf pk.val) (bytesOf message.val)
    (bytesOf signature.val) (bytesOf context.val) (phSpec ph) (tau_le ps)
  have hlong : (bytesOf context.val).length > 255 → HashVerifyWith Bounds.profile (psSpec ps)
      (bytesOf pk.val) (bytesOf message.val) (bytesOf signature.val) (bytesOf context.val)
      (phSpec ph) = pure false := fun hc => by simp only [HashVerifyWith, hc, ite_true]
  unfold accepts
  step with decode_spec ps pk as ⟨d, hd⟩
  by_cases hl : pk.val.length = (psSpec ps).pkLen
  · simp only [hl, ite_true] at hd
    obtain ⟨key, rfl, hK⟩ := hd
    dsimp only
    step with verify_prehash_outcome (psSpec ps) (bytesOf pk.val) key hK ph message context
      signature as ⟨r, hr⟩
    by_cases hc : context.val.length > 255
    · simp only [hc, ite_true] at hr
      subst hr
      rw [WP.spec_ok]
      exact agrees_false _ _ (.inl (hlong (by rw [bytesOf_length]; exact hc))) hu
    · simp only [hc, ite_false] at hr
      exact agrees_outcome r _ _ hr hu
  · simp only [hl, ite_false] at hd
    subst hd
    rw [WP.spec_ok]
    apply agrees_false _ _ (.inl _) hu
    by_cases hc : (bytesOf context.val).length > 255
    · exact hlong hc
    · have : (bytesOf pk.val).length ≠ (psSpec ps).pkLen := by rw [bytesOf_length]; exact hl
      simp only [HashVerifyWith, hc, ite_false, verify_internal_mu, muVerify, this, ne_eq,
        not_false_eq_true, true_or, ite_true]

end MlDsaVerify
