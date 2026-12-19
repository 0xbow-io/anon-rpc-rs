/-
FIPS 204 Algorithm 8 as `verify_mu` computes it: with the message representative `μ` given, and
with the challenge hash's input written row by row.
-/
import MlDsaVerify.Proofs.Commit
import MlDsaVerify.Proofs.Expand
import MlDsaVerify.Proofs.Response
import MlDsaVerify.Proofs.Ball
import MlDsa.Spec.External

open Aeneas Aeneas.Std Result
open MlDsa.Spec

namespace MlDsaVerify

/-- Algorithm 8 from line 8, with line 7's `μ` given. -/
def muVerify (b : Bounds) (P : ParamSet) (pk μ σ : Bytes) : MlDsa.Spec.Sampled Bool := do
  if pk.length ≠ P.pkLen ∨ σ.length ≠ P.sigLen then return false
  let (ρ, t₁) := pkDecode P pk
  let (cTilde, z, h) := sigDecode P σ
  match h with
  | none => return false
  | some h =>
    let AHat ← ExpandAWith b P ρ
    let c ← SampleInBallWith b P cTilde
    let t1Scaled : PolyVec := t₁.map fun p => p.map fun x => toZq (x * 2 ^ d)
    let wApprox := NTTInvVec (SubVectorNTT
      (MatrixVectorNTT P.k P.ℓ AHat (NTTVec z.toPolyVec))
      (ScalarVectorNTT (NTT c.toPoly) (NTTVec t1Scaled)))
    let w₁' := UseHintVec P.γ₂ h wApprox
    let cTilde' := H (μ ++ w1Encode P w₁') (P.lam / 4)
    return decide (z.norm < P.γ₁ - P.β) && cTilde == cTilde'

theorem verify_internal_mu (b : Bounds) (P : ParamSet) (pk M' σ : Bytes) :
    Verify_internalWith b P pk M' σ = muVerify b P pk (H (H pk 64 ++ M') 64) σ := rfl

/-- `muVerify` on inputs of Table 2's lengths, over the decoded signature. -/
theorem muVerify_eq (b : Bounds) (P : ParamSet) (pk μ σ cT y : Bytes) (z : IntPolyVec)
    (hpk : pk.length = P.pkLen) (hσ : σ.length = P.sigLen)
    (hs : sigDecode P σ = (cT, z, HintBitUnpack P y)) :
    muVerify b P pk μ σ = (match HintBitUnpack P y with
      | none => pure false
      | some h => do
        let A ← ExpandAWith b P (slice pk 0 32)
        let c ← SampleInBallWith b P cT
        pure (decide (z.norm < P.γ₁ - P.β) && cT == H (μ ++ w1Encode P (UseHintVec P.γ₂ h
          (NTTInvVec (SubVectorNTT (MatrixVectorNTT P.k P.ℓ A (NTTVec z.toPolyVec))
            (ScalarVectorNTT (NTT c.toPoly) (NTTVec ((pkDecode P pk).2.map fun p => p.map fun x =>
              toZq (x * 2 ^ d)))))))) (P.lam / 4))) := by
  have hc : ¬ (pk.length ≠ P.pkLen ∨ σ.length ≠ P.sigLen) := by simp [hpk, hσ]
  unfold muVerify
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc), hs]
  cases HintBitUnpack P y <;> rfl

/-! ## Sampling under `Bounds.profile` always ends -/

theorem expandA_or (P : ParamSet) (ρ : Bytes) :
    (∃ A, ExpandAWith Bounds.profile P ρ = pure A) ∨
      ExpandAWith Bounds.profile P ρ = throw .reached := by
  by_cases h : ∃ r < P.k, ∃ s < P.ℓ,
      (RejNTTPolyWith Bounds.profile (entrySeed ρ r s)).run = some (.error .reached)
  · exact .inr (expandA_err _ _ _ (fun r s => (entry_or _ r s).imp (fun h => ⟨_, h⟩) id) h)
  · obtain ⟨A, hA, _⟩ := expandA_ok Bounds.profile P ρ (entryOf ρ) (fun r hr s hs =>
      (entry_or ρ r s).resolve_right fun e => h ⟨r, hr, s, hs, e⟩)
    exact .inl ⟨A, hA⟩

theorem ballRun_bound (g : Nat → Nat) (τ m : Nat) :
    ∀ k c, ballRun g τ m = some (k, c) → ∀ x, -2 < c x ∧ c x < 2 := by
  induction m with
  | zero =>
    intro k c h x
    simp only [ballRun, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    show (-2 : Int) < 0 ∧ (0 : Int) < 2
    decide
  | succ m ih =>
    intro k c h x
    rw [ballRun] at h
    obtain ⟨⟨k0, c0⟩, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    have hb := ih k0 c0 h0
    simp only [ballStep] at h1
    split at h1
    · cases h1
    · rename_i p _
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rw [← h1.2]
      by_cases e1 : x = g p
      · rw [e1, Function.update_self]; split <;> decide
      · rw [Function.update_of_ne e1]
        by_cases e2 : x = 256 - τ + m
        · rw [e2, Function.update_self]; exact hb _
        · rw [Function.update_of_ne e2]; exact hb _

/-- SampleInBall ends under `Bounds.profile`, and its coefficients lie in `(-2, 2)`. -/
theorem ball_or (P : ParamSet) (M : List Std.U8) (h : P.τ ≤ 64) :
    (∃ V, SampleInBallWith Bounds.profile P (bytesOf M) = pure V ∧
      ∀ x < 256, (-2 : Int) < V[x]! ∧ V[x]! < (2 : Int)) ∨
      SampleInBallWith Bounds.profile P (bytesOf M) = throw .reached := by
  rcases sampleInBall_spec P (bytesOf M) (strm 136 M) (shake256_xof M) h with
    ⟨_, hrun⟩ | ⟨k, cf, hk, V, hrun, hV⟩
  · exact .inr (except_ext hrun)
  · exact .inl ⟨V, except_ext hrun, fun x hx => by
      rw [hV x hx]; exact ballRun_bound _ _ _ _ _ hk x⟩

/-! ## The challenge hash's input -/

theorem catTo_congr (f g : Nat → Bytes) (n : Nat) (h : ∀ i < n, f i = g i) :
    catTo f n = catTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [catTo, catTo, ih fun i hi => h i (by omega), h n (by omega)]

/-- w1Encode of Algorithm 8's `𝐰₁'`, as `verify_mu`'s rows. -/
theorem w1Encode_rows (P : ParamSet) (pk : Bytes) (h : Hint) (A : PolyMat) (zh : PolyVec) (C : Poly)
    (hs : h.size = P.k) :
    w1Encode P (UseHintVec P.γ₂ h (NTTInvVec (SubVectorNTT (MatrixVectorNTT P.k P.ℓ A zh)
      (ScalarVectorNTT C (NTTVec ((pkDecode P pk).2.map fun p => p.map fun x =>
        toZq (x * 2 ^ d))))))) =
      catTo (rowBytes P h (fun i => SubNTT ((MatrixVectorNTT P.k P.ℓ A zh)[i]!)
        (MultiplyNTT C (NTT (t1Row P pk i))))) P.k := by
  rw [w1Encode_eq]
  apply catTo_congr
  intro i hi
  have hm := (matrixVector_get P.k P.ℓ A zh).1
  have ht : (pkDecode P pk).2.size = P.k := by simp [pkDecode]
  unfold rowBytes
  congr 1
  generalize MatrixVectorNTT P.k P.ℓ A zh = mv at hm ⊢
  unfold t1Row
  generalize (pkDecode P pk).2 = t at ht ⊢
  dsimp only
  rw [getElem!_pos (UseHintVec _ _ _) i (by
      simp [UseHintVec, NTTInvVec, SubVectorNTT, ScalarVectorNTT, NTTVec, hs, hm, ht, hi]),
    getElem!_pos h i (by omega), getElem!_pos mv i (by omega), getElem!_pos t i (by omega)]
  simp [UseHintVec, NTTInvVec, SubVectorNTT, ScalarVectorNTT, NTTVec]

end MlDsaVerify
