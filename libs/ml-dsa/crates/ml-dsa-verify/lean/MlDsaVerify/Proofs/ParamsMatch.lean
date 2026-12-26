/-
The extraction's parameter sets against FIPS 204 Table 1: `Matches p P` says the Rust `Params`
value `p` carries the specification's `P`.
-/
import MlDsaVerify.Proofs.Rounding
import MlDsa.Spec.Params

open Aeneas Aeneas.Std
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- The Rust parameter set `p` carries FIPS 204's parameter set `P`. -/
def Matches (p : params.Params) (P : ParamSet) : Prop :=
  p.k.val = P.k ∧ p.l.val = P.ℓ ∧ p.tau.val = P.τ ∧ p.c_tilde_bytes.val = P.lam / 4 ∧
    (p.gamma1_log2.val = 17 ∨ p.gamma1_log2.val = 19) ∧ P.γ₁ = 2^p.gamma1_log2.val ∧
    gamma2Nat p.gamma2 = P.γ₂ ∧ p.omega.val = P.ω ∧ p.beta.val = P.β

theorem matches_44 : Matches params.ML_DSA_44 MLDSA44 := by
  simp [Matches, params.ML_DSA_44, MLDSA44, gamma2Nat, ParamSet.β, q]

theorem matches_65 : Matches params.ML_DSA_65 MLDSA65 := by
  simp [Matches, params.ML_DSA_65, MLDSA65, gamma2Nat, ParamSet.β, q]

theorem matches_87 : Matches params.ML_DSA_87 MLDSA87 := by
  simp [Matches, params.ML_DSA_87, MLDSA87, gamma2Nat, ParamSet.β, q]
