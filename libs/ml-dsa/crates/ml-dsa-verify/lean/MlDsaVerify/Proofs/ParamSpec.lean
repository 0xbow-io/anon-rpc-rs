/-
What verification needs of a parameter set: `ParameterSet::params` gives the `Params` that carry
FIPS 204 Table 1 and Table 2's sizes, and the functions of `Params` compute those sizes.
-/
import MlDsaVerify.Proofs.Oid

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- The `Params` of a parameter set. -/
def prm : params.ParameterSet → params.Params
  | .MlDsa44 => params.ML_DSA_44
  | .MlDsa65 => params.ML_DSA_65
  | .MlDsa87 => params.ML_DSA_87

theorem params_eq (ps : params.ParameterSet) : params.ParameterSet.params ps = ok (prm ps) := by
  cases ps <;> rfl

/-- The bits of one packed `w₁` coefficient. -/
def w1Bits : params.Gamma2 → Nat
  | .QMinusOneOver88 => 6
  | .QMinusOneOver32 => 4

/-- `p` carries the parameter set `P`, within the sizes the code's arrays and bytes hold. -/
structure Good (p : params.Params) (P : ParamSet) : Prop where
  m : Matches p P
  k0 : 0 < p.k.val
  k8 : p.k.val ≤ 8
  l0 : 0 < p.l.val
  l7 : p.l.val ≤ 7
  tau0 : 0 < p.tau.val
  tau64 : p.tau.val ≤ 64
  ct0 : 0 < p.c_tilde_bytes.val
  ct64 : p.c_tilde_bytes.val ≤ 64
  om : p.omega.val < 256
  beta0 : 0 ≤ p.beta.val
  betaB : p.beta.val < 2^16
  pk : P.pkLen = 32 + p.k.val * 320
  sig : P.sigLen = p.c_tilde_bytes.val + p.l.val * (32 * (p.gamma1_log2.val + 1)) +
    p.omega.val + p.k.val
  xb : 32 * (1 + bitlen (P.γ₁ - 1)) = 32 * (p.gamma1_log2.val + 1)
  w1 : bitlen ((q - 1) / (2 * P.γ₂) - 1) = w1Bits p.gamma2
  w1m : (q - 1) / (2 * P.γ₂) = 2 ^ w1Bits p.gamma2 ∨ (q - 1) / (2 * P.γ₂) = 44

theorem good (ps : params.ParameterSet) : Good (prm ps) (psSpec ps) := by
  have b23 : bitlen 8380416 = 23 := by decide
  have b17 : bitlen 131071 = 17 := by decide
  have b19 : bitlen 524287 = 19 := by decide
  have b43 : bitlen 43 = 6 := by decide
  have b15 : bitlen 15 = 4 := by decide
  cases ps
  · refine ⟨matches_44, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [prm, psSpec, params.ML_DSA_44, MLDSA44, ParamSet.pkLen, ParamSet.sigLen, w1Bits, q, d,
        b23, b17, b43]
  · refine ⟨matches_65, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [prm, psSpec, params.ML_DSA_65, MLDSA65, ParamSet.pkLen, ParamSet.sigLen, w1Bits, q, d,
        b23, b19, b15]
  · refine ⟨matches_87, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [prm, psSpec, params.ML_DSA_87, MLDSA87, ParamSet.pkLen, ParamSet.sigLen, w1Bits, q, d,
        b23, b19, b15]

theorem two20_le_usize : (2:Nat)^20 ≤ 2^UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> simp [*])

@[step] theorem z_poly_bytes_spec (p : params.Params) (h : p.gamma1_log2.val ≤ 19) :
    params.Params.z_poly_bytes p ⦃ r => r.val = 32 * (p.gamma1_log2.val + 1) ⦄ := by
  unfold params.Params.z_poly_bytes params.Params.z_bits
  step as ⟨zb, hzb⟩
  step as ⟨zbu, hzbu⟩
  step as ⟨r, hr⟩
  rw [hr, hzbu, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
    rw [hzb]; have := two20_le_usize; omega), hzb]
  ring

@[step] theorem gamma1_spec (p : params.Params) (h : p.gamma1_log2.val = 17 ∨ p.gamma1_log2.val = 19) :
    params.Params.gamma1 p ⦃ r => r.val = 2 ^ p.gamma1_log2.val ⦄ := by
  unfold params.Params.gamma1
  rcases h with h | h
  · rw [show p.gamma1_log2 = 17#u32 from UScalar.eq_of_val_eq (by rw [h]; rfl),
      show (1#i32 <<< 17#u32 : Result Std.I32) = ok 131072#i32 from by rfl, WP.spec_ok]
    rfl
  · rw [show p.gamma1_log2 = 19#u32 from UScalar.eq_of_val_eq (by rw [h]; rfl),
      show (1#i32 <<< 19#u32 : Result Std.I32) = ok 524288#i32 from by rfl, WP.spec_ok]
    rfl

@[step] theorem w1_bits_spec (g : params.Gamma2) :
    params.Gamma2.w1_bits g ⦃ r => r.val = w1Bits g ⦄ := by
  cases g <;> simp [params.Gamma2.w1_bits, w1Bits]

@[step] theorem w1_poly_bytes_spec (p : params.Params) :
    params.Params.w1_poly_bytes p ⦃ r => r.val = 32 * w1Bits p.gamma2 ⦄ := by
  unfold params.Params.w1_poly_bytes
  have hw : w1Bits p.gamma2 ≤ 6 := by cases p.gamma2 <;> decide
  step as ⟨b, hb⟩
  step as ⟨bu, hbu⟩
  have hbv : bu.val = w1Bits p.gamma2 := by
    rw [hbu, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      rw [hb]; have := two20_le_usize; omega), hb]
  step as ⟨r, hr⟩
  rw [hr, hbv]

@[step] theorem public_key_bytes_spec (p : params.Params) (h : p.k.val ≤ 8) :
    params.Params.public_key_bytes p ⦃ r => r.val = 32 + p.k.val * 320 ⦄ := by
  unfold params.Params.public_key_bytes
  simp only [params.RHO_BYTES, params.T1_POLY_BYTES]
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  rw [hr, ha]

@[step] theorem signature_bytes_spec (p : params.Params) (hg : p.gamma1_log2.val ≤ 19)
    (hl : p.l.val ≤ 7) (hk : p.k.val ≤ 8) (hc : p.c_tilde_bytes.val ≤ 64) (ho : p.omega.val < 256) :
    params.Params.signature_bytes p ⦃ r => r.val = p.c_tilde_bytes.val +
      p.l.val * (32 * (p.gamma1_log2.val + 1)) + p.omega.val + p.k.val ⦄ := by
  unfold params.Params.signature_bytes
  have hm : p.l.val * (32 * (p.gamma1_log2.val + 1)) ≤ 7 * 640 := by
    apply Nat.mul_le_mul hl; omega
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc'⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [hr, hd, hc', hb, ha]

end MlDsaVerify
