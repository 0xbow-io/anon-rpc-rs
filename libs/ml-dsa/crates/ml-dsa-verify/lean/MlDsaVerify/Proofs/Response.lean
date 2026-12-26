/-
The response `z` (`decode_z_ntt` and `below` in `src/verify.rs`) against FIPS 204: BitUnpack of
each polynomial, Algorithm 8 line 13's test `‖z‖∞ < γ₁ - β`, and `NTT(z)` for line 9.
-/
import MlDsaVerify.Proofs.Decode

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-! ## The norm -/

theorem foldl_max_lt {α : Type} (f : α → Nat) (l : List α) (m c : Nat) :
    l.foldl (fun m x => max m (f x)) m < c ↔ m < c ∧ ∀ x ∈ l, f x < c := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, Nat.max_lt]
    simp [and_assoc]

theorem intPoly_norm_lt (w : IntPoly) (c : Nat) (hc : 0 < c) :
    w.norm < c ↔ ∀ j < 256, (w[j]!).natAbs < c := by
  rw [IntPoly.norm, ← Vector.foldl_toArray, ← Array.foldl_toList, foldl_max_lt]
  constructor
  · rintro ⟨_, h⟩ j hj
    rw [getElem!_pos w j hj]
    exact h _ (by simp)
  · refine fun h => ⟨hc, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < 256 := by simpa using hj
    have := h j hj'
    rw [getElem!_pos w j hj'] at this
    simpa using this

theorem vec_norm_lt (w : IntPolyVec) (c : Nat) (hc : 0 < c) :
    w.norm < c ↔ ∀ i < w.size, ∀ j < 256, ((w[i]!)[j]!).natAbs < c := by
  rw [IntPolyVec.norm, ← Array.foldl_toList, foldl_max_lt]
  constructor
  · rintro ⟨_, h⟩ i hi
    rw [getElem!_pos w i hi]
    exact (intPoly_norm_lt _ c hc).mp (h _ (by simp))
  · refine fun h => ⟨hc, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < w.size := by simpa using hi
    have := h i hi'
    rw [getElem!_pos w i hi'] at this
    exact (intPoly_norm_lt _ c hc).mpr (by simpa using this)

/-! ## `below` -/

theorem abs_spec (x : Std.I32) (h : -(2 ^ 31) < x.val) :
    core.num.I32.abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold core.num.I32.abs
  have hb := x.hBounds
  simp only [IScalarTy.I32_numBits_eq] at hb
  split
  · omega
  · split
    · rename_i h0
      rw [WP.spec_ok]
      have e : (⟨-x.bv⟩ : Std.I32).val = -x.val := by
        change (-x.bv).toInt = -x.val
        rw [BitVec.toInt_neg]
        change Int.bmod (-x.val) (2 ^ 32) = -x.val
        rw [Int.bmod_def]
        omega
      rw [e]; omega
    · rw [WP.spec_ok]; omega

/-- `below`: whether every coefficient's absolute value is under `bound`. -/
theorem below_spec (row : Array Std.I32 256#usize) (bound : Std.I32)
    (h : ∀ j < 256, -(2 ^ 31) < (row.val[j]!).val) :
    verify.below row bound ⦃ b => b = true ↔
      ∀ j < 256, (((row.val[j]!).val.natAbs : Nat) : Int) < bound.val ⦄ := by
  have hrl : row.val.length = 256 := row.property
  unfold verify.below verify.below_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => 256 - j.val)
    (fun j => j.val ≤ 256 ∧ ∀ x < j.val, (((row.val[x]!).val.natAbs : Nat) : Int) < bound.val)
  · rintro j ⟨hj, hdone⟩
    unfold verify.below_loop.body
    simp only [params.N]
    split
    · rename_i hlt
      have hlt' : j.val < 256 := hlt
      step as ⟨x, hx⟩
      have ex : row.val[j.val]! = x := by rw [hx, getElem!_pos _ _ (by omega)]
      have hx0 := h j.val hlt'
      rw [ex] at hx0
      step with abs_spec x hx0 as ⟨y, hy⟩
      split
      · rename_i hge
        have hge' : bound.val ≤ y.val := hge
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨j.val, hlt', by rw [ex]; omega⟩
      · rename_i hge
        have hge' : ¬ bound.val ≤ y.val := hge
        step as ⟨j1, hj1⟩
        refine ⟨by omega, fun x' hx' => ?_, by omega⟩
        by_cases e : x' = j.val
        · rw [e, ex]; omega
        · exact hdone x' (by omega)
    · rename_i hge
      have hge' : ¬ j.val < 256 := hge
      rw [WP.spec_ok]
      simp only [true_iff]
      exact fun x hx => hdone x (by omega)
  · exact ⟨by simp, fun x hx => by simp at hx⟩

/-! ## `decode_z_ntt` -/

/-- The result of decoding `z`: each polynomial under the bound and its NTT, or one at or over
the bound. -/
def ZResult (zs : Nat → IntPoly) (l c : Nat)
    (r : core.result.Result Unit error.Refusal × Array (Array Std.I32 256#usize) 7#usize) : Prop :=
  match r.1 with
  | .Ok _ => ∀ i < l, (∀ j < 256, ((zs i)[j]!).natAbs < c) ∧
      ∀ n < 256, toZq ((r.2.val[i]!).val[n]!).val = (NTT (zs i).toPoly)[n]!
  | .Err e => e = .ZTooLarge ∧ ∃ i < l, ∃ j < 256, ¬ ((zs i)[j]!).natAbs < c

theorem decode_z_ntt_spec (p : params.Params) (P : ParamSet) (hg : Good p P) (z : Slice Std.U8)
    (z_hat : Array (Array Std.I32 256#usize) 7#usize) (zs : Nat → IntPoly)
    (hlen : z.val.length = p.l.val * (32 * (p.gamma1_log2.val + 1)))
    (hzs : ∀ i < p.l.val, BitUnpack (slice (bytesOf z.val) (i * (32 * (p.gamma1_log2.val + 1)))
      ((i + 1) * (32 * (p.gamma1_log2.val + 1)))) (P.γ₁ - 1) P.γ₁ = zs i) :
    verify.decode_z_ntt p z z_hat ⦃ r => ZResult zs p.l.val (P.γ₁ - P.β) r ⦄ := by
  have hQ : Q = 8380417 := rfl
  obtain ⟨_, _, _, _, hgl, hg1, _, _, hbeta⟩ := hg.m
  have hb0 := hg.beta0
  have hbB := hg.betaB
  have hl7 := hg.l7
  have h217 : (2 : Nat) ^ 17 ≤ P.γ₁ ∧ P.γ₁ ≤ 2 ^ 19 := by
    rw [hg1]; rcases hgl with h | h <;> rw [h] <;> decide
  have hbl : bitlen (P.γ₁ - 1 + P.γ₁) = p.gamma1_log2.val + 1 := by
    rw [hg1]; rcases hgl with h | h <;> rw [h] <;> decide
  have hrange : ∀ i < p.l.val, ∀ j < 256,
      -(2 ^ 21 : Int) < (zs i)[j]! ∧ (zs i)[j]! < (2 ^ 21 : Int) := by
    intro i hi j hj
    have hm : (i + 1) * (32 * (p.gamma1_log2.val + 1)) ≤ p.l.val * (32 * (p.gamma1_log2.val + 1)) :=
      Nat.mul_le_mul_right _ hi
    rw [← hzs i hi, bitUnpack_get _ _ _ (by
      rw [hbl, slice, List.length_take, List.length_drop, bytesOf_length, hlen]
      rw [Nat.add_mul] at hm ⊢; omega) j hj, hbl]
    have h1 := Nat.mod_lt (leNat (slice (bytesOf z.val) (i * (32 * (p.gamma1_log2.val + 1)))
      ((i + 1) * (32 * (p.gamma1_log2.val + 1)))) / 2 ^ (j * (p.gamma1_log2.val + 1)))
      (show 0 < 2 ^ (p.gamma1_log2.val + 1) by positivity)
    have h2 : 2 ^ (p.gamma1_log2.val + 1) ≤ 2 ^ 20 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    generalize leNat _ / 2 ^ (j * (p.gamma1_log2.val + 1)) % 2 ^ (p.gamma1_log2.val + 1) = u at h1 ⊢
    generalize 2 ^ (p.gamma1_log2.val + 1) = t at h1 h2
    have h3 := h217.2
    constructor <;> omega
  unfold verify.decode_z_ntt
  step as ⟨g1, hg1'⟩
  step as ⟨bound, hbound⟩
  have hbd : bound.val = ((P.γ₁ - P.β : Nat) : Int) := by
    have hg1i : ((P.γ₁ : Nat) : Int) = 2 ^ p.gamma1_log2.val := by rw [hg1]; push_cast; rfl
    rw [hbound, hg1', ← hg1i]; omega
  unfold verify.decode_z_ntt_loop
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.I32 256#usize) 7#usize × Std.Usize) => p.l.val - s.2.val)
    (fun s => s.2.val ≤ p.l.val ∧ ∀ i < s.2.val, (∀ j < 256, ((zs i)[j]!).natAbs < P.γ₁ - P.β) ∧
      ∀ n < 256, toZq ((s.1.val[i]!).val[n]!).val = (NTT (zs i).toPoly)[n]!)
  · rintro ⟨b, i⟩ ⟨hi, hdone⟩
    simp only at hi hdone ⊢
    unfold verify.decode_z_ntt_loop.body
    have hbl' : b.val.length = 7 := b.property
    split
    · rename_i hlt
      have hlt' : i.val < p.l.val := hlt
      step as ⟨row, back, hrow, hback⟩
      step with unpack_z_spec p P hg.m z i row (by
        rw [show z.length = z.val.length from rfl, hlen]; exact Nat.mul_le_mul_right _ hlt')
        as ⟨row1, h1⟩
      rw [hzs i.val hlt'] at h1
      have hr := hrange i.val hlt'
      step with below_spec row1 bound (fun j hj => by rw [h1 j hj]; have := hr j hj; omega)
        as ⟨ok, hok⟩
      split
      · rename_i ht
        have hlt2 : ∀ j < 256, ((zs i.val)[j]!).natAbs < P.γ₁ - P.β := fun j hj => by
          have := hok.mp ht j hj
          rw [h1 j hj, hbd] at this; exact_mod_cast this
        step with ntt_spec row1 (2 ^ 21) (by rw [hQ]; norm_num)
          (fun j hj => by rw [h1 j hj]; exact hr j hj) as ⟨row2, h2⟩
        step as ⟨i8, hi8⟩
        have hp : polyOf row1 = (zs i.val).toPoly := by
          apply Vector.ext
          intro x hx
          rw [← getElem!_pos, ← getElem!_pos, polyOf_get _ _ hx, h1 x hx]
          simp [IntPoly.toPoly, hx]
        refine ⟨by omega, fun i' hi' => ?_, by omega⟩
        rw [hback, Array.set_val_eq]
        by_cases e : i' = i.val
        · subst e
          rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]
          exact ⟨hlt2, fun n hn => by rw [(h2 n hn).1, hp]⟩
        · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
          exact hdone i' (by omega)
      · rename_i hf
        rw [WP.spec_ok]
        refine ⟨rfl, i.val, hlt', ?_⟩
        by_contra hn
        push Not at hn
        exact hf (hok.mpr fun j hj => by
          rw [h1 j hj, hbd]; exact_mod_cast hn j hj)
    · rename_i hge
      have hge' : ¬ i.val < p.l.val := hge
      rw [WP.spec_ok]
      exact fun i' hi' => hdone i' (by omega)
  · exact ⟨by simp, fun i hi => by simp at hi⟩

end MlDsaVerify
