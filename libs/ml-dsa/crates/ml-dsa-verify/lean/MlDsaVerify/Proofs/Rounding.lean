/-
`src/rounding.rs` on the extracted code: the division-free Decompose of the Dilithium reference
implementation equals FIPS 204 Algorithm 36 on every `r ∈ [0, q)`, for both values of `γ₂`, and so
`high_bits` is HighBits and `use_hint_one` is UseHint with a hint of one.

Both forms of `r₁` depend on `r` only through `c = ⌈r / 128⌉`, because `2γ₂` and `γ₂` are
multiples of 128. The kernel checks the two forms equal on every `c ≤ 65473`.
-/
import MlDsaVerify.Proofs.Arith
import MlDsaVerify.Proofs.RoundingTable
import MlDsa.Spec.Rounding
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Aeneas Aeneas.Std Result
open ml_dsa_verify

namespace MlDsaVerify

/-- An `I32` is determined by its value. -/
theorem i32_eq_ofInt (x : Std.I32) (k : Int) (h : x.val = k)
    (hk : IScalar.cMin .I32 ≤ k ∧ k ≤ IScalar.cMax .I32) : x = IScalar.ofInt k hk := by
  apply IScalar.val_eq_imp
  rw [h]; simp

theorem and15_val (x : Std.I32) (h0 : 0 ≤ x.val) (h1 : x.val ≤ 16) :
    (x &&& 15#i32).val = x.val % 16 := by
  generalize hv : x.val = v at h0 h1
  obtain ⟨n, rfl⟩ : ∃ n : Nat, (n : Int) = v := ⟨v.toNat, by omega⟩
  have hn : n ≤ 16 := by omega
  interval_cases n <;> (rw [i32_eq_ofInt x _ hv (by decide)]; decide)

theorem toZq_val_of (r : Int) (h0 : 0 ≤ r) (h1 : r < 8380417) :
    ((MlDsa.Spec.toZq r).val : Int) = r := by
  simp only [MlDsa.Spec.toZq, MlDsa.Spec.q, Nat.cast_ofNat]
  rw [Int.emod_eq_of_lt h0 h1]; omega

/-- FIPS 204's Decompose on `r ∈ [0, q)` for `2γ₂ = (q - 1)/16`, through `c = ⌈r / 128⌉`. -/
theorem decompose32_spec_int (r : Int) (h0 : 0 ≤ r) (h1 : r < 8380417) :
    MlDsa.Spec.Decompose 261888 (MlDsa.Spec.toZq r) =
      (let t := (128 * ((r + 127) / 128) + 261887) / 523776
       if t = 16 then (0, r - 8380417) else (t, r - t * 523776)) := by
  simp only [MlDsa.Spec.Decompose, MlDsa.Spec.modNat, MlDsa.Spec.modPM, toZq_val_of r h0 h1,
    MlDsa.Spec.q, Nat.cast_ofNat]
  rw [Int.emod_eq_of_lt h0 h1]
  norm_num
  have hc1 : 128 * ((r + 127) / 128) ≤ r + 127 := Int.mul_ediv_self_le (by decide)
  have hc2 : r + 127 < 128 * ((r + 127) / 128) + 128 := by omega
  generalize (r + 127) / 128 = c at *
  obtain ⟨e, he1, he2⟩ : ∃ e : Nat, (e : Int) = r / 523776 ∧ e ≤ 16 :=
    ⟨(r / 523776).toNat, by omega, by omega⟩
  have hr1 : 523776 * (r / 523776) ≤ r := Int.mul_ediv_self_le (by decide)
  have hr2 : r < 523776 * (r / 523776) + 523776 := by omega
  have hrr : r % 523776 = r - 523776 * (r / 523776) := by omega
  have ht1 : 523776 * ((128 * c + 261887) / 523776) ≤ 128 * c + 261887 :=
    Int.mul_ediv_self_le (by decide)
  have ht2 : 128 * c + 261887 < 523776 * ((128 * c + 261887) / 523776) + 523776 := by omega
  generalize (128 * c + 261887) / 523776 = t at *
  have hc3 : 128 * c - 127 ≤ r := by omega
  have hc4 : r ≤ 128 * c := by omega
  clear hc1 hc2
  rw [hrr]
  rw [← he1] at hr1 hr2 ⊢
  interval_cases e <;> split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- FIPS 204's Decompose on `r ∈ [0, q)` for `2γ₂ = (q - 1)/44`, through `c = ⌈r / 128⌉`. -/
theorem decompose88_spec_int (r : Int) (h0 : 0 ≤ r) (h1 : r < 8380417) :
    MlDsa.Spec.Decompose 95232 (MlDsa.Spec.toZq r) =
      (let t := (128 * ((r + 127) / 128) + 95231) / 190464
       if t = 44 then (0, r - 8380417) else (t, r - t * 190464)) := by
  simp only [MlDsa.Spec.Decompose, MlDsa.Spec.modNat, MlDsa.Spec.modPM, toZq_val_of r h0 h1,
    MlDsa.Spec.q, Nat.cast_ofNat]
  rw [Int.emod_eq_of_lt h0 h1]
  norm_num
  have hc1 : 128 * ((r + 127) / 128) ≤ r + 127 := Int.mul_ediv_self_le (by decide)
  have hc2 : r + 127 < 128 * ((r + 127) / 128) + 128 := by omega
  generalize (r + 127) / 128 = c at *
  obtain ⟨e, he1, he2⟩ : ∃ e : Nat, (e : Int) = r / 190464 ∧ e ≤ 44 :=
    ⟨(r / 190464).toNat, by omega, by omega⟩
  have hr1 : 190464 * (r / 190464) ≤ r := Int.mul_ediv_self_le (by decide)
  have hr2 : r < 190464 * (r / 190464) + 190464 := by omega
  have hrr : r % 190464 = r - 190464 * (r / 190464) := by omega
  have ht1 : 190464 * ((128 * c + 95231) / 190464) ≤ 128 * c + 95231 :=
    Int.mul_ediv_self_le (by decide)
  have ht2 : 128 * c + 95231 < 190464 * ((128 * c + 95231) / 190464) + 190464 := by omega
  generalize (128 * c + 95231) / 190464 = t at *
  have hc3 : 128 * c - 127 ≤ r := by omega
  have hc4 : r ≤ 128 * c := by omega
  clear hc1 hc2
  rw [hrr]
  rw [← he1] at hr1 hr2 ⊢
  interval_cases e <;> split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- `γ₂` of a `Gamma2`, as FIPS 204's parameter sets give it. -/
def gamma2Nat : params.Gamma2 → Nat
  | .QMinusOneOver88 => 95232
  | .QMinusOneOver32 => 261888

theorem xor_fix (x i5 : Std.I32) (h0 : 0 ≤ x.val) (h1 : x.val ≤ 44)
    (h5 : i5.val = (43 - x.val) >>> 31) :
    (x ^^^ (i5 &&& x)).val = if x.val > 43 then 0 else x.val := by
  rw [Int.shiftRight_eq_div_pow] at h5
  generalize hv : x.val = v at h0 h1 h5
  obtain ⟨n, rfl⟩ : ∃ n : Nat, (n : Int) = v := ⟨v.toNat, by omega⟩
  have hn : n ≤ 44 := by omega
  interval_cases n <;> (rw [i32_eq_ofInt x _ hv (by decide)]
                        rw [i32_eq_ofInt i5 _ h5 (by decide)]; decide)

/-- An arithmetic shift by 31 gives a mask of all ones or all zeros, and so selects `y` or 0. -/
theorem sign_mask_and (x y : Std.I32) (h : x.val = -1 ∨ x.val = 0) :
    (x &&& y).val = if x.val = -1 then y.val else 0 := by
  rcases h with h | h
  · rw [i32_eq_ofInt x _ h (by decide)]
    have hb : (IScalar.ofInt (ty := .I32) (-1) (by decide)).bv = BitVec.allOnes 32 := by decide
    simp only [IScalar.val, IScalar.bv_and, hb, BitVec.allOnes_and]
    simp only [IScalar.val] at h
    simp at h ⊢
  · rw [i32_eq_ofInt x _ h (by decide)]
    have hb : (IScalar.ofInt (ty := .I32) 0 (by decide)).bv = 0#32 := by decide
    simp only [IScalar.val, IScalar.bv_and, hb, BitVec.zero_and]
    simp

theorem shr31_val (x : Std.I32) (k : Int) (h : x.val = k >>> 31) (hk1 : -2^31 ≤ k) (hk2 : k < 2^31) :
    x.val = if k < 0 then -1 else 0 := by
  rw [h, Int.shiftRight_eq_div_pow]; split_ifs <;> omega

@[step] theorem gamma2_value_spec (g : params.Gamma2) :
    params.Gamma2.value g ⦃ v => v.val = gamma2Nat g ⦄ := by
  cases g <;> (unfold params.Gamma2.value; have := params_Q_val; step*) <;> simp_all [gamma2Nat, Q]

/-- FIPS 204 Algorithm 36 Decompose: on `r ∈ [0, q)`, `decompose` returns Decompose's `(r₁, r₀)`. -/
theorem decompose_spec (g : params.Gamma2) (r : Std.I32) (h0 : 0 ≤ r.val) (h1 : r.val < Q) :
    rounding.decompose g r ⦃ p => ((p.1.val, p.2.val) : Int × Int) =
      MlDsa.Spec.Decompose (gamma2Nat g) (MlDsa.Spec.toZq r.val) ⦄ := by
  unfold rounding.decompose
  have hQ := params_Q_val
  step as ⟨i, hi⟩
  step as ⟨c, hc, _⟩
  rw [Int.shiftRight_eq_div_pow] at hc
  have hcv : c.val = (r.val + 127) / 128 := by rw [hc, hi]; rfl
  have hcb : 0 ≤ c.val ∧ c.val ≤ 65473 := by rw [hcv]; simp only [Q] at h1; omega
  cases g
  · simp only
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2, _⟩
    have hi2' : i2.val = 8388608 := by
      rw [hi2]; simp [I32.size, Int.shiftLeft_eq, Int.bmod_def, I32.numBits]
    step as ⟨i3, hi3⟩
    step as ⟨a, ha, _⟩
    rw [Int.shiftRight_eq_div_pow] at ha
    have hav : a.val = (c.val * 11275 + 8388608) / 16777216 := by rw [ha, hi3, hi1, hi2']; rfl
    have hab : 0 ≤ a.val ∧ a.val ≤ 44 := by rw [hav]; omega
    step as ⟨d, hd⟩
    step as ⟨e5, he5, _⟩
    have hr1 := xor_fix a e5 hab.1 hab.2 (by rw [he5, hd])
    simp only [lift, bind_ok]
    generalize a ^^^ (e5 &&& a) = r1 at hr1 ⊢
    have hr1b : 0 ≤ r1.val ∧ r1.val ≤ 43 := by split_ifs at hr1 <;> omega
    step as ⟨m2, hm2⟩
    step as ⟨g2, hg2⟩
    simp only [gamma2Nat] at hg2
    step as ⟨m, hm⟩
    step as ⟨r0, hr0⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hi5' : i5.val = 4190208 := by rw [hi5, hi4, hQ]; decide
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7, _⟩
    have hi7' := shr31_val i7 _ hi7 (by scalar_tac) (by scalar_tac)
    have hmask := sign_mask_and i7 params.Q (by split_ifs at hi7' <;> simp [hi7'])
    have hmb : 0 ≤ (i7 &&& params.Q).val ∧ (i7 &&& params.Q).val ≤ Q := by
      rw [hmask]; split_ifs <;> simp [hQ, Q]
    step as ⟨r01, hr01⟩
    have tab := high88_table c.val hcb.1 hcb.2
    simp only [rustHigh88, specHigh88] at tab
    rw [show gamma2Nat .QMinusOneOver88 = 95232 from rfl, decompose88_spec_int r.val h0 h1]
    rw [← hcv]
    simp only
    have ht1 : 190464 * ((128 * c.val + 95231) / 190464) ≤ 128 * c.val + 95231 :=
      Int.mul_ediv_self_le (by decide)
    have ht2 : 128 * c.val + 95231 < 190464 * ((128 * c.val + 95231) / 190464) + 190464 := by
      omega
    rw [← hav, ← hr1] at tab
    generalize (128 * c.val + 95231) / 190464 = t at *
    rw [hg2] at hm
    have hc3 : 128 * c.val - 127 ≤ r.val := by omega
    have hc4 : r.val ≤ 128 * c.val := by omega
    rw [hmask] at hr01
    simp only [hQ, Q] at *
    by_cases ht : t = 44
    · simp only [ht, ite_true] at tab ⊢
      have hi6n : i6.val < 0 := by omega
      simp only [hi6n, ite_true] at hi7'
      simp only [hi7', ite_true] at hr01
      simp only [Prod.mk.injEq]; omega
    · simp only [ht, ite_false] at tab ⊢
      have hi6n : ¬ i6.val < 0 := by omega
      simp only [hi6n, ite_false] at hi7'
      simp only [hi7'] at hr01
      simp only [Prod.mk.injEq]; omega
  · simp only
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2, _⟩
    have hi2' : i2.val = 2097152 := by
      rw [hi2]; simp [I32.size, Int.shiftLeft_eq, Int.bmod_def, I32.numBits]
    step as ⟨i3, hi3⟩
    step as ⟨a, ha, _⟩
    rw [Int.shiftRight_eq_div_pow] at ha
    have hav : a.val = (c.val * 1025 + 2097152) / 4194304 := by rw [ha, hi3, hi1, hi2']; rfl
    have hab : 0 ≤ a.val ∧ a.val ≤ 16 := by rw [hav]; omega
    have hr1 := and15_val a hab.1 hab.2
    generalize a &&& 15#i32 = r1 at hr1 ⊢
    have hr1b : 0 ≤ r1.val ∧ r1.val ≤ 15 := by omega
    step as ⟨m2, hm2⟩
    step as ⟨g2, hg2⟩
    simp only [gamma2Nat] at hg2
    step as ⟨m, hm⟩
    step as ⟨r0, hr0⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hi5' : i5.val = 4190208 := by rw [hi5, hi4, hQ]; decide
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7, _⟩
    have hi7' := shr31_val i7 _ hi7 (by scalar_tac) (by scalar_tac)
    have hmask := sign_mask_and i7 params.Q (by split_ifs at hi7' <;> simp [hi7'])
    have hmb : 0 ≤ (i7 &&& params.Q).val ∧ (i7 &&& params.Q).val ≤ Q := by
      rw [hmask]; split_ifs <;> simp [hQ, Q]
    simp only [lift, bind_ok]
    step as ⟨r01, hr01⟩
    have tab := high32_table c.val hcb.1 hcb.2
    simp only [rustHigh32, specHigh32] at tab
    rw [show gamma2Nat .QMinusOneOver32 = 261888 from rfl, decompose32_spec_int r.val h0 h1]
    rw [← hcv]
    simp only
    have ht1 : 523776 * ((128 * c.val + 261887) / 523776) ≤ 128 * c.val + 261887 :=
      Int.mul_ediv_self_le (by decide)
    have ht2 : 128 * c.val + 261887 < 523776 * ((128 * c.val + 261887) / 523776) + 523776 := by
      omega
    rw [← hav, ← hr1] at tab
    generalize (128 * c.val + 261887) / 523776 = t at *
    rw [hg2] at hm
    have hc3 : 128 * c.val - 127 ≤ r.val := by omega
    have hc4 : r.val ≤ 128 * c.val := by omega
    rw [hmask] at hr01
    simp only [hQ, Q] at *
    by_cases ht : t = 16
    · simp only [ht, ite_true] at tab ⊢
      have hi6n : i6.val < 0 := by omega
      simp only [hi6n, ite_true] at hi7'
      simp only [hi7', ite_true] at hr01
      simp only [Prod.mk.injEq]; omega
    · simp only [ht, ite_false] at tab ⊢
      have hi6n : ¬ i6.val < 0 := by omega
      simp only [hi6n, ite_false] at hi7'
      simp only [hi7'] at hr01
      simp only [Prod.mk.injEq]; omega

/-- `(q - 1)/(2γ₂)`, the number of values HighBits takes. -/
def highCount : params.Gamma2 → Int
  | .QMinusOneOver88 => 44
  | .QMinusOneOver32 => 16

/-- Decompose's `r₁` on `[0, q)` lies in `[0, (q - 1)/(2γ₂))`, and its `r₀` is positive only off the
corner case. -/
theorem decompose_range (g : params.Gamma2) (r : Int) (h0 : 0 ≤ r) (h1 : r < 8380417) :
    0 ≤ (MlDsa.Spec.Decompose (gamma2Nat g) (MlDsa.Spec.toZq r)).1 ∧
      (MlDsa.Spec.Decompose (gamma2Nat g) (MlDsa.Spec.toZq r)).1 < highCount g := by
  cases g
  · rw [show gamma2Nat .QMinusOneOver88 = 95232 from rfl, decompose88_spec_int r h0 h1]
    simp only [highCount]
    split_ifs <;> simp only <;> omega
  · rw [show gamma2Nat .QMinusOneOver32 = 261888 from rfl, decompose32_spec_int r h0 h1]
    simp only [highCount]
    split_ifs <;> simp only <;> omega

/-- FIPS 204 Algorithm 37 HighBits on `r ∈ [0, q)`. -/
@[step] theorem high_bits_spec (g : params.Gamma2) (r : Std.I32) (h0 : 0 ≤ r.val) (h1 : r.val < Q) :
    rounding.high_bits g r ⦃ x => x.val = MlDsa.Spec.HighBits (gamma2Nat g) (MlDsa.Spec.toZq r.val) ⦄ := by
  unfold rounding.high_bits
  apply WP.spec_bind (decompose_spec g r h0 h1)
  rintro ⟨r1, r0⟩ h
  simp only [MlDsa.Spec.HighBits, ← h]
  simp

theorem high_bits_count_spec (g : params.Gamma2) :
    params.Gamma2.high_bits_count g ⦃ m => m.val = highCount g ⦄ := by
  cases g <;> (unfold params.Gamma2.high_bits_count; simp [highCount])

/-- FIPS 204 Algorithm 40 UseHint with a hint of one, on `r ∈ [0, q)`. -/
@[step] theorem use_hint_one_spec (g : params.Gamma2) (r : Std.I32) (h0 : 0 ≤ r.val) (h1 : r.val < Q) :
    rounding.use_hint_one g r ⦃ x => x.val = MlDsa.Spec.UseHint (gamma2Nat g) true (MlDsa.Spec.toZq r.val) ⦄ := by
  unfold rounding.use_hint_one
  have hrange := decompose_range g r.val h0 (by simpa [Q] using h1)
  apply WP.spec_bind (decompose_spec g r h0 h1)
  rintro ⟨r1, r0⟩ h
  apply WP.spec_bind (high_bits_count_spec g)
  intro m hm
  rw [← h] at hrange
  simp only at hrange
  simp only [MlDsa.Spec.UseHint, ← h, Bool.true_and]
  have hm' : (((MlDsa.Spec.q - 1) / (2 * gamma2Nat g) : Nat) : Int) = highCount g := by
    cases g <;> decide
  rw [hm']
  have hgc : highCount g = 44 ∨ highCount g = 16 := by cases g <;> simp [highCount]
  have hne : ∀ a b : Std.I32, ¬ a = b → a.val ≠ b.val := fun a b h e => h (IScalar.val_eq_imp _ _ e)
  by_cases hp : r0.val > 0
  · simp only [hp, ite_true, decide_true]
    rw [ite_eq_left (by simpa using hp)]
    step*
    · rename_i hri
      rw [show (0#i32 : Std.I32).val = 0 from rfl]
      rcases hgc with hc | hc <;> simp only [hc] at hm hrange ⊢ <;> omega
    · rename_i hri
      have := hne _ _ hri
      rcases hgc with hc | hc <;> simp only [hc] at hm hrange ⊢ <;> omega
  · simp only [hp, decide_false]
    have hle : r0.val ≤ 0 := by omega
    simp only [hle, decide_true, ite_true]
    rw [ite_eq_right (by simpa using hp)]
    step*
    · rename_i hri
      subst hri
      rcases hgc with hc | hc <;> simp only [hc] at hm hrange ⊢ <;> simp <;> omega
    · rename_i hri
      have := hne _ _ hri
      rw [show (0#i32 : Std.I32).val = 0 from rfl] at this
      rcases hgc with hc | hc <;> simp only [hc] at hm hrange ⊢ <;> omega

theorem useHint_false (γ : Nat) (r : MlDsa.Spec.Zq) :
    MlDsa.Spec.UseHint γ false r = MlDsa.Spec.HighBits γ r := by
  simp [MlDsa.Spec.UseHint, MlDsa.Spec.HighBits]

/-- Whether position `j` holds a one in a row's hint, given by the positions of its ones. -/
def hintAt (positions : List Std.U8) (j : Nat) : Bool := decide (∃ p ∈ positions, p.val = j)

/-- In a strictly increasing list, `j` is a member exactly when it is the first entry not below `j`,
given that the entries before index `next` are below `j`. -/
theorem hintAt_iff (positions : List Std.U8)
    (hs : positions.Pairwise (fun a b => a.val < b.val)) (next j : Nat)
    (hbefore : ∀ k < next, k < positions.length → (positions[k]!).val < j)
    (hafter : next < positions.length → j ≤ (positions[next]!).val) :
    hintAt positions j = (decide (next < positions.length) && decide ((positions[next]!).val = j)) := by
  unfold hintAt
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨p, hp, hpj⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
    have hm' : positions[m]! = positions[m] := by simp [hm]
    rcases Nat.lt_trichotomy m next with hlt | heq | hgt
    · have := hbefore m hlt hm; rw [hm'] at this; omega
    · subst heq; exact ⟨hm, by rw [hm']; exact hpj⟩
    · have hn : next < positions.length := by omega
      have h1 := hafter hn
      have h2 := List.pairwise_iff_getElem.mp hs next m hn hm hgt
      have hn' : positions[next]! = positions[next] := by simp [hn]
      rw [hn'] at h1; omega
  · rintro ⟨hn, hj⟩
    exact ⟨positions[next]!, by simp [hn], hj⟩

theorem use_hint_row_loop_spec (g : params.Gamma2) (positions : Slice Std.U8)
    (w0 : Array Std.I32 256#usize)
    (hs : positions.val.Pairwise (fun a b => a.val < b.val))
    (hw : ∀ j < 256, 0 ≤ (w0.val[j]!).val ∧ (w0.val[j]!).val < Q)
    (w : Array Std.I32 256#usize) (next j : Std.Usize) (hj : j.val ≤ 256)
    (hn : next.val ≤ positions.length)
    (hbefore : ∀ k < next.val, k < positions.length → (positions.val[k]!).val < j.val)
    (hafter : next.val < positions.length → j.val ≤ (positions.val[next.val]!).val)
    (hdone : ∀ k < j.val, (w.val[k]!).val = MlDsa.Spec.UseHint (gamma2Nat g)
      (hintAt positions.val k) (MlDsa.Spec.toZq (w0.val[k]!).val))
    (hrest : ∀ k, j.val ≤ k → w.val[k]! = w0.val[k]!) :
    rounding.use_hint_row_loop g positions w next j ⦃ p =>
      p.2.val = positions.length ∧
      ∀ k < 256, (p.1.val[k]!).val = MlDsa.Spec.UseHint (gamma2Nat g)
        (hintAt positions.val k) (MlDsa.Spec.toZq (w0.val[k]!).val) ⦄ := by
  unfold rounding.use_hint_row_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.I32 256#usize × Std.Usize × Std.Usize) => 256 - p.2.2.val)
    (fun p => p.2.2.val ≤ 256 ∧ p.2.1.val ≤ positions.length ∧
      (∀ k < p.2.1.val, k < positions.length → (positions.val[k]!).val < p.2.2.val) ∧
      (p.2.1.val < positions.length → p.2.2.val ≤ (positions.val[p.2.1.val]!).val) ∧
      (∀ k < p.2.2.val, (p.1.val[k]!).val = MlDsa.Spec.UseHint (gamma2Nat g)
        (hintAt positions.val k) (MlDsa.Spec.toZq (w0.val[k]!).val)) ∧
      (∀ k, p.2.2.val ≤ k → p.1.val[k]! = w0.val[k]!))
  · rintro ⟨w, next, j⟩ ⟨hj, hn, hbefore, hafter, hdone, hrest⟩
    simp only at hj hn hbefore hafter hdone hrest ⊢
    unfold rounding.use_hint_row_loop.body
    simp only [params.N]
    have hlen := Slice.len_val positions
    have hwl : w.val.length = 256 := w.property
    split
    · rename_i hlt
      have hj' : j.val < 256 := by scalar_tac
      have hwj : w.val[j.val]! = w0.val[j.val]! := hrest j.val (le_refl _)
      have hwjb := hw j.val hj'
      have hiff := hintAt_iff positions.val hs next.val j.val hbefore hafter
      -- The entry and the cells after it, once the row's value at `j` is `v`.
      have upd : ∀ (v : Std.I32) (a : Array Std.I32 256#usize), a = w.set j v →
          ((∀ k < j.val + 1, (a.val[k]!).val = MlDsa.Spec.UseHint (gamma2Nat g)
            (hintAt positions.val k) (MlDsa.Spec.toZq (w0.val[k]!).val)) ↔
          v.val = MlDsa.Spec.UseHint (gamma2Nat g) (hintAt positions.val j.val)
            (MlDsa.Spec.toZq (w0.val[j.val]!).val)) := by
        intro v a ha
        subst ha
        constructor
        · intro h
          have := h j.val (by omega)
          rw [Array.set_val_eq, List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩] at this
          exact this
        · intro h k hk
          rw [Array.set_val_eq]
          by_cases hkj : k = j.val
          · subst hkj; rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]; exact h
          · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
            exact hdone k (by omega)
      have rest : ∀ (v : Std.I32) (a : Array Std.I32 256#usize), a = w.set j v →
          ∀ k, j.val + 1 ≤ k → a.val[k]! = w0.val[k]! := by
        intro v a ha k hk
        subst ha
        rw [Array.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
        exact hrest k (by omega)
      split
      · rename_i hnl
        have hnl' : next.val < positions.length := by scalar_tac
        step as ⟨p, hp⟩
        have hpv : p = positions.val[next.val]! := by
          rw [hp]; simp [hnl']
        simp only [lift, bind_ok]
        split
        · rename_i heq
          have heq' : (positions.val[next.val]!).val = j.val := by
            rw [← hpv]; have := congrArg UScalar.val heq
            rwa [core.convert.num.FromUsizeU8.from_val_eq] at this
          step as ⟨x, hx⟩
          have hxw : x = w0.val[j.val]! := by rw [hx, ← hwj]; simp [hwl, hj']
          step with use_hint_one_spec g x (by rw [hxw]; exact hwjb.1) (by rw [hxw]; exact hwjb.2)
            as ⟨y, hy⟩
          step as ⟨a, ha⟩
          step as ⟨next1, hnext1⟩
          step as ⟨j1, hj1⟩
          have hhint : hintAt positions.val j.val = true := by
            rw [hiff]
            simp only [show next.val < positions.val.length from hnl', heq', decide_true,
              Bool.and_self]
          refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, ?_, ?_, by scalar_tac⟩
          · intro k hk hkl
            rw [hj1]
            rcases Nat.lt_or_ge k next.val with hkn | hkn
            · have := hbefore k hkn hkl; omega
            · have : k = next.val := by scalar_tac
              subst this; omega
          · intro hn1
            rw [hj1]
            have hn1' : next.val + 1 < positions.val.length := by scalar_tac
            have h2 := List.pairwise_iff_getElem.mp hs next.val (next.val + 1) (by omega) hn1'
              (by omega)
            rw [hnext1]
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn1',
              List.getElem?_eq_getElem (show next.val < positions.val.length by omega),
              Option.getD_some] at heq' ⊢
            omega
          · rw [hj1]
            refine (upd y a ha).mpr ?_
            rw [hy, hhint, hxw]
          · rw [hj1]; exact rest y a ha
        · rename_i hne
          have hne' : (positions.val[next.val]!).val ≠ j.val := by
            intro h; apply hne; apply UScalar.val_eq_imp
            rw [core.convert.num.FromUsizeU8.from_val_eq, hpv, h]
          step as ⟨x, hx⟩
          have hxw : x = w0.val[j.val]! := by rw [hx, ← hwj]; simp [hwl, hj']
          step with high_bits_spec g x (by rw [hxw]; exact hwjb.1) (by rw [hxw]; exact hwjb.2)
            as ⟨y, hy⟩
          step as ⟨a, ha⟩
          step as ⟨j1, hj1⟩
          have hhint : hintAt positions.val j.val = false := by
            rw [hiff]
            simp only [show next.val < positions.val.length from hnl', decide_true,
              Bool.true_and, decide_eq_false_iff_not]
            exact hne'
          refine ⟨by scalar_tac, hn, ?_, ?_, ?_, ?_, by scalar_tac⟩
          · intro k hk hkl
            have := hbefore k hk hkl; rw [hj1]; omega
          · intro hn1
            have := hafter hn1; rw [hj1]; omega
          · rw [hj1]
            refine (upd y a ha).mpr ?_
            rw [hy, hhint, useHint_false, hxw]
          · rw [hj1]; exact rest y a ha
      · rename_i hnl
        have hnl' : ¬ next.val < positions.length := by scalar_tac
        step as ⟨x, hx⟩
        have hxw : x = w0.val[j.val]! := by rw [hx, ← hwj]; simp [hwl, hj']
        step with high_bits_spec g x (by rw [hxw]; exact hwjb.1) (by rw [hxw]; exact hwjb.2)
          as ⟨y, hy⟩
        step as ⟨a, ha⟩
        step as ⟨j1, hj1⟩
        have hhint : hintAt positions.val j.val = false := by
          rw [hiff]
          simp only [show ¬ next.val < positions.val.length from hnl', decide_false,
            Bool.false_and]
        refine ⟨by scalar_tac, hn, ?_, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk hkl
          have := hbefore k hk hkl; rw [hj1]; omega
        · intro hn1; exact absurd hn1 hnl'
        · rw [hj1]
          refine (upd y a ha).mpr ?_
          rw [hy, hhint, useHint_false, hxw]
        · rw [hj1]; exact rest y a ha
    · rename_i hge
      have hj256 : j.val = 256 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, ?_⟩
      · by_contra hne
        have hlt : next.val < positions.length := by omega
        have h1 := hafter hlt
        have h2 := (positions.val[next.val]!).hBounds
        simp only [UScalarTy.U8_numBits_eq] at h2
        omega
      · intro k hk; exact hdone k (by omega)
  · exact ⟨hj, hn, hbefore, hafter, hdone, hrest⟩

/-- `w1'` for one row (FIPS 204 Algorithm 8 line 10): UseHint on each coefficient of `w` in
`[0, q)`, with a one at each position of the strictly increasing `positions` and zeros
elsewhere. -/
theorem use_hint_row_spec (g : params.Gamma2) (positions : Slice Std.U8)
    (w : Array Std.I32 256#usize)
    (hs : positions.val.Pairwise (fun a b => a.val < b.val))
    (hw : ∀ j < 256, 0 ≤ (w.val[j]!).val ∧ (w.val[j]!).val < Q) :
    rounding.use_hint_row g positions w ⦃ r => ∀ k < 256, (r.val[k]!).val =
      MlDsa.Spec.UseHint (gamma2Nat g) (hintAt positions.val k)
        (MlDsa.Spec.toZq (w.val[k]!).val) ⦄ := by
  unfold rounding.use_hint_row
  apply WP.spec_bind (use_hint_row_loop_spec g positions w hs hw w 0#usize 0#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  rintro ⟨w1, next⟩ ⟨hn, hw1⟩
  simp only at hn hw1
  have hlen := Slice.len_val positions
  step*
