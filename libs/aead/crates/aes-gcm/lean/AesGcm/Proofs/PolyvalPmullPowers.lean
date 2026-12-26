import AesGcm.Proofs.PolyvalPmullKernel

/-!
# The PMULL POLYVAL kernel's key powers

`powers::<N>(h)` stores, for `i < N / 2`, the factors of `H^(i+1)` in POLYVAL's field: entries
`2i` and `2i + 1` load back to registers whose multiplier is `κ H ^ (i + 1)` (`PowersOk`,
`powers_spec`), because each turn stores `factors(power)` and multiplies `power` by `H`
(`mul_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Into)

namespace AesGcm.PolyvalPmull

open ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128 Aead.Spec

theorem getElem!_set' {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[j]! = if i = j then x else l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos l j hj, List.getElem_set]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg l j hj]
    split_ifs with hij
    · omega
    · rfl

/-- The factors of `H^j` for `j = 1 .. n` sit in entries `2(j - 1)` and `2(j - 1) + 1`. -/
def FactorsUpTo {N : Std.Usize} (a : Std.Array (Std.Array Std.U8 16#usize) N) (k : F) (n : Nat) :
    Prop :=
  ∀ j < n, FactorsOf (ld1Octets (a.val[2 * j]!).val 0) (ld1Octets (a.val[2 * j + 1]!).val 0)
    (k ^ (j + 1))

/-- `p` holds the factors of the POLYVAL key `H`: entries `2i` and `2i + 1`, for `i < N / 2`,
are the factors of `H^(i+1)`. -/
def PowersOk {N : Std.Usize} (p : polyval.pmull.Powers N) (H : Vector UInt8 16) : Prop :=
  FactorsUpTo (N := N) p (κ H) (N.val / 2)

theorem powers_loop_spec {N : Std.Usize} (h1 : BitVec 128)
    (a : Std.Array (Std.Array Std.U8 16#usize) N) (power : BitVec 128) (i : Std.Usize)
    (hi : i.val ≤ N.val / 2) (hpow : rv power * ρ ^ 128 = (rv h1 * ρ ^ 128) ^ (i.val + 1))
    (ha : FactorsUpTo a (rv h1 * ρ ^ 128) i.val) :
    polyval.pmull.powers_pmull_loop h1 a power i ⦃ a' =>
      FactorsUpTo a' (rv h1 * ρ ^ 128) (N.val / 2) ⦄ := by
  unfold polyval.pmull.powers_pmull_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) N × BitVec 128 × Std.Usize) =>
      N.val / 2 - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val / 2 ∧
      rv x.2.1 * ρ ^ 128 = (rv h1 * ρ ^ 128) ^ (x.2.2.val + 1) ∧
      FactorsUpTo x.1 (rv h1 * ρ ^ 128) x.2.2.val)
  · clear hi hpow ha
    rintro ⟨a, power, i⟩ ⟨hi, hpow, ha⟩
    simp only at hi hpow ha ⊢
    unfold polyval.pmull.powers_pmull_loop.body
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt
      have hlt' : i.val < N.val / 2 := by scalar_tac
      have hal : a.val.length = N.val := by simp
      step with factors_spec power as ⟨p, q, hpq⟩
      step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨i3, hi3⟩
      step as ⟨a4, ha4⟩
      step with mul_spec power h1 as ⟨power1, hp1⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hp1, show rv power * (rv h1 * ρ ^ 128) * ρ ^ 128 =
          (rv power * ρ ^ 128) * (rv h1 * ρ ^ 128) by ring, hpow, hi4]
        ring
      · intro j hj
        have e4 : ∀ k, a4.val[k]! = if 2 * i.val + 1 = k then a3 else
            (if 2 * i.val = k then a1 else a.val[k]!) := by
          intro k
          rw [ha4, Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega), hi3, hi2, ha2,
            Array.set_val_eq, getElem!_set' _ _ _ _ (by omega), hi2]
        rw [e4, e4]
        by_cases hji : j < i.val
        · simp only [show 2 * i.val + 1 ≠ 2 * j by omega, show 2 * i.val ≠ 2 * j by omega,
            show 2 * i.val + 1 ≠ 2 * j + 1 by omega, show 2 * i.val ≠ 2 * j + 1 by omega,
            ↓reduceIte]
          exact ha j hji
        · have hj' : j = i.val := by omega
          subst hj'
          simp only [show 2 * i.val + 1 ≠ 2 * i.val by omega, ↓reduceIte]
          rw [ld1_store p a1 ha1, ld1_store q a3 ha3, ← hpow]
          exact hpq
    · rename_i hge
      have hge' : ¬ i.val < N.val / 2 := by scalar_tac
      simp only [WP.spec_ok]
      intro j hj
      exact ha j (by omega)
  · exact ⟨hi, hpow, ha⟩

/-- `powers::<N>(h)`, for `N = 2` or `8`, holds the factors of the POLYVAL key `h`. -/
theorem powers_spec (hcpu : cpuHasPmull = true) (N : Std.Usize) (hN : N.val = 2 ∨ N.val = 8)
    (h : Std.Array Std.U8 16#usize) :
    polyval.pmull.powers N h ⦃ p => PowersOk p (GhashHash.blk h) ⦄ := by
  have hAg : polyval.pmull.AGGREGATE = 4#usize := by unfold polyval.pmull.AGGREGATE; rfl
  unfold polyval.pmull.powers polyval.pmull.available polyval.pmull.powers_pmull
  simp only [hcpu, hAg, core.num.Usize.is_multiple_of, bind_ok]
  step
  have hN0 : N > 0#usize := by scalar_tac
  step with massert_spec _ hN0
  step as ⟨i, hi⟩
  have hN8 : N ≤ i := by scalar_tac
  step with massert_spec _ hN8
  step with UScalar.is_multiple_of.spec N 2#usize as ⟨b, hb⟩
  have hb2 : b = true := by
    have hN' : N.val % 2 = 0 := by omega
    simp [hb, hN']
  step with massert_spec _ hb2
  step as ⟨h1, hh1⟩
  step with powers_loop_spec h1 _ h1 0#usize (by simp) (by simp)
    (by intro j hj; simp at hj) as ⟨a2, ha2⟩
  unfold PowersOk
  have hk : κ (GhashHash.blk h) = rv h1 * ρ ^ 128 := by
    rw [hh1, rv_load]
    rfl
  rw [hk]
  exact ha2

end AesGcm.PolyvalPmull
