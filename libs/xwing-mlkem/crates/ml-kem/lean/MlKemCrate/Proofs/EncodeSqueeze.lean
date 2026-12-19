/-
`squeeze` and `word16` of `src/mlkem/encode.rs`, the data-independent packing the secret
encoders use. `squeeze D LANE word` takes a word whose `LANE`-bit lanes each hold a `D`-bit value
and halves the lane count in each round of its loop, ending with the values as one stream of
`D`-bit fields: the statement is `Packed LANE G c → Packed D G c`. Each round is proved bit by bit
in `LaneForm`, once for each lane width the three callers reach, so that every index is a
literal multiple and `omega` decides it.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeWords

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

theorem mod_of_aligned (a m L : Nat) (ha : a % L = 0) (h1 : a ≤ m) (h2 : m < a + L) :
    m % L = m - a := by
  have : m = a + (m - a) := by omega
  rw [this, Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem mask_testBit (d s m : Nat) :
    ((2 ^ d - 1) <<< s % 2 ^ 64).testBit m =
      (decide (m < 64) && decide (s ≤ m) && decide (m - s < d)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [ge_iff_le, Bool.and_assoc]

theorem squeeze_low_spec (d lane : Std.U32) (hdl : d.val ≤ lane.val) (hl : lane.val ≤ 32)
    (hl0 : 1 ≤ lane.val) (low : Std.U64) («at» : Std.U32)
    (hat : «at».val % (2 * lane.val) = 0) (hat' : «at».val ≤ 64)
    (hlow : ∀ m, low.val.testBit m =
      (decide (m < 64) && decide (m < «at».val) && decide (m % (2 * lane.val) < d.val))) :
    mlkem.encode.squeeze_loop0_loop0 d lane low «at» ⦃ r => ∀ m, r.val.testBit m =
      (decide (m < 64) && decide (m % (2 * lane.val) < d.val)) ⦄ := by
  unfold mlkem.encode.squeeze_loop0_loop0
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.U32) => 64 - x.2.val)
    (fun x => x.2.val % (2 * lane.val) = 0 ∧ x.2.val ≤ 64 + 2 * lane.val ∧
      ∀ m, x.1.val.testBit m =
        (decide (m < 64) && decide (m < x.2.val) && decide (m % (2 * lane.val) < d.val)))
  · rintro ⟨low, «at»⟩ ⟨hat, hat', hlow⟩
    simp only at hat hat' hlow ⊢
    unfold mlkem.encode.squeeze_loop0_loop0.body
    split
    · have hlt : «at».val < 64 := by scalar_tac
      step as ⟨i, _, i_post⟩
      rename_i i_post'
      have hi : i.val = 2 ^ d.val := by
        rw [i_post', show (1 : Nat) <<< d.val = 2 ^ d.val by simp [Nat.shiftLeft_eq], U64.size_eq,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega)
            (show d.val < 64 by omega)) (by norm_num))]
      have : 1 ≤ i.val := by rw [hi]; exact Nat.one_le_two_pow
      step*
      have hlow1 : low1.val = low.val ||| ((2 ^ d.val - 1) <<< «at».val % 2 ^ 64) := by
        rw [low1_post, UScalar.val_or, i2_post, i1_post, hi, U64.size_eq]; rfl
      refine ⟨?_, by scalar_tac, ?_, by scalar_tac⟩
      · rw [at1_post, i3_post, Nat.add_mod_right]; exact hat
      · intro m
        rw [hlow1, Nat.testBit_or, hlow m, mask_testBit, at1_post, i3_post]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases h1 : m < «at».val
        · constructor
          · rintro (⟨⟨a, _⟩, c⟩ | ⟨⟨a, b⟩, c⟩) <;> omega
          · rintro ⟨⟨a, _⟩, c⟩; left; exact ⟨⟨a, h1⟩, c⟩
        · by_cases h2 : m < «at».val + 2 * lane.val
          · have hm := mod_of_aligned _ m _ hat (by omega) h2
            rw [hm]
            constructor
            · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) <;> omega
            · rintro ⟨⟨a, b⟩, c⟩; right; omega
          · constructor
            · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) <;> omega
            · rintro ⟨⟨a, b⟩, c⟩; omega
    · rw [WP.spec_ok]
      intro m
      rw [hlow m]
      have : ¬ «at».val < 64 := by scalar_tac
      by_cases hm : m < 64
      · simp [hm, show m < «at».val by omega]
      · simp [hm]
  · exact ⟨hat, by simp only; omega, hlow⟩


/-- Bit `m` of a word in which each `lane`-bit lane holds, in its low `d` bits, the next `d` bits
of the stream `P`. -/
def LaneForm (d lane : Nat) (P : Nat → Bool) (x : Nat) : Prop :=
  ∀ m, x.testBit m = (decide (m < 64) && decide (m % lane < d) && P (m / lane * d + m % lane))

theorem stage_10_16 (P : Nat → Bool) (x low : Nat) (hx : LaneForm 10 16 P x)
    (hlow : ∀ m, low.testBit m = (decide (m < 64) && decide (m % 32 < 10))) :
    LaneForm 20 32 P ((x &&& low) ||| ((x >>> (16 - 10)) &&& (low <<< 10 % 2 ^ 64))) := by
  unfold LaneForm at hx
  intro m
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hx, hlow]
  by_cases hm : m < 64 <;> by_cases r1 : m % 32 < 10 <;> by_cases r2 : m % 32 < 20 <;>
    by_cases r3 : m ≥ 10 <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or] <;>
    (congr 1; omega)

theorem stage_20_32 (P : Nat → Bool) (x low : Nat) (hx : LaneForm 20 32 P x)
    (hlow : ∀ m, low.testBit m = (decide (m < 64) && decide (m % 64 < 20))) :
    LaneForm 40 64 P ((x &&& low) ||| ((x >>> (32 - 20)) &&& (low <<< 20 % 2 ^ 64))) := by
  unfold LaneForm at hx
  intro m
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hx, hlow]
  by_cases hm : m < 64 <;> by_cases r1 : m % 64 < 20 <;> by_cases r2 : m % 64 < 40 <;>
    by_cases r3 : m ≥ 20 <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or] <;>
    (congr 1; omega)

theorem stage_5_8 (P : Nat → Bool) (x low : Nat) (hx : LaneForm 5 8 P x)
    (hlow : ∀ m, low.testBit m = (decide (m < 64) && decide (m % 16 < 5))) :
    LaneForm 10 16 P ((x &&& low) ||| ((x >>> (8 - 5)) &&& (low <<< 5 % 2 ^ 64))) := by
  unfold LaneForm at hx
  intro m
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hx, hlow]
  by_cases hm : m < 64 <;> by_cases r1 : m % 16 < 5 <;> by_cases r2 : m % 16 < 10 <;>
    by_cases r3 : m ≥ 5 <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or] <;>
    (congr 1; omega)

theorem stage_4_8 (P : Nat → Bool) (x low : Nat) (hx : LaneForm 4 8 P x)
    (hlow : ∀ m, low.testBit m = (decide (m < 64) && decide (m % 16 < 4))) :
    LaneForm 8 16 P ((x &&& low) ||| ((x >>> (8 - 4)) &&& (low <<< 4 % 2 ^ 64))) := by
  unfold LaneForm at hx
  intro m
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hx, hlow]
  by_cases hm : m < 64 <;> by_cases r1 : m % 16 < 4 <;> by_cases r2 : m % 16 < 8 <;>
    by_cases r3 : m ≥ 4 <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or] <;>
    (congr 1; omega)

theorem stage_8_16 (P : Nat → Bool) (x low : Nat) (hx : LaneForm 8 16 P x)
    (hlow : ∀ m, low.testBit m = (decide (m < 64) && decide (m % 32 < 8))) :
    LaneForm 16 32 P ((x &&& low) ||| ((x >>> (16 - 8)) &&& (low <<< 8 % 2 ^ 64))) := by
  unfold LaneForm at hx
  intro m
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hx, hlow]
  by_cases hm : m < 64 <;> by_cases r1 : m % 32 < 8 <;> by_cases r2 : m % 32 < 16 <;>
    by_cases r3 : m ≥ 8 <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or] <;>
    (congr 1; omega)

theorem stage_16_32 (P : Nat → Bool) (x low : Nat) (hx : LaneForm 16 32 P x)
    (hlow : ∀ m, low.testBit m = (decide (m < 64) && decide (m % 64 < 16))) :
    LaneForm 32 64 P ((x &&& low) ||| ((x >>> (32 - 16)) &&& (low <<< 16 % 2 ^ 64))) := by
  unfold LaneForm at hx
  intro m
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hx, hlow]
  by_cases hm : m < 64 <;> by_cases r1 : m % 64 < 16 <;> by_cases r2 : m % 64 < 32 <;>
    by_cases r3 : m ≥ 16 <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true,
      Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or] <;>
    (congr 1; omega)

theorem squeeze_outer_spec (S : Nat → Nat → Prop) (P : Nat → Bool) (dfin : Nat)
    (hS : ∀ d lane, S d lane → lane < 64 →
      1 ≤ d ∧ d ≤ lane ∧ lane ≤ 32 ∧ S (d * 2) (lane * 2) ∧
      ∀ x low, LaneForm d lane P x →
        (∀ m, low.testBit m = (decide (m < 64) && decide (m % (2 * lane) < d))) →
        LaneForm (d * 2) (lane * 2) P ((x &&& low) ||| ((x >>> (lane - d)) &&& (low <<< d % 2 ^ 64))))
    (hfin : ∀ d lane, S d lane → ¬ lane < 64 → lane = 64 ∧ d = dfin)
    (x : Std.U64) (d lane : Std.U32) (h : S d.val lane.val) (hx : LaneForm d.val lane.val P x.val) :
    mlkem.encode.squeeze_loop0 x d lane ⦃ r => LaneForm dfin 64 P r.val ⦄ := by
  unfold mlkem.encode.squeeze_loop0
  apply loop.spec_decr_nat (fun (y : Std.U64 × Std.U32 × Std.U32) => 64 - y.2.2.val)
    (fun y => S y.2.1.val y.2.2.val ∧ LaneForm y.2.1.val y.2.2.val P y.1.val)
  · rintro ⟨x, d, lane⟩ ⟨h, hx⟩
    simp only at h hx ⊢
    unfold mlkem.encode.squeeze_loop0.body
    split
    · have hl : lane.val < 64 := by scalar_tac
      obtain ⟨h1, h2, h3, hS', hstage⟩ := hS _ _ h hl
      step with squeeze_low_spec d lane h2 h3 (by omega) 0#u64 0#u32 (by simp) (by simp)
        (fun m => by simp) as ⟨low, hlow⟩
      step*
      have hx1 : x1.val = (x.val &&& low.val) |||
          ((x.val >>> (lane.val - d.val)) &&& (low.val <<< d.val % 2 ^ 64)) := by
        rw [x1_post, UScalar.val_or, i_post, UScalar.val_and, i4_post, UScalar.val_and, i2_post,
          i1_post, i3_post, U64.size_eq]
        rfl
      refine ⟨?_, ?_, by scalar_tac⟩
      · rw [d1_post, lane1_post]; exact hS'
      · rw [d1_post, lane1_post, hx1]; exact hstage _ _ hx hlow
    · rw [WP.spec_ok]
      obtain ⟨h1, h2⟩ := hfin _ _ h (by scalar_tac)
      rw [h1, h2] at hx
      exact hx
  · exact ⟨h, hx⟩



/-- The `(d, lane)` pairs `squeeze 10 16` passes through. -/
def Rounds10_16 (d lane : Nat) : Prop :=
  (d = 10 ∧ lane = 16) ∨ (d = 20 ∧ lane = 32) ∨ (d = 40 ∧ lane = 64)

theorem squeeze_10_16_stages (P : Nat → Bool) : ∀ d lane, Rounds10_16 d lane → lane < 64 →
    1 ≤ d ∧ d ≤ lane ∧ lane ≤ 32 ∧ Rounds10_16 (d * 2) (lane * 2) ∧
    ∀ x low, LaneForm d lane P x →
      (∀ m, low.testBit m = (decide (m < 64) && decide (m % (2 * lane) < d))) →
      LaneForm (d * 2) (lane * 2) P
        ((x &&& low) ||| ((x >>> (lane - d)) &&& (low <<< d % 2 ^ 64))) := by
  intro d lane h hl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds10_16],
      fun x low hx hlow => stage_10_16 P x low hx hlow⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds10_16],
      fun x low hx hlow => stage_20_32 P x low hx hlow⟩
  · exact absurd hl (by omega)

/-- `squeeze 10 16` packs the low 10 bits of each 16-bit lane of `word` into one
40-bit stream, given each lane holds a value below `2^10`. -/
@[step] theorem squeeze_10_16_spec (word : Std.U64) (c : Nat → Nat)
    (hw : Packed 16 4 c word.val) (hc : ∀ k < 4, c k < 2 ^ 10) :
    mlkem.encode.squeeze 10#u32 16#u32 word ⦃ r => Packed 10 4 c r.val ⦄ := by
  unfold mlkem.encode.squeeze
  apply WP.spec_bind (Pₘ := fun x => x = word) ((WP.spec_ok word).mpr rfl)
  intro x hx
  rw [hx]
  have hinit : LaneForm 10 16 (fun n => (c (n / 10)).testBit (n % 10)) word.val := by
    intro m
    rw [hw m]
    by_cases hm : m < 64
    · by_cases hr : m % 16 < 10
      · simp only [show m < 16 * 4 by omega, hr, decide_true, Bool.true_and]
        rw [show (m / 16 * 10 + m % 16) / 10 = m / 16 by omega,
          show (m / 16 * 10 + m % 16) % 10 = m % 16 by omega]
      · simp only [show m < 16 * 4 by omega, hr, decide_true, decide_false,
          Bool.true_and, Bool.false_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hc _ (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hm]
  apply WP.spec_mono (squeeze_outer_spec Rounds10_16
    (fun n => (c (n / 10)).testBit (n % 10)) 40
    (squeeze_10_16_stages _)
    (by intro d lane h hl; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    word 10#u32 16#u32 (by simp [Rounds10_16]) hinit)
  intro r hr m
  rw [hr m]
  by_cases hm : m < 64
  · by_cases h2 : m < 40
    · simp [hm, h2, show m % 64 = m by omega, show m / 64 = 0 by omega]
    · simp [hm, h2, show m % 64 = m by omega]
  · simp [hm, show ¬ m < 10 * 4 by omega]

/-- The `(d, lane)` pairs `squeeze 5 8` passes through. -/
def Rounds5_8 (d lane : Nat) : Prop :=
  (d = 5 ∧ lane = 8) ∨ (d = 10 ∧ lane = 16) ∨ (d = 20 ∧ lane = 32) ∨ (d = 40 ∧ lane = 64)

theorem squeeze_5_8_stages (P : Nat → Bool) : ∀ d lane, Rounds5_8 d lane → lane < 64 →
    1 ≤ d ∧ d ≤ lane ∧ lane ≤ 32 ∧ Rounds5_8 (d * 2) (lane * 2) ∧
    ∀ x low, LaneForm d lane P x →
      (∀ m, low.testBit m = (decide (m < 64) && decide (m % (2 * lane) < d))) →
      LaneForm (d * 2) (lane * 2) P
        ((x &&& low) ||| ((x >>> (lane - d)) &&& (low <<< d % 2 ^ 64))) := by
  intro d lane h hl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds5_8],
      fun x low hx hlow => stage_5_8 P x low hx hlow⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds5_8],
      fun x low hx hlow => stage_10_16 P x low hx hlow⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds5_8],
      fun x low hx hlow => stage_20_32 P x low hx hlow⟩
  · exact absurd hl (by omega)

/-- `squeeze 5 8` packs the low 5 bits of each 8-bit lane of `word` into one
40-bit stream, given each lane holds a value below `2^5`. -/
@[step] theorem squeeze_5_8_spec (word : Std.U64) (c : Nat → Nat)
    (hw : Packed 8 8 c word.val) (hc : ∀ k < 8, c k < 2 ^ 5) :
    mlkem.encode.squeeze 5#u32 8#u32 word ⦃ r => Packed 5 8 c r.val ⦄ := by
  unfold mlkem.encode.squeeze
  apply WP.spec_bind (Pₘ := fun x => x = word) ((WP.spec_ok word).mpr rfl)
  intro x hx
  rw [hx]
  have hinit : LaneForm 5 8 (fun n => (c (n / 5)).testBit (n % 5)) word.val := by
    intro m
    rw [hw m]
    by_cases hm : m < 64
    · by_cases hr : m % 8 < 5
      · simp only [show m < 8 * 8 by omega, hr, decide_true, Bool.true_and]
        rw [show (m / 8 * 5 + m % 8) / 5 = m / 8 by omega,
          show (m / 8 * 5 + m % 8) % 5 = m % 8 by omega]
      · simp only [show m < 8 * 8 by omega, hr, decide_true, decide_false,
          Bool.true_and, Bool.false_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hc _ (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hm]
  apply WP.spec_mono (squeeze_outer_spec Rounds5_8
    (fun n => (c (n / 5)).testBit (n % 5)) 40
    (squeeze_5_8_stages _)
    (by intro d lane h hl; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    word 5#u32 8#u32 (by simp [Rounds5_8]) hinit)
  intro r hr m
  rw [hr m]
  by_cases hm : m < 64
  · by_cases h2 : m < 40
    · simp [hm, h2, show m % 64 = m by omega, show m / 64 = 0 by omega]
    · simp [hm, h2, show m % 64 = m by omega]
  · simp [hm, show ¬ m < 5 * 8 by omega]

/-- The `(d, lane)` pairs `squeeze 4 8` passes through. -/
def Rounds4_8 (d lane : Nat) : Prop :=
  (d = 4 ∧ lane = 8) ∨ (d = 8 ∧ lane = 16) ∨ (d = 16 ∧ lane = 32) ∨ (d = 32 ∧ lane = 64)

theorem squeeze_4_8_stages (P : Nat → Bool) : ∀ d lane, Rounds4_8 d lane → lane < 64 →
    1 ≤ d ∧ d ≤ lane ∧ lane ≤ 32 ∧ Rounds4_8 (d * 2) (lane * 2) ∧
    ∀ x low, LaneForm d lane P x →
      (∀ m, low.testBit m = (decide (m < 64) && decide (m % (2 * lane) < d))) →
      LaneForm (d * 2) (lane * 2) P
        ((x &&& low) ||| ((x >>> (lane - d)) &&& (low <<< d % 2 ^ 64))) := by
  intro d lane h hl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds4_8],
      fun x low hx hlow => stage_4_8 P x low hx hlow⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds4_8],
      fun x low hx hlow => stage_8_16 P x low hx hlow⟩
  · exact ⟨by omega, by omega, by omega, by simp [Rounds4_8],
      fun x low hx hlow => stage_16_32 P x low hx hlow⟩
  · exact absurd hl (by omega)

/-- `squeeze 4 8` packs the low 4 bits of each 8-bit lane of `word` into one
32-bit stream, given each lane holds a value below `2^4`. -/
@[step] theorem squeeze_4_8_spec (word : Std.U64) (c : Nat → Nat)
    (hw : Packed 8 8 c word.val) (hc : ∀ k < 8, c k < 2 ^ 4) :
    mlkem.encode.squeeze 4#u32 8#u32 word ⦃ r => Packed 4 8 c r.val ⦄ := by
  unfold mlkem.encode.squeeze
  apply WP.spec_bind (Pₘ := fun x => x = word) ((WP.spec_ok word).mpr rfl)
  intro x hx
  rw [hx]
  have hinit : LaneForm 4 8 (fun n => (c (n / 4)).testBit (n % 4)) word.val := by
    intro m
    rw [hw m]
    by_cases hm : m < 64
    · by_cases hr : m % 8 < 4
      · simp only [show m < 8 * 8 by omega, hr, decide_true, Bool.true_and]
        rw [show (m / 8 * 4 + m % 8) / 4 = m / 8 by omega,
          show (m / 8 * 4 + m % 8) % 4 = m % 8 by omega]
      · simp only [show m < 8 * 8 by omega, hr, decide_true, decide_false,
          Bool.true_and, Bool.false_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hc _ (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hm]
  apply WP.spec_mono (squeeze_outer_spec Rounds4_8
    (fun n => (c (n / 4)).testBit (n % 4)) 32
    (squeeze_4_8_stages _)
    (by intro d lane h hl; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    word 4#u32 8#u32 (by simp [Rounds4_8]) hinit)
  intro r hr m
  rw [hr m]
  by_cases hm : m < 64
  · by_cases h2 : m < 32
    · simp [hm, h2, show m % 64 = m by omega, show m / 64 = 0 by omega]
    · simp [hm, h2, show m % 64 = m by omega]
  · simp [hm, show ¬ m < 4 * 8 by omega]

theorem u16_lt (x : Std.U16) : x.val < 2 ^ 16 := by
  have := x.hBounds; simpa using this

/-- `word16 t i` joins `t[4i..4i+4)` as four 16-bit lanes of one word. -/
@[step] theorem word16_spec (t : Array Std.U16 256#usize) (i : Std.Usize) (hi : i.val < 64) :
    mlkem.encode.word16 t i ⦃ r =>
      Packed 16 4 (fun k => (t.val[4 * i.val + k]!).val) r.val ⦄ := by
  unfold mlkem.encode.word16
  step*
  have c0 : i3.val = (t.val[4 * i.val + 0]!).val := by
    rw [i3_post, i2_post, ← getElem!_pos, i1_post]; rfl
  have c1 : i6.val = (t.val[4 * i.val + 1]!).val := by
    rw [i6_post, i5_post, ← getElem!_pos, i4_post, i1_post]
  have c2 : i11.val = (t.val[4 * i.val + 2]!).val := by
    rw [i11_post, i10_post, ← getElem!_pos, i9_post, i1_post]
  have c3 : i16.val = (t.val[4 * i.val + 3]!).val := by
    rw [i16_post, i15_post, ← getElem!_pos, i14_post, i1_post]
  have p1 := packed_step 16 0 (fun k => (t.val[4 * i.val + k]!).val) 0 (by omega) (u16_lt _)
    (packed_zero 16 _)
  have p2 := packed_step 16 1 _ _ (by omega) (u16_lt _) p1
  have p3 := packed_step 16 2 _ _ (by omega) (u16_lt _) p2
  have p4 := packed_step 16 3 _ _ (by omega) (u16_lt _) p3
  have v8 : i8.val = (t.val[4 * i.val + 0]!).val ||| ((t.val[4 * i.val + 1]!).val <<< (16 * 1)) := by
    rw [i8_post, UScalar.val_or, i7_post, U64.size_eq, c0, ← c1,
      Nat.mod_eq_of_lt (by simpa using shl_lt _ 16 16 64 (by rw [c1]; exact u16_lt _) (by omega))]
  have v13 : i13.val = i8.val ||| ((t.val[4 * i.val + 2]!).val <<< (16 * 2)) := by
    rw [i13_post, UScalar.val_or, i12_post, U64.size_eq, ← c2,
      Nat.mod_eq_of_lt (by simpa using shl_lt _ 32 16 64 (by rw [c2]; exact u16_lt _) (by omega))]
  have v : (i13 ||| i17).val = i13.val ||| ((t.val[4 * i.val + 3]!).val <<< (16 * 3)) := by
    rw [UScalar.val_or, i17_post, U64.size_eq, ← c3,
      Nat.mod_eq_of_lt (by simpa using shl_lt _ 48 16 64 (by rw [c3]; exact u16_lt _) (by omega))]
  rw [v, v13, v8]
  simpa using p4

end MlKemCrate.Encode
