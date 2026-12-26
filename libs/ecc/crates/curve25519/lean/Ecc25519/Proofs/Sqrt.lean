/-
The square-root chain of `src/field.rs` on the 64-bit backend: `square_n`, the addition chains
for `x^(2^250 − 1)` and `x^((p − 5)/8)`, the constant `√−1`, and `sqrt_ratio`, RFC 8032 §5.1.3
step 2's candidate root `w = u v³ (u v⁷)^((p − 5)/8)` of `u/v` with its two checks.
-/
import Ecc25519.Proofs.Field

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519

theorem square_n_loop_spec (n : Std.U32) (out : field.FieldElement) (i : Std.U32) {x : F}
    (hi : i.val ≤ n.val) (h : Elem out x) :
    field.FieldElement.square_n_loop n out i ⦃ r => Elem r (x ^ 2 ^ (n.val - i.val)) ⦄ := by
  unfold field.FieldElement.square_n_loop
  apply loop.spec_decr_nat (fun (s : field.FieldElement × Std.U32) => n.val - s.2.val)
    (fun s => i.val ≤ s.2.val ∧ s.2.val ≤ n.val ∧ Elem s.1 (x ^ 2 ^ (s.2.val - i.val)))
  · rintro ⟨o, j⟩ ⟨hij, hj, ho⟩
    simp only at hj ho ⊢
    unfold field.FieldElement.square_n_loop.body
    split
    · step with fe_square ho as ⟨o1, h1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have e : j1.val - i.val = (j.val - i.val) + 1 := by scalar_tac
      rw [e, pow_succ, pow_mul, sq]
      exact h1
    · simp only [WP.spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [this] at ho
      have e : n.val - i.val = n.val - i.val := rfl
      exact ho
  · exact ⟨le_refl _, hi, by simpa using h⟩

theorem square_n_spec (a : field.FieldElement) (n : Std.U32) {x : F} (h : Elem a x)
    (h1 : 1 ≤ n.val) (h100 : n.val ≤ 100) :
    field.FieldElement.square_n a n ⦃ r => Elem r (x ^ 2 ^ n.val) ⦄ := by
  unfold field.FieldElement.square_n
  rw [show field.MAX_SQUARINGS = 100#u32 by unfold field.MAX_SQUARINGS; rfl]
  step
  step
  step with fe_square h as ⟨o, ho⟩
  apply WP.spec_mono (square_n_loop_spec n o 1#u32 (by scalar_tac) ho)
  intro r hr
  have e : n.val = (n.val - (1#u32).val) + 1 := by scalar_tac
  rw [e, pow_succ', pow_mul, sq]
  exact hr

theorem pow_two_fifty_spec (a : field.FieldElement) {x : F} (h : Elem a x) :
    field.FieldElement.pow_two_fifty a ⦃ r => Elem r (x ^ (2 ^ 250 - 1)) ⦄ := by
  unfold field.FieldElement.pow_two_fifty
  step with fe_square h as ⟨z2, h2⟩
  step with square_n_spec z2 2#u32 h2 (by decide) (by decide) as ⟨f, hf⟩
  step with fe_mul hf h as ⟨z9, h9⟩
  step with fe_mul h9 h2 as ⟨z11, h11⟩
  step with fe_square h11 as ⟨f1, hf1⟩
  step with fe_mul hf1 h9 as ⟨r5, h5⟩
  step with square_n_spec r5 5#u32 h5 (by decide) (by decide) as ⟨f2, hf2⟩
  step with fe_mul hf2 h5 as ⟨r10, h10⟩
  step with square_n_spec r10 10#u32 h10 (by decide) (by decide) as ⟨f3, hf3⟩
  step with fe_mul hf3 h10 as ⟨r20, h20⟩
  step with square_n_spec r20 20#u32 h20 (by decide) (by decide) as ⟨f4, hf4⟩
  step with fe_mul hf4 h20 as ⟨r40, h40⟩
  step with square_n_spec r40 10#u32 h40 (by decide) (by decide) as ⟨f5, hf5⟩
  step with fe_mul hf5 h10 as ⟨r50, h50⟩
  step with square_n_spec r50 50#u32 h50 (by decide) (by decide) as ⟨f6, hf6⟩
  step with fe_mul hf6 h50 as ⟨r100, h100⟩
  step with square_n_spec r100 100#u32 h100 (by decide) (by decide) as ⟨f7, hf7⟩
  step with fe_mul hf7 h100 as ⟨r200, h200⟩
  step with square_n_spec r200 50#u32 h200 (by decide) (by decide) as ⟨f8, hf8⟩
  apply WP.spec_mono (fe_mul hf8 h50)
  intro r hr
  convert hr using 1
  ring

theorem pow_p58_spec (a : field.FieldElement) {x : F} (h : Elem a x) :
    field.FieldElement.pow_p58 a ⦃ r => Elem r (x ^ ((p - 5) / 8)) ⦄ := by
  unfold field.FieldElement.pow_p58
  step with pow_two_fifty_spec a h as ⟨r250, h250⟩
  step with square_n_spec r250 2#u32 h250 (by decide) (by decide) as ⟨f, hf⟩
  apply WP.spec_mono (fe_mul hf h)
  intro r hr
  convert hr using 1
  rw [show (p - 5) / 8 = (2 ^ 250 - 1) * 2 ^ 2 + 1 by unfold p; norm_num, pow_succ, pow_mul]

/-- `√−1`, the value of `SQRT_M1`: `2^((p − 1)/4) mod p`. -/
def sqrtM1 : Nat :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

theorem sqrtM1_sq : ((sqrtM1 : Nat) : F) ^ 2 = -1 := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff]
  unfold sqrtM1 p
  norm_num

theorem sqrt_m1_spec : field.SQRT_M1 ⦃ r => Elem r (sqrtM1 : F) ⦄ := by
  unfold field.SQRT_M1
  apply WP.spec_mono (fe_from_bytes_spec _)
  rintro r ⟨hb, hr⟩
  refine ⟨bounded_carried hb, ?_⟩
  unfold Ecc25519.Repr at hr ⊢
  rw [hr]
  congr 1

/-- The candidate root of RFC 8032 §5.1.3 step 2. -/
def cand (x y : F) : F := x * y ^ 3 * (x * y ^ 7) ^ ((p - 5) / 8)

theorem sqrt_ratio_spec (a b : field.FieldElement) {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.FieldElement.sqrt_ratio a b ⦃ r =>
      Elem r.1 (if y * cand x y ^ 2 = -x then cand x y * (sqrtM1 : F) else cand x y) ∧
      Ch r.2 (y * cand x y ^ 2 = x ∨ y * cand x y ^ 2 = -x) ⦄ := by
  unfold field.FieldElement.sqrt_ratio
  step with fe_square hb as ⟨f, hf⟩
  step with fe_mul hf hb as ⟨v3, h3⟩
  step with fe_square h3 as ⟨f1, hf1⟩
  step with fe_mul hf1 hb as ⟨v7, h7⟩
  step with fe_mul ha h3 as ⟨f2, hf2⟩
  step with fe_mul ha h7 as ⟨f3, hf3⟩
  step with pow_p58_spec f3 hf3 as ⟨f4, hf4⟩
  step with fe_mul hf2 hf4 as ⟨w, hw⟩
  replace hw : Elem w (cand x y) := by convert hw using 1; unfold cand; ring
  step with fe_square hw as ⟨f5, hf5⟩
  step with fe_mul hb hf5 as ⟨chk, hchk⟩
  rw [← sq] at hchk
  step with fe_ct_eq hchk ha as ⟨plain, hplain⟩
  step with fe_neg ha as ⟨f6, hf6⟩
  step with fe_ct_eq hchk hf6 as ⟨flipped, hflip⟩
  step with sqrt_m1_spec as ⟨f7, hf7⟩
  step with fe_mul hw hf7 as ⟨f8, hf8⟩
  step with fe_select_spec w f8 flipped hflip.1 as ⟨root, hroot⟩
  step with ch_or_spec hplain hflip as ⟨c, hc⟩
  refine ⟨?_, hc⟩
  rw [hroot]
  by_cases hm : y * cand x y ^ 2 = -x
  · rw [if_pos hm, if_neg (hflip.2.mpr hm)]
    exact hf8
  · have h0 : flipped.val = 0 := by
      by_contra h; exact hm (hflip.2.mp h)
    rw [if_neg hm, if_pos h0]
    exact hw

end ecc_25519
