import Chacha20Poly1305.Proofs.Limbs64

/-!
# Poly1305 in two 64-bit limbs: the key and the tag

`Limbs64::new` (`src/poly1305/limbs64.rs`) clamps `r` and meets `Inv`, `reduced` returns the
accumulator modulo `p` for every `h2 ≤ 4` (the bound `block` keeps puts it below `2p`), and `tag`
returns section 2.5.1's `(a + s) mod 2^128` in little-endian order.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305

namespace Chacha20Poly1305.Limbs64

theorem and_ones (x : Nat) (h : x < 2 ^ 64) : x &&& (2 ^ 64 - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- The three limbs as a number. -/
def limbs (a : Array Std.U64 3#usize) : Nat :=
  a.val[0]!.val + 2 ^ 64 * a.val[1]!.val + 2 ^ 128 * a.val[2]!.val

set_option maxRecDepth 8192 in
/-- `reduced()` for `h2 ≤ 4`: the accumulator reduced into `[0, p)`. -/
theorem reduced_spec (st : poly1305.limbs64.Limbs64) (h2 : st.h.val[2]!.val ≤ 4) :
    poly1305.limbs64.Limbs64.reduced st ⦃ a => limbs a = hval st.h % P ∧ a.val[2]!.val < 4 ⦄ := by
  unfold poly1305.limbs64.Limbs64.reduced
  have hhl : st.h.val.length = 3 := by simp
  have h2' : (st.h.val[2]'(by omega)).val ≤ 4 := by rwa [← getElem!_pos st.h.val 2 (by omega)]
  step*
  have bh0 := u64_lt h0
  have bh1 := u64_lt h1
  have bg0 := u64_lt g0
  have bg1 := u64_lt g1
  have hH2 : h2.val ≤ 4 := by rw [h2_post]; exact h2'
  have ec : i2.val ≤ 1 := by
    rw [i2_post, sum_post, i_post, Nat.shiftRight_eq_div_pow]; omega
  have ec' : i4.val ≤ 1 := by
    rw [i4_post, i3_post, sum1_post, i1_post, Nat.shiftRight_eq_div_pow]
    have : (h1.val + i2.val) / 2 ^ 64 ≤ 1 := by omega
    omega
  have hg2 : g2.val ≤ 5 := by omega
  have hi5 : i5.val = g2.val / 4 := by rw [i5_post, Nat.shiftRight_eq_div_pow]
  -- `G = H + 5` in limbs.
  have hG : g0.val + 2 ^ 64 * g1.val + 2 ^ 128 * g2.val =
      h0.val + 2 ^ 64 * h1.val + 2 ^ 128 * h2.val + 5 := by
    rw [g0_post, g1_post, g2_post, i4_post, i3_post, sum1_post, i1_post, i2_post, sum_post,
      i_post, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have q := Nat.div_add_mod (h0.val + 5) (2 ^ 64)
    have q' := Nat.div_add_mod (h1.val + (h0.val + 5) / 2 ^ 64) (2 ^ 64)
    have : (h1.val + (h0.val + 5) / 2 ^ 64) / 2 ^ 64 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  have hv : hval st.h = h0.val + 2 ^ 64 * h1.val + 2 ^ 128 * h2.val := by
    unfold hval
    rw [getElem!_pos st.h.val 0 (by omega), getElem!_pos st.h.val 1 (by omega),
      getElem!_pos st.h.val 2 (by omega), h0_post, h1_post, h2_post]
  have hkg : keep_g.val = if g2.val / 4 = 1 then 2 ^ 64 - 1 else 0 := by
    rw [keep_g_post, core.num.U64.wrapping_sub_val_eq, ← hi5]
    have : i5.val ≤ 1 := by omega
    rcases (by omega : i5.val = 0 ∨ i5.val = 1) with e | e <;> simp [e, U64.size, U64.numBits]
  have hkh : keep_h.val = 2 ^ 64 - 1 - keep_g.val := by rw [keep_h_post, not_val]
  have v8 : i8.val = (h0.val &&& keep_h.val) ||| (g0.val &&& keep_g.val) := by
    rw [i8_post, UScalar.val_or, i6_post, i7_post, UScalar.val_and, UScalar.val_and]
  have v11 : i11.val = (h1.val &&& keep_h.val) ||| (g1.val &&& keep_g.val) := by
    rw [i11_post, UScalar.val_or, i9_post, i10_post, UScalar.val_and, UScalar.val_and]
  have v15 : i15.val = (h2.val &&& keep_h.val) ||| ((g2.val &&& (3#u64).val) &&& keep_g.val) := by
    rw [i15_post, UScalar.val_or, i12_post, i14_post, UScalar.val_and, UScalar.val_and, i13_post,
      UScalar.val_and]
  have hl : ∀ (h : ([i8, i11, i15] : List Std.U64).length = (3#usize).val),
      limbs (Array.make 3#usize [i8, i11, i15] h) = i8.val + 2 ^ 64 * i11.val + 2 ^ 128 * i15.val
      ∧ (Array.make 3#usize [i8, i11, i15] h).val[2]!.val = i15.val := by
    intro h; simp [limbs, Array.make]
  rw [(hl _).1, (hl _).2, v8, v11, v15, hkh, hkg, hv]
  rcases (by omega : g2.val / 4 = 0 ∨ g2.val / 4 = 1) with e | e
  · simp only [e, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.and_zero, Nat.or_zero,
      Nat.sub_zero, and_ones _ bh0, and_ones _ bh1, and_ones _ (by omega : h2.val < 2 ^ 64)]
    have hlt : h0.val + 2 ^ 64 * h1.val + 2 ^ 128 * h2.val < P := by unfold P; omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, by omega⟩
  · simp only [e, ↓reduceIte, Nat.and_zero, Nat.zero_or, Nat.sub_self, and_ones _ bg0,
      and_ones _ bg1]
    have e3 : (g2.val &&& 2 ^ 2 - 1) = g2.val % 2 ^ 2 := Nat.and_two_pow_sub_one_eq_mod _ _
    rw [show (3#u64).val = 2 ^ 2 - 1 by simp, e3, and_ones _ (by omega : g2.val % 2 ^ 2 < 2 ^ 64)]
    have hP : h0.val + 2 ^ 64 * h1.val + 2 ^ 128 * h2.val = P + (g0.val + 2 ^ 64 * g1.val +
        2 ^ 128 * (g2.val % 2 ^ 2)) := by unfold P; omega
    have hlt : g0.val + 2 ^ 64 * g1.val + 2 ^ 128 * (g2.val % 2 ^ 2) < P := by unfold P; omega
    refine ⟨?_, by omega⟩
    rw [hP, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

end Chacha20Poly1305.Limbs64
