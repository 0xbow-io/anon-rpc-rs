/-
The products of `src/field/radix25.rs`, proven on the wasm32 extraction: `mul`, `square` and
`mul_a24`, whose ten column sums stay below `2^63` for operands within `3.1` widths, against
`F = ZMod p`.
-/
import Ecc25519.Wasm32.Proofs.Radix25

open Aeneas Aeneas.Std Result

namespace ecc_25519.wasm32

open Ecc25519

/-! ## Products -/

theorem spec_eq_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem product_eq (a b : Std.U32) :
    ∃ r, field.radix25.product a b = ok r ∧ r.val = a.val * b.val := by
  apply spec_eq_ok
  unfold field.radix25.product
  have := u32_lt a; have := u32_lt b
  have : a.val * b.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [lift, bind_ok]
  step*

theorem add_eq (a b : Std.U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ r, a + b = ok r ∧ r.val = a.val + b.val := by
  apply spec_eq_ok
  step*

theorem scale_eq (m a : Std.U32) (h : m.val * a.val < 2 ^ 32) :
    ∃ r, m * a = ok r ∧ r.val = m.val * a.val := by
  apply spec_eq_ok
  step*

theorem scale_two : (2#u32).val = 2 := rfl
theorem scale_19 : (19#u32).val = 19 := rfl
theorem scale_38 : (38#u32).val = 38 := rfl

theorem loose_make {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U32}
    (h : Loose (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9])) :
    x0.val ≤ 208037478 ∧ x1.val ≤ 104018739 ∧ x2.val ≤ 208037478 ∧ x3.val ≤ 104018739 ∧
      x4.val ≤ 208037478 ∧ x5.val ≤ 104018739 ∧ x6.val ≤ 208037478 ∧ x7.val ≤ 104018739 ∧
      x8.val ≤ 208037478 ∧ x9.val ≤ 104018739 := by
  have h0 : 10 * x0.val < 31 * 2 ^ 26 := h 0 (by norm_num)
  have h1 : 10 * x1.val < 31 * 2 ^ 25 := h 1 (by norm_num)
  have h2 : 10 * x2.val < 31 * 2 ^ 26 := h 2 (by norm_num)
  have h3 : 10 * x3.val < 31 * 2 ^ 25 := h 3 (by norm_num)
  have h4 : 10 * x4.val < 31 * 2 ^ 26 := h 4 (by norm_num)
  have h5 : 10 * x5.val < 31 * 2 ^ 25 := h 5 (by norm_num)
  have h6 : 10 * x6.val < 31 * 2 ^ 26 := h 6 (by norm_num)
  have h7 : 10 * x7.val < 31 * 2 ^ 25 := h 7 (by norm_num)
  have h8 : 10 * x8.val < 31 * 2 ^ 26 := h 8 (by norm_num)
  have h9 : 10 * x9.val < 31 * 2 ^ 25 := h 9 (by norm_num)
  clear h
  omega

/-! One column: its products summed in order, as one word. Each lemma replaces a column's
statements in `mul` or `square` at once, so the context holds ten sums and not a hundred
products. -/

theorem col5 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Std.U32)
    (h : x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val < 2 ^ 64) :
    ∃ c : Std.U64, c.val = x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val ∧
      ∀ {β : Type} (f : Std.U64 → Result β), (do
        let s0 ← field.radix25.product x0 y0
        let p1 ← field.radix25.product x1 y1
        let s1 ← s0 + p1
        let p2 ← field.radix25.product x2 y2
        let s2 ← s1 + p2
        let p3 ← field.radix25.product x3 y3
        let s3 ← s2 + p3
        let p4 ← field.radix25.product x4 y4
        let s4 ← s3 + p4
        f s4) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq x1 y1
  obtain ⟨s1, g1, k1⟩ := add_eq s0 p1 (by omega)
  obtain ⟨p2, e2, h2⟩ := product_eq x2 y2
  obtain ⟨s2, g2, k2⟩ := add_eq s1 p2 (by omega)
  obtain ⟨p3, e3, h3⟩ := product_eq x3 y3
  obtain ⟨s3, g3, k3⟩ := add_eq s2 p3 (by omega)
  obtain ⟨p4, e4, h4⟩ := product_eq x4 y4
  obtain ⟨s4, g4, k4⟩ := add_eq s3 p4 (by omega)
  refine ⟨s4, by omega, fun f => ?_⟩
  simp only [e0, e1, g1, e2, g2, e3, g3, e4, g4, bind_ok]

theorem col6 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Std.U32)
    (h : x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val + x5.val *
      y5.val < 2 ^ 64) :
    ∃ c : Std.U64, c.val = x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val + x5.val *
        y5.val ∧
      ∀ {β : Type} (f : Std.U64 → Result β), (do
        let s0 ← field.radix25.product x0 y0
        let p1 ← field.radix25.product x1 y1
        let s1 ← s0 + p1
        let p2 ← field.radix25.product x2 y2
        let s2 ← s1 + p2
        let p3 ← field.radix25.product x3 y3
        let s3 ← s2 + p3
        let p4 ← field.radix25.product x4 y4
        let s4 ← s3 + p4
        let p5 ← field.radix25.product x5 y5
        let s5 ← s4 + p5
        f s5) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq x1 y1
  obtain ⟨s1, g1, k1⟩ := add_eq s0 p1 (by omega)
  obtain ⟨p2, e2, h2⟩ := product_eq x2 y2
  obtain ⟨s2, g2, k2⟩ := add_eq s1 p2 (by omega)
  obtain ⟨p3, e3, h3⟩ := product_eq x3 y3
  obtain ⟨s3, g3, k3⟩ := add_eq s2 p3 (by omega)
  obtain ⟨p4, e4, h4⟩ := product_eq x4 y4
  obtain ⟨s4, g4, k4⟩ := add_eq s3 p4 (by omega)
  obtain ⟨p5, e5, h5⟩ := product_eq x5 y5
  obtain ⟨s5, g5, k5⟩ := add_eq s4 p5 (by omega)
  refine ⟨s5, by omega, fun f => ?_⟩
  simp only [e0, e1, g1, e2, g2, e3, g3, e4, g4, e5, g5, bind_ok]

theorem col10 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : Std.U32)
    (h : x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val + x5.val *
      y5.val + x6.val * y6.val + x7.val * y7.val + x8.val * y8.val + x9.val * y9.val < 2 ^ 64) :
    ∃ c : Std.U64, c.val = x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val + x5.val *
        y5.val + x6.val * y6.val + x7.val * y7.val + x8.val * y8.val + x9.val * y9.val ∧
      ∀ {β : Type} (f : Std.U64 → Result β), (do
        let s0 ← field.radix25.product x0 y0
        let p1 ← field.radix25.product x1 y1
        let s1 ← s0 + p1
        let p2 ← field.radix25.product x2 y2
        let s2 ← s1 + p2
        let p3 ← field.radix25.product x3 y3
        let s3 ← s2 + p3
        let p4 ← field.radix25.product x4 y4
        let s4 ← s3 + p4
        let p5 ← field.radix25.product x5 y5
        let s5 ← s4 + p5
        let p6 ← field.radix25.product x6 y6
        let s6 ← s5 + p6
        let p7 ← field.radix25.product x7 y7
        let s7 ← s6 + p7
        let p8 ← field.radix25.product x8 y8
        let s8 ← s7 + p8
        let p9 ← field.radix25.product x9 y9
        let s9 ← s8 + p9
        f s9) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq x1 y1
  obtain ⟨s1, g1, k1⟩ := add_eq s0 p1 (by omega)
  obtain ⟨p2, e2, h2⟩ := product_eq x2 y2
  obtain ⟨s2, g2, k2⟩ := add_eq s1 p2 (by omega)
  obtain ⟨p3, e3, h3⟩ := product_eq x3 y3
  obtain ⟨s3, g3, k3⟩ := add_eq s2 p3 (by omega)
  obtain ⟨p4, e4, h4⟩ := product_eq x4 y4
  obtain ⟨s4, g4, k4⟩ := add_eq s3 p4 (by omega)
  obtain ⟨p5, e5, h5⟩ := product_eq x5 y5
  obtain ⟨s5, g5, k5⟩ := add_eq s4 p5 (by omega)
  obtain ⟨p6, e6, h6⟩ := product_eq x6 y6
  obtain ⟨s6, g6, k6⟩ := add_eq s5 p6 (by omega)
  obtain ⟨p7, e7, h7⟩ := product_eq x7 y7
  obtain ⟨s7, g7, k7⟩ := add_eq s6 p7 (by omega)
  obtain ⟨p8, e8, h8⟩ := product_eq x8 y8
  obtain ⟨s8, g8, k8⟩ := add_eq s7 p8 (by omega)
  obtain ⟨p9, e9, h9⟩ := product_eq x9 y9
  obtain ⟨s9, g9, k9⟩ := add_eq s8 p9 (by omega)
  refine ⟨s9, by omega, fun f => ?_⟩
  simp only [e0, e1, g1, e2, g2, e3, g3, e4, g4, e5, g5, e6, g6, e7, g7, e8, g8, e9, g9, bind_ok]

/-- `column` reads its two rows and sums their products in order, as `col10` does. -/
theorem column_eq (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : Std.U32)
    (h : x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val + x5.val *
      y5.val + x6.val * y6.val + x7.val * y7.val + x8.val * y8.val + x9.val * y9.val < 2 ^ 64) :
    ∃ c : Std.U64, c.val = x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val + x4.val * y4.val + x5.val *
        y5.val + x6.val * y6.val + x7.val * y7.val + x8.val * y8.val + x9.val * y9.val ∧
      ∀ {β : Type} (f : Std.U64 → Result β), (do
        let c ← field.radix25.column (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9])
          (Array.make 10#usize [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9])
        f c) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq x1 y1
  obtain ⟨s1, g1, k1⟩ := add_eq s0 p1 (by omega)
  obtain ⟨p2, e2, h2⟩ := product_eq x2 y2
  obtain ⟨s2, g2, k2⟩ := add_eq s1 p2 (by omega)
  obtain ⟨p3, e3, h3⟩ := product_eq x3 y3
  obtain ⟨s3, g3, k3⟩ := add_eq s2 p3 (by omega)
  obtain ⟨p4, e4, h4⟩ := product_eq x4 y4
  obtain ⟨s4, g4, k4⟩ := add_eq s3 p4 (by omega)
  obtain ⟨p5, e5, h5⟩ := product_eq x5 y5
  obtain ⟨s5, g5, k5⟩ := add_eq s4 p5 (by omega)
  obtain ⟨p6, e6, h6⟩ := product_eq x6 y6
  obtain ⟨s6, g6, k6⟩ := add_eq s5 p6 (by omega)
  obtain ⟨p7, e7, h7⟩ := product_eq x7 y7
  obtain ⟨s7, g7, k7⟩ := add_eq s6 p7 (by omega)
  obtain ⟨p8, e8, h8⟩ := product_eq x8 y8
  obtain ⟨s8, g8, k8⟩ := add_eq s7 p8 (by omega)
  obtain ⟨p9, e9, h9⟩ := product_eq x9 y9
  obtain ⟨s9, g9, k9⟩ := add_eq s8 p9 (by omega)
  refine ⟨s9, by omega, fun f => ?_⟩
  unfold field.radix25.column
  simp only [index_make10_0, index_make10_1, index_make10_2, index_make10_3, index_make10_4, index_make10_5, index_make10_6, index_make10_7, index_make10_8, index_make10_9,
    e0, e1, g1, e2, g2, e3, g3, e4, g4, e5, g5, e6, g6, e7, g7, e8, g8, e9, g9, bind_ok]

/-- The columns of `mul` stand for the product: `2^255 = 19` folds the high half back. -/
theorem mul_cols25 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (((a0 * b0 + (2 * a1) * (19 * b9) + a2 * (19 * b8) + (2 * a3) * (19 * b7) + a4 * (19 * b6) + (2
      * a5) * (19 * b5) + a6 * (19 * b4) + (2 * a7) * (19 * b3) + a8 * (19 * b2) + (2 * a9) * (19
      * b1)) +
      2 ^ 26 * (a0 * b1 + a1 * b0 + a2 * (19 * b9) + a3 * (19 * b8) + a4 * (19 * b7) + a5 * (19 *
        b6) + a6 * (19 * b5) + a7 * (19 * b4) + a8 * (19 * b3) + a9 * (19 * b2)) +
      2 ^ 51 * (a0 * b2 + (2 * a1) * b1 + a2 * b0 + (2 * a3) * (19 * b9) + a4 * (19 * b8) + (2 *
        a5) * (19 * b7) + a6 * (19 * b6) + (2 * a7) * (19 * b5) + a8 * (19 * b4) + (2 * a9) * (19
        * b3)) +
      2 ^ 77 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (19 * b9) + a5 * (19 * b8) + a6 * (19
        * b7) + a7 * (19 * b6) + a8 * (19 * b5) + a9 * (19 * b4)) +
      2 ^ 102 * (a0 * b4 + (2 * a1) * b3 + a2 * b2 + (2 * a3) * b1 + a4 * b0 + (2 * a5) * (19 *
        b9) + a6 * (19 * b8) + (2 * a7) * (19 * b7) + a8 * (19 * b6) + (2 * a9) * (19 * b5)) +
      2 ^ 128 * (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 + a6 * (19 * b9) + a7 *
        (19 * b8) + a8 * (19 * b7) + a9 * (19 * b6)) +
      2 ^ 153 * (a0 * b6 + (2 * a1) * b5 + a2 * b4 + (2 * a3) * b3 + a4 * b2 + (2 * a5) * b1 + a6
        * b0 + (2 * a7) * (19 * b9) + a8 * (19 * b8) + (2 * a9) * (19 * b7)) +
      2 ^ 179 * (a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0 +
        a8 * (19 * b9) + a9 * (19 * b8)) +
      2 ^ 204 * (a0 * b8 + (2 * a1) * b7 + a2 * b6 + (2 * a3) * b5 + a4 * b4 + (2 * a5) * b3 + a6
        * b2 + (2 * a7) * b1 + a8 * b0 + (2 * a9) * (19 * b9)) +
      2 ^ 230 * (a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3 + a7 * b2 +
        a8 * b1 + a9 * b0) : Nat) : F) =
    ((a0 + 2 ^ 26 * a1 + 2 ^ 51 * a2 + 2 ^ 77 * a3 + 2 ^ 102 * a4 + 2 ^ 128 * a5 + 2 ^ 153 * a6 +
      2 ^ 179 * a7 + 2 ^ 204 * a8 + 2 ^ 230 * a9 : Nat) : F) *
      ((b0 + 2 ^ 26 * b1 + 2 ^ 51 * b2 + 2 ^ 77 * b3 + 2 ^ 102 * b4 + 2 ^ 128 * b5 + 2 ^ 153 * b6
        + 2 ^ 179 * b7 + 2 ^ 204 * b8 + 2 ^ 230 * b9 : Nat) : F) := by
  push_cast
  linear_combination (-((2 * a1 * b9 + a2 * b8 + 2 * a3 * b7 + a4 * b6 + 2 * a5 * b5 + a6 * b4 + 2
    * a7 * b3 + a8 * b2 + 2 * a9 * b1 : F) + 2 ^ 26 * (a2 * b9 + a3 * b8 + a4 * b7 + a5 * b6 + a6
    * b5 + a7 * b4 + a8 * b3 + a9 * b2) + 2 ^ 51 * (2 * a3 * b9 + a4 * b8 + 2 * a5 * b7 + a6 * b6
    + 2 * a7 * b5 + a8 * b4 + 2 * a9 * b3) + 2 ^ 77 * (a4 * b9 + a5 * b8 + a6 * b7 + a7 * b6 + a8
    * b5 + a9 * b4) + 2 ^ 102 * (2 * a5 * b9 + a6 * b8 + 2 * a7 * b7 + a8 * b6 + 2 * a9 * b5) + 2
    ^ 128 * (a6 * b9 + a7 * b8 + a8 * b7 + a9 * b6) + 2 ^ 153 * (2 * a7 * b9 + a8 * b8 + 2 * a9 *
    b7) + 2 ^ 179 * (a8 * b9 + a9 * b8) + 2 ^ 204 * (2 * a9 * b9))) * two_pow_255

/-- `mul`: the carried product of two elements within `3.1` widths. -/
theorem fe_mul_spec (a b : field.FieldElement) (x y : F) (ha : LooseElem a x)
    (hb : LooseElem b y) :
    field.radix25.FieldElement.mul a b ⦃ c => Elem c (x * y) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩ := arr10_cases a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩ := arr10_cases b
  obtain ⟨hla, hra⟩ := ha
  obtain ⟨hlb, hrb⟩ := hb
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := loose_make hla
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := loose_make hlb
  unfold field.radix25.FieldElement.mul
  rw [index_make10_0, bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3,
    bind_ok, index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok,
    index_make10_7, bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok, index_make10_0,
    bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3, bind_ok,
    index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok, index_make10_7,
    bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok]
  obtain ⟨a1_2, g_a1_2, e_a1_2⟩ := scale_eq 2#u32 a1 (by simp; omega)
  rw [g_a1_2, bind_ok]
  have h_a1_2 : a1_2.val ≤ 208037478 := by rw [e_a1_2]; simp; omega
  obtain ⟨a3_2, g_a3_2, e_a3_2⟩ := scale_eq 2#u32 a3 (by simp; omega)
  rw [g_a3_2, bind_ok]
  have h_a3_2 : a3_2.val ≤ 208037478 := by rw [e_a3_2]; simp; omega
  obtain ⟨a5_2, g_a5_2, e_a5_2⟩ := scale_eq 2#u32 a5 (by simp; omega)
  rw [g_a5_2, bind_ok]
  have h_a5_2 : a5_2.val ≤ 208037478 := by rw [e_a5_2]; simp; omega
  obtain ⟨a7_2, g_a7_2, e_a7_2⟩ := scale_eq 2#u32 a7 (by simp; omega)
  rw [g_a7_2, bind_ok]
  have h_a7_2 : a7_2.val ≤ 208037478 := by rw [e_a7_2]; simp; omega
  obtain ⟨a9_2, g_a9_2, e_a9_2⟩ := scale_eq 2#u32 a9 (by simp; omega)
  rw [g_a9_2, bind_ok]
  have h_a9_2 : a9_2.val ≤ 208037478 := by rw [e_a9_2]; simp; omega
  obtain ⟨b1_19, g_b1_19, e_b1_19⟩ := scale_eq 19#u32 b1 (by simp; omega)
  rw [g_b1_19, bind_ok]
  have h_b1_19 : b1_19.val ≤ 1976356041 := by rw [e_b1_19]; simp; omega
  obtain ⟨b2_19, g_b2_19, e_b2_19⟩ := scale_eq 19#u32 b2 (by simp; omega)
  rw [g_b2_19, bind_ok]
  have h_b2_19 : b2_19.val ≤ 3952712082 := by rw [e_b2_19]; simp; omega
  obtain ⟨b3_19, g_b3_19, e_b3_19⟩ := scale_eq 19#u32 b3 (by simp; omega)
  rw [g_b3_19, bind_ok]
  have h_b3_19 : b3_19.val ≤ 1976356041 := by rw [e_b3_19]; simp; omega
  obtain ⟨b4_19, g_b4_19, e_b4_19⟩ := scale_eq 19#u32 b4 (by simp; omega)
  rw [g_b4_19, bind_ok]
  have h_b4_19 : b4_19.val ≤ 3952712082 := by rw [e_b4_19]; simp; omega
  obtain ⟨b5_19, g_b5_19, e_b5_19⟩ := scale_eq 19#u32 b5 (by simp; omega)
  rw [g_b5_19, bind_ok]
  have h_b5_19 : b5_19.val ≤ 1976356041 := by rw [e_b5_19]; simp; omega
  obtain ⟨b6_19, g_b6_19, e_b6_19⟩ := scale_eq 19#u32 b6 (by simp; omega)
  rw [g_b6_19, bind_ok]
  have h_b6_19 : b6_19.val ≤ 3952712082 := by rw [e_b6_19]; simp; omega
  obtain ⟨b7_19, g_b7_19, e_b7_19⟩ := scale_eq 19#u32 b7 (by simp; omega)
  rw [g_b7_19, bind_ok]
  have h_b7_19 : b7_19.val ≤ 1976356041 := by rw [e_b7_19]; simp; omega
  obtain ⟨b8_19, g_b8_19, e_b8_19⟩ := scale_eq 19#u32 b8 (by simp; omega)
  rw [g_b8_19, bind_ok]
  have h_b8_19 : b8_19.val ≤ 3952712082 := by rw [e_b8_19]; simp; omega
  obtain ⟨b9_19, g_b9_19, e_b9_19⟩ := scale_eq 19#u32 b9 (by simp; omega)
  rw [g_b9_19, bind_ok]
  have h_b9_19 : b9_19.val ≤ 1976356041 := by rw [e_b9_19]; simp; omega
  obtain ⟨c0, hc0, f0⟩ := column_eq a0 b0 a1_2 b9_19 a2 b8_19 a3_2 b7_19 a4 b6_19 a5_2 b5_19 a6 b4_19 a7_2 b3_19 a8 b2_19 a9_2 b1_19 (by
    have q0 := Nat.mul_le_mul ha0 hb0
    have q1 := Nat.mul_le_mul h_a1_2 h_b9_19
    have q2 := Nat.mul_le_mul ha2 h_b8_19
    have q3 := Nat.mul_le_mul h_a3_2 h_b7_19
    have q4 := Nat.mul_le_mul ha4 h_b6_19
    have q5 := Nat.mul_le_mul h_a5_2 h_b5_19
    have q6 := Nat.mul_le_mul ha6 h_b4_19
    have q7 := Nat.mul_le_mul h_a7_2 h_b3_19
    have q8 := Nat.mul_le_mul ha8 h_b2_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b1_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f0]; clear f0
  have bc0 : c0.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb0
    have q1 := Nat.mul_le_mul h_a1_2 h_b9_19
    have q2 := Nat.mul_le_mul ha2 h_b8_19
    have q3 := Nat.mul_le_mul h_a3_2 h_b7_19
    have q4 := Nat.mul_le_mul ha4 h_b6_19
    have q5 := Nat.mul_le_mul h_a5_2 h_b5_19
    have q6 := Nat.mul_le_mul ha6 h_b4_19
    have q7 := Nat.mul_le_mul h_a7_2 h_b3_19
    have q8 := Nat.mul_le_mul ha8 h_b2_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b1_19
    clear * - hc0 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c1, hc1, f1⟩ := column_eq a0 b1 a1 b0 a2 b9_19 a3 b8_19 a4 b7_19 a5 b6_19 a6 b5_19 a7 b4_19 a8 b3_19 a9 b2_19 (by
    have q0 := Nat.mul_le_mul ha0 hb1
    have q1 := Nat.mul_le_mul ha1 hb0
    have q2 := Nat.mul_le_mul ha2 h_b9_19
    have q3 := Nat.mul_le_mul ha3 h_b8_19
    have q4 := Nat.mul_le_mul ha4 h_b7_19
    have q5 := Nat.mul_le_mul ha5 h_b6_19
    have q6 := Nat.mul_le_mul ha6 h_b5_19
    have q7 := Nat.mul_le_mul ha7 h_b4_19
    have q8 := Nat.mul_le_mul ha8 h_b3_19
    have q9 := Nat.mul_le_mul ha9 h_b2_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f1]; clear f1
  have bc1 : c1.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb1
    have q1 := Nat.mul_le_mul ha1 hb0
    have q2 := Nat.mul_le_mul ha2 h_b9_19
    have q3 := Nat.mul_le_mul ha3 h_b8_19
    have q4 := Nat.mul_le_mul ha4 h_b7_19
    have q5 := Nat.mul_le_mul ha5 h_b6_19
    have q6 := Nat.mul_le_mul ha6 h_b5_19
    have q7 := Nat.mul_le_mul ha7 h_b4_19
    have q8 := Nat.mul_le_mul ha8 h_b3_19
    have q9 := Nat.mul_le_mul ha9 h_b2_19
    clear * - hc1 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c2, hc2, f2⟩ := column_eq a0 b2 a1_2 b1 a2 b0 a3_2 b9_19 a4 b8_19 a5_2 b7_19 a6 b6_19 a7_2 b5_19 a8 b4_19 a9_2 b3_19 (by
    have q0 := Nat.mul_le_mul ha0 hb2
    have q1 := Nat.mul_le_mul h_a1_2 hb1
    have q2 := Nat.mul_le_mul ha2 hb0
    have q3 := Nat.mul_le_mul h_a3_2 h_b9_19
    have q4 := Nat.mul_le_mul ha4 h_b8_19
    have q5 := Nat.mul_le_mul h_a5_2 h_b7_19
    have q6 := Nat.mul_le_mul ha6 h_b6_19
    have q7 := Nat.mul_le_mul h_a7_2 h_b5_19
    have q8 := Nat.mul_le_mul ha8 h_b4_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b3_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f2]; clear f2
  have bc2 : c2.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb2
    have q1 := Nat.mul_le_mul h_a1_2 hb1
    have q2 := Nat.mul_le_mul ha2 hb0
    have q3 := Nat.mul_le_mul h_a3_2 h_b9_19
    have q4 := Nat.mul_le_mul ha4 h_b8_19
    have q5 := Nat.mul_le_mul h_a5_2 h_b7_19
    have q6 := Nat.mul_le_mul ha6 h_b6_19
    have q7 := Nat.mul_le_mul h_a7_2 h_b5_19
    have q8 := Nat.mul_le_mul ha8 h_b4_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b3_19
    clear * - hc2 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c3, hc3, f3⟩ := column_eq a0 b3 a1 b2 a2 b1 a3 b0 a4 b9_19 a5 b8_19 a6 b7_19 a7 b6_19 a8 b5_19 a9 b4_19 (by
    have q0 := Nat.mul_le_mul ha0 hb3
    have q1 := Nat.mul_le_mul ha1 hb2
    have q2 := Nat.mul_le_mul ha2 hb1
    have q3 := Nat.mul_le_mul ha3 hb0
    have q4 := Nat.mul_le_mul ha4 h_b9_19
    have q5 := Nat.mul_le_mul ha5 h_b8_19
    have q6 := Nat.mul_le_mul ha6 h_b7_19
    have q7 := Nat.mul_le_mul ha7 h_b6_19
    have q8 := Nat.mul_le_mul ha8 h_b5_19
    have q9 := Nat.mul_le_mul ha9 h_b4_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f3]; clear f3
  have bc3 : c3.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb3
    have q1 := Nat.mul_le_mul ha1 hb2
    have q2 := Nat.mul_le_mul ha2 hb1
    have q3 := Nat.mul_le_mul ha3 hb0
    have q4 := Nat.mul_le_mul ha4 h_b9_19
    have q5 := Nat.mul_le_mul ha5 h_b8_19
    have q6 := Nat.mul_le_mul ha6 h_b7_19
    have q7 := Nat.mul_le_mul ha7 h_b6_19
    have q8 := Nat.mul_le_mul ha8 h_b5_19
    have q9 := Nat.mul_le_mul ha9 h_b4_19
    clear * - hc3 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c4, hc4, f4⟩ := column_eq a0 b4 a1_2 b3 a2 b2 a3_2 b1 a4 b0 a5_2 b9_19 a6 b8_19 a7_2 b7_19 a8 b6_19 a9_2 b5_19 (by
    have q0 := Nat.mul_le_mul ha0 hb4
    have q1 := Nat.mul_le_mul h_a1_2 hb3
    have q2 := Nat.mul_le_mul ha2 hb2
    have q3 := Nat.mul_le_mul h_a3_2 hb1
    have q4 := Nat.mul_le_mul ha4 hb0
    have q5 := Nat.mul_le_mul h_a5_2 h_b9_19
    have q6 := Nat.mul_le_mul ha6 h_b8_19
    have q7 := Nat.mul_le_mul h_a7_2 h_b7_19
    have q8 := Nat.mul_le_mul ha8 h_b6_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b5_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f4]; clear f4
  have bc4 : c4.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb4
    have q1 := Nat.mul_le_mul h_a1_2 hb3
    have q2 := Nat.mul_le_mul ha2 hb2
    have q3 := Nat.mul_le_mul h_a3_2 hb1
    have q4 := Nat.mul_le_mul ha4 hb0
    have q5 := Nat.mul_le_mul h_a5_2 h_b9_19
    have q6 := Nat.mul_le_mul ha6 h_b8_19
    have q7 := Nat.mul_le_mul h_a7_2 h_b7_19
    have q8 := Nat.mul_le_mul ha8 h_b6_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b5_19
    clear * - hc4 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c5, hc5, f5⟩ := column_eq a0 b5 a1 b4 a2 b3 a3 b2 a4 b1 a5 b0 a6 b9_19 a7 b8_19 a8 b7_19 a9 b6_19 (by
    have q0 := Nat.mul_le_mul ha0 hb5
    have q1 := Nat.mul_le_mul ha1 hb4
    have q2 := Nat.mul_le_mul ha2 hb3
    have q3 := Nat.mul_le_mul ha3 hb2
    have q4 := Nat.mul_le_mul ha4 hb1
    have q5 := Nat.mul_le_mul ha5 hb0
    have q6 := Nat.mul_le_mul ha6 h_b9_19
    have q7 := Nat.mul_le_mul ha7 h_b8_19
    have q8 := Nat.mul_le_mul ha8 h_b7_19
    have q9 := Nat.mul_le_mul ha9 h_b6_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f5]; clear f5
  have bc5 : c5.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb5
    have q1 := Nat.mul_le_mul ha1 hb4
    have q2 := Nat.mul_le_mul ha2 hb3
    have q3 := Nat.mul_le_mul ha3 hb2
    have q4 := Nat.mul_le_mul ha4 hb1
    have q5 := Nat.mul_le_mul ha5 hb0
    have q6 := Nat.mul_le_mul ha6 h_b9_19
    have q7 := Nat.mul_le_mul ha7 h_b8_19
    have q8 := Nat.mul_le_mul ha8 h_b7_19
    have q9 := Nat.mul_le_mul ha9 h_b6_19
    clear * - hc5 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c6, hc6, f6⟩ := column_eq a0 b6 a1_2 b5 a2 b4 a3_2 b3 a4 b2 a5_2 b1 a6 b0 a7_2 b9_19 a8 b8_19 a9_2 b7_19 (by
    have q0 := Nat.mul_le_mul ha0 hb6
    have q1 := Nat.mul_le_mul h_a1_2 hb5
    have q2 := Nat.mul_le_mul ha2 hb4
    have q3 := Nat.mul_le_mul h_a3_2 hb3
    have q4 := Nat.mul_le_mul ha4 hb2
    have q5 := Nat.mul_le_mul h_a5_2 hb1
    have q6 := Nat.mul_le_mul ha6 hb0
    have q7 := Nat.mul_le_mul h_a7_2 h_b9_19
    have q8 := Nat.mul_le_mul ha8 h_b8_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b7_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f6]; clear f6
  have bc6 : c6.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb6
    have q1 := Nat.mul_le_mul h_a1_2 hb5
    have q2 := Nat.mul_le_mul ha2 hb4
    have q3 := Nat.mul_le_mul h_a3_2 hb3
    have q4 := Nat.mul_le_mul ha4 hb2
    have q5 := Nat.mul_le_mul h_a5_2 hb1
    have q6 := Nat.mul_le_mul ha6 hb0
    have q7 := Nat.mul_le_mul h_a7_2 h_b9_19
    have q8 := Nat.mul_le_mul ha8 h_b8_19
    have q9 := Nat.mul_le_mul h_a9_2 h_b7_19
    clear * - hc6 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c7, hc7, f7⟩ := column_eq a0 b7 a1 b6 a2 b5 a3 b4 a4 b3 a5 b2 a6 b1 a7 b0 a8 b9_19 a9 b8_19 (by
    have q0 := Nat.mul_le_mul ha0 hb7
    have q1 := Nat.mul_le_mul ha1 hb6
    have q2 := Nat.mul_le_mul ha2 hb5
    have q3 := Nat.mul_le_mul ha3 hb4
    have q4 := Nat.mul_le_mul ha4 hb3
    have q5 := Nat.mul_le_mul ha5 hb2
    have q6 := Nat.mul_le_mul ha6 hb1
    have q7 := Nat.mul_le_mul ha7 hb0
    have q8 := Nat.mul_le_mul ha8 h_b9_19
    have q9 := Nat.mul_le_mul ha9 h_b8_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f7]; clear f7
  have bc7 : c7.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb7
    have q1 := Nat.mul_le_mul ha1 hb6
    have q2 := Nat.mul_le_mul ha2 hb5
    have q3 := Nat.mul_le_mul ha3 hb4
    have q4 := Nat.mul_le_mul ha4 hb3
    have q5 := Nat.mul_le_mul ha5 hb2
    have q6 := Nat.mul_le_mul ha6 hb1
    have q7 := Nat.mul_le_mul ha7 hb0
    have q8 := Nat.mul_le_mul ha8 h_b9_19
    have q9 := Nat.mul_le_mul ha9 h_b8_19
    clear * - hc7 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c8, hc8, f8⟩ := column_eq a0 b8 a1_2 b7 a2 b6 a3_2 b5 a4 b4 a5_2 b3 a6 b2 a7_2 b1 a8 b0 a9_2 b9_19 (by
    have q0 := Nat.mul_le_mul ha0 hb8
    have q1 := Nat.mul_le_mul h_a1_2 hb7
    have q2 := Nat.mul_le_mul ha2 hb6
    have q3 := Nat.mul_le_mul h_a3_2 hb5
    have q4 := Nat.mul_le_mul ha4 hb4
    have q5 := Nat.mul_le_mul h_a5_2 hb3
    have q6 := Nat.mul_le_mul ha6 hb2
    have q7 := Nat.mul_le_mul h_a7_2 hb1
    have q8 := Nat.mul_le_mul ha8 hb0
    have q9 := Nat.mul_le_mul h_a9_2 h_b9_19
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f8]; clear f8
  have bc8 : c8.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb8
    have q1 := Nat.mul_le_mul h_a1_2 hb7
    have q2 := Nat.mul_le_mul ha2 hb6
    have q3 := Nat.mul_le_mul h_a3_2 hb5
    have q4 := Nat.mul_le_mul ha4 hb4
    have q5 := Nat.mul_le_mul h_a5_2 hb3
    have q6 := Nat.mul_le_mul ha6 hb2
    have q7 := Nat.mul_le_mul h_a7_2 hb1
    have q8 := Nat.mul_le_mul ha8 hb0
    have q9 := Nat.mul_le_mul h_a9_2 h_b9_19
    clear * - hc8 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  obtain ⟨c9, hc9, f9⟩ := column_eq a0 b9 a1 b8 a2 b7 a3 b6 a4 b5 a5 b4 a6 b3 a7 b2 a8 b1 a9 b0 (by
    have q0 := Nat.mul_le_mul ha0 hb9
    have q1 := Nat.mul_le_mul ha1 hb8
    have q2 := Nat.mul_le_mul ha2 hb7
    have q3 := Nat.mul_le_mul ha3 hb6
    have q4 := Nat.mul_le_mul ha4 hb5
    have q5 := Nat.mul_le_mul ha5 hb4
    have q6 := Nat.mul_le_mul ha6 hb3
    have q7 := Nat.mul_le_mul ha7 hb2
    have q8 := Nat.mul_le_mul ha8 hb1
    have q9 := Nat.mul_le_mul ha9 hb0
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega)
  rw [f9]; clear f9
  have bc9 : c9.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 hb9
    have q1 := Nat.mul_le_mul ha1 hb8
    have q2 := Nat.mul_le_mul ha2 hb7
    have q3 := Nat.mul_le_mul ha3 hb6
    have q4 := Nat.mul_le_mul ha4 hb5
    have q5 := Nat.mul_le_mul ha5 hb4
    have q6 := Nat.mul_le_mul ha6 hb3
    have q7 := Nat.mul_le_mul ha7 hb2
    have q8 := Nat.mul_le_mul ha8 hb1
    have q9 := Nat.mul_le_mul ha9 hb0
    clear * - hc9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  apply WP.spec_mono (carry_spec25 _ (by
    intro k hk
    interval_cases k <;> assumption))
  rintro r ⟨hr, hv⟩
  refine ⟨hr, ?_⟩
  unfold Repr at hv hra hrb ⊢
  rw [hv, ← hra, ← hrb, val25_make, val25_make, ← mul_cols25, digits_col]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, e_a1_2, e_a3_2, e_a5_2, e_a7_2,
      e_a9_2, e_b1_19, e_b2_19, e_b3_19, e_b4_19, e_b5_19, e_b6_19, e_b7_19, e_b8_19, e_b9_19,
      scale_two, scale_19]

/-- The columns of `square` stand for the square: `2^255 = 19` folds the high half back. -/
theorem sq_cols25 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) :
    (((a0 * a0 + (2 * a1) * (38 * a9) + (2 * a2) * (19 * a8) + (2 * a3) * (38 * a7) + (2 * a4) * (19
      * a6) + (2 * a5) * (19 * a5)) +
      2 ^ 26 * ((2 * a0) * a1 + (2 * a2) * (19 * a9) + (2 * a3) * (19 * a8) + (2 * a4) * (19 * a7)
        + (2 * a5) * (19 * a6)) +
      2 ^ 51 * ((2 * a0) * a2 + (2 * a1) * a1 + (2 * a3) * (38 * a9) + (2 * a4) * (19 * a8) + (2 *
        a5) * (38 * a7) + a6 * (19 * a6)) +
      2 ^ 77 * ((2 * a0) * a3 + (2 * a1) * a2 + (2 * a4) * (19 * a9) + (2 * a5) * (19 * a8) + (2 *
        a6) * (19 * a7)) +
      2 ^ 102 * ((2 * a0) * a4 + (2 * a1) * (2 * a3) + a2 * a2 + (2 * a5) * (38 * a9) + (2 * a6) *
        (19 * a8) + (2 * a7) * (19 * a7)) +
      2 ^ 128 * ((2 * a0) * a5 + (2 * a1) * a4 + (2 * a2) * a3 + (2 * a6) * (19 * a9) + (2 * a7) *
        (19 * a8)) +
      2 ^ 153 * ((2 * a0) * a6 + (2 * a1) * (2 * a5) + (2 * a2) * a4 + (2 * a3) * a3 + (2 * a7) *
        (38 * a9) + a8 * (19 * a8)) +
      2 ^ 179 * ((2 * a0) * a7 + (2 * a1) * a6 + (2 * a2) * a5 + (2 * a3) * a4 + (2 * a8) * (19 *
        a9)) +
      2 ^ 204 * ((2 * a0) * a8 + (2 * a1) * (2 * a7) + (2 * a2) * a6 + (2 * a3) * (2 * a5) + a4 *
        a4 + (2 * a9) * (19 * a9)) +
      2 ^ 230 * ((2 * a0) * a9 + (2 * a1) * a8 + (2 * a2) * a7 + (2 * a3) * a6 + (2 * a4) * a5) : Nat) : F) =
    ((a0 + 2 ^ 26 * a1 + 2 ^ 51 * a2 + 2 ^ 77 * a3 + 2 ^ 102 * a4 + 2 ^ 128 * a5 + 2 ^ 153 * a6 +
      2 ^ 179 * a7 + 2 ^ 204 * a8 + 2 ^ 230 * a9 : Nat) : F) ^ 2 := by
  push_cast
  linear_combination (-((4 * a1 * a9 + 2 * a2 * a8 + 4 * a3 * a7 + 2 * a4 * a6 + 2 * a5 * a5 : F)
    + 2 ^ 26 * (2 * a2 * a9 + 2 * a3 * a8 + 2 * a4 * a7 + 2 * a5 * a6) + 2 ^ 51 * (4 * a3 * a9 + 2
    * a4 * a8 + 4 * a5 * a7 + a6 * a6) + 2 ^ 77 * (2 * a4 * a9 + 2 * a5 * a8 + 2 * a6 * a7) + 2 ^
    102 * (4 * a5 * a9 + 2 * a6 * a8 + 2 * a7 * a7) + 2 ^ 128 * (2 * a6 * a9 + 2 * a7 * a8) + 2 ^
    153 * (4 * a7 * a9 + a8 * a8) + 2 ^ 179 * (2 * a8 * a9) + 2 ^ 204 * (2 * a9 * a9))) *
    two_pow_255

/-- `square`: the carried square of an element within `3.1` widths. -/
theorem fe_square_spec (a : field.FieldElement) (x : F) (ha : LooseElem a x) :
    field.radix25.FieldElement.square a ⦃ c => Elem c (x ^ 2) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩ := arr10_cases a
  obtain ⟨hla, hra⟩ := ha
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := loose_make hla
  unfold field.radix25.FieldElement.square
  rw [index_make10_0, bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3,
    bind_ok, index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok,
    index_make10_7, bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok]
  obtain ⟨a0_2, g_a0_2, e_a0_2⟩ := scale_eq 2#u32 a0 (by simp; omega)
  rw [g_a0_2, bind_ok]
  have h_a0_2 : a0_2.val ≤ 416074956 := by rw [e_a0_2]; simp; omega
  obtain ⟨a1_2, g_a1_2, e_a1_2⟩ := scale_eq 2#u32 a1 (by simp; omega)
  rw [g_a1_2, bind_ok]
  have h_a1_2 : a1_2.val ≤ 208037478 := by rw [e_a1_2]; simp; omega
  obtain ⟨a2_2, g_a2_2, e_a2_2⟩ := scale_eq 2#u32 a2 (by simp; omega)
  rw [g_a2_2, bind_ok]
  have h_a2_2 : a2_2.val ≤ 416074956 := by rw [e_a2_2]; simp; omega
  obtain ⟨a3_2, g_a3_2, e_a3_2⟩ := scale_eq 2#u32 a3 (by simp; omega)
  rw [g_a3_2, bind_ok]
  have h_a3_2 : a3_2.val ≤ 208037478 := by rw [e_a3_2]; simp; omega
  obtain ⟨a4_2, g_a4_2, e_a4_2⟩ := scale_eq 2#u32 a4 (by simp; omega)
  rw [g_a4_2, bind_ok]
  have h_a4_2 : a4_2.val ≤ 416074956 := by rw [e_a4_2]; simp; omega
  obtain ⟨a5_2, g_a5_2, e_a5_2⟩ := scale_eq 2#u32 a5 (by simp; omega)
  rw [g_a5_2, bind_ok]
  have h_a5_2 : a5_2.val ≤ 208037478 := by rw [e_a5_2]; simp; omega
  obtain ⟨a6_2, g_a6_2, e_a6_2⟩ := scale_eq 2#u32 a6 (by simp; omega)
  rw [g_a6_2, bind_ok]
  have h_a6_2 : a6_2.val ≤ 416074956 := by rw [e_a6_2]; simp; omega
  obtain ⟨a7_2, g_a7_2, e_a7_2⟩ := scale_eq 2#u32 a7 (by simp; omega)
  rw [g_a7_2, bind_ok]
  have h_a7_2 : a7_2.val ≤ 208037478 := by rw [e_a7_2]; simp; omega
  obtain ⟨a8_2, g_a8_2, e_a8_2⟩ := scale_eq 2#u32 a8 (by simp; omega)
  rw [g_a8_2, bind_ok]
  have h_a8_2 : a8_2.val ≤ 416074956 := by rw [e_a8_2]; simp; omega
  obtain ⟨a9_2, g_a9_2, e_a9_2⟩ := scale_eq 2#u32 a9 (by simp; omega)
  rw [g_a9_2, bind_ok]
  have h_a9_2 : a9_2.val ≤ 208037478 := by rw [e_a9_2]; simp; omega
  obtain ⟨a5_19, g_a5_19, e_a5_19⟩ := scale_eq 19#u32 a5 (by simp; omega)
  rw [g_a5_19, bind_ok]
  have h_a5_19 : a5_19.val ≤ 1976356041 := by rw [e_a5_19]; simp; omega
  obtain ⟨a6_19, g_a6_19, e_a6_19⟩ := scale_eq 19#u32 a6 (by simp; omega)
  rw [g_a6_19, bind_ok]
  have h_a6_19 : a6_19.val ≤ 3952712082 := by rw [e_a6_19]; simp; omega
  obtain ⟨a7_19, g_a7_19, e_a7_19⟩ := scale_eq 19#u32 a7 (by simp; omega)
  rw [g_a7_19, bind_ok]
  have h_a7_19 : a7_19.val ≤ 1976356041 := by rw [e_a7_19]; simp; omega
  obtain ⟨a8_19, g_a8_19, e_a8_19⟩ := scale_eq 19#u32 a8 (by simp; omega)
  rw [g_a8_19, bind_ok]
  have h_a8_19 : a8_19.val ≤ 3952712082 := by rw [e_a8_19]; simp; omega
  obtain ⟨a9_19, g_a9_19, e_a9_19⟩ := scale_eq 19#u32 a9 (by simp; omega)
  rw [g_a9_19, bind_ok]
  have h_a9_19 : a9_19.val ≤ 1976356041 := by rw [e_a9_19]; simp; omega
  obtain ⟨a7_38, g_a7_38, e_a7_38⟩ := scale_eq 38#u32 a7 (by simp; omega)
  rw [g_a7_38, bind_ok]
  have h_a7_38 : a7_38.val ≤ 3952712082 := by rw [e_a7_38]; simp; omega
  obtain ⟨a9_38, g_a9_38, e_a9_38⟩ := scale_eq 38#u32 a9 (by simp; omega)
  rw [g_a9_38, bind_ok]
  have h_a9_38 : a9_38.val ≤ 3952712082 := by rw [e_a9_38]; simp; omega
  obtain ⟨c0, hc0, f0⟩ := col6 a0 a0 a1_2 a9_38 a2_2 a8_19 a3_2 a7_38 a4_2 a6_19 a5_2 a5_19 (by
    have q0 := Nat.mul_le_mul ha0 ha0
    have q1 := Nat.mul_le_mul h_a1_2 h_a9_38
    have q2 := Nat.mul_le_mul h_a2_2 h_a8_19
    have q3 := Nat.mul_le_mul h_a3_2 h_a7_38
    have q4 := Nat.mul_le_mul h_a4_2 h_a6_19
    have q5 := Nat.mul_le_mul h_a5_2 h_a5_19
    clear * - q0 q1 q2 q3 q4 q5; omega)
  rw [f0]; clear f0
  have bc0 : c0.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 ha0
    have q1 := Nat.mul_le_mul h_a1_2 h_a9_38
    have q2 := Nat.mul_le_mul h_a2_2 h_a8_19
    have q3 := Nat.mul_le_mul h_a3_2 h_a7_38
    have q4 := Nat.mul_le_mul h_a4_2 h_a6_19
    have q5 := Nat.mul_le_mul h_a5_2 h_a5_19
    clear * - hc0 q0 q1 q2 q3 q4 q5; omega
  obtain ⟨c1, hc1, f1⟩ := col5 a0_2 a1 a2_2 a9_19 a3_2 a8_19 a4_2 a7_19 a5_2 a6_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha1
    have q1 := Nat.mul_le_mul h_a2_2 h_a9_19
    have q2 := Nat.mul_le_mul h_a3_2 h_a8_19
    have q3 := Nat.mul_le_mul h_a4_2 h_a7_19
    have q4 := Nat.mul_le_mul h_a5_2 h_a6_19
    clear * - q0 q1 q2 q3 q4; omega)
  rw [f1]; clear f1
  have bc1 : c1.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha1
    have q1 := Nat.mul_le_mul h_a2_2 h_a9_19
    have q2 := Nat.mul_le_mul h_a3_2 h_a8_19
    have q3 := Nat.mul_le_mul h_a4_2 h_a7_19
    have q4 := Nat.mul_le_mul h_a5_2 h_a6_19
    clear * - hc1 q0 q1 q2 q3 q4; omega
  obtain ⟨c2, hc2, f2⟩ := col6 a0_2 a2 a1_2 a1 a3_2 a9_38 a4_2 a8_19 a5_2 a7_38 a6 a6_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha2
    have q1 := Nat.mul_le_mul h_a1_2 ha1
    have q2 := Nat.mul_le_mul h_a3_2 h_a9_38
    have q3 := Nat.mul_le_mul h_a4_2 h_a8_19
    have q4 := Nat.mul_le_mul h_a5_2 h_a7_38
    have q5 := Nat.mul_le_mul ha6 h_a6_19
    clear * - q0 q1 q2 q3 q4 q5; omega)
  rw [f2]; clear f2
  have bc2 : c2.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha2
    have q1 := Nat.mul_le_mul h_a1_2 ha1
    have q2 := Nat.mul_le_mul h_a3_2 h_a9_38
    have q3 := Nat.mul_le_mul h_a4_2 h_a8_19
    have q4 := Nat.mul_le_mul h_a5_2 h_a7_38
    have q5 := Nat.mul_le_mul ha6 h_a6_19
    clear * - hc2 q0 q1 q2 q3 q4 q5; omega
  obtain ⟨c3, hc3, f3⟩ := col5 a0_2 a3 a1_2 a2 a4_2 a9_19 a5_2 a8_19 a6_2 a7_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha3
    have q1 := Nat.mul_le_mul h_a1_2 ha2
    have q2 := Nat.mul_le_mul h_a4_2 h_a9_19
    have q3 := Nat.mul_le_mul h_a5_2 h_a8_19
    have q4 := Nat.mul_le_mul h_a6_2 h_a7_19
    clear * - q0 q1 q2 q3 q4; omega)
  rw [f3]; clear f3
  have bc3 : c3.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha3
    have q1 := Nat.mul_le_mul h_a1_2 ha2
    have q2 := Nat.mul_le_mul h_a4_2 h_a9_19
    have q3 := Nat.mul_le_mul h_a5_2 h_a8_19
    have q4 := Nat.mul_le_mul h_a6_2 h_a7_19
    clear * - hc3 q0 q1 q2 q3 q4; omega
  obtain ⟨c4, hc4, f4⟩ := col6 a0_2 a4 a1_2 a3_2 a2 a2 a5_2 a9_38 a6_2 a8_19 a7_2 a7_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha4
    have q1 := Nat.mul_le_mul h_a1_2 h_a3_2
    have q2 := Nat.mul_le_mul ha2 ha2
    have q3 := Nat.mul_le_mul h_a5_2 h_a9_38
    have q4 := Nat.mul_le_mul h_a6_2 h_a8_19
    have q5 := Nat.mul_le_mul h_a7_2 h_a7_19
    clear * - q0 q1 q2 q3 q4 q5; omega)
  rw [f4]; clear f4
  have bc4 : c4.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha4
    have q1 := Nat.mul_le_mul h_a1_2 h_a3_2
    have q2 := Nat.mul_le_mul ha2 ha2
    have q3 := Nat.mul_le_mul h_a5_2 h_a9_38
    have q4 := Nat.mul_le_mul h_a6_2 h_a8_19
    have q5 := Nat.mul_le_mul h_a7_2 h_a7_19
    clear * - hc4 q0 q1 q2 q3 q4 q5; omega
  obtain ⟨c5, hc5, f5⟩ := col5 a0_2 a5 a1_2 a4 a2_2 a3 a6_2 a9_19 a7_2 a8_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha5
    have q1 := Nat.mul_le_mul h_a1_2 ha4
    have q2 := Nat.mul_le_mul h_a2_2 ha3
    have q3 := Nat.mul_le_mul h_a6_2 h_a9_19
    have q4 := Nat.mul_le_mul h_a7_2 h_a8_19
    clear * - q0 q1 q2 q3 q4; omega)
  rw [f5]; clear f5
  have bc5 : c5.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha5
    have q1 := Nat.mul_le_mul h_a1_2 ha4
    have q2 := Nat.mul_le_mul h_a2_2 ha3
    have q3 := Nat.mul_le_mul h_a6_2 h_a9_19
    have q4 := Nat.mul_le_mul h_a7_2 h_a8_19
    clear * - hc5 q0 q1 q2 q3 q4; omega
  obtain ⟨c6, hc6, f6⟩ := col6 a0_2 a6 a1_2 a5_2 a2_2 a4 a3_2 a3 a7_2 a9_38 a8 a8_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha6
    have q1 := Nat.mul_le_mul h_a1_2 h_a5_2
    have q2 := Nat.mul_le_mul h_a2_2 ha4
    have q3 := Nat.mul_le_mul h_a3_2 ha3
    have q4 := Nat.mul_le_mul h_a7_2 h_a9_38
    have q5 := Nat.mul_le_mul ha8 h_a8_19
    clear * - q0 q1 q2 q3 q4 q5; omega)
  rw [f6]; clear f6
  have bc6 : c6.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha6
    have q1 := Nat.mul_le_mul h_a1_2 h_a5_2
    have q2 := Nat.mul_le_mul h_a2_2 ha4
    have q3 := Nat.mul_le_mul h_a3_2 ha3
    have q4 := Nat.mul_le_mul h_a7_2 h_a9_38
    have q5 := Nat.mul_le_mul ha8 h_a8_19
    clear * - hc6 q0 q1 q2 q3 q4 q5; omega
  obtain ⟨c7, hc7, f7⟩ := col5 a0_2 a7 a1_2 a6 a2_2 a5 a3_2 a4 a8_2 a9_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha7
    have q1 := Nat.mul_le_mul h_a1_2 ha6
    have q2 := Nat.mul_le_mul h_a2_2 ha5
    have q3 := Nat.mul_le_mul h_a3_2 ha4
    have q4 := Nat.mul_le_mul h_a8_2 h_a9_19
    clear * - q0 q1 q2 q3 q4; omega)
  rw [f7]; clear f7
  have bc7 : c7.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha7
    have q1 := Nat.mul_le_mul h_a1_2 ha6
    have q2 := Nat.mul_le_mul h_a2_2 ha5
    have q3 := Nat.mul_le_mul h_a3_2 ha4
    have q4 := Nat.mul_le_mul h_a8_2 h_a9_19
    clear * - hc7 q0 q1 q2 q3 q4; omega
  obtain ⟨c8, hc8, f8⟩ := col6 a0_2 a8 a1_2 a7_2 a2_2 a6 a3_2 a5_2 a4 a4 a9_2 a9_19 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha8
    have q1 := Nat.mul_le_mul h_a1_2 h_a7_2
    have q2 := Nat.mul_le_mul h_a2_2 ha6
    have q3 := Nat.mul_le_mul h_a3_2 h_a5_2
    have q4 := Nat.mul_le_mul ha4 ha4
    have q5 := Nat.mul_le_mul h_a9_2 h_a9_19
    clear * - q0 q1 q2 q3 q4 q5; omega)
  rw [f8]; clear f8
  have bc8 : c8.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha8
    have q1 := Nat.mul_le_mul h_a1_2 h_a7_2
    have q2 := Nat.mul_le_mul h_a2_2 ha6
    have q3 := Nat.mul_le_mul h_a3_2 h_a5_2
    have q4 := Nat.mul_le_mul ha4 ha4
    have q5 := Nat.mul_le_mul h_a9_2 h_a9_19
    clear * - hc8 q0 q1 q2 q3 q4 q5; omega
  obtain ⟨c9, hc9, f9⟩ := col5 a0_2 a9 a1_2 a8 a2_2 a7 a3_2 a6 a4_2 a5 (by
    have q0 := Nat.mul_le_mul h_a0_2 ha9
    have q1 := Nat.mul_le_mul h_a1_2 ha8
    have q2 := Nat.mul_le_mul h_a2_2 ha7
    have q3 := Nat.mul_le_mul h_a3_2 ha6
    have q4 := Nat.mul_le_mul h_a4_2 ha5
    clear * - q0 q1 q2 q3 q4; omega)
  rw [f9]; clear f9
  have bc9 : c9.val < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha9
    have q1 := Nat.mul_le_mul h_a1_2 ha8
    have q2 := Nat.mul_le_mul h_a2_2 ha7
    have q3 := Nat.mul_le_mul h_a3_2 ha6
    have q4 := Nat.mul_le_mul h_a4_2 ha5
    clear * - hc9 q0 q1 q2 q3 q4; omega
  apply WP.spec_mono (carry_spec25 _ (by
    intro k hk
    interval_cases k <;> assumption))
  rintro r ⟨hr, hv⟩
  refine ⟨hr, ?_⟩
  unfold Repr at hv hra ⊢
  rw [hv, ← hra, val25_make, ← sq_cols25, digits_col]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, e_a0_2, e_a1_2, e_a2_2, e_a3_2,
      e_a4_2, e_a5_2, e_a6_2, e_a7_2, e_a8_2, e_a9_2, e_a5_19, e_a6_19, e_a7_19, e_a8_19, e_a9_19,
      e_a7_38, e_a9_38, scale_two, scale_19, scale_38]

/-! ## `mul_a24` -/

theorem mul_a24_loop_spec (a : field.FieldElement) (z : Array Std.U64 10#usize)
    (i : Std.Usize) (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val, (z.val.getD k 0#u64).val = limb a k * 121665) :
    field.radix25.FieldElement.mul_a24_loop a z i ⦃ z =>
      ∀ k < 10, col z k = limb a k * 121665 ⦄ := by
  unfold field.radix25.FieldElement.mul_a24_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × Array Std.U64 10#usize × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.1 = a ∧ x.2.2.val ≤ 10 ∧
      ∀ k < x.2.2.val, (x.2.1.val.getD k 0#u64).val = limb a k * 121665)
  · rintro ⟨a', z, i⟩ ⟨ha', hi, hinv⟩
    simp only at ha' hi hinv ⊢
    subst ha'
    unfold field.radix25.FieldElement.mul_a24_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      have ex : x.val = limb a' i.val := by rw [hx]; rfl
      obtain ⟨s, es, hs⟩ := product_eq x 121665#u32
      rw [es, bind_ok]
      step as ⟨z', hz⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step z z' i i' s 0#u64 (fun k v => v.val = limb a' k * 121665)
        (by simpa using hi10) hz hi' hinv (by rw [hs, ex]; rfl)
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨rfl, hi, hinv⟩

theorem digits_mul (f g : Nat → Nat) (m : Nat) (e : ∀ k < 10, g k = f k * m) :
    digits g = m * digits f := by
  rw [digits_congr e]
  simp only [digits]
  ring

/-- `mul_a24`: the carried product by `a24 = 121665` of an element within `3.1` widths. -/
theorem fe_mul_a24_spec (a : field.FieldElement) (x : F) (ha : LooseElem a x) :
    field.radix25.FieldElement.mul_a24 a ⦃ c => Elem c (121665 * x) ⦄ := by
  obtain ⟨hla, hra⟩ := ha
  unfold field.radix25.FieldElement.mul_a24
  step with mul_a24_loop_spec a _ 0#usize (by simp) (fun k hk => absurd hk (by simp))
    as ⟨z, hz⟩
  apply WP.spec_mono (carry_spec25 z (fun k hk => by
    have := hla k hk; have := wid_two k; rw [hz k hk]; omega))
  rintro r ⟨hr, hv⟩
  refine ⟨hr, ?_⟩
  unfold Repr at hv hra ⊢
  rw [hv, ← hra, digits_mul _ _ _ hz, Nat.cast_mul]; rfl

/-! ## Selection and swapping -/

/-- A 32-bit mask word: all zeros or all ones. -/
def IsMask32 (c : Std.U32) : Prop := c.val = 0 ∨ c.val = 2 ^ 32 - 1

theorem select_word32 (a b c : Std.U32) (hc : IsMask32 c) :
    a ^^^ (c &&& (a ^^^ b)) = if c.val = 0 then a else b := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_xor, UScalar.val_and, UScalar.val_xor]
  rcases hc with h | h
  · simp [h]
  · have hx : a.val ^^^ b.val < 2 ^ 32 := Nat.xor_lt_two_pow (u32_lt a) (u32_lt b)
    rw [h, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx, ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor]
    simp

theorem swap_word32 (a b c : Std.U32) (hc : IsMask32 c) :
    b ^^^ (c &&& (a ^^^ b)) = if c.val = 0 then b else a := by
  have : a ^^^ b = b ^^^ a := UScalar.eq_of_val_eq (by rw [UScalar.val_xor, UScalar.val_xor,
    Nat.xor_comm])
  rw [this]
  exact select_word32 b a c hc

theorem select_loop_spec (a b : field.FieldElement) (mask : Std.U32) (hm : IsMask32 mask)
    (out : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ 10)
    (hinv : ∀ k < i.val,
      out.val.getD k 0#u32 = if mask.val = 0 then a.val.getD k 0#u32 else b.val.getD k 0#u32) :
    field.radix25.FieldElement.select_loop a b mask out i ⦃ r =>
      r = if mask.val = 0 then a else b ⦄ := by
  unfold field.radix25.FieldElement.select_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Array Std.U32 10#usize × Std.Usize) =>
      10 - x.2.2.2.val)
    (fun x => x.1 = a ∧ x.2.1 = b ∧ x.2.2.2.val ≤ 10 ∧ ∀ k < x.2.2.2.val,
      x.2.2.1.val.getD k 0#u32 =
        if mask.val = 0 then a.val.getD k 0#u32 else b.val.getD k 0#u32)
  · rintro ⟨a', b', out, i⟩ ⟨ha', hb', hi, hinv⟩
    simp only at ha' hb' hi hinv ⊢
    subst ha' hb'
    unfold field.radix25.FieldElement.select_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with index_getD b' i 0#u32 (by simpa using hi10) as ⟨y, hy⟩
      simp only [lift, bind_ok]
      rw [select_word32 x y mask hm, hx, hy]
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      exact fill_step out out' i i' _ 0#u32
        (fun k v => v = if mask.val = 0 then a'.val.getD k 0#u32 else b'.val.getD k 0#u32)
        (by simpa using hi10) ho hi' hinv rfl
    · simp only [WP.spec_ok]
      apply arr_eq_of_getD _ _ 0#u32
      intro k hk
      rw [hinv k (by scalar_tac)]
      split <;> rfl
  · exact ⟨rfl, rfl, hi, hinv⟩

theorem cast_mask (c : Std.U64) (hc : _root_.ecc_field.IsMask c) :
    IsMask32 (UScalar.cast .U32 c) ∧ ((UScalar.cast .U32 c).val = 0 ↔ c.val = 0) := by
  have e : (UScalar.cast .U32 c).val = c.val % 2 ^ 32 := by simp [UScalar.cast_val_eq]
  unfold IsMask32
  rcases hc with h | h <;> rw [e, h] <;> norm_num

/-- `select`: `a` for a clear choice and `b` for a set one, as arrays. -/
theorem fe_select_spec (a b : field.FieldElement) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    field.radix25.FieldElement.select a b c ⦃ r => r = if c.val = 0 then a else b ⦄ := by
  unfold field.radix25.FieldElement.select _root_.ct_choice.choice.Choice.mask
  simp only [lift, bind_ok]
  obtain ⟨hm, hz⟩ := cast_mask c hc
  step with select_loop_spec a b _ hm _ 0#usize (by simp) (fun k hk => absurd hk (by simp))
    as ⟨r, hr⟩
  rw [hr]
  simp only [hz]

theorem swap_loop_spec (a b : field.FieldElement) (mask : Std.U32) (hm : IsMask32 mask) :
    field.radix25.FieldElement.swap_loop a b mask 0#usize ⦃ r =>
      r = if mask.val = 0 then (a, b) else (b, a) ⦄ := by
  unfold field.radix25.FieldElement.swap_loop
  apply loop.spec_decr_nat
    (fun (x : field.FieldElement × field.FieldElement × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.2.2.val ≤ 10 ∧ ∀ k < 10,
      x.1.val.getD k 0#u32 =
        (if k < x.2.2.val then (if mask.val = 0 then a else b) else a).val.getD k 0#u32 ∧
      x.2.1.val.getD k 0#u32 =
        (if k < x.2.2.val then (if mask.val = 0 then b else a) else b).val.getD k 0#u32)
  · rintro ⟨a', b', i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.radix25.FieldElement.swap_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD a' i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      step with index_getD b' i 0#u32 (by simpa using hi10) as ⟨y, hy⟩
      have gx : x = a.val.getD i.val 0#u32 := by
        have := (hinv i.val hi10).1; rw [hx]; simpa using this
      have gy : y = b.val.getD i.val 0#u32 := by
        have := (hinv i.val hi10).2; rw [hy]; simpa using this
      simp only [lift, bind_ok]
      rw [select_word32 x y mask hm, swap_word32 x y mask hm]
      step as ⟨a1, h1⟩
      step as ⟨b1, h2⟩
      step as ⟨i', hi'⟩
      have hl1 : i.val < a'.val.length := by rw [a'.property]; simpa using hi10
      have hl2 : i.val < b'.val.length := by rw [b'.property]; simpa using hi10
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [h1, h2, Array.set_val_eq, Array.set_val_eq, getD_set _ _ _ _ _ hl1,
        getD_set _ _ _ _ _ hl2]
      by_cases hki : k = i.val
      · subst hki
        have hlt : i.val < i'.val := by omega
        by_cases hm0 : mask.val = 0 <;> simp [hm0, gx, gy, hlt]
      · have hiff : k < i'.val ↔ k < i.val := by omega
        simp only [hki, ite_false, hiff]
        exact hinv k hk
    · rw [WP.spec_ok]
      have h10 : i.val = 10 := by scalar_tac
      have ha' : a' = if mask.val = 0 then a else b := arr_eq_of_getD _ _ 0#u32 (fun k hk => by
        have := (hinv k hk).1; simp only [h10, show k < 10 from hk, ite_true] at this; exact this)
      have hb' : b' = if mask.val = 0 then b else a := arr_eq_of_getD _ _ 0#u32 (fun k hk => by
        have := (hinv k hk).2; simp only [h10, show k < 10 from hk, ite_true] at this; exact this)
      rw [ha', hb']
      by_cases hm0 : mask.val = 0 <;> simp [hm0]
  · exact ⟨by simp, fun k hk => by simp⟩

/-- `swap`: the two elements exchanged for bit 1 and left for bit 0, as arrays. -/
theorem fe_swap_spec (a b : field.FieldElement) (bit : Std.U64) (hbit : bit.val ≤ 1) :
    field.radix25.FieldElement.swap a b bit ⦃ r =>
      r = if bit.val = 0 then (a, b) else (b, a) ⦄ := by
  unfold field.radix25.FieldElement.swap core.num.U32.wrapping_neg
  simp only [lift, bind_ok]
  have e : (core.num.U32.wrapping_sub 0#u32 (UScalar.cast .U32 bit)).val =
      (2 ^ 32 - bit.val) % 2 ^ 32 := by
    have hb : (UScalar.cast .U32 bit).val = bit.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [core.num.U32.wrapping_sub_val_eq, hb, show UScalar.size .U32 = 2 ^ 32 by
      simp [U32.size, U32.numBits]]
    simp
  have hm : IsMask32 (core.num.U32.wrapping_sub 0#u32 (UScalar.cast .U32 bit)) := by
    unfold IsMask32
    rcases (by omega : bit.val = 0 ∨ bit.val = 1) with h | h <;> rw [e, h] <;> norm_num
  have hz : (core.num.U32.wrapping_sub 0#u32 (UScalar.cast .U32 bit)).val = 0 ↔ bit.val = 0 := by
    rcases (by omega : bit.val = 0 ∨ bit.val = 1) with h | h <;> rw [e, h] <;> norm_num
  apply WP.spec_mono (swap_loop_spec a b _ hm)
  intro r hr
  rw [hr]
  simp only [hz]

end ecc_25519.wasm32
