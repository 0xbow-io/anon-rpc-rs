/-
The lane products of `src/lanes.rs`: `mul`, `square` and `mul_a24`, each lane against
`F = ZMod p`. The ten column sums are the one-element field's, so the folding identities of
`Ecc25519.Wasm32.Proofs.Radix25Mul` apply to each lane.
-/
import X25519.Simd128.Proofs.Lanes

open Aeneas Aeneas.Std Result

namespace x25519.wasm32.simd128

open _root_.ecc_25519.wasm32

open Ecc25519 hiding Bounded Carried Elem Loose LooseElem Repr limb
open core.core_arch.wasm32.simd128

theorem lane_loose_make (k : Fin 4) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : v128}
    (h : Loose (lane k (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]))) :
    word k x0 ≤ 208037478 ∧ word k x1 ≤ 104018739 ∧ word k x2 ≤ 208037478 ∧
      word k x3 ≤ 104018739 ∧ word k x4 ≤ 208037478 ∧ word k x5 ≤ 104018739 ∧
      word k x6 ≤ 208037478 ∧ word k x7 ≤ 104018739 ∧ word k x8 ≤ 208037478 ∧
      word k x9 ≤ 104018739 := by
  have h0 : 10 * word k x0 < 31 * 2 ^ 26 := h 0 (by norm_num)
  have h1 : 10 * word k x1 < 31 * 2 ^ 25 := h 1 (by norm_num)
  have h2 : 10 * word k x2 < 31 * 2 ^ 26 := h 2 (by norm_num)
  have h3 : 10 * word k x3 < 31 * 2 ^ 25 := h 3 (by norm_num)
  have h4 : 10 * word k x4 < 31 * 2 ^ 26 := h 4 (by norm_num)
  have h5 : 10 * word k x5 < 31 * 2 ^ 25 := h 5 (by norm_num)
  have h6 : 10 * word k x6 < 31 * 2 ^ 26 := h 6 (by norm_num)
  have h7 : 10 * word k x7 < 31 * 2 ^ 25 := h 7 (by norm_num)
  have h8 : 10 * word k x8 < 31 * 2 ^ 26 := h 8 (by norm_num)
  have h9 : 10 * word k x9 < 31 * 2 ^ 25 := h 9 (by norm_num)
  clear h
  omega

/-! One column: its products summed in order, as one `Wide`. Each lemma replaces a column's
statements in `mul` or `square` at once, so the context holds ten sums and not a hundred
products. -/

theorem lane_col5 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : v128) :
    ∃ c : lanes.Wide, (∀ k, word k x0 * word k y0 + word k x1 * word k y1 + word k x2 * word k y2 + word k x3 * word k y3 +
        word k x4 * word k y4 < 2 ^ 64 →
        wide k c = word k x0 * word k y0 + word k x1 * word k y1 + word k x2 * word k y2 + word k x3 * word k y3 +
          word k x4 * word k y4) ∧
      ∀ {β : Type} (f : lanes.Wide → Result β), (do
        let s0 ← lanes.Wide.product x0 y0
        let p1 ← lanes.Wide.product x1 y1
        let s1 ← lanes.Wide.add s0 p1
        let p2 ← lanes.Wide.product x2 y2
        let s2 ← lanes.Wide.add s1 p2
        let p3 ← lanes.Wide.product x3 y3
        let s3 ← lanes.Wide.add s2 p3
        let p4 ← lanes.Wide.product x4 y4
        let s4 ← lanes.Wide.add s3 p4
        f s4) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq4 x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq4 x1 y1
  obtain ⟨s1, g1, k1⟩ := wide_add_eq s0 p1
  obtain ⟨p2, e2, h2⟩ := product_eq4 x2 y2
  obtain ⟨s2, g2, k2⟩ := wide_add_eq s1 p2
  obtain ⟨p3, e3, h3⟩ := product_eq4 x3 y3
  obtain ⟨s3, g3, k3⟩ := wide_add_eq s2 p3
  obtain ⟨p4, e4, h4⟩ := product_eq4 x4 y4
  obtain ⟨s4, g4, k4⟩ := wide_add_eq s3 p4
  refine ⟨s4, fun k hk => ?_, fun f => ?_⟩
  · rw [k4, h4, k3, h3, k2, h2, k1, h1, h0]
    clear * - hk
    omega
  · simp only [e0, e1, g1, e2, g2, e3, g3, e4, g4, bind_ok]

theorem lane_col6 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : v128) :
    ∃ c : lanes.Wide, (∀ k, word k x0 * word k y0 + word k x1 * word k y1 + word k x2 * word k y2 + word k x3 * word k y3 +
        word k x4 * word k y4 + word k x5 * word k y5 < 2 ^ 64 →
        wide k c = word k x0 * word k y0 + word k x1 * word k y1 + word k x2 * word k y2 + word k x3 * word k y3 +
          word k x4 * word k y4 + word k x5 * word k y5) ∧
      ∀ {β : Type} (f : lanes.Wide → Result β), (do
        let s0 ← lanes.Wide.product x0 y0
        let p1 ← lanes.Wide.product x1 y1
        let s1 ← lanes.Wide.add s0 p1
        let p2 ← lanes.Wide.product x2 y2
        let s2 ← lanes.Wide.add s1 p2
        let p3 ← lanes.Wide.product x3 y3
        let s3 ← lanes.Wide.add s2 p3
        let p4 ← lanes.Wide.product x4 y4
        let s4 ← lanes.Wide.add s3 p4
        let p5 ← lanes.Wide.product x5 y5
        let s5 ← lanes.Wide.add s4 p5
        f s5) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq4 x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq4 x1 y1
  obtain ⟨s1, g1, k1⟩ := wide_add_eq s0 p1
  obtain ⟨p2, e2, h2⟩ := product_eq4 x2 y2
  obtain ⟨s2, g2, k2⟩ := wide_add_eq s1 p2
  obtain ⟨p3, e3, h3⟩ := product_eq4 x3 y3
  obtain ⟨s3, g3, k3⟩ := wide_add_eq s2 p3
  obtain ⟨p4, e4, h4⟩ := product_eq4 x4 y4
  obtain ⟨s4, g4, k4⟩ := wide_add_eq s3 p4
  obtain ⟨p5, e5, h5⟩ := product_eq4 x5 y5
  obtain ⟨s5, g5, k5⟩ := wide_add_eq s4 p5
  refine ⟨s5, fun k hk => ?_, fun f => ?_⟩
  · rw [k5, h5, k4, h4, k3, h3, k2, h2, k1, h1, h0]
    clear * - hk
    omega
  · simp only [e0, e1, g1, e2, g2, e3, g3, e4, g4, e5, g5, bind_ok]

theorem lane_col10 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : v128) :
    ∃ c : lanes.Wide, (∀ k, word k x0 * word k y0 + word k x1 * word k y1 + word k x2 * word k y2 + word k x3 * word k y3 +
        word k x4 * word k y4 + word k x5 * word k y5 + word k x6 * word k y6 + word k x7 * word k
        y7 + word k x8 * word k y8 + word k x9 * word k y9 < 2 ^ 64 →
        wide k c = word k x0 * word k y0 + word k x1 * word k y1 + word k x2 * word k y2 + word k x3 * word k y3 +
          word k x4 * word k y4 + word k x5 * word k y5 + word k x6 * word k y6 + word k x7 * word
          k y7 + word k x8 * word k y8 + word k x9 * word k y9) ∧
      ∀ {β : Type} (f : lanes.Wide → Result β), (do
        let s0 ← lanes.Wide.product x0 y0
        let p1 ← lanes.Wide.product x1 y1
        let s1 ← lanes.Wide.add s0 p1
        let p2 ← lanes.Wide.product x2 y2
        let s2 ← lanes.Wide.add s1 p2
        let p3 ← lanes.Wide.product x3 y3
        let s3 ← lanes.Wide.add s2 p3
        let p4 ← lanes.Wide.product x4 y4
        let s4 ← lanes.Wide.add s3 p4
        let p5 ← lanes.Wide.product x5 y5
        let s5 ← lanes.Wide.add s4 p5
        let p6 ← lanes.Wide.product x6 y6
        let s6 ← lanes.Wide.add s5 p6
        let p7 ← lanes.Wide.product x7 y7
        let s7 ← lanes.Wide.add s6 p7
        let p8 ← lanes.Wide.product x8 y8
        let s8 ← lanes.Wide.add s7 p8
        let p9 ← lanes.Wide.product x9 y9
        let s9 ← lanes.Wide.add s8 p9
        f s9) = f c := by
  obtain ⟨s0, e0, h0⟩ := product_eq4 x0 y0
  obtain ⟨p1, e1, h1⟩ := product_eq4 x1 y1
  obtain ⟨s1, g1, k1⟩ := wide_add_eq s0 p1
  obtain ⟨p2, e2, h2⟩ := product_eq4 x2 y2
  obtain ⟨s2, g2, k2⟩ := wide_add_eq s1 p2
  obtain ⟨p3, e3, h3⟩ := product_eq4 x3 y3
  obtain ⟨s3, g3, k3⟩ := wide_add_eq s2 p3
  obtain ⟨p4, e4, h4⟩ := product_eq4 x4 y4
  obtain ⟨s4, g4, k4⟩ := wide_add_eq s3 p4
  obtain ⟨p5, e5, h5⟩ := product_eq4 x5 y5
  obtain ⟨s5, g5, k5⟩ := wide_add_eq s4 p5
  obtain ⟨p6, e6, h6⟩ := product_eq4 x6 y6
  obtain ⟨s6, g6, k6⟩ := wide_add_eq s5 p6
  obtain ⟨p7, e7, h7⟩ := product_eq4 x7 y7
  obtain ⟨s7, g7, k7⟩ := wide_add_eq s6 p7
  obtain ⟨p8, e8, h8⟩ := product_eq4 x8 y8
  obtain ⟨s8, g8, k8⟩ := wide_add_eq s7 p8
  obtain ⟨p9, e9, h9⟩ := product_eq4 x9 y9
  obtain ⟨s9, g9, k9⟩ := wide_add_eq s8 p9
  refine ⟨s9, fun k hk => ?_, fun f => ?_⟩
  · rw [k9, h9, k8, h8, k7, h7, k6, h6, k5, h5, k4, h4, k3, h3, k2, h2, k1, h1, h0]
    clear * - hk
    omega
  · simp only [e0, e1, g1, e2, g2, e3, g3, e4, g4, e5, g5, e6, g6, e7, g7, e8, g8, e9, g9, bind_ok]

/-- `mul`, in every lane: the carried product of two elements within `3.1` widths. -/
theorem lanes_mul_spec (a b : lanes.Lanes4) :
    lanes.Lanes4.mul a b ⦃ c => ∀ k x y, LooseElem (lane k a) x → LooseElem (lane k b) y →
      Elem (lane k c) (x * y) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩ := arr10_cases a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩ := arr10_cases b
  unfold lanes.Lanes4.mul
  rw [index_make10_0, bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3,
    bind_ok, index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok,
    index_make10_7, bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok, index_make10_0,
    bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3, bind_ok,
    index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok, index_make10_7,
    bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok]
  obtain ⟨a1_2, g, e_a1_2⟩ := i32x4_add_eq a1 a1
  rw [g, bind_ok]; clear g
  obtain ⟨a3_2, g, e_a3_2⟩ := i32x4_add_eq a3 a3
  rw [g, bind_ok]; clear g
  obtain ⟨a5_2, g, e_a5_2⟩ := i32x4_add_eq a5 a5
  rw [g, bind_ok]; clear g
  obtain ⟨a7_2, g, e_a7_2⟩ := i32x4_add_eq a7 a7
  rw [g, bind_ok]; clear g
  obtain ⟨a9_2, g, e_a9_2⟩ := i32x4_add_eq a9 a9
  rw [g, bind_ok]; clear g
  obtain ⟨nineteen, g, e19⟩ := splat_eq 19#u32
  rw [g, bind_ok]; clear g
  obtain ⟨b1_19, g, e_b1_19⟩ := i32x4_mul_eq b1 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b2_19, g, e_b2_19⟩ := i32x4_mul_eq b2 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b3_19, g, e_b3_19⟩ := i32x4_mul_eq b3 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b4_19, g, e_b4_19⟩ := i32x4_mul_eq b4 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b5_19, g, e_b5_19⟩ := i32x4_mul_eq b5 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b6_19, g, e_b6_19⟩ := i32x4_mul_eq b6 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b7_19, g, e_b7_19⟩ := i32x4_mul_eq b7 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b8_19, g, e_b8_19⟩ := i32x4_mul_eq b8 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨b9_19, g, e_b9_19⟩ := i32x4_mul_eq b9 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨c0, hc0, f⟩ := lane_col10 a0 b0 a1_2 b9_19 a2 b8_19 a3_2 b7_19 a4 b6_19 a5_2 b5_19 a6 b4_19 a7_2 b3_19 a8 b2_19 a9_2 b1_19
  rw [f]; clear f
  obtain ⟨c1, hc1, f⟩ := lane_col10 a0 b1 a1 b0 a2 b9_19 a3 b8_19 a4 b7_19 a5 b6_19 a6 b5_19 a7 b4_19 a8 b3_19 a9 b2_19
  rw [f]; clear f
  obtain ⟨c2, hc2, f⟩ := lane_col10 a0 b2 a1_2 b1 a2 b0 a3_2 b9_19 a4 b8_19 a5_2 b7_19 a6 b6_19 a7_2 b5_19 a8 b4_19 a9_2 b3_19
  rw [f]; clear f
  obtain ⟨c3, hc3, f⟩ := lane_col10 a0 b3 a1 b2 a2 b1 a3 b0 a4 b9_19 a5 b8_19 a6 b7_19 a7 b6_19 a8 b5_19 a9 b4_19
  rw [f]; clear f
  obtain ⟨c4, hc4, f⟩ := lane_col10 a0 b4 a1_2 b3 a2 b2 a3_2 b1 a4 b0 a5_2 b9_19 a6 b8_19 a7_2 b7_19 a8 b6_19 a9_2 b5_19
  rw [f]; clear f
  obtain ⟨c5, hc5, f⟩ := lane_col10 a0 b5 a1 b4 a2 b3 a3 b2 a4 b1 a5 b0 a6 b9_19 a7 b8_19 a8 b7_19 a9 b6_19
  rw [f]; clear f
  obtain ⟨c6, hc6, f⟩ := lane_col10 a0 b6 a1_2 b5 a2 b4 a3_2 b3 a4 b2 a5_2 b1 a6 b0 a7_2 b9_19 a8 b8_19 a9_2 b7_19
  rw [f]; clear f
  obtain ⟨c7, hc7, f⟩ := lane_col10 a0 b7 a1 b6 a2 b5 a3 b4 a4 b3 a5 b2 a6 b1 a7 b0 a8 b9_19 a9 b8_19
  rw [f]; clear f
  obtain ⟨c8, hc8, f⟩ := lane_col10 a0 b8 a1_2 b7 a2 b6 a3_2 b5 a4 b4 a5_2 b3 a6 b2 a7_2 b1 a8 b0 a9_2 b9_19
  rw [f]; clear f
  obtain ⟨c9, hc9, f⟩ := lane_col10 a0 b9 a1 b8 a2 b7 a3 b6 a4 b5 a5 b4 a6 b3 a7 b2 a8 b1 a9 b0
  rw [f]; clear f
  apply WP.spec_mono (carry_spec4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9)
  intro r hr k x y ⟨hla, hra⟩ ⟨hlb, hrb⟩
  replace hr := hr k
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := lane_loose_make k hla
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := lane_loose_make k hlb
  replace e19 : word k nineteen = 19 := e19 k
  replace e_a1_2 : word k a1_2 = 2 * word k a1 := by
    rw [e_a1_2 k]; clear * - ha1; omega
  have h_a1_2 : word k a1_2 ≤ 208037478 := by rw [e_a1_2]; clear * - ha1; omega
  replace e_a3_2 : word k a3_2 = 2 * word k a3 := by
    rw [e_a3_2 k]; clear * - ha3; omega
  have h_a3_2 : word k a3_2 ≤ 208037478 := by rw [e_a3_2]; clear * - ha3; omega
  replace e_a5_2 : word k a5_2 = 2 * word k a5 := by
    rw [e_a5_2 k]; clear * - ha5; omega
  have h_a5_2 : word k a5_2 ≤ 208037478 := by rw [e_a5_2]; clear * - ha5; omega
  replace e_a7_2 : word k a7_2 = 2 * word k a7 := by
    rw [e_a7_2 k]; clear * - ha7; omega
  have h_a7_2 : word k a7_2 ≤ 208037478 := by rw [e_a7_2]; clear * - ha7; omega
  replace e_a9_2 : word k a9_2 = 2 * word k a9 := by
    rw [e_a9_2 k]; clear * - ha9; omega
  have h_a9_2 : word k a9_2 ≤ 208037478 := by rw [e_a9_2]; clear * - ha9; omega
  replace e_b1_19 : word k b1_19 = 19 * word k b1 := by
    rw [e_b1_19 k, e19]; clear * - hb1; omega
  have h_b1_19 : word k b1_19 ≤ 1976356041 := by rw [e_b1_19]; clear * - hb1; omega
  replace e_b2_19 : word k b2_19 = 19 * word k b2 := by
    rw [e_b2_19 k, e19]; clear * - hb2; omega
  have h_b2_19 : word k b2_19 ≤ 3952712082 := by rw [e_b2_19]; clear * - hb2; omega
  replace e_b3_19 : word k b3_19 = 19 * word k b3 := by
    rw [e_b3_19 k, e19]; clear * - hb3; omega
  have h_b3_19 : word k b3_19 ≤ 1976356041 := by rw [e_b3_19]; clear * - hb3; omega
  replace e_b4_19 : word k b4_19 = 19 * word k b4 := by
    rw [e_b4_19 k, e19]; clear * - hb4; omega
  have h_b4_19 : word k b4_19 ≤ 3952712082 := by rw [e_b4_19]; clear * - hb4; omega
  replace e_b5_19 : word k b5_19 = 19 * word k b5 := by
    rw [e_b5_19 k, e19]; clear * - hb5; omega
  have h_b5_19 : word k b5_19 ≤ 1976356041 := by rw [e_b5_19]; clear * - hb5; omega
  replace e_b6_19 : word k b6_19 = 19 * word k b6 := by
    rw [e_b6_19 k, e19]; clear * - hb6; omega
  have h_b6_19 : word k b6_19 ≤ 3952712082 := by rw [e_b6_19]; clear * - hb6; omega
  replace e_b7_19 : word k b7_19 = 19 * word k b7 := by
    rw [e_b7_19 k, e19]; clear * - hb7; omega
  have h_b7_19 : word k b7_19 ≤ 1976356041 := by rw [e_b7_19]; clear * - hb7; omega
  replace e_b8_19 : word k b8_19 = 19 * word k b8 := by
    rw [e_b8_19 k, e19]; clear * - hb8; omega
  have h_b8_19 : word k b8_19 ≤ 3952712082 := by rw [e_b8_19]; clear * - hb8; omega
  replace e_b9_19 : word k b9_19 = 19 * word k b9 := by
    rw [e_b9_19 k, e19]; clear * - hb9; omega
  have h_b9_19 : word k b9_19 ≤ 1976356041 := by rw [e_b9_19]; clear * - hb9; omega
  have bc0 : word k a0 * word k b0 + word k a1_2 * word k b9_19 + word k a2 * word k b8_19 + word k a3_2 * word
      k b7_19 + word k a4 * word k b6_19 + word k a5_2 * word k b5_19 + word k a6 * word k b4_19 +
      word k a7_2 * word k b3_19 + word k a8 * word k b2_19 + word k a9_2 * word k b1_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc0 := hc0 k (Nat.lt_trans bc0 (by norm_num))
  rw [← hc0] at bc0
  have bc1 : word k a0 * word k b1 + word k a1 * word k b0 + word k a2 * word k b9_19 + word k a3 * word k
      b8_19 + word k a4 * word k b7_19 + word k a5 * word k b6_19 + word k a6 * word k b5_19 +
      word k a7 * word k b4_19 + word k a8 * word k b3_19 + word k a9 * word k b2_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc1 := hc1 k (Nat.lt_trans bc1 (by norm_num))
  rw [← hc1] at bc1
  have bc2 : word k a0 * word k b2 + word k a1_2 * word k b1 + word k a2 * word k b0 + word k a3_2 * word k
      b9_19 + word k a4 * word k b8_19 + word k a5_2 * word k b7_19 + word k a6 * word k b6_19 +
      word k a7_2 * word k b5_19 + word k a8 * word k b4_19 + word k a9_2 * word k b3_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc2 := hc2 k (Nat.lt_trans bc2 (by norm_num))
  rw [← hc2] at bc2
  have bc3 : word k a0 * word k b3 + word k a1 * word k b2 + word k a2 * word k b1 + word k a3 * word k b0 +
      word k a4 * word k b9_19 + word k a5 * word k b8_19 + word k a6 * word k b7_19 + word k a7 *
      word k b6_19 + word k a8 * word k b5_19 + word k a9 * word k b4_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc3 := hc3 k (Nat.lt_trans bc3 (by norm_num))
  rw [← hc3] at bc3
  have bc4 : word k a0 * word k b4 + word k a1_2 * word k b3 + word k a2 * word k b2 + word k a3_2 * word k b1
      + word k a4 * word k b0 + word k a5_2 * word k b9_19 + word k a6 * word k b8_19 + word k
      a7_2 * word k b7_19 + word k a8 * word k b6_19 + word k a9_2 * word k b5_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc4 := hc4 k (Nat.lt_trans bc4 (by norm_num))
  rw [← hc4] at bc4
  have bc5 : word k a0 * word k b5 + word k a1 * word k b4 + word k a2 * word k b3 + word k a3 * word k b2 +
      word k a4 * word k b1 + word k a5 * word k b0 + word k a6 * word k b9_19 + word k a7 * word
      k b8_19 + word k a8 * word k b7_19 + word k a9 * word k b6_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc5 := hc5 k (Nat.lt_trans bc5 (by norm_num))
  rw [← hc5] at bc5
  have bc6 : word k a0 * word k b6 + word k a1_2 * word k b5 + word k a2 * word k b4 + word k a3_2 * word k b3
      + word k a4 * word k b2 + word k a5_2 * word k b1 + word k a6 * word k b0 + word k a7_2 *
      word k b9_19 + word k a8 * word k b8_19 + word k a9_2 * word k b7_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc6 := hc6 k (Nat.lt_trans bc6 (by norm_num))
  rw [← hc6] at bc6
  have bc7 : word k a0 * word k b7 + word k a1 * word k b6 + word k a2 * word k b5 + word k a3 * word k b4 +
      word k a4 * word k b3 + word k a5 * word k b2 + word k a6 * word k b1 + word k a7 * word k
      b0 + word k a8 * word k b9_19 + word k a9 * word k b8_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc7 := hc7 k (Nat.lt_trans bc7 (by norm_num))
  rw [← hc7] at bc7
  have bc8 : word k a0 * word k b8 + word k a1_2 * word k b7 + word k a2 * word k b6 + word k a3_2 * word k b5
      + word k a4 * word k b4 + word k a5_2 * word k b3 + word k a6 * word k b2 + word k a7_2 *
      word k b1 + word k a8 * word k b0 + word k a9_2 * word k b9_19 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc8 := hc8 k (Nat.lt_trans bc8 (by norm_num))
  rw [← hc8] at bc8
  have bc9 : word k a0 * word k b9 + word k a1 * word k b8 + word k a2 * word k b7 + word k a3 * word k b6 +
      word k a4 * word k b5 + word k a5 * word k b4 + word k a6 * word k b3 + word k a7 * word k
      b2 + word k a8 * word k b1 + word k a9 * word k b0 < 2 ^ 63 := by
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
    clear * - q0 q1 q2 q3 q4 q5 q6 q7 q8 q9; omega
  replace hc9 := hc9 k (Nat.lt_trans bc9 (by norm_num))
  rw [← hc9] at bc9
  obtain ⟨hr, hv⟩ := hr bc0 bc1 bc2 bc3 bc4 bc5 bc6 bc7 bc8 bc9
  refine ⟨hr, ?_⟩
  unfold ecc_25519.wasm32.Repr at hra hrb ⊢
  unfold val25 at hra hrb
  rw [limb_lane_make] at hra hrb
  rw [hv, ← hra, ← hrb, ← mul_cols25]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, e_a1_2, e_a3_2, e_a5_2, e_a7_2,
      e_a9_2, e_b1_19, e_b2_19, e_b3_19, e_b4_19, e_b5_19, e_b6_19, e_b7_19, e_b8_19, e_b9_19]

/-- `square`, in every lane: the carried square of an element within `3.1` widths. -/
theorem lanes_square_spec (a : lanes.Lanes4) :
    lanes.Lanes4.square a ⦃ c => ∀ k x, LooseElem (lane k a) x →
      Elem (lane k c) (x ^ 2) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩ := arr10_cases a
  unfold lanes.Lanes4.square
  rw [index_make10_0, bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3,
    bind_ok, index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok,
    index_make10_7, bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok]
  obtain ⟨a0_2, g, e_a0_2⟩ := i32x4_add_eq a0 a0
  rw [g, bind_ok]; clear g
  obtain ⟨a1_2, g, e_a1_2⟩ := i32x4_add_eq a1 a1
  rw [g, bind_ok]; clear g
  obtain ⟨a2_2, g, e_a2_2⟩ := i32x4_add_eq a2 a2
  rw [g, bind_ok]; clear g
  obtain ⟨a3_2, g, e_a3_2⟩ := i32x4_add_eq a3 a3
  rw [g, bind_ok]; clear g
  obtain ⟨a4_2, g, e_a4_2⟩ := i32x4_add_eq a4 a4
  rw [g, bind_ok]; clear g
  obtain ⟨a5_2, g, e_a5_2⟩ := i32x4_add_eq a5 a5
  rw [g, bind_ok]; clear g
  obtain ⟨a6_2, g, e_a6_2⟩ := i32x4_add_eq a6 a6
  rw [g, bind_ok]; clear g
  obtain ⟨a7_2, g, e_a7_2⟩ := i32x4_add_eq a7 a7
  rw [g, bind_ok]; clear g
  obtain ⟨a8_2, g, e_a8_2⟩ := i32x4_add_eq a8 a8
  rw [g, bind_ok]; clear g
  obtain ⟨a9_2, g, e_a9_2⟩ := i32x4_add_eq a9 a9
  rw [g, bind_ok]; clear g
  obtain ⟨nineteen, g, e19⟩ := splat_eq 19#u32
  rw [g, bind_ok]; clear g
  obtain ⟨thirty_eight, g, e38⟩ := splat_eq 38#u32
  rw [g, bind_ok]; clear g
  obtain ⟨a5_19, g, e_a5_19⟩ := i32x4_mul_eq a5 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨a6_19, g, e_a6_19⟩ := i32x4_mul_eq a6 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨a7_19, g, e_a7_19⟩ := i32x4_mul_eq a7 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨a8_19, g, e_a8_19⟩ := i32x4_mul_eq a8 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨a9_19, g, e_a9_19⟩ := i32x4_mul_eq a9 nineteen
  rw [g, bind_ok]; clear g
  obtain ⟨a7_38, g, e_a7_38⟩ := i32x4_mul_eq a7 thirty_eight
  rw [g, bind_ok]; clear g
  obtain ⟨a9_38, g, e_a9_38⟩ := i32x4_mul_eq a9 thirty_eight
  rw [g, bind_ok]; clear g
  obtain ⟨c0, hc0, f⟩ := lane_col6 a0 a0 a1_2 a9_38 a2_2 a8_19 a3_2 a7_38 a4_2 a6_19 a5_2 a5_19
  rw [f]; clear f
  obtain ⟨c1, hc1, f⟩ := lane_col5 a0_2 a1 a2_2 a9_19 a3_2 a8_19 a4_2 a7_19 a5_2 a6_19
  rw [f]; clear f
  obtain ⟨c2, hc2, f⟩ := lane_col6 a0_2 a2 a1_2 a1 a3_2 a9_38 a4_2 a8_19 a5_2 a7_38 a6 a6_19
  rw [f]; clear f
  obtain ⟨c3, hc3, f⟩ := lane_col5 a0_2 a3 a1_2 a2 a4_2 a9_19 a5_2 a8_19 a6_2 a7_19
  rw [f]; clear f
  obtain ⟨c4, hc4, f⟩ := lane_col6 a0_2 a4 a1_2 a3_2 a2 a2 a5_2 a9_38 a6_2 a8_19 a7_2 a7_19
  rw [f]; clear f
  obtain ⟨c5, hc5, f⟩ := lane_col5 a0_2 a5 a1_2 a4 a2_2 a3 a6_2 a9_19 a7_2 a8_19
  rw [f]; clear f
  obtain ⟨c6, hc6, f⟩ := lane_col6 a0_2 a6 a1_2 a5_2 a2_2 a4 a3_2 a3 a7_2 a9_38 a8 a8_19
  rw [f]; clear f
  obtain ⟨c7, hc7, f⟩ := lane_col5 a0_2 a7 a1_2 a6 a2_2 a5 a3_2 a4 a8_2 a9_19
  rw [f]; clear f
  obtain ⟨c8, hc8, f⟩ := lane_col6 a0_2 a8 a1_2 a7_2 a2_2 a6 a3_2 a5_2 a4 a4 a9_2 a9_19
  rw [f]; clear f
  obtain ⟨c9, hc9, f⟩ := lane_col5 a0_2 a9 a1_2 a8 a2_2 a7 a3_2 a6 a4_2 a5
  rw [f]; clear f
  apply WP.spec_mono (carry_spec4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9)
  intro r hr k x ⟨hla, hra⟩
  replace hr := hr k
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := lane_loose_make k hla
  replace e19 : word k nineteen = 19 := e19 k
  replace e38 : word k thirty_eight = 38 := e38 k
  replace e_a0_2 : word k a0_2 = 2 * word k a0 := by
    rw [e_a0_2 k]; clear * - ha0; omega
  have h_a0_2 : word k a0_2 ≤ 416074956 := by rw [e_a0_2]; clear * - ha0; omega
  replace e_a1_2 : word k a1_2 = 2 * word k a1 := by
    rw [e_a1_2 k]; clear * - ha1; omega
  have h_a1_2 : word k a1_2 ≤ 208037478 := by rw [e_a1_2]; clear * - ha1; omega
  replace e_a2_2 : word k a2_2 = 2 * word k a2 := by
    rw [e_a2_2 k]; clear * - ha2; omega
  have h_a2_2 : word k a2_2 ≤ 416074956 := by rw [e_a2_2]; clear * - ha2; omega
  replace e_a3_2 : word k a3_2 = 2 * word k a3 := by
    rw [e_a3_2 k]; clear * - ha3; omega
  have h_a3_2 : word k a3_2 ≤ 208037478 := by rw [e_a3_2]; clear * - ha3; omega
  replace e_a4_2 : word k a4_2 = 2 * word k a4 := by
    rw [e_a4_2 k]; clear * - ha4; omega
  have h_a4_2 : word k a4_2 ≤ 416074956 := by rw [e_a4_2]; clear * - ha4; omega
  replace e_a5_2 : word k a5_2 = 2 * word k a5 := by
    rw [e_a5_2 k]; clear * - ha5; omega
  have h_a5_2 : word k a5_2 ≤ 208037478 := by rw [e_a5_2]; clear * - ha5; omega
  replace e_a6_2 : word k a6_2 = 2 * word k a6 := by
    rw [e_a6_2 k]; clear * - ha6; omega
  have h_a6_2 : word k a6_2 ≤ 416074956 := by rw [e_a6_2]; clear * - ha6; omega
  replace e_a7_2 : word k a7_2 = 2 * word k a7 := by
    rw [e_a7_2 k]; clear * - ha7; omega
  have h_a7_2 : word k a7_2 ≤ 208037478 := by rw [e_a7_2]; clear * - ha7; omega
  replace e_a8_2 : word k a8_2 = 2 * word k a8 := by
    rw [e_a8_2 k]; clear * - ha8; omega
  have h_a8_2 : word k a8_2 ≤ 416074956 := by rw [e_a8_2]; clear * - ha8; omega
  replace e_a9_2 : word k a9_2 = 2 * word k a9 := by
    rw [e_a9_2 k]; clear * - ha9; omega
  have h_a9_2 : word k a9_2 ≤ 208037478 := by rw [e_a9_2]; clear * - ha9; omega
  replace e_a5_19 : word k a5_19 = 19 * word k a5 := by
    rw [e_a5_19 k, e19]; clear * - ha5; omega
  have h_a5_19 : word k a5_19 ≤ 1976356041 := by rw [e_a5_19]; clear * - ha5; omega
  replace e_a6_19 : word k a6_19 = 19 * word k a6 := by
    rw [e_a6_19 k, e19]; clear * - ha6; omega
  have h_a6_19 : word k a6_19 ≤ 3952712082 := by rw [e_a6_19]; clear * - ha6; omega
  replace e_a7_19 : word k a7_19 = 19 * word k a7 := by
    rw [e_a7_19 k, e19]; clear * - ha7; omega
  have h_a7_19 : word k a7_19 ≤ 1976356041 := by rw [e_a7_19]; clear * - ha7; omega
  replace e_a8_19 : word k a8_19 = 19 * word k a8 := by
    rw [e_a8_19 k, e19]; clear * - ha8; omega
  have h_a8_19 : word k a8_19 ≤ 3952712082 := by rw [e_a8_19]; clear * - ha8; omega
  replace e_a9_19 : word k a9_19 = 19 * word k a9 := by
    rw [e_a9_19 k, e19]; clear * - ha9; omega
  have h_a9_19 : word k a9_19 ≤ 1976356041 := by rw [e_a9_19]; clear * - ha9; omega
  replace e_a7_38 : word k a7_38 = 38 * word k a7 := by
    rw [e_a7_38 k, e38]; clear * - ha7; omega
  have h_a7_38 : word k a7_38 ≤ 3952712082 := by rw [e_a7_38]; clear * - ha7; omega
  replace e_a9_38 : word k a9_38 = 38 * word k a9 := by
    rw [e_a9_38 k, e38]; clear * - ha9; omega
  have h_a9_38 : word k a9_38 ≤ 3952712082 := by rw [e_a9_38]; clear * - ha9; omega
  have bc0 : word k a0 * word k a0 + word k a1_2 * word k a9_38 + word k a2_2 * word k a8_19 + word k a3_2 *
      word k a7_38 + word k a4_2 * word k a6_19 + word k a5_2 * word k a5_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul ha0 ha0
    have q1 := Nat.mul_le_mul h_a1_2 h_a9_38
    have q2 := Nat.mul_le_mul h_a2_2 h_a8_19
    have q3 := Nat.mul_le_mul h_a3_2 h_a7_38
    have q4 := Nat.mul_le_mul h_a4_2 h_a6_19
    have q5 := Nat.mul_le_mul h_a5_2 h_a5_19
    clear * - q0 q1 q2 q3 q4 q5; omega
  replace hc0 := hc0 k (Nat.lt_trans bc0 (by norm_num))
  rw [← hc0] at bc0
  have bc1 : word k a0_2 * word k a1 + word k a2_2 * word k a9_19 + word k a3_2 * word k a8_19 + word k a4_2 *
      word k a7_19 + word k a5_2 * word k a6_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha1
    have q1 := Nat.mul_le_mul h_a2_2 h_a9_19
    have q2 := Nat.mul_le_mul h_a3_2 h_a8_19
    have q3 := Nat.mul_le_mul h_a4_2 h_a7_19
    have q4 := Nat.mul_le_mul h_a5_2 h_a6_19
    clear * - q0 q1 q2 q3 q4; omega
  replace hc1 := hc1 k (Nat.lt_trans bc1 (by norm_num))
  rw [← hc1] at bc1
  have bc2 : word k a0_2 * word k a2 + word k a1_2 * word k a1 + word k a3_2 * word k a9_38 + word k a4_2 *
      word k a8_19 + word k a5_2 * word k a7_38 + word k a6 * word k a6_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha2
    have q1 := Nat.mul_le_mul h_a1_2 ha1
    have q2 := Nat.mul_le_mul h_a3_2 h_a9_38
    have q3 := Nat.mul_le_mul h_a4_2 h_a8_19
    have q4 := Nat.mul_le_mul h_a5_2 h_a7_38
    have q5 := Nat.mul_le_mul ha6 h_a6_19
    clear * - q0 q1 q2 q3 q4 q5; omega
  replace hc2 := hc2 k (Nat.lt_trans bc2 (by norm_num))
  rw [← hc2] at bc2
  have bc3 : word k a0_2 * word k a3 + word k a1_2 * word k a2 + word k a4_2 * word k a9_19 + word k a5_2 *
      word k a8_19 + word k a6_2 * word k a7_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha3
    have q1 := Nat.mul_le_mul h_a1_2 ha2
    have q2 := Nat.mul_le_mul h_a4_2 h_a9_19
    have q3 := Nat.mul_le_mul h_a5_2 h_a8_19
    have q4 := Nat.mul_le_mul h_a6_2 h_a7_19
    clear * - q0 q1 q2 q3 q4; omega
  replace hc3 := hc3 k (Nat.lt_trans bc3 (by norm_num))
  rw [← hc3] at bc3
  have bc4 : word k a0_2 * word k a4 + word k a1_2 * word k a3_2 + word k a2 * word k a2 + word k a5_2 * word k
      a9_38 + word k a6_2 * word k a8_19 + word k a7_2 * word k a7_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha4
    have q1 := Nat.mul_le_mul h_a1_2 h_a3_2
    have q2 := Nat.mul_le_mul ha2 ha2
    have q3 := Nat.mul_le_mul h_a5_2 h_a9_38
    have q4 := Nat.mul_le_mul h_a6_2 h_a8_19
    have q5 := Nat.mul_le_mul h_a7_2 h_a7_19
    clear * - q0 q1 q2 q3 q4 q5; omega
  replace hc4 := hc4 k (Nat.lt_trans bc4 (by norm_num))
  rw [← hc4] at bc4
  have bc5 : word k a0_2 * word k a5 + word k a1_2 * word k a4 + word k a2_2 * word k a3 + word k a6_2 * word k
      a9_19 + word k a7_2 * word k a8_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha5
    have q1 := Nat.mul_le_mul h_a1_2 ha4
    have q2 := Nat.mul_le_mul h_a2_2 ha3
    have q3 := Nat.mul_le_mul h_a6_2 h_a9_19
    have q4 := Nat.mul_le_mul h_a7_2 h_a8_19
    clear * - q0 q1 q2 q3 q4; omega
  replace hc5 := hc5 k (Nat.lt_trans bc5 (by norm_num))
  rw [← hc5] at bc5
  have bc6 : word k a0_2 * word k a6 + word k a1_2 * word k a5_2 + word k a2_2 * word k a4 + word k a3_2 * word
      k a3 + word k a7_2 * word k a9_38 + word k a8 * word k a8_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha6
    have q1 := Nat.mul_le_mul h_a1_2 h_a5_2
    have q2 := Nat.mul_le_mul h_a2_2 ha4
    have q3 := Nat.mul_le_mul h_a3_2 ha3
    have q4 := Nat.mul_le_mul h_a7_2 h_a9_38
    have q5 := Nat.mul_le_mul ha8 h_a8_19
    clear * - q0 q1 q2 q3 q4 q5; omega
  replace hc6 := hc6 k (Nat.lt_trans bc6 (by norm_num))
  rw [← hc6] at bc6
  have bc7 : word k a0_2 * word k a7 + word k a1_2 * word k a6 + word k a2_2 * word k a5 + word k a3_2 * word k
      a4 + word k a8_2 * word k a9_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha7
    have q1 := Nat.mul_le_mul h_a1_2 ha6
    have q2 := Nat.mul_le_mul h_a2_2 ha5
    have q3 := Nat.mul_le_mul h_a3_2 ha4
    have q4 := Nat.mul_le_mul h_a8_2 h_a9_19
    clear * - q0 q1 q2 q3 q4; omega
  replace hc7 := hc7 k (Nat.lt_trans bc7 (by norm_num))
  rw [← hc7] at bc7
  have bc8 : word k a0_2 * word k a8 + word k a1_2 * word k a7_2 + word k a2_2 * word k a6 + word k a3_2 * word
      k a5_2 + word k a4 * word k a4 + word k a9_2 * word k a9_19 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha8
    have q1 := Nat.mul_le_mul h_a1_2 h_a7_2
    have q2 := Nat.mul_le_mul h_a2_2 ha6
    have q3 := Nat.mul_le_mul h_a3_2 h_a5_2
    have q4 := Nat.mul_le_mul ha4 ha4
    have q5 := Nat.mul_le_mul h_a9_2 h_a9_19
    clear * - q0 q1 q2 q3 q4 q5; omega
  replace hc8 := hc8 k (Nat.lt_trans bc8 (by norm_num))
  rw [← hc8] at bc8
  have bc9 : word k a0_2 * word k a9 + word k a1_2 * word k a8 + word k a2_2 * word k a7 + word k a3_2 * word k
      a6 + word k a4_2 * word k a5 < 2 ^ 63 := by
    have q0 := Nat.mul_le_mul h_a0_2 ha9
    have q1 := Nat.mul_le_mul h_a1_2 ha8
    have q2 := Nat.mul_le_mul h_a2_2 ha7
    have q3 := Nat.mul_le_mul h_a3_2 ha6
    have q4 := Nat.mul_le_mul h_a4_2 ha5
    clear * - q0 q1 q2 q3 q4; omega
  replace hc9 := hc9 k (Nat.lt_trans bc9 (by norm_num))
  rw [← hc9] at bc9
  obtain ⟨hr, hv⟩ := hr bc0 bc1 bc2 bc3 bc4 bc5 bc6 bc7 bc8 bc9
  refine ⟨hr, ?_⟩
  unfold ecc_25519.wasm32.Repr at hra ⊢
  unfold val25 at hra
  rw [limb_lane_make] at hra
  rw [hv, ← hra, ← sq_cols25]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, e_a0_2, e_a1_2, e_a2_2, e_a3_2,
      e_a4_2, e_a5_2, e_a6_2, e_a7_2, e_a8_2, e_a9_2, e_a5_19, e_a6_19, e_a7_19, e_a8_19, e_a9_19,
      e_a7_38, e_a9_38]

end x25519.wasm32.simd128
