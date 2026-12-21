/-
`src/wide.rs`'s row machinery: eight digits read out of an array (`digits`) and written back
(`place`), the column step run along a row (`row`), the two-chain step of the conversion
(`chain`), the low half of an eight-by-eight product (`low_product`) and the triangle of a
block's own digits (`corner`).
-/
import EccField.Proofs.WideBase

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

theorem wideRow_row_digits : wide.ROW_DIGITS = 8#usize := by unfold wide.ROW_DIGITS; rfl

theorem wideRow_getD_set_ne (l : List Std.U64) (k j : Nat) (v : Std.U64) (h : j ≠ k) :
    (l.set k v).getD j 0#u64 = l.getD j 0#u64 := by
  simp [List.getD_eq_getElem?_getD, show k ≠ j by omega]

/-- Writing `v` over word `k` of `l` trades that word's weight in the value for `v`'s. -/
theorem wideRow_limbSum_set (l : List Std.U64) (k n : Nat) (v : Std.U64) (hk : k < n)
    (hl : k < l.length) :
    limbSum (l.set k v) n + (l.getD k 0#u64).val * 2^(64*k) = limbSum l n + v.val * 2^(64*k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · rw [limbSum_succ, limbSum_succ, wideRow_getD_set_ne _ _ _ _ (by omega)]
      have := ih h
      linarith
    · subst h
      rw [limbSum_set _ _ _ hl, limbSum_succ]
      ring

/-- The value of an array after one word is written. -/
theorem wideRow_val_set {W : Std.Usize} (t : Array Std.U64 W) (k : Std.Usize) (v : Std.U64)
    (hk : k.val < W.val) :
    val (t.set k v) + (t.val.getD k.val 0#u64).val * 2^(64*k.val)
      = val t + v.val * 2^(64*k.val) := by
  unfold val
  rw [Array.set_val_eq]
  exact wideRow_limbSum_set _ _ _ _ hk (by simp; omega)

theorem wideRow_set_getD {W : Std.Usize} (t : Array Std.U64 W) (k : Std.Usize) (v : Std.U64)
    (j : Nat) (h : j ≠ k.val) : (t.set k v).val.getD j 0#u64 = t.val.getD j 0#u64 := by
  rw [Array.set_val_eq]
  exact wideRow_getD_set_ne _ _ _ _ h

/-- The low `i + n` words are the low `i` words and the `n` words from `i` on. -/
theorem wideRow_limbSum_add (l : List Std.U64) (i n : Nat) :
    limbSum l (i + n) = limbSum l i + 2^(64*i) * words l i n := by
  induction n with
  | zero => simp [words, limbSum_zero]
  | succ n ih =>
    simp only [words] at *
    rw [← add_assoc, limbSum_succ, ih, limbSum_succ (l.drop i), words_getD]
    ring

theorem wideRow_limbSum_mono (l : List Std.U64) (i j : Nat) (h : i ≤ j) :
    limbSum l i ≤ limbSum l j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wideRow_limbSum_add]
  omega

theorem wideRow_limbSum_eq_zero (l : List Std.U64) (n : Nat)
    (h : ∀ j < n, l.getD j 0#u64 = 0#u64) : limbSum l n = 0 := by
  unfold limbSum
  apply Finset.sum_eq_zero
  intro j hj
  simp at hj
  rw [h j hj]
  simp

theorem wide_digits_spec {M : Std.Usize} (v : Array Std.U64 M) (at' : Std.Usize)
    (h : at'.val + 8 ≤ M.val) :
    wide.digits v at' ⦃ r => val r = words v.val at'.val 8 ∧
      ∀ k < 8, r.val.getD k 0#u64 = v.val.getD (at'.val + k) 0#u64 ⦄ := by
  unfold wide.digits
  rw [wideRow_row_digits]
  step*
  have hg : ∀ k < 8, (Array.make 8#usize [i1, i3, i5, i7, i9, i11, i13, i15]).val.getD k 0#u64
      = v.val.getD (at'.val + k) 0#u64 := by
    intro k hk
    interval_cases k <;> simp [i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post,
      i15_post, i2_post, i4_post, i6_post, i8_post, i10_post, i12_post, i14_post, getElem_eq_getD]
  refine ⟨?_, hg⟩
  unfold val words
  exact limbSum_congr _ _ 8 (fun j hj => by rw [words_getD]; exact hg j hj)

theorem wideRow_place_loop_spec {W : Std.Usize} (t0 t : Array Std.U64 W) (at' : Std.Usize)
    (acc : Array Std.U64 8#usize) (r : Std.Usize) (h : at'.val + 8 ≤ W.val) (hr : r.val ≤ 8)
    (hinv : val t + 2^(64*at'.val) * words t0.val at'.val r.val
        = val t0 + 2^(64*at'.val) * limbSum acc.val r.val)
    (hfr : ∀ k, (k < at'.val ∨ at'.val + r.val ≤ k) → t.val.getD k 0#u64 = t0.val.getD k 0#u64) :
    wide.place_loop t at' acc r ⦃ res => val res + 2^(64*at'.val) * words t0.val at'.val 8
        = val t0 + 2^(64*at'.val) * val acc ∧
      ∀ k, (k < at'.val ∨ at'.val + 8 ≤ k) → res.val.getD k 0#u64 = t0.val.getD k 0#u64 ⦄ := by
  unfold wide.place_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 W × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ val x.1 + 2^(64*at'.val) * words t0.val at'.val x.2.val
        = val t0 + 2^(64*at'.val) * limbSum acc.val x.2.val ∧
      ∀ k, (k < at'.val ∨ at'.val + x.2.val ≤ k) → x.1.val.getD k 0#u64 = t0.val.getD k 0#u64)
  · rintro ⟨t, r⟩ ⟨hr, hinv, hfr⟩
    simp only at hr hinv hfr ⊢
    unfold wide.place_loop.body
    rw [wideRow_row_digits]
    split
    · step as ⟨x, hx⟩
      step as ⟨i, hi⟩
      step as ⟨a, ha⟩
      step as ⟨r1, hr1⟩
      have hik : i.val < W.val := by scalar_tac
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · have hs := wideRow_val_set t i x hik
        rw [← ha, hfr _ (Or.inr (by scalar_tac)), hi] at hs
        have hx' : x.val = (acc.val.getD r.val 0#u64).val := by rw [hx, getElem_eq_getD]
        rw [hr1, words, limbSum_succ (t0.val.drop at'.val), words_getD, ← words,
          limbSum_succ acc.val, ← hx']
        zify at hs hinv ⊢
        linear_combination hs + hinv
      · intro k hk
        rw [ha, wideRow_set_getD _ _ _ _ (by scalar_tac)]
        exact hfr k (by scalar_tac)
    · have hr8 : r.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      rw [hr8] at hinv hfr
      exact ⟨hinv, hfr⟩
  · exact ⟨hr, hinv, hfr⟩

theorem wide_place_spec {W : Std.Usize} (t : Array Std.U64 W) (at' : Std.Usize)
    (acc : Array Std.U64 8#usize) (h : at'.val + 8 ≤ W.val) :
    wide.place t at' acc ⦃ r => val r + 2^(64*at'.val) * words t.val at'.val 8
        = val t + 2^(64*at'.val) * val acc ∧
      ∀ k, (k < at'.val ∨ at'.val + 8 ≤ k) → r.val.getD k 0#u64 = t.val.getD k 0#u64 ⦄ := by
  unfold wide.place
  rw [wideRow_row_digits]
  step as ⟨i, hi⟩
  step
  exact wideRow_place_loop_spec t t at' acc 0#usize h (by simp)
    (by simp [words, limbSum_zero]) (fun _ _ => rfl)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wide_chain_spec (u n : Array Std.U64 8#usize) (q high : Std.U64) (c : Std.U64 × Std.U64)
    (hc1 : c.1.val ≤ 1) (hc2 : c.2.val ≤ 1) :
    wide.chain u q n high c ⦃ r =>
      val r.1 + 2^512 * (r.2.1.val + r.2.2.1.val + r.2.2.2.val)
        = val u + q.val * val n + high.val + c.1.val + c.2.val ∧
      r.2.2.1.val ≤ 1 ∧ r.2.2.2.val ≤ 1 ⦄ := by
  obtain ⟨c1, c2⟩ := c
  simp only at hc1 hc2 ⊢
  unfold wide.chain
  step as ⟨n0, h_n0⟩
  step as ⟨l0, h0, e0⟩
  step as ⟨n1, h_n1⟩
  step as ⟨l1, h1, e1⟩
  step as ⟨n2, h_n2⟩
  step as ⟨l2, h2, e2⟩
  step as ⟨n3, h_n3⟩
  step as ⟨l3, h3, e3⟩
  step as ⟨n4, h_n4⟩
  step as ⟨l4, h4, e4⟩
  step as ⟨n5, h_n5⟩
  step as ⟨l5, h5, e5⟩
  step as ⟨n6, h_n6⟩
  step as ⟨l6, h6, e6⟩
  step as ⟨n7, h_n7⟩
  step as ⟨l7, h7, e7⟩
  step as ⟨u0, h_u0⟩
  step as ⟨s0, k0, f0, b0⟩
  step as ⟨u1, h_u1⟩
  step as ⟨s1, k1, f1, b1⟩
  step as ⟨u2, h_u2⟩
  step as ⟨s2, k2, f2, b2⟩
  step as ⟨u3, h_u3⟩
  step as ⟨s3, k3, f3, b3⟩
  step as ⟨u4, h_u4⟩
  step as ⟨s4, k4, f4, b4⟩
  step as ⟨u5, h_u5⟩
  step as ⟨s5, k5, f5, b5⟩
  step as ⟨u6, h_u6⟩
  step as ⟨s6, k6, f6, b6⟩
  step as ⟨u7, h_u7⟩
  step as ⟨s7, k7, f7, b7⟩
  step as ⟨o0, m0, g0, q0⟩
  step as ⟨o1, m1, g1, q1⟩
  step as ⟨o2, m2, g2, q2⟩
  step as ⟨o3, m3, g3, q3⟩
  step as ⟨o4, m4, g4, q4⟩
  step as ⟨o5, m5, g5, q5⟩
  step as ⟨o6, m6, g6, q6⟩
  step as ⟨o7, m7, g7, q7⟩
  have r0 := read_limb8 n 0 (by decide) n0 h_n0
  have r1 := read_limb8 n 1 (by decide) n1 h_n1
  have r2 := read_limb8 n 2 (by decide) n2 h_n2
  have r3 := read_limb8 n 3 (by decide) n3 h_n3
  have r4 := read_limb8 n 4 (by decide) n4 h_n4
  have r5 := read_limb8 n 5 (by decide) n5 h_n5
  have r6 := read_limb8 n 6 (by decide) n6 h_n6
  have r7 := read_limb8 n 7 (by decide) n7 h_n7
  have p0 := read_limb8 u 0 (by decide) u0 h_u0
  have p1 := read_limb8 u 1 (by decide) u1 h_u1
  have p2 := read_limb8 u 2 (by decide) u2 h_u2
  have p3 := read_limb8 u 3 (by decide) u3 h_u3
  have p4 := read_limb8 u 4 (by decide) u4 h_u4
  have p5 := read_limb8 u 5 (by decide) u5 h_u5
  have p6 := read_limb8 u 6 (by decide) u6 h_u6
  have p7 := read_limb8 u 7 (by decide) u7 h_u7
  have vn := val_eight n
  have vu := val_eight u
  rw [← r0, ← r1, ← r2, ← r3, ← r4, ← r5, ← r6, ← r7] at vn
  rw [← p0, ← p1, ← p2, ← p3, ← p4, ← p5, ← p6, ← p7] at vu
  refine ⟨?_, b7, q7⟩
  rw [val_make8, vu, vn]
  simp only [add_zero, zero_add] at e0 e1 e2 e3 e4 e5 e6 e7
  zify at e0 e1 e2 e3 e4 e5 e6 e7 f0 f1 f2 f3 f4 f5 f6 f7 g0 g1 g2 g3 g4 g5 g6 g7 ⊢
  linear_combination f0 + (2:ℤ)^64 * f1 + (2:ℤ)^128 * f2 + (2:ℤ)^192 * f3 + (2:ℤ)^256 * f4
    + (2:ℤ)^320 * f5 + (2:ℤ)^384 * f6 + (2:ℤ)^448 * f7 + g0 + (2:ℤ)^64 * g1
    + (2:ℤ)^128 * g2 + (2:ℤ)^192 * g3 + (2:ℤ)^256 * g4 + (2:ℤ)^320 * g5 + (2:ℤ)^384 * g6
    + (2:ℤ)^448 * g7 + e0 + (2:ℤ)^64 * e1 + (2:ℤ)^128 * e2 + (2:ℤ)^192 * e3
    + (2:ℤ)^256 * e4 + (2:ℤ)^320 * e5 + (2:ℤ)^384 * e6 + (2:ℤ)^448 * e7

/-- A value below `2^512` that differs from `X` by a multiple of `2^512` is `X mod 2^512`. -/
theorem wideRow_mod_of_eq {N : Std.Usize} (a : Array Std.U64 N) (hN : N.val = 8) (X k : Nat)
    (h : val a + 2^512 * k = X) : val a = X % 2^512 := by
  have hR := val_lt a
  rw [hN] at hR
  subst h
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wide_low_product_spec (x y : Array Std.U64 8#usize) :
    wide.low_product x y ⦃ r => val r = val x * val y % 2^512 ⦄ := by
  unfold wide.low_product
  step as ⟨x0, hx0⟩
  step with wide_step_spec as ⟨o0, a1, e0⟩
  step as ⟨x1, hx1⟩
  step as ⟨y0, hy0⟩
  step as ⟨y1, hy1⟩
  step as ⟨y2, hy2⟩
  step as ⟨y3, hy3⟩
  step as ⟨y4, hy4⟩
  step as ⟨y5, hy5⟩
  step as ⟨y6, hy6⟩
  step with wide_step_spec as ⟨o1, a2, e1⟩
  step as ⟨x2, hx2⟩
  step with wide_step_spec as ⟨o2, a3, e2⟩
  step as ⟨x3, hx3⟩
  step with wide_step_spec as ⟨o3, a4, e3⟩
  step as ⟨x4, hx4⟩
  step with wide_step_spec as ⟨o4, a5, e4⟩
  step as ⟨x5, hx5⟩
  step with wide_step_spec as ⟨o5, a6, e5⟩
  step as ⟨x6, hx6⟩
  step with wide_step_spec as ⟨o6, a7, e6⟩
  step as ⟨x7, hx7⟩
  step with wide_step_spec as ⟨o7, a8, e7⟩
  have rx0 := read_limb8 x 0 (by decide) x0 hx0
  have rx1 := read_limb8 x 1 (by decide) x1 hx1
  have rx2 := read_limb8 x 2 (by decide) x2 hx2
  have rx3 := read_limb8 x 3 (by decide) x3 hx3
  have rx4 := read_limb8 x 4 (by decide) x4 hx4
  have rx5 := read_limb8 x 5 (by decide) x5 hx5
  have rx6 := read_limb8 x 6 (by decide) x6 hx6
  have rx7 := read_limb8 x 7 (by decide) x7 hx7
  have ry0 := read_limb8 y 0 (by decide) y0 hy0
  have ry1 := read_limb8 y 1 (by decide) y1 hy1
  have ry2 := read_limb8 y 2 (by decide) y2 hy2
  have ry3 := read_limb8 y 3 (by decide) y3 hy3
  have ry4 := read_limb8 y 4 (by decide) y4 hy4
  have ry5 := read_limb8 y 5 (by decide) y5 hy5
  have ry6 := read_limb8 y 6 (by decide) y6 hy6
  have vx := val_eight x
  have vy := val_eight y
  rw [← rx0, ← rx1, ← rx2, ← rx3, ← rx4, ← rx5, ← rx6, ← rx7] at vx
  rw [← ry0, ← ry1, ← ry2, ← ry3, ← ry4, ← ry5, ← ry6] at vy
  have z : (0#u64 : Std.U64).val = 0 := by simp
  apply wideRow_mod_of_eq _ rfl _ (val a8 + (x1.val * (y.val.getD 7 0#u64).val + x2.val * y6.val + 2^64 * x2.val * (y.val.getD 7
        0#u64).val + x3.val * y5.val + 2^64 * x3.val * y6.val + 2^128 * x3.val * (y.val.getD 7
        0#u64).val + x4.val * y4.val + 2^64 * x4.val * y5.val + 2^128 * x4.val * y6.val + 2^192 *
        x4.val * (y.val.getD 7 0#u64).val + x5.val * y3.val + 2^64 * x5.val * y4.val + 2^128 *
        x5.val * y5.val + 2^192 * x5.val * y6.val + 2^256 * x5.val * (y.val.getD 7 0#u64).val +
        x6.val * y2.val + 2^64 * x6.val * y3.val + 2^128 * x6.val * y4.val + 2^192 * x6.val *
        y5.val + 2^256 * x6.val * y6.val + 2^320 * x6.val * (y.val.getD 7 0#u64).val + x7.val *
        y1.val + 2^64 * x7.val * y2.val + 2^128 * x7.val * y3.val + 2^192 * x7.val * y4.val +
        2^256 * x7.val * y5.val + 2^320 * x7.val * y6.val + 2^384 * x7.val * (y.val.getD 7
        0#u64).val))
  rw [val_make8, vx, vy]
  rw [vy] at e0
  simp only [val_make8, val_repeat_zero, z, mul_zero, add_zero, zero_add] at e0 e1 e2 e3 e4 e5 e6 e7
  zify at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
  linear_combination e0 + (2:ℤ)^64 * e1 + (2:ℤ)^128 * e2 + (2:ℤ)^192 * e3 + (2:ℤ)^256 * e4 + (2:ℤ)^320 * e5 + (2:ℤ)^384 * e6 + (2:ℤ)^448 * e7

/-- The loop of `row`, from word `j` on, with the invariant of the words before `j`. -/
theorem wideRow_row_loop_spec {N W : Std.Usize} (t0 t : Array Std.U64 W) (base : Std.Usize)
    (x : Array Std.U64 N) (d : Array Std.U64 8#usize) (from' : Std.Usize)
    (acc0 acc : Array Std.U64 8#usize) (j : Std.Usize) (h1 : base.val + N.val ≤ W.val)
    (hfj : from'.val ≤ j.val) (hj : j.val ≤ N.val)
    (hinv : val t + 2^(64*(base.val + j.val)) * val acc
        + 2^(64*base.val) * val d * limbSum x.val from'.val
      = val t0 + 2^(64*(base.val + from'.val)) * val acc0
        + 2^(64*base.val) * val d * limbSum x.val j.val)
    (hfr : ∀ k, (k < base.val + from'.val ∨ base.val + j.val ≤ k) →
      t.val.getD k 0#u64 = t0.val.getD k 0#u64) :
    wide.row_loop t base x d acc j ⦃ r =>
      val r.2 + 2^(64*(base.val + N.val)) * val r.1
          + 2^(64*base.val) * val d * limbSum x.val from'.val
        = val t0 + 2^(64*(base.val + from'.val)) * val acc0
          + 2^(64*base.val) * val d * limbSum x.val N.val ∧
      ∀ k, (k < base.val + from'.val ∨ base.val + N.val ≤ k) →
        r.2.val.getD k 0#u64 = t0.val.getD k 0#u64 ⦄ := by
  unfold wide.row_loop
  apply loop.spec_decr_nat
    (fun (y : Array Std.U64 W × Array Std.U64 8#usize × Std.Usize) => N.val - y.2.2.val)
    (fun y => from'.val ≤ y.2.2.val ∧ y.2.2.val ≤ N.val ∧
      val y.1 + 2^(64*(base.val + y.2.2.val)) * val y.2.1
          + 2^(64*base.val) * val d * limbSum x.val from'.val
        = val t0 + 2^(64*(base.val + from'.val)) * val acc0
          + 2^(64*base.val) * val d * limbSum x.val y.2.2.val ∧
      ∀ k, (k < base.val + from'.val ∨ base.val + y.2.2.val ≤ k) →
        y.1.val.getD k 0#u64 = t0.val.getD k 0#u64)
  · rintro ⟨t, acc, j⟩ ⟨hfj, hj, hinv, hfr⟩
    simp only at hfj hj hinv hfr ⊢
    unfold wide.row_loop.body
    split
    · step as ⟨i, hi⟩
      step as ⟨w, hw⟩
      step as ⟨xj, hxj⟩
      step with wide_step_spec as ⟨out, next, hstep⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      have hik : i.val < W.val := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · have hs := wideRow_val_set t i out hik
        have hw' : w.val = (t.val.getD i.val 0#u64).val := by rw [hw, getElem_eq_getD]
        have hx' : xj.val = (x.val.getD j.val 0#u64).val := by rw [hxj, getElem_eq_getD]
        rw [← ha, ← hw', hi] at hs
        rw [hj1, limbSum_succ x.val, ← hx']
        zify at hs hinv hstep ⊢
        linear_combination hs + hinv + (2:ℤ)^(64*(base.val + j.val)) * hstep
      · intro k hk
        rw [ha, wideRow_set_getD _ _ _ _ (by scalar_tac)]
        exact hfr k (by scalar_tac)
    · have hjN : j.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      rw [hjN] at hinv hfr
      exact ⟨hinv, hfr⟩
  · exact ⟨hfj, hj, hinv, hfr⟩

/-- **`row`**: the digits `d` times the words of `x` from `from` on, added into `t` at `base`
with the accumulator `acc` entering at word `base + from` and leaving at word `base + N`. Only
the words from `base + from` to `base + N` change. -/
theorem wide_row_spec {N W : Std.Usize} (t : Array Std.U64 W) (base : Std.Usize) (x : Array Std.U64 N)
    (d : Array Std.U64 8#usize) (from' : Std.Usize) (acc : Array Std.U64 8#usize)
    (h1 : base.val + N.val ≤ W.val) (h2 : from'.val ≤ N.val) :
    wide.row t base x d from' acc ⦃ r =>
      val r.2 + 2^(64*(base.val + N.val)) * val r.1
        = val t + 2^(64*(base.val + from'.val)) * val acc
          + 2^(64*base.val) * val d * (limbSum x.val N.val - limbSum x.val from'.val) ∧
      ∀ k, (k < base.val + from'.val ∨ base.val + N.val ≤ k) →
        r.2.val.getD k 0#u64 = t.val.getD k 0#u64 ⦄ := by
  unfold wide.row
  step as ⟨i, hi⟩
  step
  step
  step with wideRow_row_loop_spec t t base x d from' acc acc from' h1 (le_refl _) h2
    (by ring) (fun _ _ => rfl) as ⟨r, hv, hfr⟩
  refine ⟨?_, hfr⟩
  have hle := wideRow_limbSum_mono x.val from'.val N.val h2
  zify [hle] at hv ⊢
  linear_combination hv

/-- The products of a block's digits with the digits below them, each pair once. -/
def cornerSum (d : Array Std.U64 8#usize) : Nat :=
  ∑ k ∈ Finset.range 8, 2^(64*k) * (d.val.getD k 0#u64).val * limbSum d.val k

/-- **`corner_step`**: one `step` at word `at`, the accumulator leaving one word up. -/
theorem wideRow_corner_step_spec {W : Std.Usize} (t : Array Std.U64 W) (at' : Std.Usize)
    (x : Std.U64) (d acc : Array Std.U64 8#usize) (h : at'.val < W.val) :
    wide.corner_step t at' x d acc ⦃ r =>
      val r.2 + 2^(64*at'.val) * 2^64 * val r.1
        = val t + 2^(64*at'.val) * (val acc + x.val * val d) ∧
      ∀ k, k ≠ at'.val → r.2.val.getD k 0#u64 = t.val.getD k 0#u64 ⦄ := by
  unfold wide.corner_step
  step as ⟨w, hw⟩
  step with wide_step_spec as ⟨out, next, hstep⟩
  step as ⟨t1, ht1⟩
  refine ⟨?_, fun k hk => by rw [ht1, wideRow_set_getD _ _ _ _ hk]⟩
  have hs := wideRow_val_set t at' out h
  have hw' : w.val = (t.val.getD at'.val 0#u64).val := by rw [hw, getElem_eq_getD]
  rw [← ht1, ← hw'] at hs
  zify at hs hstep ⊢
  linear_combination hs + (2:ℤ)^(64*at'.val) * hstep

/-- `cornerSum` written out in the eight digits. -/
theorem wideRow_cornerSum (d : Array Std.U64 8#usize) :
    cornerSum d = 2^64 * (d.val.getD 1 0#u64).val * (d.val.getD 0 0#u64).val
      + 2^128 * (d.val.getD 2 0#u64).val * ((d.val.getD 0 0#u64).val
        + 2^64 * (d.val.getD 1 0#u64).val)
      + 2^192 * (d.val.getD 3 0#u64).val * ((d.val.getD 0 0#u64).val
        + 2^64 * (d.val.getD 1 0#u64).val + 2^128 * (d.val.getD 2 0#u64).val)
      + 2^256 * (d.val.getD 4 0#u64).val * ((d.val.getD 0 0#u64).val
        + 2^64 * (d.val.getD 1 0#u64).val + 2^128 * (d.val.getD 2 0#u64).val
        + 2^192 * (d.val.getD 3 0#u64).val)
      + 2^320 * (d.val.getD 5 0#u64).val * ((d.val.getD 0 0#u64).val
        + 2^64 * (d.val.getD 1 0#u64).val + 2^128 * (d.val.getD 2 0#u64).val
        + 2^192 * (d.val.getD 3 0#u64).val + 2^256 * (d.val.getD 4 0#u64).val)
      + 2^384 * (d.val.getD 6 0#u64).val * ((d.val.getD 0 0#u64).val
        + 2^64 * (d.val.getD 1 0#u64).val + 2^128 * (d.val.getD 2 0#u64).val
        + 2^192 * (d.val.getD 3 0#u64).val + 2^256 * (d.val.getD 4 0#u64).val
        + 2^320 * (d.val.getD 5 0#u64).val)
      + 2^448 * (d.val.getD 7 0#u64).val * ((d.val.getD 0 0#u64).val
        + 2^64 * (d.val.getD 1 0#u64).val + 2^128 * (d.val.getD 2 0#u64).val
        + 2^192 * (d.val.getD 3 0#u64).val + 2^256 * (d.val.getD 4 0#u64).val
        + 2^320 * (d.val.getD 5 0#u64).val + 2^384 * (d.val.getD 6 0#u64).val) := by
  simp only [cornerSum, Finset.sum_range_succ, Finset.sum_range_zero, limbSum_succ, limbSum_zero]
  ring

/-- **`corner`**: the triangle of the block `d`'s own products, added into `t` from word
`at + 1`, with the accumulator leaving at word `at + 8`. Only the words from `at + 1` to
`at + 8` change. -/
theorem wide_corner_spec {W : Std.Usize} (t : Array Std.U64 W) (at' : Std.Usize)
    (d : Array Std.U64 8#usize) (h : at'.val + 8 ≤ W.val) :
    wide.corner t at' d ⦃ r =>
      val r.2 + 2^(64*(at'.val + 8)) * val r.1 = val t + 2^(64*at'.val) * cornerSum d ∧
      ∀ k, (k ≤ at'.val ∨ at'.val + 8 ≤ k) → r.2.val.getD k 0#u64 = t.val.getD k 0#u64 ⦄ := by
  unfold wide.corner
  rw [wideRow_row_digits]
  step as ⟨i, hi⟩
  step
  step as ⟨i1, hi1⟩
  step as ⟨d1, hd1⟩
  step as ⟨d0, hd0⟩
  step with wideRow_corner_step_spec as ⟨a1, t1, v1, f1⟩
  step as ⟨i2, hi2⟩
  step as ⟨d2, hd2⟩
  step with wideRow_corner_step_spec as ⟨a2, t2, v2, f2⟩
  step as ⟨i3, hi3⟩
  step as ⟨d3, hd3⟩
  step with wideRow_corner_step_spec as ⟨a3, t3, v3, f3⟩
  step as ⟨i4, hi4⟩
  step as ⟨d4, hd4⟩
  step with wideRow_corner_step_spec as ⟨a4, t4, v4, f4⟩
  step as ⟨i5, hi5⟩
  step as ⟨d5, hd5⟩
  step with wideRow_corner_step_spec as ⟨a5, t5, v5, f5⟩
  step as ⟨i6, hi6⟩
  step as ⟨d6, hd6⟩
  step with wideRow_corner_step_spec as ⟨a6, t6, v6, f6⟩
  step as ⟨i7, hi7⟩
  step as ⟨d7, hd7⟩
  step with wideRow_corner_step_spec as ⟨r, v7, f7⟩
  refine ⟨?_, ?_⟩
  · have z : (0#u64 : Std.U64).val = 0 := by simp
    have hc := wideRow_cornerSum d
    rw [← read_limb8 d 0 (by decide) d0 hd0, ← read_limb8 d 1 (by decide) d1 hd1,
      ← read_limb8 d 2 (by decide) d2 hd2, ← read_limb8 d 3 (by decide) d3 hd3,
      ← read_limb8 d 4 (by decide) d4 hd4, ← read_limb8 d 5 (by decide) d5 hd5,
      ← read_limb8 d 6 (by decide) d6 hd6, ← read_limb8 d 7 (by decide) d7 hd7] at hc
    simp only [val_make8, val_repeat_zero, hi1, hi2, hi3, hi4, hi5, hi6, hi7,
      z, mul_zero, add_zero, zero_add] at v1 v2 v3 v4 v5 v6 v7
    rw [hc]
    zify at v1 v2 v3 v4 v5 v6 v7 ⊢
    linear_combination v1 + v2 + v3 + v4 + v5 + v6 + v7
  · intro k hk
    rw [f7 k (by scalar_tac), f6 k (by scalar_tac), f5 k (by scalar_tac), f4 k (by scalar_tac),
      f3 k (by scalar_tac), f2 k (by scalar_tac), f1 k (by scalar_tac)]

end ecc_field
