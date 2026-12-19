/-
RFC 7748 §5's Montgomery ladder computes `u([k]P)`: for a point `P` of Edwards25519 and its
Montgomery u-coordinate `u(P) = (1 + y) / (1 − y)` (RFC 7748 §4.1's birational map, `montU`), the
ladder from `u(P)` returns `u([k mod 2^bits]P)`.

A pair `(X : Z)` stands for a point `Q` when `(X, Z) = λ(1 + y_Q, 1 − y_Q)` with `λ ≠ 0`: it fixes
`Q` up to sign, and `X · Z^(p−2) = u(Q)`. The doubling half of the ladder step takes a pair for
`Q` to one for `[2]Q`, and the differential addition takes pairs for `Q₂` and `Q₃` to one for
`Q₂ + Q₃` when `y(Q₃ − Q₂) = y(P)` and `u(P) ≠ 0`. Both are `linear_combination` certificates
over the curve equation and `d (a24 + 1) = −a24` (RFC 7748 §4.1: `d = −121665 / 121666`). By
induction over the bits, the state holds pairs for `[m]P` and `[m + 1]P`, `m` the bits read so far.
When `u(P) = 0`, `P` is `(0, ±1)`, so is every multiple, and the ladder returns 0
(`LadderMath.loop_degen`).
-/
import X25519.Proofs.LadderX25519

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc25519.Ladder Ecc.Spec

/-- `(X : Z)` stands for `Q`: `(X, Z) = λ(1 + y, 1 − y)` with `λ ≠ 0`. -/
def URep (X Z : F) (Q : Pt) : Prop := ∃ l : F, l ≠ 0 ∧ X = l * (1 + Q.y) ∧ Z = l * (1 - Q.y)

theorem urep_of_cross {X Z : F} {Q : Pt} (h : X * (1 - Q.y) = Z * (1 + Q.y)) (hs : X + Z ≠ 0) :
    URep X Z Q := by
  refine ⟨(X + Z) / 2, div_ne_zero hs two_ne_zero_F, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, eq_div_iff two_ne_zero_F]
  · linear_combination h
  · linear_combination -h

theorem urep_out {X Z : F} {Q : Pt} (h : URep X Z Q) : X * Z ^ (p - 2) = montU Q := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  rw [pow_p_sub_two, ← div_eq_mul_inv, mul_div_mul_left _ _ hl]
  rfl

/-- `u = 0` at `y = ±1`: `(1 + y) / (1 − y)` with `x / 0 = 0`. -/
theorem montU_of_sq {Q : Pt} (h : Q.y ^ 2 = 1) : montU Q = 0 := by
  unfold montU
  have h' : (Q.y - 1) * (Q.y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · rw [show 1 - Q.y = 0 by linear_combination -h1, div_zero]
  · rw [show 1 + Q.y = 0 by linear_combination h1, zero_div]

/-- RFC 7748 §4.1's `d = −121665 / 121666`, as `d (a24 + 1) = −a24`. -/
theorem d_a24 : dE * ((121665 : F) + 1) = -121665 := by
  have h : ((Ed25519.d * 121666 + 121665 : Nat) : F) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    decide +kernel
  unfold dE
  push_cast at h
  linear_combination h

section Steps

variable {a : F} (ha : dE * (a + 1) = -a)
include ha

theorem a_term_ne (y : F) : 1 + a * (1 - y ^ 2) ≠ 0 := by
  intro h0
  apply one_add_d_sq_ne dE_not_sq sqrt_neg_one y
  linear_combination (1 + dE) * h0 + (y ^ 2 - 1) * ha

/-- The doubling half of the ladder step takes a pair for `Q` to one for `[2]Q`. -/
theorem urep_dbl {X Z : F} {Q : Pt} (hQ : OnE dE Q) (h : URep X Z Q) :
    URep (dbl a X Z).1 (dbl a X Z).2 (addE dE Q Q) := by
  have hD := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F hQ hQ
  have hA := a_term_ne ha Q.y
  obtain ⟨l, hl, rfl, rfl⟩ := h
  unfold OnE at hQ
  have hY' : (addE dE Q Q).y * (1 - dE * Q.x * Q.x * Q.y * Q.y) = Q.y * Q.y + Q.x * Q.x :=
    div_mul_cancel₀ _ hD
  refine ⟨2 ^ 3 * l ^ 4 * (1 - dE * Q.x * Q.x * Q.y * Q.y) * (1 + a * (1 - Q.y ^ 2)),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 two_ne_zero_F) (pow_ne_zero 4 hl)) hD) hA,
    ?_, ?_⟩ <;> generalize (addE dE Q Q).y = Y at hY' ⊢ <;> simp only [dbl]
  · linear_combination (-8 * l ^ 4 * (1 + a * (1 - Q.y ^ 2))) * hY'
      + (-8 * l ^ 4 * (1 + a * (1 - Q.y ^ 2) - 2 * (a + 1))) * hQ
      + (16 * l ^ 4 * Q.x ^ 2 * Q.y ^ 2) * ha
  · linear_combination (8 * l ^ 4 * (1 + a * (1 - Q.y ^ 2))) * hY'
      + (-8 * l ^ 4 * (1 + a * (1 - Q.y ^ 2))) * hQ

end Steps

/-- The differential addition of the ladder step takes pairs for `Q₂` and `Q₃` to one for
`Q₂ + Q₃`, when `u` is the u-coordinate of a point `y₁ = y(Q₃ − Q₂)` other than `y₁ = ±1`. -/
theorem urep_add {u y1 X2 Z2 X3 Z3 : F} {Q2 Q3 : Pt} (h2 : OnE dE Q2) (h3 : OnE dE Q3)
    (hdiff : (addE dE Q3 (negE Q2)).y = y1) (hu : u * (1 - y1) = 1 + y1) (hy1 : y1 ≠ 1)
    (hy1' : y1 ≠ -1) (r2 : URep X2 Z2 Q2) (r3 : URep X3 Z3 Q3) :
    URep (((X3 - Z3) * (X2 + Z2) + (X3 + Z3) * (X2 - Z2)) *
        ((X3 - Z3) * (X2 + Z2) + (X3 + Z3) * (X2 - Z2)))
      (u * (((X3 - Z3) * (X2 + Z2) - (X3 + Z3) * (X2 - Z2)) *
        ((X3 - Z3) * (X2 + Z2) - (X3 + Z3) * (X2 - Z2)))) (addE dE Q2 Q3) := by
  obtain ⟨l, hl, rfl, rfl⟩ := r2
  obtain ⟨m, hm, rfl, rfl⟩ := r3
  have hD5 := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F h2 h3
  have hD1 := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F h3 (onE_neg h2)
  have hY5 : (addE dE Q2 Q3).y * (1 - dE * Q2.x * Q3.x * Q2.y * Q3.y) =
      Q2.y * Q3.y + Q2.x * Q3.x := div_mul_cancel₀ _ hD5
  have hY1 : y1 * (1 - dE * Q3.x * (negE Q2).x * Q3.y * (negE Q2).y) =
      Q3.y * (negE Q2).y + Q3.x * (negE Q2).x := by
    rw [← hdiff]; exact div_mul_cancel₀ _ hD1
  generalize addE dE Q2 Q3 = S at hY5 ⊢
  obtain ⟨x5, y5⟩ := S
  obtain ⟨x2, y2⟩ := Q2
  obtain ⟨x3, y3⟩ := Q3
  unfold OnE at h2 h3
  simp only [negE] at hY1 hY5 hD1 hD5 h2 h3
  have e1 : (1 - y5) * (1 - dE * x2 * x3 * y2 * y3) =
      (1 - dE * x2 * x3 * y2 * y3) - (y2 * y3 + x2 * x3) := by linear_combination -hY5
  have e2 : (1 + y5) * (1 - dE * x2 * x3 * y2 * y3) =
      (1 - dE * x2 * x3 * y2 * y3) + (y2 * y3 + x2 * x3) := by linear_combination hY5
  have e3 : (1 - y1) * (1 - dE * x3 * -x2 * y3 * y2) =
      (1 - dE * x3 * -x2 * y3 * y2) - (y3 * y2 + x3 * -x2) := by linear_combination -hY1
  have e4 : (1 + y1) * (1 - dE * x3 * -x2 * y3 * y2) =
      (1 - dE * x3 * -x2 * y3 * y2) + (y3 * y2 + x3 * -x2) := by linear_combination hY1
  -- `y(Q₂ + Q₃)` and `y(Q₃ − Q₂)` against `y₂` and `y₃`, cleared of the denominators.
  have key : ((y2 + y3) ^ 2 * (1 - y5) * (1 - y1) - (1 + y1) * (y3 - y2) ^ 2 * (1 + y5)) *
      ((1 - dE * x2 * x3 * y2 * y3) * (1 - dE * x3 * -x2 * y3 * y2)) = 0 := by
    linear_combination (y2 + y3) ^ 2 * ((1 - y5) * (1 - dE * x2 * x3 * y2 * y3)) * e3
      + (y2 + y3) ^ 2 * ((1 - dE * x3 * -x2 * y3 * y2) - (y3 * y2 + x3 * -x2)) * e1
      - (y3 - y2) ^ 2 * ((1 + y1) * (1 - dE * x3 * -x2 * y3 * y2)) * e2
      - (y3 - y2) ^ 2 * ((1 - dE * x2 * x3 * y2 * y3) + (y2 * y3 + x2 * x3)) * e4
      + 4 * x3 ^ 2 * y2 * y3 * (dE * y3 ^ 2 + 1) * h2 + 4 * y2 * y3 * (y2 - 1) * (y2 + 1) * h3
  have hG := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero hD5 hD1))
  have h1y : 1 - y1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hy1' (by linear_combination -hu)
  have hc : ((2 ^ 4 * l ^ 2 * m ^ 2 * (y2 + y3) ^ 2) * (1 - y5) -
      (u * (2 ^ 4 * l ^ 2 * m ^ 2 * (y3 - y2) ^ 2)) * (1 + y5)) * (1 - y1) = 0 := by
    linear_combination (2 ^ 4 * l ^ 2 * m ^ 2) * hG
      - (2 ^ 4 * l ^ 2 * m ^ 2 * (y3 - y2) ^ 2 * (1 + y5)) * hu
  have cross := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right h1y)
  have hlm : (2 : F) ^ 4 * l ^ 2 * m ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 two_ne_zero_F) (pow_ne_zero 2 hl)) (pow_ne_zero 2 hm)
  apply urep_of_cross <;> dsimp only
  · linear_combination cross
  · intro hs
    have h2x : 2 * (2 ^ 4 * l ^ 2 * m ^ 2 * (y2 + y3) ^ 2) = 0 := by
      linear_combination cross + (1 + y5) * hs
    have hx0 := (mul_eq_zero.mp h2x).resolve_left two_ne_zero_F
    have hz0 : u * (2 ^ 4 * l ^ 2 * m ^ 2 * (y3 - y2) ^ 2) = 0 := by linear_combination hs - hx0
    have hs0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((mul_eq_zero.mp hx0).resolve_left hlm)
    have hd0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hu0)).resolve_left hlm)
    have hy2 : y2 = 0 := by
      have : 2 * y2 = 0 := by linear_combination hs0 - hd0
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero_F
    have hy3 : y3 = 0 := by linear_combination hs0 - hy2
    subst hy2 hy3
    have hsq : (y1 - 1) * (y1 + 1) = 0 := by
      linear_combination (y1 - x2 * x3) * hY1 - x2 ^ 2 * h3 + h2
    rcases mul_eq_zero.mp hsq with h | h
    · exact hy1 (by linear_combination h)
    · exact hy1' (by linear_combination h)

/-! ## The ladder -/

theorem pt_add (P : CPt) (i j n : Nat) (h : n = i + j) :
    (n • P).1 = addE dE (i • P).1 (j • P).1 := by
  subst h; rw [← CPt.add_val, add_nsmul]

theorem diff_up (P : CPt) (j : Nat) : (addE dE ((j + 1) • P).1 (negE (j • P).1)).y = P.1.y := by
  have : (j + 1) • P + -(j • P) = P := by rw [add_nsmul, one_nsmul]; abel
  rw [← CPt.neg_val, ← CPt.add_val, this]

theorem diff_down (P : CPt) (j : Nat) :
    (addE dE (j • P).1 (negE ((j + 1) • P).1)).y = P.1.y := by
  have : j • P + -((j + 1) • P) = -P := by rw [add_nsmul, one_nsmul]; abel
  rw [← CPt.neg_val, ← CPt.add_val, this, CPt.neg_val]
  rfl

/-- After the bits that make `m`, the state holds pairs for `[m]P` and `[m + 1]P`, in that order
when `swap = 0` and exchanged when `swap = 1`. -/
def LInv (P : CPt) (m : Nat) (st : St p) : Prop :=
  (st.swap = 0 ∧ URep st.x₂ st.z₂ (m • P).1 ∧ URep st.x₃ st.z₃ ((m + 1) • P).1) ∨
    (st.swap = 1 ∧ URep st.x₂ st.z₂ ((m + 1) • P).1 ∧ URep st.x₃ st.z₃ (m • P).1)

section Invariant

variable {a : F} (ha : dE * (a + 1) = -a)
include ha

theorem step_inv (P : CPt) (hy : P.1.y ≠ 1) (hy' : P.1.y ≠ -1) {m kt : Nat}
    (hk : kt = 0 ∨ kt = 1) {st : St p} (h : LInv P m st) :
    LInv P (2 * m + kt) (step a (montU P.1) kt st) := by
  have hu : montU P.1 * (1 - P.1.y) = 1 + P.1.y :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hy))
  have on := fun j : Nat => (j • P).2
  rcases h with ⟨hs, r2, r3⟩ | ⟨hs, r2, r3⟩ <;> rcases hk with rfl | rfl
  · have hn : ¬(st.swap ^^^ 0 = 1) := by rw [hs]; decide
    refine Or.inl ⟨rfl, ?_, ?_⟩ <;> simp only [step, cs, hn, ↓reduceIte]
    · rw [pt_add P m m (2 * m + 0) (by omega)]; exact urep_dbl ha (on m) r2
    · rw [pt_add P m (m + 1) (2 * m + 0 + 1) (by omega)]
      exact urep_add (on m) (on (m + 1)) (diff_up P m) hu hy hy' r2 r3
  · have hn : st.swap ^^^ 1 = 1 := by rw [hs]; decide
    refine Or.inr ⟨rfl, ?_, ?_⟩ <;> simp only [step, cs, hn, ↓reduceIte]
    · rw [pt_add P (m + 1) (m + 1) (2 * m + 1 + 1) (by omega)]; exact urep_dbl ha (on (m + 1)) r3
    · rw [pt_add P (m + 1) m (2 * m + 1) (by omega)]
      exact urep_add (on (m + 1)) (on m) (diff_down P m) hu hy hy' r3 r2
  · have hn : st.swap ^^^ 0 = 1 := by rw [hs]; decide
    refine Or.inl ⟨rfl, ?_, ?_⟩ <;> simp only [step, cs, hn, ↓reduceIte]
    · rw [pt_add P m m (2 * m + 0) (by omega)]; exact urep_dbl ha (on m) r3
    · rw [pt_add P m (m + 1) (2 * m + 0 + 1) (by omega)]
      exact urep_add (on m) (on (m + 1)) (diff_up P m) hu hy hy' r3 r2
  · have hn : ¬(st.swap ^^^ 1 = 1) := by rw [hs]; decide
    refine Or.inr ⟨rfl, ?_, ?_⟩ <;> simp only [step, cs, hn, ↓reduceIte]
    · rw [pt_add P (m + 1) (m + 1) (2 * m + 1 + 1) (by omega)]; exact urep_dbl ha (on (m + 1)) r2
    · rw [pt_add P (m + 1) m (2 * m + 1) (by omega)]
      exact urep_add (on (m + 1)) (on m) (diff_down P m) hu hy hy' r2 r3

theorem loop_inv (P : CPt) (hy : P.1.y ≠ 1) (hy' : P.1.y ≠ -1) (k : Nat) :
    ∀ t m (st : St p), LInv P m st →
      LInv P (m * 2 ^ t + k % 2 ^ t) (loop a (montU P.1) k t st) := by
  intro t
  induction t with
  | zero =>
    intro m st h
    show LInv P (m * 2 ^ 0 + k % 2 ^ 0) st
    rw [pow_zero, mul_one, Nat.mod_one, add_zero]
    exact h
  | succ t ih =>
    intro m st h
    have h' := ih (2 * m + bit k t) (step a (montU P.1) (bit k t) st)
      (step_inv ha P hy hy' (Nat.mod_two_eq_zero_or_one (k / 2 ^ t)) h)
    have hn : m * 2 ^ (t + 1) + k % 2 ^ (t + 1) = (2 * m + bit k t) * 2 ^ t + k % 2 ^ t := by
      rw [Nat.mod_pow_succ, pow_succ]
      unfold bit
      ring
    rw [hn]
    exact h'

end Invariant

theorem axis_x {Q : Pt} (hQ : OnE dE Q) (h : Q.y ^ 2 = 1) : Q.x = 0 := by
  unfold OnE at hQ
  have h' : Q.x ^ 2 * (1 + dE) = 0 := by linear_combination -hQ + (1 - dE * Q.x ^ 2) * h
  have hd : (1 : F) + dE ≠ 0 := by
    intro h0
    exact d_ne_neg_one dE_not_sq sqrt_neg_one (by linear_combination h0)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h').resolve_right hd)

theorem smul_axis {Q : Pt} (hx : Q.x = 0) : ∀ n, smulE n Q = ⟨0, Q.y ^ n⟩
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
    show addE dE (smulE n Q) Q = _
    rw [smul_axis hx n]
    obtain ⟨x, y⟩ := Q
    simp only at hx
    subst hx
    simp [addE, pow_succ]

/-- **The ladder computes `u([k]P)`**: RFC 7748 §5's ladder, from the u-coordinate of a point
`P` of Edwards25519, returns the u-coordinate of `[k mod 2^bits]P`. -/
theorem rfcLadder_montU {a : F} (ha : dE * (a + 1) = -a) (P : CPt) (bits k : Nat) :
    rfcLadder a bits k (montU P.1) = montU ((k % 2 ^ bits) • P).1 := by
  by_cases hy : P.1.y = 1 ∨ P.1.y = -1
  · have h2 : P.1.y ^ 2 = 1 := by rcases hy with h | h <;> rw [h] <;> ring
    rw [montU_of_sq h2, CPt.nsmul_val, smul_axis (axis_x P.2 h2),
      montU_of_sq (Q := ⟨0, P.1.y ^ (k % 2 ^ bits)⟩) (by
        show (P.1.y ^ (k % 2 ^ bits)) ^ 2 = 1
        rw [← pow_mul, mul_comm, pow_mul, h2, one_pow])]
    unfold rfcLadder finish
    have hD := loop_degen a k bits (s := { x₂ := 1, z₂ := 0, x₃ := 0, z₃ := 1, swap := 0 })
      ⟨Or.inr rfl, Or.inl rfl⟩
    generalize loop a 0 k bits { x₂ := 1, z₂ := 0, x₃ := 0, z₃ := 1, swap := 0 } = st at hD
    rcases cs_degen (s := st.swap) hD.1 hD.2 with h | h <;> rw [h]
    · rw [zero_mul]
    · rw [zero_pow (by unfold Ecc25519.p; norm_num), mul_zero]
  · push Not at hy
    have h1y : 1 - P.1.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.1)
    have r0 : URep 1 0 ((0 : Nat) • P).1 := by
      rw [zero_nsmul, CPt.zero_val]
      refine ⟨2⁻¹, inv_ne_zero two_ne_zero_F, ?_, ?_⟩ <;> simp only [O]
      · rw [show (1 : F) + 1 = 2 by ring, inv_mul_cancel₀ two_ne_zero_F]
      · ring
    have r1 : URep (montU P.1) 1 ((0 + 1) • P).1 := by
      rw [zero_add, one_nsmul]
      exact ⟨(1 - P.1.y)⁻¹, inv_ne_zero h1y, by rw [montU, div_eq_inv_mul],
        (inv_mul_cancel₀ h1y).symm⟩
    have hl := loop_inv ha P hy.1 hy.2 k bits 0
      { x₂ := 1, z₂ := 0, x₃ := montU P.1, z₃ := 1, swap := 0 } (Or.inl ⟨rfl, r0, r1⟩)
    rw [zero_mul, zero_add] at hl
    unfold rfcLadder finish
    generalize loop a (montU P.1) k bits
      { x₂ := 1, z₂ := 0, x₃ := montU P.1, z₃ := 1, swap := 0 } = st at hl
    rcases hl with ⟨hs, r2, _⟩ | ⟨hs, _, r3⟩
    · simp only [cs, hs, zero_ne_one, ↓reduceIte]; exact urep_out r2
    · simp only [cs, hs, ↓reduceIte]; exact urep_out r3

end x25519
