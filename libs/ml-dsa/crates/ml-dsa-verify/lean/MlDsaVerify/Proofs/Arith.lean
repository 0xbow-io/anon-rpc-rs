/-
`src/arith.rs` on the extracted code: Montgomery reduction with `R = 2^32`, the reduction to a
small representative, and the conditional addition of `q`, each with the input range the Rust
documents and the output range and congruence the callers rely on.
-/
import MlDsaVerify.Proofs.Basic

open Aeneas Aeneas.Std Result
open ml_dsa_verify

namespace MlDsaVerify

/-- `q = 8380417` as an integer. -/
abbrev Q : Int := 8380417

theorem params_Q_val : params.Q.val = Q := by simp [params.Q]

theorem bmod32_emod (x : Int) : x.bmod 4294967296 % 4294967296 = x % 4294967296 := by
  rw [Int.bmod_def]; split <;> omega

theorem bmod32_bounds (x : Int) : -2147483648 ≤ x.bmod 4294967296 ∧ x.bmod 4294967296 < 2147483648 := by
  rw [Int.bmod_def]; split <;> omega

theorem i32_cast_i64_val (x : Std.I32) : (IScalar.cast IScalarTy.I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits _ _ (by decide)

theorem i64_cast_i32_val (x : Std.I64) : (IScalar.cast IScalarTy.I32 x).val = x.val.bmod 4294967296 := by
  rw [IScalar.cast_val_eq]; rfl

theorem i64_cast_i32_val_of (x : Std.I64) (h1 : -2147483648 ≤ x.val) (h2 : x.val < 2147483648) :
    (IScalar.cast IScalarTy.I32 x).val = x.val := by
  rw [i64_cast_i32_val]; rw [Int.bmod_def]; split <;> omega

/-- Montgomery reduction on integers: with `i ≡ a`, `t ≡ i q^-1 (mod 2^32)` and both words, `a - t q`
is a multiple of `2^32` whose quotient lies in `(-q, q)`. -/
theorem mont_core (a i t : Int) (h1 : -(2^31 * Q) < a) (h2 : a < 2^31 * Q)
    (hi : i % 4294967296 = a % 4294967296) (ht : t % 4294967296 = (i * 58728449) % 4294967296)
    (ht1 : -2147483648 ≤ t) (ht2 : t < 2147483648) :
    (a - t * Q) % 4294967296 = 0 ∧ -Q < (a - t * Q) / 4294967296 ∧ (a - t * Q) / 4294967296 < Q := by
  simp only [Q] at *
  omega

/-- Montgomery reduction: for `|a| < 2^31 q`, the result lies in `(-q, q)` and is `a · 2^-32`
modulo `q`. -/
theorem montgomery_reduce_spec (a : Std.I64) (h1 : -(2^31 * Q) < a.val) (h2 : a.val < 2^31 * Q) :
    arith.montgomery_reduce a ⦃ r => -Q < r.val ∧ r.val < Q ∧ (r.val * 2^32 - a.val) % Q = 0 ⦄ := by
  unfold arith.montgomery_reduce
  have hQ : (IScalar.cast IScalarTy.I64 params.Q).val = Q := by rw [i32_cast_i64_val, params_Q_val]
  have hQI : arith.QINV.val = 58728449 := by simp [arith.QINV]
  have hi : (IScalar.cast IScalarTy.I32 a).val % 4294967296 = a.val % 4294967296 := by
    rw [i64_cast_i32_val, bmod32_emod]
  have ht : (core.num.I32.wrapping_mul (IScalar.cast IScalarTy.I32 a) arith.QINV).val % 4294967296 =
      ((IScalar.cast IScalarTy.I32 a).val * 58728449) % 4294967296 := by
    rw [core.num.I32.wrapping_mul_val_eq, hQI]; exact bmod32_emod _
  have htb := (core.num.I32.wrapping_mul (IScalar.cast IScalarTy.I32 a) arith.QINV).hBounds
  simp only [IScalarTy.I32_numBits_eq] at htb
  obtain ⟨hd, hl, hu⟩ := mont_core a.val _ _ h1 h2 hi ht (by omega) (by omega)
  step*
  subst i_post t_post i1_post i2_post
  rw [i32_cast_i64_val] at i3_post
  rw [hQ] at i3_post
  rw [Int.shiftRight_eq_div_pow] at i5_post
  rw [i64_cast_i32_val_of i5 (by simp only [Q] at *; omega) (by simp only [Q] at *; omega)]
  simp only [Q] at *
  omega

/-- Montgomery multiplication: `a · b · 2^-32 mod q` in `(-q, q)`, for `|a · b| < 2^31 q`. -/
theorem mont_mul_spec (a b : Std.I32) (h1 : -(2^31 * Q) < a.val * b.val)
    (h2 : a.val * b.val < 2^31 * Q) :
    arith.mont_mul a b ⦃ r => -Q < r.val ∧ r.val < Q ∧ (r.val * 2^32 - a.val * b.val) % Q = 0 ⦄ := by
  unfold arith.mont_mul
  have ha := a.hBounds
  have hb := b.hBounds
  simp only [IScalarTy.I32_numBits_eq] at ha hb
  step*
  have hv : i2.val = a.val * b.val := by
    rw [i2_post, i_post, i1_post, i32_cast_i64_val, i32_cast_i64_val]
  have := montgomery_reduce_spec i2 (by rw [hv]; exact h1) (by rw [hv]; exact h2)
  rw [hv] at this
  exact this

/-- `reduce32` as a formula: `a - ⌊(a + 2^22) / 2^23⌋ q`, for `a ≤ 2^31 - 2^22 - 1`. -/
theorem reduce32_val (a : Std.I32) (h : a.val ≤ 2^31 - 2^22 - 1) :
    arith.reduce32 a ⦃ r => r.val = a.val - (a.val + 4194304) / 8388608 * Q ⦄ := by
  unfold arith.reduce32
  have ha := a.hBounds
  simp only [IScalarTy.I32_numBits_eq] at ha
  have hQ := params_Q_val
  have h1 : (1#i32 <<< 22#i32) = ok 4194304#i32 := by rfl
  rw [h1, bind_ok]
  step*

/-- The reduction to a small representative: congruent to `a` modulo `q` and in
`[-6283009, 6283008]`, for `a ≤ 2^31 - 2^22 - 1`. -/
theorem reduce32_spec (a : Std.I32) (h : a.val ≤ 2^31 - 2^22 - 1) :
    arith.reduce32 a ⦃ r => r.val % Q = a.val % Q ∧ -6283009 ≤ r.val ∧ r.val ≤ 6283008 ⦄ := by
  apply WP.spec_mono (reduce32_val a h)
  intro r hr
  have ha := a.hBounds
  simp only [IScalarTy.I32_numBits_eq] at ha
  simp only [Q] at *
  omega

/-- The upper end of `reduce32_spec`'s range is reached, at the largest input it takes. -/
theorem reduce32_max : arith.reduce32 2143289343#i32 ⦃ r => r.val = 6283008 ⦄ := by
  apply WP.spec_mono (reduce32_val _ (by decide))
  intro r hr
  rw [hr]; decide

/-- The conditional addition of `q`: the representative in `[0, q)` of an `a` in `(-q, q)`. -/
theorem caddq_spec (a : Std.I32) (h1 : -Q < a.val) (h2 : a.val < Q) :
    arith.caddq a ⦃ r => r.val = a.val % Q ⦄ := by
  unfold arith.caddq
  have hQ := params_Q_val
  have hb := a.hBounds
  simp only [IScalarTy.I32_numBits_eq] at hb
  step as ⟨i, hi, _⟩
  rw [Int.shiftRight_eq_div_pow] at hi
  rcases Int.lt_or_le a.val 0 with hn | hp
  · have hi' : i = (-1)#i32 := by
      apply IScalar.val_eq_imp; rw [hi]; simp only [Q] at *; simp; omega
    have ha : ((-1)#i32 &&& params.Q) = params.Q := by unfold params.Q; rfl
    subst hi'
    simp only [lift, ha, bind_ok]
    step*
  · have hi' : i = 0#i32 := by
      apply IScalar.val_eq_imp; rw [hi]; simp only [Q] at *; simp; omega
    have ha : (0#i32 &&& params.Q) = 0#i32 := by unfold params.Q; rfl
    subst hi'
    simp only [lift, ha, bind_ok]
    step*

/-- `reduce_poly`: `reduce32` on each coefficient. -/
theorem reduce_poly_spec (a : Array Std.I32 256#usize)
    (h : ∀ j < 256, (a.val[j]!).val ≤ 2^31 - 2^22 - 1) :
    arith.reduce_poly a ⦃ r => ∀ j < 256, (r.val[j]!).val % Q = (a.val[j]!).val % Q ∧
      -6283009 ≤ (r.val[j]!).val ∧ (r.val[j]!).val ≤ 6283008 ⦄ := by
  unfold arith.reduce_poly arith.reduce_poly_loop
  apply map_loop_rel_spec arith.reduce32
    (fun x r => r.val % Q = x.val % Q ∧ -6283009 ≤ r.val ∧ r.val ≤ 6283008)
    (fun x => x.val ≤ 2^31 - 2^22 - 1) reduce32_spec
  · intro b i; simp only [arith.reduce_poly_loop.body, params.N]
  · exact h

/-- `caddq_poly`: `caddq` on each coefficient. -/
theorem caddq_poly_spec (a : Array Std.I32 256#usize)
    (h : ∀ j < 256, -Q < (a.val[j]!).val ∧ (a.val[j]!).val < Q) :
    arith.caddq_poly a ⦃ r => ∀ j < 256, (r.val[j]!).val = (a.val[j]!).val % Q ⦄ := by
  unfold arith.caddq_poly arith.caddq_poly_loop
  apply map_loop_rel_spec arith.caddq (fun x r => r.val = x.val % Q)
    (fun x => -Q < x.val ∧ x.val < Q) (fun x hx => caddq_spec x hx.1 hx.2)
  · intro b i; simp only [arith.caddq_poly_loop.body, params.N]
  · exact h
