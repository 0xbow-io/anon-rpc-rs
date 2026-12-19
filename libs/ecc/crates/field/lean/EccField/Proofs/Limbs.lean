/-
The limb primitives of `src/limbs.rs` and the copy in `src/mont.rs`, proven on the extracted code
for every limb count `N`: the carry, borrow and multiply-accumulate steps, addition and
subtraction over `N` limbs, masked selection, the zero, equality and less-than masks, and
`resized`.

The value of a limb array is `val` (`Value.lean`), restated from u256num; its lemmas are
about lists of 64-bit words and hold for any limb count.
-/
import EccField.Funs
import EccField.Proofs.Value

open Aeneas Aeneas.Std Result

namespace ecc_field

theorem u64_ext {x y : Std.U64} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

theorem u64_size : UScalar.size .U64 = 2^64 := by simp; scalar_tac

/-! ## Words -/

@[step] theorem split_spec (x : Std.U128) :
    limbs.split x ⦃ r => r.1.val = x.val % 2^64 ∧ r.2.val = x.val / 2^64 ⦄ := by
  unfold limbs.split
  step*

@[step] theorem adc_spec (a b c : Std.U64) (hc : c.val ≤ 1) :
    limbs.adc a b c ⦃ r => r.1.val + 2^64 * r.2.val = a.val + b.val + c.val ∧ r.2.val ≤ 1 ⦄ := by
  unfold limbs.adc
  step*
  scalar_tac

@[step] theorem sbb_spec (a b c : Std.U64) (hc : c.val ≤ 1) :
    limbs.sbb a b c ⦃ r => r.1.val + b.val + c.val = a.val + 2^64 * r.2.val ∧ r.2.val ≤ 1 ⦄ := by
  unfold limbs.sbb
  step*
  split_ifs at d_post d1_post <;> simp_all <;> scalar_tac

@[step] theorem mac_spec (a b c carry : Std.U64) :
    limbs.mac a b c carry ⦃ r => r.1.val + 2^64 * r.2.val = a.val + b.val * c.val + carry.val ⦄ := by
  unfold limbs.mac
  step*

@[step] theorem wrapping_neg_spec (x : Std.U64) :
    core.num.U64.wrapping_neg x ⦃ y => y.val = (2^64 - x.val) % 2^64 ⦄ := by
  unfold core.num.U64.wrapping_neg
  rw [WP.spec_ok, core.num.U64.wrapping_sub_val_eq, u64_size]
  simp

/-- A mask word: all zeros or all ones. -/
def IsMask (c : Std.U64) : Prop := c.val = 0 ∨ c.val = 2^64 - 1

@[step] theorem mask_of_bit_spec (bit : Std.U64) (h : bit.val ≤ 1) :
    limbs.mask_of_bit bit ⦃ c => IsMask c ∧ (c.val = 0 ↔ bit.val = 0) ⦄ := by
  unfold limbs.mask_of_bit
  step as ⟨c, hc⟩
  unfold IsMask
  rw [hc]
  interval_cases hb : bit.val <;> norm_num

theorem and_mask (c x : Std.U64) (hc : IsMask c) :
    (c &&& x).val = if c.val = 0 then 0 else x.val := by
  rw [UScalar.val_and]
  rcases hc with h | h
  · simp [h]
  · have hx := u64_lt x
    simp only [h, show (2:Nat)^64 - 1 ≠ 0 by norm_num, ↓reduceIte]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem select_word (a b c : Std.U64) (hc : IsMask c) :
    (a ^^^ (c &&& (a ^^^ b))).val = if c.val = 0 then a.val else b.val := by
  rw [UScalar.val_xor, and_mask c _ hc]
  split
  · simp
  · rw [UScalar.val_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ## Limb arrays -/

theorem limbSum_eq_val {N : Std.Usize} (a : Array Std.U64 N) : limbSum a.val N.val = val a := rfl

/-- The weight of limb `i + 1` is `2^64` times that of limb `i`. -/
theorem pow_succ_limb (i : Nat) : 2^(64*(i+1)) = 2^(64*i) * 2^64 := by ring

theorem val_repeat_zero (N : Std.Usize) : val (Array.repeat N 0#u64) = 0 := by
  unfold val limbSum
  apply Finset.sum_eq_zero
  intro j _
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem add_loop_spec {N : Std.Usize} (a b out : Array Std.U64 N) (carry : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ N.val) (hc : carry.val ≤ 1)
    (hinv : limbSum out.val i.val + carry.val * 2^(64*i.val)
      = limbSum a.val i.val + limbSum b.val i.val) :
    limbs.add_loop a b out carry i ⦃ r => r.2.val ≤ 1 ∧
      val r.1 + r.2.val * 2^(64*N.val) = val a + val b ⦄ := by
  unfold limbs.add_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧
      limbSum x.1.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val)
        = limbSum a.val x.2.2.val + limbSum b.val x.2.2.val)
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold limbs.add_loop.body
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      subst a1_post i1_post i2_post
      simp only [Array.set_val_eq, i4_post, limbSum_set _ _ _ hlen, limbSum_succ] at *
      rw [getElem_eq_getD, getElem_eq_getD] at i3_post
      refine ⟨by scalar_tac, i3_post1, ?_, by scalar_tac⟩
      rw [pow_succ_limb]
      have h2 := congrArg (· * 2^(64*i.val)) i3_post
      simp only [add_mul] at h2
      linarith
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact ⟨hc, hinv⟩
  · exact ⟨hi, hc, hinv⟩

/-- `add`: the sum over `N` limbs and the carry out. -/
@[step] theorem add_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    limbs.add a b ⦃ r => r.2.val ≤ 1 ∧ val r.1 + r.2.val * 2^(64*N.val) = val a + val b ⦄ := by
  unfold limbs.add
  exact add_loop_spec a b _ 0#u64 0#usize (by simp) (by simp) (by simp [limbSum_zero])

theorem sub_loop_spec {N : Std.Usize} (a b out : Array Std.U64 N) (borrow : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ N.val) (hc : borrow.val ≤ 1)
    (hinv : limbSum out.val i.val + limbSum b.val i.val
      = limbSum a.val i.val + borrow.val * 2^(64*i.val)) :
    limbs.sub_loop a b out borrow i ⦃ r => r.2.val ≤ 1 ∧
      val r.1 + val b = val a + r.2.val * 2^(64*N.val) ⦄ := by
  unfold limbs.sub_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧
      limbSum x.1.val x.2.2.val + limbSum b.val x.2.2.val
        = limbSum a.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val))
  · rintro ⟨out, borrow, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold limbs.sub_loop.body
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      subst a1_post i1_post i2_post
      simp only [Array.set_val_eq, i4_post, limbSum_set _ _ _ hlen, limbSum_succ] at *
      rw [getElem_eq_getD, getElem_eq_getD] at i3_post
      refine ⟨by scalar_tac, i3_post1, ?_, by scalar_tac⟩
      rw [pow_succ_limb]
      have h2 := congrArg (· * 2^(64*i.val)) i3_post
      simp only [add_mul] at h2
      linarith
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact ⟨hc, hinv⟩
  · exact ⟨hi, hc, hinv⟩

/-- `sub`: the difference over `N` limbs and the borrow out. -/
@[step] theorem sub_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    limbs.sub a b ⦃ r => r.2.val ≤ 1 ∧ val r.1 + val b = val a + r.2.val * 2^(64*N.val) ⦄ := by
  unfold limbs.sub
  exact sub_loop_spec a b _ 0#u64 0#usize (by simp) (by simp) (by simp [limbSum_zero])

/-- The borrow of a subtraction of values below `2^(64 N)` is whether `a < b`. -/
theorem borrow_iff {N : Std.Usize} (a b d : Array Std.U64 N) (br : Std.U64) (hbr : br.val ≤ 1)
    (h : val d + val b = val a + br.val * 2^(64*N.val)) : br.val = 1 ↔ val a < val b := by
  have := val_lt d
  have := val_lt a
  have := val_lt b
  rcases (by omega : br.val = 0 ∨ br.val = 1) with h0 | h1
  · rw [h0] at h ⊢; omega
  · rw [h1] at h ⊢; omega

theorem select_loop_spec {N : Std.Usize} (a b : Array Std.U64 N) (mask : Std.U64)
    (hm : IsMask mask) (out : Array Std.U64 N) (i : Std.Usize) (hi : i.val ≤ N.val)
    (hinv : limbSum out.val i.val
      = if mask.val = 0 then limbSum a.val i.val else limbSum b.val i.val) :
    limbs.select_loop a b mask out i ⦃ r => val r = if mask.val = 0 then val a else val b ⦄ := by
  unfold limbs.select_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ limbSum x.1.val x.2.val
      = if mask.val = 0 then limbSum a.val x.2.val else limbSum b.val x.2.val)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold limbs.select_loop.body
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hw : i5.val = if mask.val = 0 then i1.val else i2.val := by
        rw [i5_post, u64_ext i4_post, u64_ext i3_post]; exact select_word i1 i2 mask hm
      subst a1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp only [Array.set_val_eq, i6_post, limbSum_set _ _ _ hlen, limbSum_succ, hinv, hw]
      rw [i1_post, i2_post, getElem_eq_getD, getElem_eq_getD]
      split <;> rfl
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact hinv
  · exact ⟨hi, hinv⟩

/-- `select`: `a` for a zero mask, `b` for an all-ones one. -/
@[step] theorem select_spec {N : Std.Usize} (a b : Array Std.U64 N) (mask : Std.U64)
    (hm : IsMask mask) :
    limbs.select a b mask ⦃ r => val r = if mask.val = 0 then val a else val b ⦄ := by
  unfold limbs.select
  exact select_loop_spec a b mask hm _ 0#usize (by simp) (by simp [limbSum_zero])

/-- A sum of limbs is zero exactly when the last limb and the sum below it are. -/
theorem limbSum_succ_eq_zero (l : List Std.U64) (i : Nat) :
    limbSum l (i+1) = 0 ↔ limbSum l i = 0 ∧ (l.getD i 0#u64).val = 0 := by
  rw [limbSum_succ]
  have : 0 < 2^(64*i) := by positivity
  constructor
  · intro h
    have h2 : (l.getD i 0#u64).val * 2^(64*i) = 0 := by omega
    exact ⟨by omega, by simpa [this.ne'] using h2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

theorem is_zero_mask_loop_spec {N : Std.Usize} (a : Array Std.U64 N) (any : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ N.val) (hinv : any.val = 0 ↔ limbSum a.val i.val = 0) :
    limbs.is_zero_mask_loop a any i ⦃ r => r.val = 0 ↔ val a = 0 ⦄ := by
  unfold limbs.is_zero_mask_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ (x.1.val = 0 ↔ limbSum a.val x.2.val = 0))
  · rintro ⟨any, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold limbs.is_zero_mask_loop.body ct_choice.barrier.hide
    simp only [bind_ok]
    split
    · step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post, limbSum_succ_eq_zero, any1_post, UScalar.val_or, Nat.or_eq_zero_iff, hinv,
        i2_post, getElem_eq_getD]
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact hinv
  · exact ⟨hi, hinv⟩

/-- `is_zero_word`: all ones exactly for zero. -/
@[step] theorem is_zero_word_spec (x : Std.U64) :
    limbs.is_zero_word x ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ x.val = 0) ⦄ := by
  unfold limbs.is_zero_word
  step as ⟨d, borrow, hd, hb⟩
  step as ⟨c, hc1, hc2⟩
  refine ⟨hc1, ?_⟩
  have hd1 := u64_lt d
  have hx := u64_lt x
  rw [ne_eq, hc2]
  have h1 : (1#u64).val = 1 := rfl
  have h0 : (0#u64).val = 0 := rfl
  omega

/-- `is_zero_mask`: all ones exactly when every limb is zero. -/
@[step] theorem is_zero_mask_spec {N : Std.Usize} (a : Array Std.U64 N) :
    limbs.is_zero_mask a ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ val a = 0) ⦄ := by
  unfold limbs.is_zero_mask
  step with is_zero_mask_loop_spec a 0#u64 0#usize (by simp) (by simp [limbSum_zero]) as ⟨any, hany⟩
  step as ⟨c, hc1, hc2⟩
  exact ⟨hc1, hc2.trans hany⟩

theorem xor_eq_zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have : x ^^^ (x ^^^ y) = x ^^^ 0 := by rw [h]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
    exact this.symm
  · rintro rfl; exact Nat.xor_self x

theorem eq_mask_loop_spec {N : Std.Usize} (a b : Array Std.U64 N) (any : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ N.val)
    (hinv : any.val = 0 ↔ limbSum a.val i.val = limbSum b.val i.val) :
    limbs.eq_mask_loop a b any i ⦃ r => r.val = 0 ↔ val a = val b ⦄ := by
  unfold limbs.eq_mask_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧
      (x.1.val = 0 ↔ limbSum a.val x.2.val = limbSum b.val x.2.val))
  · rintro ⟨any, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold limbs.eq_mask_loop.body ct_choice.barrier.hide
    simp only [bind_ok]
    split
    · have hlt : i.val < N.val := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨d, hd⟩
      step as ⟨any', hany⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi', hany, UScalar.val_or, Nat.or_eq_zero_iff, hinv, hd, UScalar.val_xor,
        xor_eq_zero_iff, hx, hy, getElem_eq_getD, getElem_eq_getD, limbSum_succ, limbSum_succ]
      have ha := limbSum_lt a.val i.val
      have hb := limbSum_lt b.val i.val
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]
      · intro h
        have hmod := congrArg (· % 2^(64*i.val)) h
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
        refine ⟨hmod, ?_⟩
        rw [hmod] at h
        have : 0 < 2^(64*i.val) := by positivity
        exact Nat.eq_of_mul_eq_mul_right this (by omega)
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact hinv
  · exact ⟨hi, hinv⟩

/-- `eq_mask`: all ones exactly when the values are equal. -/
@[step] theorem eq_mask_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    limbs.eq_mask a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ val a = val b) ⦄ := by
  unfold limbs.eq_mask
  step with eq_mask_loop_spec a b 0#u64 0#usize (by simp) (by simp [limbSum_zero]) as ⟨d, hd⟩
  step as ⟨c, hc1, hc2⟩
  exact ⟨hc1, hc2.trans hd⟩

/-- Equal sums of the low `n` limbs have equal limbs below `n`. -/
theorem limbSum_eq_getD (l l' : List Std.U64) (n i : Nat) (hi : i < n)
    (h : limbSum l n = limbSum l' n) : (l.getD i 0#u64).val = (l'.getD i 0#u64).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [limbSum_succ, limbSum_succ] at h
    have ha := limbSum_lt l n
    have hb := limbSum_lt l' n
    have hmod := congrArg (· % 2^(64*n)) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    by_cases hlt : i < n
    · exact ih hlt hmod
    · have heq : i = n := by omega
      rw [heq]
      rw [hmod] at h
      have : 0 < 2^(64*n) := by positivity
      exact Nat.eq_of_mul_eq_mul_right this (by omega)

/-- `lt_mask`: all ones exactly when `a < b`. -/
@[step] theorem lt_mask_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    limbs.lt_mask a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ val a < val b) ⦄ := by
  unfold limbs.lt_mask
  step as ⟨d, br, hbr, h⟩
  step as ⟨c, hc1, hc2⟩
  refine ⟨hc1, ?_⟩
  rw [ne_eq, hc2, ← borrow_iff a b d br hbr h]
  omega

theorem resized_loop_spec {N M : Std.Usize} (value : Array Std.U64 N) (out : Array Std.U64 M)
    (i : Std.Usize) (hNM : N = M) (hi : i.val ≤ M.val)
    (hinv : limbSum out.val i.val = limbSum value.val i.val) :
    mont.resized_loop value out i ⦃ r => val r = val value ⦄ := by
  unfold mont.resized_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 M × Std.Usize) => M.val - x.2.val)
    (fun x => x.2.val ≤ M.val ∧ limbSum x.1.val x.2.val = limbSum value.val x.2.val)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold mont.resized_loop.body
    split
    · have hiN : i.val < N.val := by subst hNM; scalar_tac
      step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      subst a_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp only [Array.set_val_eq, i2_post, limbSum_set _ _ _ hlen, limbSum_succ, hinv]
      rw [i1_post, getElem_eq_getD]
    · have : i.val = M.val := by scalar_tac
      rw [WP.spec_ok]
      subst hNM
      simp only [val, ← this]
      exact hinv
  · exact ⟨hi, hinv⟩

/-- `resized`: the same value at the same limb count. -/
@[step] theorem resized_spec {N : Std.Usize} (M : Std.Usize) (value : Array Std.U64 N)
    (hNM : N = M) : mont.resized M value ⦃ r => val r = val value ⦄ := by
  unfold mont.resized
  step
  exact resized_loop_spec value _ 0#usize hNM (by simp) (by simp [limbSum_zero])

end ecc_field
