/-
The word implementations of `CtEq`, `CtSelect` and `CtOrd` (`src/traits.rs`), proven on the
extracted code for every input: each `ct_difference` is zero exactly when its operands are equal,
each `ct_select` returns `if_true` for a true choice and `if_false` for a false one, and each
`ct_lt` is the choice of `self < other`. The trait's provided `ct_eq`, `ct_ne`, `ct_assign`,
`ct_swap`, `ct_gt`, `ct_le` and `ct_ge` follow from them for any implementation that meets those
specifications.
-/
import Ct.Proofs.Choice

open Aeneas Aeneas.Std Result

namespace ct_choice

/-- What a `ct_difference` promises: zero exactly when the operands are equal. -/
def Differs {T : Type _} (a b : T) (d : Std.U64) : Prop := d.val = 0 ↔ a = b

theorem nat_xor_eq_zero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have : x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [this, h, Nat.zero_xor]
  · intro h; rw [h, Nat.xor_self]

theorem uscalar_xor_differs {ty : UScalarTy} (a b : UScalar ty) :
    (a ^^^ b).val = 0 ↔ a = b := by
  rw [UScalar.val_xor, nat_xor_eq_zero]
  exact ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

@[step] theorem lift_from_u64_u8 (x : Std.U8) :
    lift (core.convert.num.FromU64U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U8.from_val_eq]

@[step] theorem lift_from_u64_u16 (x : Std.U16) :
    lift (core.convert.num.FromU64U16.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U16.from_val_eq]

@[step] theorem lift_from_u64_u32 (x : Std.U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U32.from_val_eq]

@[step] theorem lift_from_u128_u64 (x : Std.U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU128U64.from_val_eq]

@[step] theorem u8_ct_difference_spec (a b : Std.U8) :
    U8.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold U8.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  rw [core.convert.num.FromU64U8.from_val_eq, i_post]
  exact uscalar_xor_differs a b

@[step] theorem u16_ct_difference_spec (a b : Std.U16) :
    U16.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold U16.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  rw [core.convert.num.FromU64U16.from_val_eq, i_post]
  exact uscalar_xor_differs a b

@[step] theorem u32_ct_difference_spec (a b : Std.U32) :
    U32.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold U32.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  rw [core.convert.num.FromU64U32.from_val_eq, i_post]
  exact uscalar_xor_differs a b

@[step] theorem u64_ct_difference_spec (a b : Std.U64) :
    U64.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold U64.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  rw [WP.spec_ok]
  exact uscalar_xor_differs a b

@[step] theorem choice_ct_difference_spec (a b : Std.U64) :
    choice.Choice.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold choice.Choice.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  subst_vars
  exact uscalar_xor_differs _ _

theorem usize_lt (x : Std.Usize) : x.val < 2^64 := by
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.Usize_numBits_eq]; omega

@[step] theorem usize_ct_difference_spec (a b : Std.Usize) :
    Usize.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold Usize.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_refl _) (usize_lt _)), i_post]
  exact uscalar_xor_differs a b

/-- A 128-bit word is zero exactly when both its 64-bit halves are. -/
theorem halves_zero (d : Nat) (hd : d < 2^128) :
    d % 2^64 ||| (d >>> 64) % 2^64 = 0 ↔ d = 0 := by
  rw [Nat.or_eq_zero_iff, Nat.shiftRight_eq_div_pow]
  have e64 : (2:Nat)^64 = 18446744073709551616 := by norm_num
  have e128 : (2:Nat)^128 = 340282366920938463463374607431768211456 := by norm_num
  rw [e64, e128] at *
  omega

@[step] theorem u128_ct_difference_spec (a b : Std.U128) :
    U128.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold U128.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  rw [i_post, i2_post, UScalar.val_or, UScalar.cast_val_eq, UScalar.cast_val_eq,
    UScalarTy.U64_numBits_eq,
    i1_post, difference_post, halves_zero _ (by scalar_tac)]
  exact uscalar_xor_differs a b

theorem iscalar_bv_ext {ty : IScalarTy} (a b : IScalar ty) : a.bv = b.bv ↔ a = b := by
  cases a; cases b; simp

theorem uscalar_bv_ext {ty : UScalarTy} (a b : UScalar ty) : a.bv = b.bv ↔ a = b := by
  cases a; cases b; simp

/-- The narrow select's arithmetic, for a mask of `n` bits. -/
theorem select_bits (n : Nat) (b : Bool) (x y : Nat) (hx : x < 2^n) (hy : y < 2^n) :
    x ^^^ ((if b then 2^n - 1 else 0) &&& (x ^^^ y)) = if b then y else x := by
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy),
      ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- A choice's mask cut to `n ≤ 64` bits is the `n`-bit mask of its flag. -/
theorem mask_mod (n : Nat) (hn : n ≤ 64) (b : Bool) :
    maskOf b % 2^n = if b then 2^n - 1 else 0 := by
  unfold maskOf
  cases b
  · simp
  · simp only [↓reduceIte]
    interval_cases n <;> decide

theorem narrow_select {ty : UScalarTy} (hn : ty.numBits ≤ 64) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) (f t r : UScalar ty)
    (hr : r.val = f.val ^^^ ((c.val % 2^ty.numBits) &&& (f.val ^^^ t.val))) :
    r = if x then t else f := by
  unfold IsChoice at hc
  rw [hc, mask_mod _ hn, select_bits _ x _ _ f.hBounds t.hBounds] at hr
  split <;> apply UScalar.eq_of_val_eq <;> simp_all

@[step] theorem u8_ct_select_spec (f t : Std.U8) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    U8.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold U8.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*
  subst_vars
  exact narrow_select (by simp) _ x hc f t _
    (by simp [UScalar.cast_val_eq, i2_post, i1_post, UScalar.val_and, UScalar.val_xor])

@[step] theorem u16_ct_select_spec (f t : Std.U16) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    U16.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold U16.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*
  subst_vars
  exact narrow_select (by simp) _ x hc f t _
    (by simp [UScalar.cast_val_eq, i2_post, i1_post, UScalar.val_and, UScalar.val_xor])

@[step] theorem u32_ct_select_spec (f t : Std.U32) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    U32.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold U32.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*
  subst_vars
  exact narrow_select (by simp) _ x hc f t _
    (by simp [UScalar.cast_val_eq, i2_post, i1_post, UScalar.val_and, UScalar.val_xor])

@[step] theorem usize_ct_select_spec (f t : Std.Usize) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) :
    Usize.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold Usize.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*
  subst_vars
  exact narrow_select (by rcases System.Platform.numBits_eq with h | h <;> simp [h]) _ x hc f t _
    (by simp [UScalar.cast_val_eq, i2_post, i1_post, UScalar.val_and, UScalar.val_xor])

@[step] theorem u64_ct_select_spec (f t : Std.U64) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    U64.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold U64.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*

@[step] theorem choice_ct_select_spec (f t : Std.U64) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) (p q : Bool) (hf : IsChoice f p) (ht : IsChoice t q) :
    choice.Choice.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r =>
      IsChoice r (if x then q else p) ⦄ := by
  unfold choice.Choice.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*
  cases x <;> cases p <;> cases q <;> simp_all [IsChoice]

/-- The 128-bit select's mask: the choice's word in both halves. -/
theorem wide_mask (b : Bool) :
    (maskOf b <<< 64) % 2^128 ||| maskOf b = if b then 2^128 - 1 else 0 := by
  cases b <;> decide

@[step] theorem u128_ct_select_spec (f t : Std.U128) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) :
    U128.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold U128.Insts.Ct_choiceTraitsCtSelect.ct_select
  step*
  unfold IsChoice at hc
  have hm : mask.val = if x then 2^128 - 1 else 0 := by
    have hs : U128.size = 2^128 := by rw [U128.size_def, U128.numBits_def]; rfl
    rw [mask_post, UScalar.val_or, i2_post, i3_post, i1_post, i_post, hc, hs]
    exact wide_mask x
  have hsel := select_bits 128 x f.val t.val f.hBounds t.hBounds
  rw [← hm] at hsel
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_xor, i5_post, UScalar.val_and, i4_post, UScalar.val_xor, hsel]
  cases x <;> rfl

@[step] theorem i8_cast_unsigned_spec (x : Std.I8) :
    core.num.I8.cast_unsigned x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.I8.cast_unsigned
  rw [WP.spec_ok]

@[step] theorem u8_cast_signed_spec (x : Std.U8) :
    core.num.U8.cast_signed x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.U8.cast_signed
  rw [WP.spec_ok]

@[step] theorem i8_ct_difference_spec (a b : Std.I8) :
    I8.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold I8.Insts.Ct_choiceTraitsCtEq.ct_difference
  step as ⟨ua, hua⟩
  step as ⟨ub, hub⟩
  step as ⟨d, hd⟩
  unfold Differs at *
  rw [hd, ← uscalar_bv_ext, ← iscalar_bv_ext]
  cases ua; cases ub; cases a; cases b
  simp_all

@[step] theorem i8_ct_select_spec (f t : Std.I8) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) :
    I8.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold I8.Insts.Ct_choiceTraitsCtSelect.ct_select
  step as ⟨uf, huf⟩
  step as ⟨ut, hut⟩
  step as ⟨ur, hur⟩
  step as ⟨r, hr⟩
  apply (iscalar_bv_ext _ _).mp
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte] at hur ⊢
    subst hur; exact hr.trans huf
  · simp only [↓reduceIte] at hur ⊢
    subst hur; exact hr.trans hut

@[step] theorem i16_cast_unsigned_spec (x : Std.I16) :
    core.num.I16.cast_unsigned x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.I16.cast_unsigned
  rw [WP.spec_ok]

@[step] theorem u16_cast_signed_spec (x : Std.U16) :
    core.num.U16.cast_signed x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.U16.cast_signed
  rw [WP.spec_ok]

@[step] theorem i16_ct_difference_spec (a b : Std.I16) :
    I16.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold I16.Insts.Ct_choiceTraitsCtEq.ct_difference
  step as ⟨ua, hua⟩
  step as ⟨ub, hub⟩
  step as ⟨d, hd⟩
  unfold Differs at *
  rw [hd, ← uscalar_bv_ext, ← iscalar_bv_ext]
  cases ua; cases ub; cases a; cases b
  simp_all

@[step] theorem i16_ct_select_spec (f t : Std.I16) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) :
    I16.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold I16.Insts.Ct_choiceTraitsCtSelect.ct_select
  step as ⟨uf, huf⟩
  step as ⟨ut, hut⟩
  step as ⟨ur, hur⟩
  step as ⟨r, hr⟩
  apply (iscalar_bv_ext _ _).mp
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte] at hur ⊢
    subst hur; exact hr.trans huf
  · simp only [↓reduceIte] at hur ⊢
    subst hur; exact hr.trans hut

@[step] theorem i32_cast_unsigned_spec (x : Std.I32) :
    core.num.I32.cast_unsigned x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.I32.cast_unsigned
  rw [WP.spec_ok]

@[step] theorem u32_cast_signed_spec (x : Std.U32) :
    core.num.U32.cast_signed x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.U32.cast_signed
  rw [WP.spec_ok]

@[step] theorem i32_ct_difference_spec (a b : Std.I32) :
    I32.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold I32.Insts.Ct_choiceTraitsCtEq.ct_difference
  step as ⟨ua, hua⟩
  step as ⟨ub, hub⟩
  step as ⟨d, hd⟩
  unfold Differs at *
  rw [hd, ← uscalar_bv_ext, ← iscalar_bv_ext]
  cases ua; cases ub; cases a; cases b
  simp_all

@[step] theorem i32_ct_select_spec (f t : Std.I32) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) :
    I32.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold I32.Insts.Ct_choiceTraitsCtSelect.ct_select
  step as ⟨uf, huf⟩
  step as ⟨ut, hut⟩
  step as ⟨ur, hur⟩
  step as ⟨r, hr⟩
  apply (iscalar_bv_ext _ _).mp
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte] at hur ⊢
    subst hur; exact hr.trans huf
  · simp only [↓reduceIte] at hur ⊢
    subst hur; exact hr.trans hut

@[step] theorem i64_cast_unsigned_spec (x : Std.I64) :
    core.num.I64.cast_unsigned x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.I64.cast_unsigned
  rw [WP.spec_ok]

@[step] theorem u64_cast_signed_spec (x : Std.U64) :
    core.num.U64.cast_signed x ⦃ y => y.bv = x.bv ⦄ := by
  unfold core.num.U64.cast_signed
  rw [WP.spec_ok]

@[step] theorem i64_ct_difference_spec (a b : Std.I64) :
    I64.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold I64.Insts.Ct_choiceTraitsCtEq.ct_difference
  step as ⟨ua, hua⟩
  step as ⟨ub, hub⟩
  step as ⟨d, hd⟩
  unfold Differs at *
  rw [hd, ← uscalar_bv_ext, ← iscalar_bv_ext]
  cases ua; cases ub; cases a; cases b
  simp_all

@[step] theorem i64_ct_select_spec (f t : Std.I64) (c : Std.U64) (x : Bool)
    (hc : IsChoice c x) :
    I64.Insts.Ct_choiceTraitsCtSelect.ct_select f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold I64.Insts.Ct_choiceTraitsCtSelect.ct_select
  step as ⟨uf, huf⟩
  step as ⟨ut, hut⟩
  step as ⟨ur, hur⟩
  step as ⟨r, hr⟩
  apply (iscalar_bv_ext _ _).mp
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte] at hur ⊢
    subst hur; exact hr.trans huf
  · simp only [↓reduceIte] at hur ⊢
    subst hur; exact hr.trans hut

@[step] theorem u8_ct_lt_spec (a b : Std.U8) :
    U8.Insts.Ct_choiceTraitsCtOrd.ct_lt a b ⦃ c => IsChoice c (decide (a.val < b.val)) ⦄ := by
  unfold U8.Insts.Ct_choiceTraitsCtOrd.ct_lt
  step*

@[step] theorem u16_ct_lt_spec (a b : Std.U16) :
    U16.Insts.Ct_choiceTraitsCtOrd.ct_lt a b ⦃ c => IsChoice c (decide (a.val < b.val)) ⦄ := by
  unfold U16.Insts.Ct_choiceTraitsCtOrd.ct_lt
  step*

@[step] theorem u32_ct_lt_spec (a b : Std.U32) :
    U32.Insts.Ct_choiceTraitsCtOrd.ct_lt a b ⦃ c => IsChoice c (decide (a.val < b.val)) ⦄ := by
  unfold U32.Insts.Ct_choiceTraitsCtOrd.ct_lt
  step*

@[step] theorem u64_ct_lt_spec (a b : Std.U64) :
    U64.Insts.Ct_choiceTraitsCtOrd.ct_lt a b ⦃ c => IsChoice c (decide (a.val < b.val)) ⦄ := by
  unfold U64.Insts.Ct_choiceTraitsCtOrd.ct_lt
  simp only [lift, core.convert.FromSame.from]
  step*

@[step] theorem usize_ct_lt_spec (a b : Std.Usize) :
    Usize.Insts.Ct_choiceTraitsCtOrd.ct_lt a b ⦃ c => IsChoice c (decide (a.val < b.val)) ⦄ := by
  unfold Usize.Insts.Ct_choiceTraitsCtOrd.ct_lt
  step*
  have ha := usize_lt a
  have hb := usize_lt b
  simp_all [UScalar.cast_val_eq, Nat.mod_eq_of_lt]

/-- The provided `ct_eq`: the choice of equality, for any `ct_difference` that meets
`Differs`. -/
@[step] theorem ct_eq_default_spec {T : Type _} [DecidableEq T] (inst : traits.CtEq T)
    (h : ∀ a b, inst.ct_difference a b ⦃ d => Differs a b d ⦄) (a b : T) :
    traits.CtEq.ct_eq.default inst a b ⦃ c => IsChoice c (decide (a = b)) ⦄ := by
  unfold traits.CtEq.ct_eq.default
  step with h a b as ⟨d, hd⟩
  step as ⟨c, hc⟩
  unfold Differs at hd
  have key : (d.val == 0) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact hd
  rwa [key] at hc

/-- The provided `ct_ne`: the choice of inequality. -/
@[step] theorem ct_ne_default_spec {T : Type _} [DecidableEq T] (inst : traits.CtEq T)
    (h : ∀ a b, inst.ct_difference a b ⦃ d => Differs a b d ⦄) (a b : T) :
    traits.CtEq.ct_ne.default inst a b ⦃ c => IsChoice c (decide (a ≠ b)) ⦄ := by
  unfold traits.CtEq.ct_ne.default
  step with h a b as ⟨d, hd⟩
  step as ⟨c, hc⟩
  unfold Differs at hd
  have key : (d.val != 0) = decide (a ≠ b) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff, hd]
  rwa [key] at hc

/-- The provided `ct_assign`: `other` for a true choice, `self` unchanged for a false one. -/
@[step] theorem ct_assign_default_spec {T : Type _} (inst : traits.CtSelect T)
    (h : ∀ f t c x, IsChoice c x → inst.ct_select f t c ⦃ r => r = if x then t else f ⦄)
    (s o : T) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    traits.CtSelect.ct_assign.default inst s o c ⦃ r => r = if x then o else s ⦄ := by
  unfold traits.CtSelect.ct_assign.default
  exact h s o c x hc

/-- The provided `ct_swap`: the pair swapped for a true choice, unchanged for a false one. -/
@[step] theorem ct_swap_default_spec {T : Type _} (inst : traits.CtSelect T)
    (h : ∀ f t c x, IsChoice c x → inst.ct_select f t c ⦃ r => r = if x then t else f ⦄)
    (a b : T) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    traits.CtSelect.ct_swap.default inst a b c ⦃ r => r = if x then (b, a) else (a, b) ⦄ := by
  unfold traits.CtSelect.ct_swap.default
  step with h a b c x hc as ⟨first, hf⟩
  step with h b a c x hc as ⟨second, hs⟩
  cases x <;> simp_all

/-- The provided `ct_gt`, `ct_le` and `ct_ge`, for any `ct_lt` that is the choice of `<` on a
key (the words' `val`). -/
@[step] theorem ct_gt_default_spec {T : Type _} (inst : traits.CtOrd T) (key : T → Nat)
    (h : ∀ a b, inst.ct_lt a b ⦃ c => IsChoice c (decide (key a < key b)) ⦄) (a b : T) :
    traits.CtOrd.ct_gt.default inst a b ⦃ c => IsChoice c (decide (key a > key b)) ⦄ := by
  unfold traits.CtOrd.ct_gt.default
  exact h b a

@[step] theorem ct_le_default_spec {T : Type _} (inst : traits.CtOrd T) (key : T → Nat)
    (h : ∀ a b, inst.ct_lt a b ⦃ c => IsChoice c (decide (key a < key b)) ⦄) (a b : T) :
    traits.CtOrd.ct_le.default inst a b ⦃ c => IsChoice c (decide (key a ≤ key b)) ⦄ := by
  unfold traits.CtOrd.ct_le.default
  step with h b a as ⟨c, hc⟩
  step as ⟨r, hr⟩
  have key : (!decide (key b < key a)) = decide (key a ≤ key b) := by
    simp [Nat.not_lt]
  rwa [key] at hr

@[step] theorem ct_ge_default_spec {T : Type _} (inst : traits.CtOrd T) (key : T → Nat)
    (h : ∀ a b, inst.ct_lt a b ⦃ c => IsChoice c (decide (key a < key b)) ⦄) (a b : T) :
    traits.CtOrd.ct_ge.default inst a b ⦃ c => IsChoice c (decide (key a ≥ key b)) ⦄ := by
  unfold traits.CtOrd.ct_ge.default
  step with h a b as ⟨c, hc⟩
  step as ⟨r, hr⟩
  have key : (!decide (key a < key b)) = decide (key a ≥ key b) := by
    simp [Nat.not_lt]
  rwa [key] at hr

end ct_choice
