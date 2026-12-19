/-
`Choice` (`src/choice.rs`), proven on the extracted code for every input. A choice holds a mask
word, all zeros for false and all ones for true (`IsChoice`): every constructor makes one from
its input as the Rust documents say, `and`, `or`, `xor` and `complement` act on the flags,
`select` picks a word by it, and `to_bool` reads it back. The operators `!`, `&`, `|`, `^`, their
assigning forms and `bool::from` are those functions.

The barrier `barrier::hide` is the identity and `u64::wrapping_neg` is negation modulo 2^64
(`Ct/FunsExternal.lean`).
-/
import Ct.Funs
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result

namespace ct_choice

/-- The mask word of a flag: all ones for true, zero for false. -/
def maskOf (b : Bool) : Nat := if b then 2^64 - 1 else 0

/-- A choice's word is the mask of the flag `b`. -/
def IsChoice (c : Std.U64) (b : Bool) : Prop := c.val = maskOf b

theorem u64_lt (x : Std.U64) : x.val < 2^64 := by scalar_tac

theorem u64_ext {x y : Std.U64} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

/-- `u64::wrapping_neg`: `2^64 - x` modulo `2^64`. -/
@[step] theorem wrapping_neg_spec (x : Std.U64) :
    core.num.U64.wrapping_neg x ⦃ r => r.val = (2^64 - x.val) % 2^64 ⦄ := by
  unfold core.num.U64.wrapping_neg
  rw [WP.spec_ok]
  change (-x.bv).toNat = (2^64 - x.bv.toNat) % 2^64
  rw [BitVec.toNat_neg]

@[step] theorem hide_spec (x : Std.U64) : barrier.hide x ⦃ r => r = x ⦄ := by
  unfold barrier.hide
  simp [WP.spec_ok]

@[step] theorem hide_in_register_spec (x : Std.U64) :
    barrier.hide_in_register x ⦃ r => r = x ⦄ := by
  unfold barrier.hide_in_register
  simp [WP.spec_ok]

@[step] theorem hidden_spec (m : Std.U64) : choice.Choice.hidden m ⦃ r => r = m ⦄ := by
  unfold choice.Choice.hidden
  step*

theorem maskOf_and (x y : Bool) : maskOf x &&& maskOf y = maskOf (x && y) := by
  cases x <;> cases y <;> decide

theorem maskOf_or (x y : Bool) : maskOf x ||| maskOf y = maskOf (x || y) := by
  cases x <;> cases y <;> decide

theorem maskOf_xor (x y : Bool) : maskOf x ^^^ maskOf y = maskOf (x ^^ y) := by
  cases x <;> cases y <;> decide

theorem maskOf_lt (b : Bool) : maskOf b < 2^64 := by
  cases b <;> decide

/-- A word and'ed with a mask: the word for true, zero for false. -/
theorem and_mask (b : Bool) (x : Nat) (hx : x < 2^64) :
    maskOf b &&& x = if b then x else 0 := by
  cases b
  · simp [maskOf]
  · simp only [maskOf, ↓reduceIte]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- The select's arithmetic: `a ^ (mask & (a ^ b))` is `a` for false and `b` for true. -/
theorem select_word (b : Bool) (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    x ^^^ (maskOf b &&& (x ^^^ y)) = if b then y else x := by
  rw [and_mask b _ (Nat.xor_lt_two_pow hx hy)]
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- `nonzero_mask`'s arithmetic: the top bit of `w | -w` is set exactly when `w` is nonzero. -/
theorem nonzero_bit (a : Nat) (ha : a < 2^64) :
    (a ||| (2^64 - a) % 2^64) >>> 63 = if a = 0 then 0 else 1 := by
  rw [Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e64 : (2:Nat)^64 = 18446744073709551616 := by norm_num
  have e63 : (2:Nat)^63 = 9223372036854775808 := by norm_num
  rw [e64, e63] at *
  split
  · subst_vars; decide
  · have h1 : a / 9223372036854775808 ≤ 1 := by omega
    have h2 : (18446744073709551616 - a) % 18446744073709551616 / 9223372036854775808 ≤ 1 := by
      omega
    have h3 : a / 9223372036854775808 = 1 ∨
        (18446744073709551616 - a) % 18446744073709551616 / 9223372036854775808 = 1 := by omega
    generalize a / 9223372036854775808 = p at *
    generalize (18446744073709551616 - a) % 18446744073709551616 / 9223372036854775808 = q at *
    interval_cases p <;> interval_cases q <;> simp_all

@[step] theorem nonzero_mask_spec (w : Std.U64) :
    choice.nonzero_mask w ⦃ r => IsChoice r (w.val != 0) ⦄ := by
  unfold choice.nonzero_mask
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨r, hr⟩
  have hw := u64_lt w
  have hbit : i2.val = if w.val = 0 then 0 else 1 := by
    rw [hi2, hi1, UScalar.val_or, hi]; exact nonzero_bit _ hw
  unfold IsChoice maskOf
  rw [hr, hbit]
  by_cases h : w.val = 0 <;> simp [h]

@[step] theorem from_bit_spec (bit : Std.U64) (h : bit.val ≤ 1) :
    choice.Choice.from_bit bit ⦃ c => IsChoice c (bit.val == 1) ⦄ := by
  unfold choice.Choice.from_bit
  step*
  subst_vars
  unfold IsChoice maskOf
  rw [i_post]
  rcases (by omega : bit.val = 0 ∨ bit.val = 1) with hb | hb <;> norm_num [hb]

/-- A word that isn't a bit is refused. -/
theorem from_bit_refuses (bit : Std.U64) (h : 1 < bit.val) :
    choice.Choice.from_bit bit = fail .assertionFailure := by
  unfold choice.Choice.from_bit
  have hle : ¬ bit ≤ 1#u64 := by scalar_tac
  simp [massert, hle]

@[step] theorem from_bool_spec (b : Bool) :
    choice.Choice.from_bool b ⦃ c => IsChoice c b ⦄ := by
  unfold choice.Choice.from_bool
  simp only [lift, bind_tc_ok]
  have hbit : (core.convert.num.FromU64Bool.from b).val ≤ 1 := by cases b <;> decide
  step with from_bit_spec _ hbit as ⟨c, hc⟩
  have hb : ((core.convert.num.FromU64Bool.from b).val == 1) = b := by cases b <;> decide
  rw [hb] at hc
  exact hc

@[step] theorem from_mask_spec (m : Std.U64) (b : Bool) (h : IsChoice m b) :
    choice.Choice.from_mask m ⦃ c => c = m ⦄ := by
  unfold choice.Choice.from_mask
  have hm : m = 0#u64 ∨ m = core.num.U64.MAX := by
    unfold IsChoice maskOf at h
    cases b
    · left; apply u64_ext; simpa using h
    · right; apply u64_ext; simp only [↓reduceIte] at h; rw [h]; rfl
  step*

/-- A word that is neither mask is refused. -/
theorem from_mask_refuses (m : Std.U64) (h0 : m.val ≠ 0) (h1 : m.val ≠ 2 ^ 64 - 1) :
    choice.Choice.from_mask m = fail .assertionFailure := by
  unfold choice.Choice.from_mask
  have hz : m ≠ 0#u64 := by intro e; apply h0; rw [e]; rfl
  have hm : m ≠ core.num.U64.MAX := by intro e; apply h1; rw [e]; rfl
  simp [massert, hz, hm]

@[step] theorem from_nonzero_spec (w : Std.U64) :
    choice.Choice.from_nonzero w ⦃ c => IsChoice c (w.val != 0) ⦄ := by
  unfold choice.Choice.from_nonzero
  step*
  subst_vars
  assumption

theorem not_val (x : Std.U64) : (~~~x).val = 2^64 - 1 - x.val := by
  simp only [UScalar.val, UScalar.bv_not, BitVec.toNat_not]
  rfl

@[step] theorem from_zero_spec (w : Std.U64) :
    choice.Choice.from_zero w ⦃ c => IsChoice c (w.val == 0) ⦄ := by
  unfold choice.Choice.from_zero
  step as ⟨i, hi⟩
  step*
  subst_vars
  unfold IsChoice maskOf at *
  rw [not_val, hi]
  by_cases h : w.val = 0 <;> simp [h]

@[step] theorem from_eq_spec (a b : Std.U64) :
    choice.Choice.from_eq a b ⦃ c => IsChoice c (a.val == b.val) ⦄ := by
  unfold choice.Choice.from_eq
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have : (i.val == 0) = (a.val == b.val) := by
    rw [hi, UScalar.val_xor]
    simp
  rwa [this] at hc

/-- `lt_mask`'s arithmetic: the top 64 bits of `a - b` modulo `2^128` are all ones exactly when
`a < b`. -/
theorem lt_bits (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    (((a + (2^128 - b)) % 2^128) >>> 64) % 2^64 = maskOf (decide (a < b)) := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold maskOf
  have e64 : (2:Nat)^64 = 18446744073709551616 := by norm_num
  have e128 : (2:Nat)^128 = 340282366920938463463374607431768211456 := by norm_num
  rw [e64, e128] at *
  by_cases h : a < b
  · simp only [h, decide_true, ↓reduceIte]
    have e : (a + (340282366920938463463374607431768211456 - b))
        % 340282366920938463463374607431768211456
        = a + 340282366920938463463374607431768211456 - b := by omega
    rw [e]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have e : (a + (340282366920938463463374607431768211456 - b))
        % 340282366920938463463374607431768211456 = a - b := by omega
    rw [e]; omega

@[step] theorem lt_mask_spec (a b : Std.U64) :
    choice.lt_mask a b ⦃ r => IsChoice r (decide (a.val < b.val)) ⦄ := by
  unfold choice.lt_mask
  step*
  unfold IsChoice
  simp only [*, UScalar.cast_val_eq, core.num.U128.wrapping_sub_val_eq]
  have ha := u64_lt a
  have hb := u64_lt b
  have hs : UScalar.size .U128 = 2^128 := by simp; scalar_tac
  simp only [UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq, hs,
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by norm_num : (2:Nat)^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by norm_num : (2:Nat)^64 < 2^128))]
  exact lt_bits _ _ ha hb

@[step] theorem from_lt_spec (a b : Std.U64) :
    choice.Choice.from_lt a b ⦃ c => IsChoice c (decide (a.val < b.val)) ⦄ := by
  unfold choice.Choice.from_lt
  step*
  subst_vars
  assumption

@[step] theorem mask_spec (c : Std.U64) : choice.Choice.mask c ⦃ m => m = c ⦄ := by
  unfold choice.Choice.mask
  simp [WP.spec_ok]

@[step] theorem and_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x) (hd : IsChoice d y) :
    choice.Choice.and c d ⦃ r => IsChoice r (x && y) ⦄ := by
  unfold choice.Choice.and
  step*
  unfold IsChoice at *
  simp only [*, UScalar.val_and, maskOf_and]

@[step] theorem or_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x) (hd : IsChoice d y) :
    choice.Choice.or c d ⦃ r => IsChoice r (x || y) ⦄ := by
  unfold choice.Choice.or
  step*
  unfold IsChoice at *
  simp only [*, UScalar.val_or, maskOf_or]

@[step] theorem xor_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x) (hd : IsChoice d y) :
    choice.Choice.xor c d ⦃ r => IsChoice r (x ^^ y) ⦄ := by
  unfold choice.Choice.xor
  step*
  unfold IsChoice at *
  simp only [*, UScalar.val_xor, maskOf_xor]

@[step] theorem complement_spec (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    choice.Choice.complement c ⦃ r => IsChoice r (!x) ⦄ := by
  unfold choice.Choice.complement
  step*
  subst_vars
  unfold IsChoice maskOf at *
  rw [not_val, hc]
  cases x <;> simp

@[step] theorem select_spec (c f t : Std.U64) (x : Bool) (hc : IsChoice c x) :
    choice.Choice.select c f t ⦃ r => r = if x then t else f ⦄ := by
  unfold choice.Choice.select
  step*
  have h := select_word x f.val t.val (u64_lt f) (u64_lt t)
  unfold IsChoice at hc
  rw [← hc] at h
  split <;> apply u64_ext <;> simp_all [UScalar.val_xor, UScalar.val_and]

@[step] theorem to_bool_spec (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    choice.Choice.to_bool c ⦃ r => r = x ⦄ := by
  unfold choice.Choice.to_bool
  unfold IsChoice maskOf at hc
  rw [WP.spec_ok]
  cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc
  · simp only [bne_eq_false_iff_eq]; exact u64_ext (by simpa using hc)
  · simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hc; simp at hc

/-- `From<Choice> for bool`: `to_bool`. -/
@[step] theorem bool_from_spec (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    Bool.Insts.CoreConvertFromChoice.from c ⦃ r => r = x ⦄ := by
  unfold Bool.Insts.CoreConvertFromChoice.from
  exact to_bool_spec c x hc

/-- `!c`: `complement`. -/
@[step] theorem not_spec (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    choice.Choice.Insts.CoreOpsBitNotChoice.not c ⦃ r => IsChoice r (!x) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitNotChoice.not
  exact complement_spec c x hc

/-- `c & d` and `c &= d`: `and`. -/
@[step] theorem bitand_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x)
    (hd : IsChoice d y) :
    choice.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand c d ⦃ r => IsChoice r (x && y) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand
  exact and_spec c d x y hc hd

@[step] theorem bitand_assign_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x)
    (hd : IsChoice d y) :
    choice.Choice.Insts.CoreOpsBitBitAndAssignChoice.bitand_assign c d
      ⦃ r => IsChoice r (x && y) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitBitAndAssignChoice.bitand_assign
  exact and_spec c d x y hc hd

/-- `c | d` and `c |= d`: `or`. -/
@[step] theorem bitor_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x)
    (hd : IsChoice d y) :
    choice.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor c d ⦃ r => IsChoice r (x || y) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor
  exact or_spec c d x y hc hd

@[step] theorem bitor_assign_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x)
    (hd : IsChoice d y) :
    choice.Choice.Insts.CoreOpsBitBitOrAssignChoice.bitor_assign c d
      ⦃ r => IsChoice r (x || y) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitBitOrAssignChoice.bitor_assign
  exact or_spec c d x y hc hd

/-- `c ^ d` and `c ^= d`: `xor`. -/
@[step] theorem bitxor_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x)
    (hd : IsChoice d y) :
    choice.Choice.Insts.CoreOpsBitBitXorChoiceChoice.bitxor c d ⦃ r => IsChoice r (x ^^ y) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitBitXorChoiceChoice.bitxor
  exact xor_spec c d x y hc hd

@[step] theorem bitxor_assign_spec (c d : Std.U64) (x y : Bool) (hc : IsChoice c x)
    (hd : IsChoice d y) :
    choice.Choice.Insts.CoreOpsBitBitXorAssignChoice.bitxor_assign c d
      ⦃ r => IsChoice r (x ^^ y) ⦄ := by
  unfold choice.Choice.Insts.CoreOpsBitBitXorAssignChoice.bitxor_assign
  exact xor_spec c d x y hc hd

end ct_choice
