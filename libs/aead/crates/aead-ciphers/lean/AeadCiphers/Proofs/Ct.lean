import AeadCiphers.Funs
import Mathlib.Tactic.IntervalCases

/-!
# The tag compare

`ct::tags_equal` (`src/ct.rs`) returns whether the first `len` octets of the two tags are equal,
for every `len ≤ 16`, through ct-choice's `CtEq` for slices of octets. The ct-choice functions it
calls are extracted with this crate, so the lemmas below follow `libs/ct/lean`'s proofs of the same
functions (`Ct/Proofs/Choice.lean`, `Words.lean`, `Collections.lean`) on this extraction.
-/

open Aeneas Aeneas.Std Result
open aead_ciphers

namespace AeadCiphers.Ct

/-- The mask word of a flag: all ones for true, zero for false. -/
def maskOf (b : Bool) : Nat := if b then 2^64 - 1 else 0

/-- A choice's word is the mask of the flag `b`. -/
def IsChoice (c : Std.U64) (b : Bool) : Prop := c.val = maskOf b

/-- What a `ct_difference` promises: zero exactly when the operands are equal. -/
def Differs {T : Type _} (a b : T) (d : Std.U64) : Prop := d.val = 0 ↔ a = b

theorem u64_lt (x : Std.U64) : x.val < 2^64 := by scalar_tac

theorem u64_ext {x y : Std.U64} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

@[step] theorem wrapping_neg_spec (x : Std.U64) :
    core.num.U64.wrapping_neg x ⦃ r => r.val = (2^64 - x.val) % 2^64 ⦄ := by
  unfold core.num.U64.wrapping_neg
  rw [WP.spec_ok]
  change (-x.bv).toNat = (2^64 - x.bv.toNat) % 2^64
  rw [BitVec.toNat_neg]

@[step] theorem hide_spec (x : Std.U64) : ct_choice.barrier.hide x ⦃ r => r = x ⦄ := by
  unfold ct_choice.barrier.hide
  simp [WP.spec_ok]

@[step] theorem hide_in_register_spec (x : Std.U64) :
    ct_choice.barrier.hide_in_register x ⦃ r => r = x ⦄ := by
  unfold ct_choice.barrier.hide_in_register
  simp [WP.spec_ok]

@[step] theorem hidden_spec (m : Std.U64) : ct_choice.choice.Choice.hidden m ⦃ r => r = m ⦄ := by
  unfold ct_choice.choice.Choice.hidden
  step*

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
    ct_choice.choice.nonzero_mask w ⦃ r => IsChoice r (w.val != 0) ⦄ := by
  unfold ct_choice.choice.nonzero_mask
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

theorem not_val (x : Std.U64) : (~~~x).val = 2^64 - 1 - x.val := by
  simp only [UScalar.val, UScalar.bv_not, BitVec.toNat_not]
  rfl

@[step] theorem from_zero_spec (w : Std.U64) :
    ct_choice.choice.Choice.from_zero w ⦃ c => IsChoice c (w.val == 0) ⦄ := by
  unfold ct_choice.choice.Choice.from_zero
  step as ⟨i, hi⟩
  step*
  subst_vars
  unfold IsChoice maskOf at *
  rw [not_val, hi]
  by_cases h : w.val = 0 <;> simp [h]

@[step] theorem to_bool_spec (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    ct_choice.choice.Choice.to_bool c ⦃ r => r = x ⦄ := by
  unfold ct_choice.choice.Choice.to_bool
  unfold IsChoice maskOf at hc
  rw [WP.spec_ok]
  cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc
  · simp only [bne_eq_false_iff_eq]; exact u64_ext (by simpa using hc)
  · simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hc; simp at hc

theorem nat_xor_eq_zero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have : x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [this, h, Nat.zero_xor]
  · intro h; rw [h, Nat.xor_self]

@[step] theorem u8_ct_difference_spec (a b : Std.U8) :
    U8.Insts.Ct_choiceTraitsCtEq.ct_difference a b ⦃ d => Differs a b d ⦄ := by
  unfold U8.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  step*
  rw [core.convert.num.FromU64U8.from_val_eq, i_post, UScalar.val_xor, nat_xor_eq_zero]
  exact ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

theorem or_zero (d e : Std.U64) : (d ||| e).val = 0 ↔ d.val = 0 ∧ e.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]

/-- The slice comparison's loop: the accumulated difference stays zero exactly while the items
read so far are equal. -/
theorem slice_difference_loop_spec (s t : Slice Std.U8) (hlen : s.length = t.length)
    (d : Std.U64) (i : Std.Usize) (hi : i.val ≤ s.length)
    (hd : d.val = 0 ↔ ∀ j < i.val, s.val[j]? = t.val[j]?) :
    Slice.Insts.Ct_choiceTraitsCtEq.ct_difference_loop U8.Insts.Ct_choiceTraitsCtEq s t d i
      ⦃ r => r.val = 0 ↔ ∀ j < s.length, s.val[j]? = t.val[j]? ⦄ := by
  unfold Slice.Insts.Ct_choiceTraitsCtEq.ct_difference_loop
  apply loop.spec_decr_nat (fun (p : Std.U64 × Std.Usize) => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ (p.1.val = 0 ↔ ∀ j < p.2.val, s.val[j]? = t.val[j]?))
  · rintro ⟨d, i⟩ ⟨hi, hd⟩
    simp only at hi hd ⊢
    unfold Slice.Insts.Ct_choiceTraitsCtEq.ct_difference_loop.body
    dsimp only
    split
    · rename_i hlt
      have hst : s.val.length = t.val.length := hlen
      have hlt' : i.val < s.val.length := by have := Slice.len_val s; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with u8_ct_difference_spec x y as ⟨e, he⟩
      step as ⟨e', he'⟩
      step as ⟨d1, hd1, hd1'⟩
      step as ⟨i1, hi1⟩
      unfold Differs at he
      subst he'
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hd1, or_zero, hd, he, hi1, hx, hy]
      constructor
      · rintro ⟨hall, heq⟩ j hj
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem (by omega), heq]
        · exact hall j (by omega)
      · intro hall
        refine ⟨fun j hj => hall j (by omega), ?_⟩
        have := hall i.val (by omega)
        rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
    · rename_i hge
      rw [WP.spec_ok]
      simp only
      have : i.val = s.length := by have := Slice.len_val s; scalar_tac
      rw [hd, this]
  · exact ⟨hi, hd⟩

theorem slice_eq_iff {T : Type _} (s t : Slice T) (hlen : s.length = t.length) :
    (∀ j < s.length, s.val[j]? = t.val[j]?) ↔ s = t := by
  constructor
  · intro hall
    apply Slice.ext
    apply List.ext_getElem?
    intro j
    by_cases hj : j < s.length
    · exact hall j hj
    · have hs : s.val.length = t.val.length := hlen
      have hj' : s.val.length ≤ j := Nat.le_of_not_lt hj
      rw [List.getElem?_eq_none hj', List.getElem?_eq_none (by omega)]
  · intro e j _; rw [e]

/-- A slice's `ct_difference`: zero exactly when the slices are equal, lengths included. -/
@[step] theorem slice_ct_difference_spec (s t : Slice Std.U8) :
    Slice.Insts.Ct_choiceTraitsCtEq.ct_difference U8.Insts.Ct_choiceTraitsCtEq s t
      ⦃ d => Differs s t d ⦄ := by
  unfold Slice.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  dsimp only
  split
  · rename_i hne
    rw [WP.spec_ok]
    have : s.length ≠ t.length := by simpa using hne
    constructor
    · intro h1; simp at h1
    · intro e; rw [e] at this; exact absurd rfl this
  · rename_i heq
    have hlen : s.length = t.length := by simpa using heq
    have := slice_difference_loop_spec s t hlen 0#u64 0#usize (by simp) (by simp)
    simp only [slice_eq_iff s t hlen] at this
    exact this

/-- The provided `ct_eq` on octet slices: the choice of equality. -/
@[step] theorem slice_ct_eq_spec (s t : Slice Std.U8) :
    ct_choice.traits.CtEq.ct_eq.default
      (Slice.Insts.Ct_choiceTraitsCtEq U8.Insts.Ct_choiceTraitsCtEq) s t
      ⦃ c => IsChoice c (decide (s = t)) ⦄ := by
  unfold ct_choice.traits.CtEq.ct_eq.default
  step with slice_ct_difference_spec s t as ⟨d, hd⟩
  step as ⟨c, hc⟩
  unfold Differs at hd
  have key : (d.val == 0) = decide (s = t) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact hd
  rwa [key] at hc

/-- `tags_equal(ours, theirs, len)` for `len ≤ 16`: whether the first `len` octets of the two
tags are equal. -/
theorem tags_equal_spec (ours theirs : Array Std.U8 16#usize) (len : Std.Usize)
    (h : len.val ≤ 16) :
    ct.tags_equal ours theirs len
      ⦃ b => b = decide (ours.val.take len.val = theirs.val.take len.val) ⦄ := by
  unfold ct.tags_equal
  have hle : len ≤ 16#usize := by scalar_tac
  simp only [hle, massert, ↓reduceIte, bind_ok, Array.index_SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have hl : len.val ≤ ours.to_slice.length := by simp; omega
  have hl' : len.val ≤ theirs.to_slice.length := by simp; omega
  simp only [hl, hl', ↓reduceIte, bind_ok]
  step with slice_ct_eq_spec _ _ as ⟨c, hc⟩
  step with to_bool_spec c _ hc as ⟨r, hr⟩
  rw [hr]
  congr 1
  apply propext
  constructor
  · intro e
    have := congrArg Slice.val e
    simpa [List.slice, Array.val_to_slice] using this
  · intro e
    apply Slice.ext
    simpa [List.slice, Array.val_to_slice] using e

end AeadCiphers.Ct
