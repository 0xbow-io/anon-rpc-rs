/-
The kernel's per-byte functions (`src/kernel.rs`), proven on the extracted code for every input:
`digit_value`, in 16-bit words, gives a digit's value, or all ones for any byte outside the
alphabet; its constant-time form `ct_digit_value`, in 32-bit words, gives the value, or a word with
bit 8 set below 2^9; `digit_of` and `ct_digit_of` give the digit of a nibble. Each is first proven
equal to a function on `Nat` that repeats its arithmetic word for word; `decide +kernel` then
checks that function on all 256 bytes or 16 nibbles against the alphabet written out in `hexValue`
and `hexDigit`.
-/
import CtHex.Funs

open Aeneas Aeneas.Std Result

namespace ct_hex

/-- `U32.size` as a numeral, for `simp`. -/
theorem u32_size : U32.size = 4294967296 := by simp [U32.size, U32.numBits]

/-- `U16.size` as a numeral, for `simp`. -/
theorem u16_size : U16.size = 65536 := by simp [U16.size, U16.numBits]

@[step] theorem wrapping_neg_spec (x : Std.U32) :
    core.num.U32.wrapping_neg x ⦃ y => y.val = (4294967296 - x.val) % 4294967296 ⦄ := by
  simp only [core.num.U32.wrapping_neg, WP.spec_ok]
  change (-x.bv).toNat = (4294967296 - x.bv.toNat) % 4294967296
  rw [BitVec.toNat_neg]

/-- `ct_in_range`'s arithmetic on `Nat`. -/
def inRangeNat (b lo hi : Nat) : Nat :=
  ((lo - 1 + (4294967296 - b)) % 4294967296 &&& (b + (4294967296 - (hi + 1))) % 4294967296) >>> 31

@[step] theorem ct_in_range_spec (b lo hi : Std.U32) (hlo : 1 ≤ lo.val) (hhi : hi.val < 255) :
    kernel.ct_in_range b lo hi ⦃ r => r.val = inRangeNat b.val lo.val hi.val ⦄ := by
  unfold kernel.ct_in_range
  step*
  simp_all [inRangeNat, u32_size]

/-- `wrapping_neg` and `wrapping_sub` on 32-bit words, as `Nat`. -/
def negNat (x : Nat) : Nat := (4294967296 - x) % 4294967296
def subNat (x k : Nat) : Nat := (x + (4294967296 - k)) % 4294967296

/-- `digit_value`'s arithmetic on `Nat`, for byte `b` and the `upper` word `u`. -/
def dvNat (b u : Nat) : Nat :=
  ((negNat (inRangeNat b 48 57) &&& subNat b 48)
    ||| (negNat (inRangeNat b 65 70 &&& u) &&& subNat b 55)
    ||| (negNat (inRangeNat b 97 102) &&& subNat b 87))
  ||| ((1 ^^^ (inRangeNat b 48 57 ||| (inRangeNat b 65 70 &&& u) ||| inRangeNat b 97 102))
    <<< 8) % 4294967296

/-- `wrapping_sub` on 16-bit words, as `Nat`. -/
def sub16Nat (x k : Nat) : Nat := (x + (65536 - k)) % 65536

/-- One range term of `digit_value` on `Nat`: the `and` of `(lo - 1) - b` and `b - (hi + 1)`,
shifted down to its high octet, and-ed with `b - k`, the digit's value plus 1 in the range. -/
def termNat (b lo hi k : Nat) : Nat :=
  ((sub16Nat (lo - 1) b &&& sub16Nat b (hi + 1)) >>> 8) &&& sub16Nat b k

/-- `digit_value`'s arithmetic on `Nat`, in 16-bit words, for byte `b` and the `upper` word `u`. -/
def pvNat (b u : Nat) : Nat :=
  sub16Nat (termNat b 48 57 47 ||| (termNat b 65 70 54 &&& u) ||| termNat b 97 102 86) 1

@[step] theorem digit_value_spec (d : Std.U8) (u : Std.U16) :
    kernel.digit_value d u ⦃ v => v.val = pvNat d.val u.val ⦄ := by
  unfold kernel.digit_value
  step*
  have hd : d.val < 256 := d.hBounds
  simp_all [pvNat, termNat, sub16Nat, u16_size, UScalar.cast_val_eq, Nat.mod_eq_of_lt
    (show d.val < 65536 by omega)]

@[step] theorem lift_from_u64_u32 (x : Std.U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U32.from_val_eq]

@[step] theorem lift_from_u64_u8 (x : Std.U8) :
    lift (core.convert.num.FromU64U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U8.from_val_eq]

@[step] theorem lift_from_u16_u8 (x : Std.U8) :
    lift (core.convert.num.FromU16U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU16U8.from_val_eq]

@[step] theorem lift_from_u32_u8 (x : Std.U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU32U8.from_val_eq]

@[step] theorem barrier_spec (w : Std.U32) : kernel.barrier w ⦃ r => r = w ⦄ := by
  unfold kernel.barrier ct_choice.barrier.hide
  step*

/-- The value of byte `b` as a hex digit: `0` to `9` and `a` to `f`, and `A` to `F` when
`upper`; `none` for any other byte. -/
def hexValue (upper : Bool) (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else if upper ∧ 65 ≤ b ∧ b ≤ 70 then some (b - 55)
  else none

/-- The `upper` word the constant-time kernel takes for an alphabet: all ones accepts `A` to
`F`. -/
def upperMask (upper : Bool) : Nat := if upper then 4294967295 else 0

/-- The `upper` word the public kernel takes, in 16 bits. -/
def upperMask16 (upper : Bool) : Nat := if upper then 65535 else 0

/-- What `ct_digit_value` returns for byte `b`: its value, or a word with bit 8 set below 2^9. -/
def DigitWord (upper : Bool) (b v : Nat) : Prop :=
  match hexValue upper b with
  | some n => v = n
  | none => 256 ≤ v ∧ v < 512

instance (upper : Bool) (b v : Nat) : Decidable (DigitWord upper b v) := by
  unfold DigitWord; split <;> infer_instance

theorem dv_table : ∀ upper : Bool, ∀ b < 256, DigitWord upper b (dvNat b (upperMask upper)) := by
  decide +kernel

/-- What `digit_value` returns for byte `b`: its value, or all ones. -/
def PubDigitWord (upper : Bool) (b v : Nat) : Prop :=
  match hexValue upper b with
  | some n => v = n
  | none => v = 65535

instance (upper : Bool) (b v : Nat) : Decidable (PubDigitWord upper b v) := by
  unfold PubDigitWord; split <;> infer_instance

theorem pv_table : ∀ upper : Bool, ∀ b < 256,
    PubDigitWord upper b (pvNat b (upperMask16 upper)) := by
  decide +kernel

/-- The digit of `n < 16`: `0` to `9`, then `a` to `f`, or `A` to `F` when `upper`. -/
def hexDigit (upper : Bool) (n : Nat) : Nat :=
  if n < 10 then 48 + n else if upper then 55 + n else 87 + n

/-- `digit_of`'s arithmetic on `Nat`, for nibble `k`. -/
def doNat (k : Nat) (upper : Bool) : Nat :=
  (48 + k + ((subNat 9 k >>> 8) &&& (39 ^^^ (upper.toNat <<< 5) % 4294967296))) &&& 255

theorem do_table : ∀ upper : Bool, ∀ k < 16, doNat k upper = hexDigit upper k := by
  decide +kernel

/-- `digit_of`'s arithmetic on `Nat`, in 16-bit words. -/
def do16Nat (k : Nat) (upper : Bool) : Nat :=
  (48 + k + ((sub16Nat 9 k >>> 8) &&& (39 ^^^ (upper.toNat <<< 5) % 65536))) &&& 255

theorem do16_table : ∀ upper : Bool, ∀ k < 16, do16Nat k upper = hexDigit upper k := by
  decide +kernel

@[step] theorem digit_of_spec (n : Std.U16) (upper : Bool) (hn : n.val < 16) :
    kernel.digit_of n upper ⦃ d => d.val = hexDigit upper n.val ⦄ := by
  unfold kernel.digit_of
  step*
  · have hl : (i3 &&& gap).val ≤ 39 := by
      have hg : gap.val ≤ 39 := by
        rw [gap_post, UScalar.val_xor, i1_post, i_post, u16_size]; cases upper <;> decide
      rw [UScalar.val_and]; exact le_trans Nat.and_le_right hg
    have hmax : U16.max = 65535 := by simp [U16.max, U16.numBits]
    rw [hmax]; omega
  · have h := do16_table upper n.val hn
    have h256 : hexDigit upper n.val < 256 := by unfold hexDigit; split_ifs <;> omega
    simp_all [do16Nat, sub16Nat, UScalar.cast_val_eq, u16_size]

@[step] theorem lift_from_u32_bool (b : Bool) :
    lift (core.convert.num.FromU32Bool.from b) ⦃ y => y.val = b.toNat ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU32Bool.from]

@[step] theorem ct_digit_value_spec (d : Std.U8) (u : Std.U32) :
    kernel.ct_digit_value d u ⦃ v => v.val = dvNat d.val u.val ⦄ := by
  unfold kernel.ct_digit_value
  step*
  simp_all [dvNat, negNat, subNat, u32_size]

@[step] theorem ct_digit_of_spec (n : Std.U32) (upper : Bool) (hn : n.val < 16) :
    kernel.ct_digit_of n upper ⦃ d => d.val = hexDigit upper n.val ⦄ := by
  unfold kernel.ct_digit_of
  have hgap : (39 ^^^ upper.toNat <<< 5 % 4294967296) ≤ 39 := by cases upper <;> decide
  step*
  · have hl : (i4 &&& gap).val ≤ 39 := by
      have hg : gap.val ≤ 39 := by
        rw [gap_post, UScalar.val_xor, i1_post, i_post, u32_size]; cases upper <;> decide
      rw [UScalar.val_and]; exact le_trans Nat.and_le_right hg
    have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    rw [hmax]; omega
  have h := do_table upper n.val hn
  have h256 : hexDigit upper n.val < 256 := by unfold hexDigit; split_ifs <;> omega
  simp_all [doNat, subNat, UScalar.cast_val_eq, u32_size]

/-- The public kernel's `upper` word is all ones or zero, and `digit_value` reads it as `upper`. -/
theorem pub_digit_word (upper : Bool) (b : Std.U8) :
    PubDigitWord upper b.val (pvNat b.val (upperMask16 upper)) := pv_table upper b.val b.hBounds

/-- The kernel's `upper` word is all ones or zero, and both digit functions read it as `upper`. -/
theorem digit_word (upper : Bool) (b : Std.U8) :
    DigitWord upper b.val (dvNat b.val (upperMask upper)) := dv_table upper b.val b.hBounds

/-- Every digit `hexDigit` writes is ASCII, so the digits are UTF-8 text without a check. -/
theorem hexDigit_ascii : ∀ upper : Bool, ∀ k < 16, hexDigit upper k < 128 := by decide

/-- A digit of either case decodes to its nibble in an alphabet that accepts that case. -/
theorem hexValue_hexDigit : ∀ upper accept : Bool, (upper → accept) →
    ∀ k < 16, hexValue accept (hexDigit upper k) = some k := by decide

/-! The scan's and the decode's per-byte functions, in byte-wide words: `outside` is 1 for a byte
outside the alphabet and 0 for a digit, and `accepted_value` is a digit's value. -/

@[step] theorem lift_from_u8_bool (b : Bool) :
    lift (core.convert.num.FromU8Bool.from b) ⦃ y => y.val = b.toNat ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU8Bool.from]

/-- The `fold` byte the public kernel takes for an alphabet: `0x20` folds `A` to `F` onto `a` to
`f`. -/
def foldMask (upper : Bool) : Nat := if upper then 32 else 0

/-- `outside`'s arithmetic on `Nat`, for byte `b` and the `fold` byte `f`. -/
def obNat (b f : Nat) : Nat :=
  (decide (10 ≤ (b + 208) % 256)).toNat &&& (decide (6 ≤ ((b ||| f) + 159) % 256)).toNat

@[step] theorem outside_spec (d f : Std.U8) :
    kernel.outside d f ⦃ v => v.val = obNat d.val f.val ⦄ := by
  unfold kernel.outside
  step*
  have h8 : U8.size = 256 := by simp [U8.size, U8.numBits]
  simp_all [obNat, UScalar.val_and]

/-- `accepted_value`'s arithmetic on `Nat`: the low nibble, plus 9 from `0x40` up. -/
def avNat (b : Nat) : Nat := (b &&& 15) + 9 * (b >>> 6)

@[step] theorem accepted_value_spec (d : Std.U8) :
    kernel.accepted_value d ⦃ v => v.val = avNat d.val ⦄ := by
  unfold kernel.accepted_value
  have hd : d.val < 256 := d.hBounds
  have h15 : d.val &&& 15 ≤ 15 := Nat.and_le_right
  have h6 : d.val >>> 6 ≤ 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
  step*
  simp_all [avNat]

/-- `outside` on all 256 bytes: 0 exactly for the alphabet's digits, 1 for every other byte. -/
theorem ob_table : ∀ upper : Bool, ∀ b < 256,
    obNat b (foldMask upper) = if (hexValue upper b).isSome then 0 else 1 := by
  decide +kernel

/-- `accepted_value` on all 256 bytes: a digit's value for every digit of either case. -/
theorem av_table : ∀ upper : Bool, ∀ b < 256, ∀ n, hexValue upper b = some n → avNat b = n := by
  intro upper b hb n hv
  have h : ∀ b < 256, (hexValue upper b).all (fun n => decide (avNat b = n)) = true := by
    cases upper <;> decide +kernel
  have := h b hb
  rw [hv] at this
  simpa using this

end ct_hex
