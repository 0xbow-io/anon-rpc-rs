/-
The scalar formulas of `src/mlkem/encode.rs`: each multiply-shift compression equals FIPS 203's
`Compress_d` (4.7) on every input below q, and each decompression formula equals `Decompress_d`
(4.8) on every `d`-bit input. These replace the Rust unit test that checked the formulas
exhaustively. Inputs are below q because the code compresses `to_unsigned` of a coefficient in
`(-q, q)`, which `to_unsigned_coeff` shows is that coefficient's residue in `[0, q)`.

`compress_value` and `compress4_value` follow from a floor-division argument: their constants
approximate `2^35 / q` and `2^28 / q` closely enough that the quotient is exact on the whole
input range. `compress10_value`'s constant is not close enough for that argument alone, so it is
checked on every input in four kernel-evaluated ranges.
-/
import MlKemCrate.Proofs.EncodeSpec

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

/-! Widening conversions keep the value. -/

@[step] theorem enc_lift_from_u32_u16 (x : Std.U16) :
    lift (core.convert.num.FromU32U16.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU32U16.from_val_eq]

@[step] theorem enc_lift_from_u64_u32 (x : Std.U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U32.from_val_eq]

@[step] theorem enc_lift_from_u128_u64 (x : Std.U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU128U64.from_val_eq]

@[step] theorem enc_lift_from_u16_u8 (x : Std.U8) :
    lift (core.convert.num.FromU16U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU16U8.from_val_eq]

@[step] theorem enc_lift_from_u64_u8 (x : Std.U8) :
    lift (core.convert.num.FromU64U8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U8.from_val_eq]

@[step] theorem enc_lift_from_u64_u16 (x : Std.U16) :
    lift (core.convert.num.FromU64U16.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU64U16.from_val_eq]

theorem toZq_val (x : Nat) (hx : x < 3329) : (toZq x).val = x := by
  simp [toZq, Nat.mod_eq_of_lt hx]

theorem toZq_coeff (a : Std.I16) : toZq (coeff a).val = coeff a := by
  apply Fin.ext; simp [toZq, Nat.mod_eq_of_lt (coeff a).isLt]

/-- `10_321_340 = ⌈2^35 / q⌉` exceeds `2^35 / q` by `2492 / q`; for the at most `2^11 · q` values
the code multiplies, that excess stays below one unit of the quotient. -/
theorem compress_value_nat (d x : Nat) (hd : d ≤ 11) (hx : x < 3329) :
    (x * 2 ^ d + 1664) * 10321340 / 2 ^ 35 = (2 * (2 ^ d * x) + 3329) / (2 * 3329) := by
  have h2 : 2 ^ d ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hd
  have hA : x * 2 ^ d ≤ 3328 * 2048 := Nat.mul_le_mul (by omega) (by simpa using h2)
  have e : (2:Nat) ^ 35 = 34359738368 := by norm_num
  rw [e, Nat.mul_comm (2 ^ d) x]
  generalize x * 2 ^ d = a at hA ⊢
  omega

@[step] theorem compress_value_spec (D : Std.U32) (x : Std.U16) (hD : D.val ≤ 11)
    (hx : x.val < 3329) :
    mlkem.encode.compress_value D x ⦃ r => r.val = (Compress D.val (toZq x.val)).val ⦄ := by
  unfold mlkem.encode.compress_value
  have h2 : 2 ^ D.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hD
  have hA : x.val * 2 ^ D.val ≤ 3328 * 2048 := Nat.mul_le_mul (by omega) (by simpa using h2)
  have hp : 0 < 2 ^ D.val := Nat.two_pow_pos _
  simp only [lift, bind_ok]
  step as ⟨i1, h1, _⟩
  have e1 : i1.val = x.val * 2 ^ D.val := by
    rw [h1]; simp only [U16.cast_U64_val_eq, Nat.shiftLeft_eq, U64.size_eq]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4, _⟩
  step as ⟨i5, _, h5⟩
  have e5 : i5.val = 2 ^ D.val := by
    rename_i h5'
    rw [h5']; simp only [U64.size_eq, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i6, h6, _⟩
  rw [UScalar.val_and, h6, e5, Nat.and_two_pow_sub_one_eq_mod, h4, h3, h2, e1,
    Nat.shiftRight_eq_div_pow, compress_value_nat _ _ hD hx]
  simp [Compress, toZ2d, roundDiv, toZq, Nat.mod_eq_of_lt hx, q]

/-- Whether `f` holds at `lo, lo + 1, …, lo + n - 1`, by recursion the kernel evaluates. -/
def allFrom (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f (lo + n) && allFrom f lo n

theorem allFrom_spec (f : Nat → Bool) (lo n : Nat) (h : allFrom f lo n = true) :
    ∀ x, lo ≤ x → x < lo + n → f x = true := by
  induction n with
  | zero => intro x h1 h2; omega
  | succ n ih =>
    intro x h1 h2
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hx : x = lo + n
    · subst hx; exact h.1
    · exact ih h.2 x h1 (by omega)

/-- The `compress10_value` quotient, checked on each input below q. -/
def c10ok (x : Nat) : Bool := (x * 161271 + 261911) / 524288 == (2 * (1024 * x) + 3329) / 6658

theorem compress10_nat (x : Nat) (hx : x < 3329) :
    (x * 161271 + 261911) / 524288 = (2 * (1024 * x) + 3329) / 6658 := by
  have h0 : allFrom c10ok 0 833 = true := by decide +kernel
  have h1 : allFrom c10ok 833 832 = true := by decide +kernel
  have h2 : allFrom c10ok 1665 832 = true := by decide +kernel
  have h3 : allFrom c10ok 2497 832 = true := by decide +kernel
  have : c10ok x = true := by
    by_cases a : x < 833
    · exact allFrom_spec _ _ _ h0 x (by omega) (by omega)
    by_cases b : x < 1665
    · exact allFrom_spec _ _ _ h1 x (by omega) (by omega)
    by_cases c : x < 2497
    · exact allFrom_spec _ _ _ h2 x (by omega) (by omega)
    · exact allFrom_spec _ _ _ h3 x (by omega) (by omega)
  simpa [c10ok] using this

@[step] theorem compress10_value_spec (x : Std.U32) (hx : x.val < 3329) :
    mlkem.encode.compress10_value x ⦃ r => r.val = (Compress 10 (toZq x.val)).val ⦄ := by
  unfold mlkem.encode.compress10_value
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  rw [UScalar.val_and, hi2, hi1, hi, Nat.shiftRight_eq_div_pow,
    show (1023#u32).val = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Compress, toZ2d, roundDiv, toZq_val _ hx]
  rw [show (2 : Nat) ^ 19 = 524288 from rfl, compress10_nat _ hx]
  rfl

/-- `80635 = round(2^28 / q)`: on `16x + 1665` for `x < q` the quotient is exact. -/
@[step] theorem compress4_value_spec (x : Std.U16) (hx : x.val < 3329) :
    mlkem.encode.compress4_value x ⦃ r => r.val = (Compress 4 (toZq x.val)).val ⦄ := by
  unfold mlkem.encode.compress4_value
  simp only [lift, bind_ok]
  step as ⟨i1, h1, _⟩
  have e1 : i1.val = 16 * x.val := by
    rw [h1]; simp only [U16.cast_U64_val_eq, Nat.shiftLeft_eq, U64.size_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4, _⟩
  rw [UScalar.val_and, h4, h3, h2, e1, Nat.shiftRight_eq_div_pow,
    show (15#u64).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Compress, toZ2d, roundDiv, toZq_val _ hx]
  rw [show (2 : Nat) ^ 28 = 268435456 from rfl, show (2 : Nat) ^ 4 = 16 from rfl,
    show q = 3329 from rfl,
    show (2 * (16 * x.val) + 3329) / (2 * 3329) = (16 * x.val + 1665) * 80635 / 268435456 by
      omega]

/-- `compress1`'s per-coefficient formula, `((2x + 1665) · 80635 >> 28) & 1`, is `Compress_1`, and
its product fits in 32 bits. -/
theorem compress1_nat (x : Nat) (hx : x < 3329) :
    (2 * x + 1665) * 80635 < 2 ^ 32 ∧
      (2 * x + 1665) * 80635 / 2 ^ 28 % 2 = (Compress 1 (toZq x)).val := by
  refine ⟨by rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]; omega, ?_⟩
  simp only [Compress, toZ2d, roundDiv, toZq_val _ hx]
  rw [show (2 : Nat) ^ 28 = 268435456 from rfl, show (2 : Nat) ^ 1 = 2 from rfl,
    show q = 3329 from rfl,
    show (2 * (2 * x) + 3329) / (2 * 3329) = (2 * x + 1665) * 80635 / 268435456 by omega]

/-- `(q·y + 2^(d-1)) >> d` is `Decompress_d y`, and lies below q. -/
theorem decompress_nat (d y : Nat) (hd : 1 ≤ d) (hd' : d ≤ 11) (hy : y < 2 ^ d) :
    (y * 3329 + 2 ^ (d - 1)) / 2 ^ d = (Decompress d ⟨y, hy⟩).val ∧
      (y * 3329 + 2 ^ (d - 1)) / 2 ^ d < 3329 := by
  have e : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hh : 2 ^ (d - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : (y * 3329 + 2 ^ (d - 1)) / 2 ^ d < 3329 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), e]
    rw [e] at hy
    generalize 2 ^ (d - 1) = h at hh hy ⊢
    have : y * 3329 ≤ (2 * h - 1) * 3329 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul] at this
    simp only [show (2:Nat) ^ 10 = 1024 from rfl] at hh
    omega
  refine ⟨?_, hlt⟩
  simp only [Decompress, roundDiv, toZq]
  rw [Nat.mod_eq_of_lt (by
    rw [show 2 * (q * y) + 2 ^ d = 2 * (y * 3329 + 2 ^ (d - 1)) by rw [e]; simp [q]; ring,
      Nat.mul_div_mul_left _ _ (by omega)]
    exact hlt)]
  rw [show 2 * (q * y) + 2 ^ d = 2 * (y * 3329 + 2 ^ (d - 1)) by rw [e]; simp [q]; ring,
    Nat.mul_div_mul_left _ _ (by omega)]

/-- A residue below q as a value of `Decompress_d`, which the decompression proofs produce. -/
theorem decompress_coeff (d y : Nat) (hd : 1 ≤ d) (hd' : d ≤ 11) (hy : y < 2 ^ d) :
    zq ((y * 3329 + 2 ^ (d - 1)) / 2 ^ d : Nat) = Decompress d ⟨y, hy⟩ := by
  obtain ⟨h1, h2⟩ := decompress_nat d y hd hd' hy
  apply Fin.ext
  simp only [zq]
  rw [← h1]
  omega

/-- `to_unsigned` of a coefficient in `(-q, q)` is its residue in `[0, q)`. -/
theorem to_unsigned_coeff (a : Std.I16) (h0 : -3329 < a.val) (h1 : a.val < 3329) :
    mlkem.poly.to_unsigned a ⦃ r => r.val = (coeff a).val ∧ r.val < 3329 ⦄ := by
  unfold mlkem.poly.to_unsigned
  step as ⟨i, hi, hi'⟩
  have hQ : mlkem.poly.Q.bv = 3329#16 := by simp [mlkem.poly.Q]
  have hi1 : (i &&& mlkem.poly.Q).val = if a.val < 0 then 3329 else 0 := by
    have hiv : i.val = if a.val < 0 then -1 else 0 := by
      rw [hi]
      split
      · rw [Int.shiftRight_eq_div_pow]; omega
      · rw [Int.shiftRight_eq_div_pow]; omega
    have hb : i.bv = if a.val < 0 then BitVec.ofInt 16 (-1) else 0#16 := by
      have := BitVec.ofInt_toInt (x := i.bv)
      rw [← this]
      have hv : i.bv.toInt = i.val := rfl
      rw [hv, hiv]; split <;> rfl
    simp only [IScalar.val, IScalar.bv_and, hb, hQ]
    split
    · rfl
    · rfl
  simp only [lift, bind_ok]
  step as ⟨i2, hi2⟩
  · rw [hi1]; split <;> scalar_tac
  · rw [hi1]; split <;> scalar_tac
  step as ⟨r, hr⟩
  have hv2 : i2.val = a.val + (if a.val < 0 then 3329 else 0) := by rw [hi2, hi1]
  have hrv : (r.val : Int) = i2.val := by
    have e1 : r.val = i2.bv.toNat := by simp only [UScalar.val, hr]
    have e2 : i2.val = i2.bv.toInt := rfl
    have hlt := i2.bv.isLt
    rw [e1, e2, BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · rename_i h
      exfalso
      have : (i2.bv.toInt : Int) = i2.val := rfl
      rw [BitVec.toInt_eq_toNat_cond, iteNeg h] at this
      split at hv2 <;> omega
  have hc : ((coeff a).val : Int) = a.val % 3329 := by
    simp only [coeff, zq]
    have := Int.emod_nonneg a.val (by decide : (3329 : Int) ≠ 0)
    omega
  constructor
  · have : (r.val : Int) = ((coeff a).val : Int) := by
      rw [hrv, hc, hv2]; split <;> omega
    exact_mod_cast this
  · have : (r.val : Int) < 3329 := by rw [hrv, hv2]; split <;> omega
    exact_mod_cast this

/-- `narrow` keeps every value below `2^15`; callers pass values below q. -/
@[step] theorem narrow_spec (x : Std.U64) (hx : x.val < 2 ^ 15) :
    mlkem.encode.narrow x ⦃ r => r.val = x.val ⦄ := by
  unfold mlkem.encode.narrow
  exact UScalar.hcast_inBounds_spec .I16 x (by scalar_tac)

/-- `narrow_wide` keeps every value below `2^64`; callers pass 11-bit values. -/
@[step] theorem narrow_wide_spec (x : Std.U128) (hx : x.val < 2 ^ 64) :
    mlkem.encode.narrow_wide x ⦃ r => r.val = x.val ⦄ := by
  unfold mlkem.encode.narrow_wide
  rw [WP.spec_ok, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using hx)

/-- `narrow_u16` keeps every value below `2^16`; callers pass compressed values below `2^11`. -/
@[step] theorem narrow_u16_spec (x : Std.U32) (hx : x.val < 2 ^ 16) :
    mlkem.encode.narrow_u16 x ⦃ r => r.val = x.val ⦄ := by
  unfold mlkem.encode.narrow_u16
  rw [WP.spec_ok, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using hx)

end MlKemCrate.Encode
