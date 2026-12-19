/-
What the kernel's results mean, in the terms of the alphabet in `hexValue` and `hexDigit`:

* the refusal word of the constant-time decode has bit 8 set exactly when some digit is outside
  the alphabet, with every bit above 8 clear; the public decode's and the scan's refusal bit is at
  most 1, and 0 exactly when every digit is in the alphabet;
* when every digit is in the alphabet, byte `k` of a decode is the byte whose high and low nibbles
  are digits `2k` and `2k + 1`;
* decoding what an encode wrote, in an alphabet that accepts the encode's case, refuses nothing and
  gives back the encoded bytes;
* `check_pairs` and `check_digits` accept exactly the lengths where there are two digits per byte;
* `mask_bytes` keeps every byte under an all-ones word and clears every byte under zero.

The decode theorems hold for `decode_pairs` and `ct_decode_pairs` alike: the public loop reads
each digit's `outside` bit and `accepted_value`, the constant-time loop its `ct_digit_value` word
(bit 8 below 2^9 for a byte outside the alphabet), and each is proven against the same alphabet.
-/
import CtHex.Proofs.CtEncode

open Aeneas Aeneas.Std Result

namespace ct_hex

/-- Digit `j` of `ds` is in the alphabet. -/
abbrev InAlphabet (upper : Bool) (ds : List Std.U8) (j : Nat) : Prop :=
  (hexValue upper ds[j]!.val).isSome

theorem hexValue_lt (upper : Bool) (b n : Nat) (h : hexValue upper b = some n) : n < 16 := by
  unfold hexValue at h
  split_ifs at h <;> simp at h <;> omega

theorem dw_word (upper : Bool) (ds : List Std.U8) (j : Nat) :
    dw ds (upperMask upper) j < 512 ∧
    (dw ds (upperMask upper) j >>> 8 = 0 ↔ InAlphabet upper ds j) ∧
    dw ds (upperMask upper) j >>> 8 ≤ 1 := by
  have h := digit_word upper ds[j]!
  simp only [dw, InAlphabet, Nat.shiftRight_eq_div_pow]
  unfold DigitWord at h
  split at h
  · rename_i n hv
    have := hexValue_lt _ _ _ hv
    simp only [hv, Option.isSome_some, iff_true]; omega
  · rename_i hv
    simp only [hv, Option.isSome_none, Bool.false_eq_true, iff_false]; omega

/-- The refusal word: below `2^9`, and bit 8 clear exactly when every digit is in the alphabet. -/
theorem refusal (upper : Bool) (ds : List Std.U8) (n : Nat) :
    orAll (dw ds (upperMask upper)) n < 512 ∧
    (orAll (dw ds (upperMask upper)) n >>> 8 = 0 ↔ ∀ j < n, InAlphabet upper ds j) ∧
    orAll (dw ds (upperMask upper)) n >>> 8 ≤ 1 := by
  induction n with
  | zero => simp [orAll]
  | succ n ih =>
    obtain ⟨hb, hiff, hle⟩ := ih
    obtain ⟨wb, wiff, wle⟩ := dw_word upper ds n
    simp only [orAll]
    refine ⟨Nat.or_lt_two_pow (n := 9) hb wb, ?_, ?_⟩
    · rw [Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, hiff, wiff]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h1 j hj
        · exact h2
      · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩
    · rw [Nat.shiftRight_or_distrib]
      exact Nat.lt_succ_iff.mp (Nat.or_lt_two_pow (n := 1) (by omega) (by omega))

/-- A digit's `outside` bit: 0 when it is in the alphabet, 1 when not. -/
theorem ow_bit (upper : Bool) (ds : List Std.U8) (j : Nat) :
    ow ds (foldMask upper) j = if InAlphabet upper ds j then 0 else 1 := by
  simp only [ow, InAlphabet]
  rw [ob_table upper _ ds[j]!.hBounds]

/-- The public refusal bit: at most 1, and 0 exactly when every digit is in the alphabet. -/
theorem pub_refusal (upper : Bool) (ds : List Std.U8) (n : Nat) :
    orAll (ow ds (foldMask upper)) n ≤ 1 ∧
    (orAll (ow ds (foldMask upper)) n = 0 ↔ ∀ j < n, InAlphabet upper ds j) := by
  induction n with
  | zero => simp [orAll]
  | succ n ih =>
    obtain ⟨hb, hiff⟩ := ih
    have hw := ow_bit upper ds n
    simp only [orAll]
    refine ⟨Nat.lt_succ_iff.mp (Nat.or_lt_two_pow (n := 1) (by omega) (by split at hw <;> omega)),
      ?_⟩
    rw [Nat.or_eq_zero_iff, hiff, hw]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · by_cases hin : InAlphabet upper ds j
        · exact hin
        · simp only [hin, ↓reduceIte] at h2; exact absurd h2 (by decide)
    · intro h
      have hn := h n (by omega)
      exact ⟨fun j hj => h j (by omega), by rw [ite_eq_left_iff]; exact fun hn' => absurd hn hn'⟩

theorem and_15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

theorem pair_table : ∀ a < 16, ∀ b < 16, ((a <<< 4) % 4294967296 ||| b) &&& 255 = 16 * a + b := by
  decide +kernel

theorem nibble_table : ∀ b < 256, 16 * (b >>> 4) + (b &&& 15) = b := by decide +kernel

/-- When digits `2k` and `2k + 1` are in the alphabet, byte `k` has them as its nibbles. -/
theorem pair_value (upper : Bool) (ds : List Std.U8) (k a b : Nat)
    (ha : hexValue upper ds[2 * k]!.val = some a)
    (hb : hexValue upper ds[2 * k + 1]!.val = some b) :
    pairByte ds (upperMask upper) k = 16 * a + b := by
  have h1 := digit_word upper ds[2 * k]!
  have h2 := digit_word upper ds[2 * k + 1]!
  simp only [DigitWord, ha, hb] at h1 h2
  simp only [pairByte, dw, h1, h2]
  exact pair_table a (hexValue_lt _ _ _ ha) b (hexValue_lt _ _ _ hb)

/-- The bytes a decode writes, given every digit is in the alphabet: digits `2k` and `2k + 1`
are the nibbles of byte `k`. -/
def Decodes (upper : Bool) (digits bytes : List Std.U8) : Prop :=
  ∀ k < bytes.length,
    hexValue upper digits[2 * k]!.val = some (bytes[k]!.val >>> 4) ∧
    hexValue upper digits[2 * k + 1]!.val = some (bytes[k]!.val &&& 15)

theorem decodes_of (upper : Bool) (digits bytes : List Std.U8)
    (hlen : digits.length = 2 * bytes.length)
    (hv : ∀ j < digits.length, InAlphabet upper digits j)
    (hb : ∀ k < bytes.length, bytes[k]!.val = pairByte digits (upperMask upper) k) :
    Decodes upper digits bytes := by
  intro k hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hv (2 * k) (by omega))
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp (hv (2 * k + 1) (by omega))
  have hab := pair_value upper digits k a b ha hb'
  have hal := hexValue_lt _ _ _ ha
  have hbl := hexValue_lt _ _ _ hb'
  rw [hb k hk, hab, ha, hb']
  constructor
  · congr 1; rw [Nat.shiftRight_eq_div_pow]; omega
  · congr 1; rw [and_15]; omega

theorem acc_pair_table : ∀ a < 16, ∀ b < 16, (a <<< 4) % 256 ||| b = 16 * a + b := by
  decide +kernel

/-- When digits `2k` and `2k + 1` are in the alphabet, the public decode's byte `k` has them as its
nibbles. -/
theorem acc_pair_value (upper : Bool) (ds : List Std.U8) (k a b : Nat)
    (ha : hexValue upper ds[2 * k]!.val = some a)
    (hb : hexValue upper ds[2 * k + 1]!.val = some b) :
    accPairByte ds k = 16 * a + b := by
  rw [accPairByte, av_table upper _ ds[2 * k]!.hBounds a ha,
    av_table upper _ ds[2 * k + 1]!.hBounds b hb]
  exact acc_pair_table a (hexValue_lt _ _ _ ha) b (hexValue_lt _ _ _ hb)

theorem acc_decodes_of (upper : Bool) (digits bytes : List Std.U8)
    (hlen : digits.length = 2 * bytes.length)
    (hv : ∀ j < digits.length, InAlphabet upper digits j)
    (hb : ∀ k < bytes.length, bytes[k]!.val = accPairByte digits k) :
    Decodes upper digits bytes := by
  intro k hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hv (2 * k) (by omega))
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp (hv (2 * k + 1) (by omega))
  have hab := acc_pair_value upper digits k a b ha hb'
  have hal := hexValue_lt _ _ _ ha
  have hbl := hexValue_lt _ _ _ hb'
  rw [hb k hk, hab, ha, hb']
  constructor
  · congr 1; rw [Nat.shiftRight_eq_div_pow]; omega
  · congr 1; rw [and_15]; omega

/-- Every digit an encode writes is ASCII and in its case's alphabet. -/
theorem encodes_digits (upper : Bool) (bytes digits : List Std.U8)
    (he : Encodes upper bytes digits) (j : Nat) (hj : j < digits.length) :
    digits[j]!.val < 128 ∧ InAlphabet upper digits j := by
  obtain ⟨hlen, hk⟩ := he
  have hk' := hk (j / 2) (by omega)
  have hnib : digits[j]!.val = hexDigit upper (bytes[j / 2]!.val >>> 4) ∨
      digits[j]!.val = hexDigit upper (bytes[j / 2]!.val &&& 15) := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · left; rw [← hk'.1]; congr 2; omega
    · right; rw [← hk'.2]; congr 2; omega
  rcases hnib with h | h
  · rw [InAlphabet, h, hexValue_hexDigit upper upper id _ (nibble_high _)]
    exact ⟨hexDigit_ascii _ _ (nibble_high _), rfl⟩
  · rw [InAlphabet, h, hexValue_hexDigit upper upper id _ (nibble_low _)]
    exact ⟨hexDigit_ascii _ _ (nibble_low _), rfl⟩

/-- Decoding what an encode wrote, in an alphabet that accepts the encode's case, accepts every
digit and gives back the encoded bytes, by the public and the constant-time decode alike. -/
theorem roundtrip (upper accept : Bool) (hua : upper → accept) (bytes digits : List Std.U8)
    (he : Encodes upper bytes digits) :
    (∀ j < digits.length, InAlphabet accept digits j) ∧
    (∀ k < bytes.length, accPairByte digits k = bytes[k]!.val) ∧
    ∀ k < bytes.length, pairByte digits (upperMask accept) k = bytes[k]!.val := by
  obtain ⟨hlen, hk⟩ := he
  have hb : ∀ k < bytes.length,
      hexValue accept digits[2 * k]!.val = some (bytes[k]!.val >>> 4) ∧
      hexValue accept digits[2 * k + 1]!.val = some (bytes[k]!.val &&& 15) := fun k hk' => by
    rw [(hk k hk').1, (hk k hk').2]
    exact ⟨hexValue_hexDigit upper accept hua _ (nibble_high _),
      hexValue_hexDigit upper accept hua _ (nibble_low _)⟩
  refine ⟨fun j hj => ?_, fun k hk' => ?_, fun k hk' => ?_⟩
  · have h := hb (j / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · rw [InAlphabet, show j = 2 * (j / 2) by omega, h.1]; rfl
    · rw [InAlphabet, show j = 2 * (j / 2) + 1 by omega, h.2]; rfl
  · rw [acc_pair_value accept digits k _ _ (hb k hk').1 (hb k hk').2]
    exact nibble_table _ (by have := (bytes[k]! : Std.U8).hBounds; scalar_tac)
  · rw [pair_value accept digits k _ _ (hb k hk').1 (hb k hk').2]
    exact nibble_table _ (by have := (bytes[k]! : Std.U8).hBounds; scalar_tac)

/-- `decode_pairs`, in the alphabet's terms: the refusal bit is at most 1 and 0 exactly when every
digit is in the alphabet, and then the bytes are the digits' pairs. -/
theorem decode_pairs_correct (digits out : Slice Std.U8) (upper : Bool) (f : Std.U8)
    (hf : f.val = foldMask upper) (hlen : digits.length = 2 * out.length) :
    kernel.decode_pairs digits out f ⦃ r =>
      r.2.length = out.length ∧ r.1.val ≤ 1 ∧
      (r.1.val = 0 ↔ ∀ j < digits.length, InAlphabet upper digits.val j) ∧
      ((∀ j < digits.length, InAlphabet upper digits.val j) → Decodes upper digits.val r.2.val) ⦄ := by
  apply WP.spec_mono (decode_pairs_spec digits out f hlen)
  rintro ⟨fl, o⟩ ⟨hl, hfl, hk⟩
  rw [hf] at hfl
  obtain ⟨hb, hiff⟩ := pub_refusal upper digits.val digits.length
  refine ⟨hl, hfl ▸ hb, hfl ▸ hiff, fun hv => ?_⟩
  exact acc_decodes_of upper digits.val o.val (by simp [Slice.length] at hlen hl ⊢; omega) hv
    (fun k hk' => hk k (by simp [Slice.length] at hl ⊢; omega))

/-- `ct_decode_pairs`, in the alphabet's terms: the same as `decode_pairs`, with the refusal word
below 2^9. -/
theorem ct_decode_pairs_correct (digits out : Slice Std.U8) (upper : Bool) (u : Std.U32)
    (hu : u.val = upperMask upper) (hlen : digits.length = 2 * out.length)
    (hmax : digits.length ≤ Usize.max / 2) :
    kernel.ct_decode_pairs digits out u ⦃ r =>
      r.2.length = out.length ∧ r.1.val < 512 ∧
      (r.1.val >>> 8 = 0 ↔ ∀ j < digits.length, InAlphabet upper digits.val j) ∧
      ((∀ j < digits.length, InAlphabet upper digits.val j) → Decodes upper digits.val r.2.val) ⦄ := by
  apply WP.spec_mono (ct_decode_pairs_spec digits out u hlen hmax)
  rintro ⟨fl, o⟩ ⟨hl, hfl, hk⟩
  rw [hu] at hfl hk
  obtain ⟨hb, hiff, _⟩ := refusal upper digits.val digits.length
  refine ⟨hl, hfl ▸ hb, hfl ▸ hiff, fun hv => ?_⟩
  exact decodes_of upper digits.val o.val (by simp [Slice.length] at hlen hl ⊢; omega) hv
    (fun k hk' => hk k (by simp [Slice.length] at hl ⊢; omega))

/-- `scan`, in the alphabet's terms: at most 1, and 0 exactly when every digit is in the alphabet. -/
theorem scan_correct (digits : Slice Std.U8) (upper : Bool) (f : Std.U8)
    (hf : f.val = foldMask upper) :
    kernel.scan digits f ⦃ r =>
      r.val ≤ 1 ∧ (r.val = 0 ↔ ∀ j < digits.length, InAlphabet upper digits.val j) ⦄ := by
  apply WP.spec_mono (scan_spec digits f)
  intro r hr
  rw [hf] at hr
  rw [hr]
  exact pub_refusal upper digits.val digits.length

/-- `check_pairs` accepts exactly two digits per byte, and reports an odd digit count first. -/
theorem check_pairs_spec (digits bytes : Std.Usize) :
    check_pairs digits bytes ⦃ r =>
      (r = .Ok () ↔ digits.val = 2 * bytes.val) ∧
      (r = .Err Error.OddLength ↔ digits.val % 2 = 1) ∧
      (r = .Ok () ∨ r = .Err Error.OddLength ∨ r = .Err Error.Length) ⦄ := by
  unfold check_pairs
  step*
  rename_i hodd hne
  have hodd' : digits.val % 2 ≠ 1 := by intro h; apply hodd; scalar_tac
  have hne' : i1.val ≠ bytes.val := by intro h; simp at hne; apply hne; scalar_tac
  simp only [reduceCtorEq, false_iff, or_true, and_true, core.result.Result.Err.injEq]
  exact ⟨by omega, hodd'⟩

/-- `check_digits` accepts exactly two digits per byte. -/
theorem check_digits_spec (bytes digits : Std.Usize) :
    check_digits bytes digits ⦃ r =>
      (r = .Ok () ↔ digits.val = 2 * bytes.val) ∧
      (r = .Ok () ∨ r = .Err Error.Length) ⦄ := by
  unfold check_digits
  step*

/-- `mask_bytes` ands every byte with `keep`. -/
theorem mask_bytes_spec (out : Slice Std.U8) (keep : Std.U32) :
    kernel.mask_bytes out keep ⦃ r =>
      r.length = out.length ∧ ∀ k < out.length, r.val[k]!.val = out.val[k]!.val &&& keep.val ⦄ := by
  unfold kernel.mask_bytes kernel.mask_bytes_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => out.length - p.2.val)
    (fun p => p.1.length = out.length ∧ p.2.val ≤ out.length ∧
      (∀ k < p.2.val, p.1.val[k]!.val = out.val[k]!.val &&& keep.val) ∧
      ∀ k, p.2.val ≤ k → p.1.val[k]! = out.val[k]!)
  · rintro ⟨cur, idx⟩ ⟨hl, hidx, hk, hrest⟩
    simp only at hl hidx hk hrest ⊢
    unfold kernel.mask_bytes_loop.body
    dsimp only
    split
    · step*
      have hc : idx.val < cur.val.length := by scalar_tac
      have hcur : i1 = out.val[idx.val]! := by
        rw [i1_post, ← hrest idx.val (le_refl _), getElem!_pos cur.val _ hc]
      have hi6 : i6.val = out.val[idx.val]!.val &&& keep.val := by
        have hlt : i1.val &&& keep.val < 256 :=
          lt_of_le_of_lt Nat.and_le_left (by scalar_tac)
        rw [i6_post, UScalar.cast_val_eq, i5_post, UScalar.val_and, i4_post, UScalar.val_and,
          i2_post, i3_post, ← hcur]
        rw [show (255#u32).val = 255 from rfl, and_255, Nat.mod_eq_of_lt hlt]
        exact Nat.mod_eq_of_lt (by simpa using hlt)
      refine ⟨by simp [s_post, hl], by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro k hk'
        by_cases hkk : k = idx.val
        · subst hkk
          simp_lists [s_post]
          rw [hi6, getElem!_pos out.val _ (by scalar_tac)]
        · have h1 : k < idx.val := by scalar_tac
          have h2 := hk k h1
          have hkl : k < cur.val.length := by scalar_tac
          rw [getElem!_pos cur.val k hkl, getElem!_pos out.val k (by scalar_tac)] at h2
          simp_lists [s_post]
          exact h2
      · intro k hk'
        have := hrest k (by omega)
        simp_lists [s_post]
        exact this
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = out.length := by scalar_tac
      exact ⟨hl, fun k hk' => hk k (by omega)⟩
  · exact ⟨rfl, by simp, fun k hk => by simp at hk, fun k _ => rfl⟩

/-- Under the all-ones word `ct_decode_to_slice` passes when it accepts, a byte is kept. -/
theorem mask_keep (b : Std.U8) : b.val &&& 4294967295 = b.val := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- Under the zero word `ct_decode_to_slice` passes when it refuses, a byte is cleared. -/
theorem mask_clear (b : Std.U8) : b.val &&& 0 = 0 := Nat.and_zero _

end ct_hex
