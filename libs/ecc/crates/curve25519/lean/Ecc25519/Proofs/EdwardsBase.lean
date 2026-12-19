/-
The fixed-base multiplication `mul_base` of `src/edwards.rs` on the 64-bit backend: the signed
radix-32 digits `stored_digits` writes, each read back through `position_bits`, and the comb
that adds `e_r 32^r B` from row `r` of the table, against `[k]B`.
-/
import Ecc25519.Proofs.EdwardsNiels
import Ecc25519.Proofs.Octets

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec Ecc25519.BaseData

/-! ## The signed digits -/

/-- Window `r` of `k`: bits `5 r` to `5 r + 4`. -/
def win (k r : Nat) : Nat := k / 32 ^ r % 32

/-- The carry into window `r`. -/
def carryC (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => (win k r + carryC k r + 16) / 32

/-- Digit `r` plus 16, the byte `stored_digits` stores. -/
def biasedB (k r : Nat) : Nat :=
  if r < 51 then win k r + carryC k r + 16 - 32 * carryC k (r + 1)
  else k / 32 ^ 51 + carryC k 51 + 16

theorem win_lt (k r : Nat) : win k r < 32 := Nat.mod_lt _ (by norm_num)

theorem carryC_le (k : Nat) : ∀ r, carryC k r ≤ 1
  | 0 => by simp [carryC]
  | r + 1 => by
    have := carryC_le k r; have := win_lt k r
    simp only [carryC]; omega

theorem biasedB_le (k : Nat) (hk : k < 2 ^ 256) (r : Nat) (_hr : r < 52) : biasedB k r ≤ 32 := by
  unfold biasedB
  split
  · have := carryC_le k r; have := win_lt k r
    have h1 : carryC k (r + 1) = (win k r + carryC k r + 16) / 32 := rfl
    omega
  · have := carryC_le k 51
    have : k / 32 ^ 51 ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; norm_num; omega
    omega

/-- The signed digits' sum below `32^n`. -/
def zsum (k n : Nat) : ℤ := ∑ r ∈ Finset.range n, ((biasedB k r : ℤ) - 16) * 32 ^ r

theorem zsum_low (k : Nat) : ∀ n ≤ 51, zsum k n = (k % 32 ^ n : Nat) - (carryC k n : ℤ) * 32 ^ n
  | 0, _ => by simp [zsum, carryC]
  | n + 1, hn => by
    rw [zsum, Finset.sum_range_succ, ← zsum, zsum_low k n (by omega)]
    have hb : biasedB k n = win k n + carryC k n + 16 - 32 * carryC k (n + 1) := by
      unfold biasedB; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have h1 : carryC k (n + 1) = (win k n + carryC k n + 16) / 32 := rfl
    have := carryC_le k n; have := win_lt k n
    have hle : 32 * carryC k (n + 1) ≤ win k n + carryC k n + 16 := by omega
    have hm : k % 32 ^ (n + 1) = k % 32 ^ n + win k n * 32 ^ n := by
      rw [pow_succ, Nat.mod_mul, win]; ring
    rw [hb, hm, Nat.cast_sub hle]
    push_cast
    ring

theorem zsum_all (k : Nat) : zsum k 52 = k := by
  rw [zsum, Finset.sum_range_succ, ← zsum, zsum_low k 51 (le_refl _)]
  have hb : biasedB k 51 = k / 32 ^ 51 + carryC k 51 + 16 := by
    unfold biasedB; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [hb]
  have hk := Nat.mod_add_div k (32 ^ 51)
  generalize carryC k 51 = c
  generalize k % 32 ^ 51 = a at hk ⊢
  generalize k / 32 ^ 51 = b at hk ⊢
  subst hk
  push_cast
  ring

/-! ## `stored_digits` -/

theorem digit_bias_spec : edwards.DIGIT_BIAS ⦃ v => v.val = 16 ⦄ := by
  unfold edwards.DIGIT_BIAS base_table.DIGIT_BITS
  step*

theorem position_bits_spec (i : Std.Usize) (hi : i.val < 52) :
    edwards.position_bits i ⦃ v => v.val % 256 = 0 ⦄ := by
  unfold edwards.position_bits edwards.DIGIT_MASK
  step*
  rw [UScalar.val_and, show (256 : Nat) = 2 ^ 8 by norm_num, Nat.and_mod_two_pow]
  have : i4.val % 2 ^ 8 = 0 := by rw [i4_post]; decide
  rw [this, Nat.and_zero]

theorem slice_getD {α : Type} (l : List α) (i j k : Nat) (d : α) (hk : i + k < j) : (l.slice i j).getD k d = l.getD (i + k) d := by
  simp only [List.slice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

theorem or_low_byte (b y : Nat) (hb : b < 256) (hy : y % 256 = 0) : (b ||| y) % 256 = b := by
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.or_mod_two_pow, show y % 2 ^ 8 = 0 from hy,
    Nat.or_zero]
  exact Nat.mod_eq_of_lt hb

theorem xor_low_byte (x y : Nat) (hy : y % 256 = 0) : (x ^^^ y) % 256 = x % 256 := by
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.xor_mod_two_pow, show y % 2 ^ 8 = 0 from hy,
    Nat.xor_zero]

@[step] theorem hide_spec (x : Std.U64) : ct_choice.barrier.hide x ⦃ r => r = x ⦄ := by
  unfold ct_choice.barrier.hide; simp

/-- The state of `stored_digits`' loop before digit `d`. -/
def DigitsInv (K : Nat) (stored : Array Std.U64 52#usize) (buffer : Std.U128) (buffered next : Nat)
    (carry : Std.U64) (d : Nat) : Prop :=
  d ≤ 51 ∧ next ≤ 4 ∧ buffered < 64 ∧ 5 * d + buffered = 64 * next ∧
    buffer.val = K / 2 ^ (5 * d) % 2 ^ buffered ∧ carry.val = carryC K d ∧
    ∀ r < d, (stored.val.getD r 0#u64).val % 256 = biasedB K r

theorem mod_split (x a b : Nat) : x % 2 ^ (a + b) = x % 2 ^ a + 2 ^ a * (x / 2 ^ a % 2 ^ b) := by
  rw [pow_add, Nat.mod_mul]

theorem stored_digits_loop_spec (k : Array Std.U8 32#usize) (stored : Array Std.U64 52#usize)
    (buffer : Std.U128) (buffered next : Std.Usize) (carry : Std.U64) (digit : Std.Usize)
    (h : DigitsInv (leNat k) stored buffer buffered.val next.val carry digit.val) :
    edwards.stored_digits_loop k stored buffer buffered next carry digit ⦃ r =>
      DigitsInv (leNat k) r.1 r.2.1 r.2.2.1.val r.2.2.2.1.val r.2.2.2.2 51 ⦄ := by
  have hK : leNat k < 2 ^ 256 := leNat_lt32 k
  unfold edwards.stored_digits_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 52#usize × Std.U128 × Std.Usize × Std.Usize × Std.U64 × Std.Usize) =>
      51 - x.2.2.2.2.2.val)
    (fun x => DigitsInv (leNat k) x.1 x.2.1 x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1 x.2.2.2.2.2.val)
  · rintro ⟨stored, buffer, buffered, next, carry, digit⟩ ⟨hd, hn, hbd, hsum, hbuf, hc, hst⟩
    simp only at hd hn hbd hsum hbuf hc hst ⊢
    unfold edwards.stored_digits_loop.body
    step with base_rows_const as ⟨n52, hn52⟩
    step as ⟨n51, hn51⟩
    split
    · -- The window load: afterwards at least five bits are buffered.
      have hload : (if buffered < base_table.DIGIT_BITS then (do
            let word := Array.repeat 8#usize 0#u8
            let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
            let i2 ← 8#usize * next
            let i3 ← i2 + 8#usize
            let s1 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := i2, «end» := i3 }
              k.to_slice
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
            let word1 := to_slice_mut_back s2
            let i4 ← lift (core.num.U64.from_le_bytes word1)
            let i5 ← ct_choice.barrier.hide i4
            let i6 ← lift (core.convert.num.FromU128U64.from i5)
            let i7 ← i6 <<< buffered
            let buffer2 ← lift (buffer ||| i7)
            let buffered2 ← buffered + 64#usize
            let next2 ← next + 1#usize
            ok (buffer2, buffered2, next2))
          else ok (buffer, buffered, next)) ⦃ r =>
            5 ≤ r.2.1.val ∧ r.2.1.val < 69 ∧ r.2.2.val ≤ 4 ∧ 5 * digit.val + r.2.1.val = 64 * r.2.2.val ∧
            r.1.val = leNat k / 2 ^ (5 * digit.val) % 2 ^ r.2.1.val ⦄ := by
        rw [show base_table.DIGIT_BITS = 5#usize by unfold base_table.DIGIT_BITS; rfl]
        split
        · have hn4 : next.val < 4 := by scalar_tac
          step as ⟨s, back, hs, hback⟩
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          step as ⟨s1, hs1, hs1l⟩
          step as ⟨s2, hs2⟩
          simp only [lift, bind_ok]
          step as ⟨i5, hi5⟩
          step as ⟨i7, hi7⟩
          step as ⟨bd2, hbd2⟩
          step as ⟨n2, hn2⟩
          have hw : (core.num.U64.from_le_bytes (back s2)).val =
              leNat k / 2 ^ (64 * next.val) % 2 ^ 64 := by
            rw [scalar.from_le_bytes_val]
            apply leNat_of_bytes _ _ (by simp; exact Nat.mod_lt _ (by positivity))
            intro m hm
            simp only [show (8#usize).val = 8 from rfl] at hm
            rw [hback, Array.from_slice_val _ _ (by rw [hs2, ← Slice.length]; scalar_tac), hs2, hs1,
              slice_getD _ _ _ _ _ (by scalar_tac), hi2, Array.val_to_slice,
              ← leNat_byte, byte_of_limb _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
            congr 3
            ring
          have hb5 : buffered.val < 5 := by scalar_tac
          have hw64 := u64_lt i5
          have hsz : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
          refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
          have hlt : i5.val * 2 ^ buffered.val < 2 ^ 128 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hw64 (Nat.pow_le_pow_right (by norm_num)
              (le_of_lt hb5)) (by positivity)) (by
                rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
          rw [UScalar.val_or, hi7, core.convert.num.FromU128U64.from_val_eq, Nat.shiftLeft_eq, hsz,
            Nat.mod_eq_of_lt hlt, hbuf, or_disjoint _ _ _ (Nat.mod_lt _ (by positivity)), hbd2,
            mod_split, Nat.div_div_eq_div_mul, ← pow_add, hi5, hw,
            show 5 * digit.val + buffered.val = 64 * next.val from hsum]
          ring
        · simp only [WP.spec_ok]
          refine ⟨by scalar_tac, by omega, hn, hsum, hbuf⟩
      step with hload as ⟨b1, bd1, n1, hr1, hr2, hr3, hr4, hr5⟩
      rw [show base_table.DIGIT_BITS = 5#usize by unfold base_table.DIGIT_BITS; rfl]
      simp only [lift, bind_ok]
      step as ⟨i3, i3_post⟩
      step as ⟨i4, i4_post⟩
      have hpow : (2 : Nat) ^ (5 * digit.val) = 32 ^ digit.val := by rw [pow_mul]; norm_num
      have hi4 : i4.val = 2 ^ 5 - 1 := by
        rw [i4_post, i3_post, u64_size]; decide
      have hm : (UScalar.cast UScalarTy.U64 b1 &&& i4).val = win (leNat k) digit.val := by
        rw [UScalar.val_and, UScalar.cast_val_eq, hi4, Nat.and_two_pow_sub_one_eq_mod,
          show UScalarTy.U64.numBits = 64 from rfl,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num : 5 ≤ 64)), hr5,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hr1), hpow, win]
        norm_num
      have hwl := win_lt (leNat k) digit.val
      have hcl := carryC_le (leNat k) digit.val
      step as ⟨unsigned, unsigned_post⟩
      step as ⟨buffer2, buffer2_post⟩
      step as ⟨buffered2, buffered2_post⟩
      step with digit_bias_spec as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨carry1, hcarry1⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨biased, hbiased⟩
      step with position_bits_spec digit (by scalar_tac) as ⟨i10, hi10⟩
      step as ⟨i12, hi12⟩
      step as ⟨a, ha⟩
      step as ⟨d1, hd1⟩
      have hdl : digit.val < 51 := by scalar_tac
      have hu : unsigned.val = win (leNat k) digit.val + carryC (leNat k) digit.val := by
        rw [unsigned_post, hm, hc]
      have hc1 : carry1.val = carryC (leNat k) (digit.val + 1) := by
        rw [hcarry1, Nat.shiftRight_eq_div_pow, hi7, hu, hi6]; rfl
      have hc1l := carryC_le (leNat k) (digit.val + 1)
      have hb : biased.val = biasedB (leNat k) digit.val := by
        have h9 : i9.val = 32 * carry1.val := by
          rw [hi9, Nat.shiftLeft_eq, u64_size, Nat.mod_eq_of_lt (by omega)]; ring
        unfold biasedB
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdl), hbiased, hi8, h9, hu, hi6, hc1]
      have hbl := biasedB_le (leNat k) hK digit.val (by omega)
      refine ⟨⟨by scalar_tac, hr3, by scalar_tac, by scalar_tac, ?_, ?_, ?_⟩, by scalar_tac⟩
      · rw [buffer2_post, Nat.shiftRight_eq_div_pow, hr5, buffered2_post,
          show bd1.val = 5 + (bd1.val - 5) by omega, pow_add, Nat.mod_mul_right_div_self,
          Nat.div_div_eq_div_mul, ← pow_add, hd1]
        congr 3
        omega
      · rw [hc1, hd1]
      · intro r hr
        rw [ha, Array.set_val_eq, getD_set _ _ _ _ _ (by rw [stored.property]; scalar_tac)]
        by_cases hrd : r = digit.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hrd), hi12, UScalar.val_or, hrd,
            or_low_byte _ _ (by omega) hi10, hb]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hrd)]
          exact hst r (by omega)
    · simp only [WP.spec_ok]
      have : digit.val = 51 := by scalar_tac
      rw [← this]
      exact ⟨hd, hn, hbd, hsum, hbuf, hc, hst⟩
  · exact h

theorem stored_digits_spec (k : Array Std.U8 32#usize) :
    edwards.stored_digits k ⦃ st => ∀ r < 52, (st.val.getD r 0#u64).val % 256 = biasedB (leNat k) r ⦄ := by
  have hK : leNat k < 2 ^ 256 := leNat_lt32 k
  unfold edwards.stored_digits
  step with stored_digits_loop_spec k (Array.repeat 52#usize 0#u64) 0#u128 0#usize 0#usize 0#u64
      0#usize (by
      refine ⟨by simp, by simp, by simp, by simp, by simp [Nat.mod_one], by simp [carryC],
        fun r hr => ?_⟩
      simp at hr)
    as ⟨st, buffer, buffered, next, carry, hinv⟩
  obtain ⟨hd, hn, hbd, hsum, hbuf, hc, hst⟩ := hinv
  have hb1 : buffered.val = 1 := by omega
  have hn4 : next.val = 4 := by omega
  step with massert_spec (next = edwards.SCALAR_WORDS) (by
    unfold edwards.SCALAR_WORDS; scalar_tac) as ⟨hm1⟩
  step with massert_spec (buffered < base_table.DIGIT_BITS) (by
    unfold base_table.DIGIT_BITS; scalar_tac) as ⟨hm2⟩
  simp only [lift, bind_ok]
  have hbuf1 : buffer.val = leNat k / 32 ^ 51 := by
    rw [hbuf, hb1, show 5 * 51 = 255 by rfl, show (32 : Nat) ^ 51 = 2 ^ 255 by norm_num]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hK
  have hcl := carryC_le (leNat k) 51
  have hb2 : buffer.val < 2 := by
    rw [hbuf1, Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hK
  step as ⟨i1, hi1⟩
  step with digit_bias_spec as ⟨i2, hi2⟩
  step as ⟨top, htop⟩
  step with base_rows_const as ⟨n52, hn52⟩
  step as ⟨n51, hn51⟩
  step with position_bits_spec n51 (by omega) as ⟨i5, hi5⟩
  step as ⟨i7, hi7⟩
  step as ⟨n51', hn51'⟩
  step as ⟨res, hres⟩
  rename_i r hr
  have htv : top.val = leNat k / 32 ^ 51 + carryC (leNat k) 51 + 16 := by
    rw [htop, hi1, UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 from rfl,
      Nat.mod_eq_of_lt (by omega), hbuf1, hc, hi2]
  have hn' : n51'.val = 51 := by omega
  rw [hres, Array.set_val_eq, getD_set _ _ _ _ _ (by rw [st.property, hn']; decide)]
  by_cases hrd : r = n51'.val
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrd), hi7, UScalar.val_or,
      or_low_byte _ _ (by rw [htv]; omega) hi5, htv]
    have : r = 51 := by omega
    subst this
    unfold biasedB
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrd)]
    exact hst r (by omega)

/-! ## The comb -/

theorem usz64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [u64_size]

theorem wrapping_neg_spec (x : Std.U64) :
    core.num.U64.wrapping_neg x ⦃ r => r.val = (0 + (2 ^ 64 - x.val)) % 2 ^ 64 ⦄ := by
  unfold core.num.U64.wrapping_neg
  simp only [WP.spec_ok, core.num.U64.wrapping_sub_val_eq, usz64]
  rfl

/-- The base point in the group of curve points. -/
def Bc : CPt := ⟨Bpt, onE_B⟩

/-- `signed`, `negative` and `magnitude` of `mul_base`'s loop, for each stored byte `b ≤ 32`. -/
theorem digit_decode : ∀ b < 33,
    let s := (b + (2 ^ 64 - 16)) % 2 ^ 64
    let n := s >>> 63
    let i5 := (0 + (2 ^ 64 - n)) % 2 ^ 64
    n = (if b < 16 then 1 else 0) ∧
      ((s ^^^ i5) + n) % 2 ^ 64 = (if b < 16 then 16 - b else b - 16) := by
  decide

/-- Row `r`'s entry for magnitude `m`. -/
theorem row_entry {r : Nat} (hr : r < 52) (m : Nat) (hm : m ≤ 16) :
    (if m = 0 then O else toF (bp r (m - 1))) = (((m * 32 ^ r : Nat) : ℤ) • Bc).1 := by
  rw [natCast_zsmul, CPt.nsmul_val]
  split
  · subst m; simp [smulE]
  · rw [bp_smul hr (by omega), Nat.sub_add_cancel (by omega)]; rfl

theorem signed_entry {r : Nat} (hr : r < 52) (b : Nat) (hb : b ≤ 32) :
    (let m := if b < 16 then 16 - b else b - 16
     let M := if m = 0 then O else toF (bp r (m - 1))
     if b < 16 then negE M else M) = ((((b : ℤ) - 16) * 32 ^ r) • Bc).1 := by
  simp only
  split
  · rw [row_entry hr _ (by omega), ← CPt.neg_val, ← neg_zsmul]
    congr 2
    push_cast [Nat.cast_sub (by omega : b ≤ 16)]
    ring
  · rw [row_entry hr _ (by omega)]
    congr 2
    push_cast [Nat.cast_sub (by omega : 16 ≤ b)]
    ring

theorem mul_base_loop_spec (k : Array Std.U8 32#usize) (stored : Array Std.U64 52#usize)
    (hst : ∀ r < 52, (stored.val.getD r 0#u64).val % 256 = biasedB (leNat k) r)
    (acc : edwards.EdwardsPoint) (row : Std.Usize) (hrow : row.val ≤ 52)
    (hacc : PtRepr acc ((zsum (leNat k) row.val • Bc).1)) :
    edwards.EdwardsPoint.mul_base_loop stored acc row ⦃ r =>
      PtRepr r ((zsum (leNat k) 52 • Bc).1) ⦄ := by
  have hK : leNat k < 2 ^ 256 := leNat_lt32 k
  unfold edwards.EdwardsPoint.mul_base_loop
  apply loop.spec_decr_nat (fun (x : edwards.EdwardsPoint × Std.Usize) => 52 - x.2.val)
    (fun x => x.2.val ≤ 52 ∧ PtRepr x.1 ((zsum (leNat k) x.2.val • Bc).1))
  · rintro ⟨acc, row⟩ ⟨hr, ha⟩
    simp only at hr ha ⊢
    unfold edwards.EdwardsPoint.mul_base_loop.body
    step with base_rows_const as ⟨n52, hn52⟩
    split
    · have hr52 : row.val < 52 := by scalar_tac
      step as ⟨i1, hi1⟩
      step with position_bits_spec row hr52 as ⟨i2, hi2⟩
      simp only [lift, bind_ok]
      step with digit_bias_spec as ⟨i4, hi4⟩
      have hbl := biasedB_le (leNat k) hK row.val hr52
      have hbv : ((i1 ^^^ i2) &&& edwards.DIGIT_MASK).val = biasedB (leNat k) row.val := by
        rw [UScalar.val_and, show edwards.DIGIT_MASK.val = 2 ^ 8 - 1 by
          unfold edwards.DIGIT_MASK; rfl, Nat.and_two_pow_sub_one_eq_mod, UScalar.val_xor,
          show (2 : Nat) ^ 8 = 256 by rfl, xor_low_byte _ _ hi2, hi1,
          ← List.getD_eq_getElem (d := 0#u64)]
        exact hst row.val hr52
      have hsg : (core.num.U64.wrapping_sub ((i1 ^^^ i2) &&& edwards.DIGIT_MASK) i4).val =
          (biasedB (leNat k) row.val + (2 ^ 64 - 16)) % 2 ^ 64 := by
        rw [core.num.U64.wrapping_sub_val_eq, hbv, hi4, usz64]
      step as ⟨neg, hneg⟩
      step with wrapping_neg_spec as ⟨i5, hi5⟩
      obtain ⟨hdn, hdm⟩ := digit_decode (biasedB (leNat k) row.val) (by omega)
      generalize hb : biasedB (leNat k) row.val = b at hbl hsg hdn hdm
      rw [hsg] at hneg
      rw [← hneg] at hdn
      rw [← hneg, ← hsg, ← hi5, ← UScalar.val_xor] at hdm
      have hmag : (core.num.U64.wrapping_add (core.num.U64.wrapping_sub
          ((i1 ^^^ i2) &&& edwards.DIGIT_MASK) i4 ^^^ i5) neg).val =
          if b < 16 then 16 - b else b - 16 := by
        rw [core.num.U64.wrapping_add_val_eq, usz64, ← hdm]
      step with base_table_spec as ⟨t, ht⟩
      step as ⟨a1, ha1⟩
      step with ch_from_bit_spec neg (by omega) as ⟨c, hc⟩
      step with row_lookup_spec a1 (fun e => toF (bp row.val e)) (fun e he => by
          have := ht row.val hr52 e he
          rw [ha1, ← List.getD_eq_getElem (d := dWRow)]; exact this) _
          (by rw [hmag]; split <;> omega) c hc as ⟨an, han⟩
      step with add_affine_spec ha han as ⟨acc1, hacc1⟩
      step as ⟨row1, hrow1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hrow1]
      convert hacc1 using 1
      rw [zsum, Finset.sum_range_succ, ← zsum, hb, add_zsmul, CPt.add_val, ← signed_entry hr52 b hbl,
        hmag]
      congr 1
      by_cases hb16 : b < 16
      · simp only [hdn, hb16, ite_true]
      · simp only [hdn, hb16, ite_false]
        simp
    · simp only [WP.spec_ok]
      have : row.val = 52 := by scalar_tac
      rw [← this]; exact ha
  · exact ⟨hrow, hacc⟩

theorem mul_base_pt_spec (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul_base k ⦃ r => PtRepr r (smulE (leNat k) Bpt) ⦄ := by
  unfold edwards.EdwardsPoint.mul_base
  step with guard_set_spec'
  step with stored_digits_spec k as ⟨st, hst⟩
  step with mul_base_loop_spec k st hst _ 0#usize (by simp) (by
      have h0 : zsum (leNat k) (0#usize).val = 0 := by simp [zsum]
      rw [h0, zero_smul, CPt.zero_val]
      exact identity_repr) as ⟨acc, hacc⟩
  step with wipe_spec U64.Insts.Ct_wipeWipePlain 0#u64 rfl st
  rwa [zsum_all, natCast_zsmul, CPt.nsmul_val] at hacc

/-- `mul_base` is the specification's `[k]G`, with the scalar's 256 bits taken as they are. -/
theorem mul_base_spec (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul_base k ⦃ r =>
      PtRepr r (toPt (Ed25519.curve.smul (leNat k) Ed25519.curve.g)) ⦄ := by
  rw [smul_spec _ (Bpt_eq ▸ onE_B), ← Bpt_eq]
  exact mul_base_pt_spec k

end ecc_25519
