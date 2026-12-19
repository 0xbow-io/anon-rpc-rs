/-
The limb helpers of `src/scalar.rs`, proven on the extracted code against natural-number
arithmetic: `mac`, `mul_word`, `add`, `sub`, `mul_c`, `above_252`, `below_252`, `times_16`, and
the octet conversions `le_limbs` and `le_bytes`. A limb array's value is ecc-field's `val`, its
limbs little-endian at 64 bits each; an octet array's is `leNat`. Each theorem carries the
precondition the Rust comment states.
-/
import Ecc25519.Proofs.Basic
import EccField.Proofs.Modulus
import EccField.Proofs.MontBase

open Aeneas Aeneas.Std Result WP

namespace ecc_25519

open _root_.ecc_field (val limbSum limbSum_succ limbSum_zero limbSum_lt val_lt limbSum_set
  limbSum_set_lt limbSum_congr getElem_eq_getD u64_lt pow_succ_limb)

/-! ## Digits -/

/-- `Σ_{j<n} f j b^j`: the value of the base-`b` digits `f 0, …, f (n - 1)`. -/
def scalar.digitSum (b : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, f j * b ^ j

namespace scalar

theorem digitSum_zero (b : Nat) (f : Nat → Nat) : digitSum b f 0 = 0 := by simp [digitSum]

theorem digitSum_succ (b : Nat) (f : Nat → Nat) (n : Nat) :
    digitSum b f (n + 1) = digitSum b f n + f n * b ^ n := by
  simp [digitSum, Finset.sum_range_succ]

theorem digitSum_add (b : Nat) (f : Nat → Nat) (k m : Nat) :
    digitSum b f (k + m) = digitSum b f k + b ^ k * digitSum b (fun j => f (k + j)) m := by
  unfold digitSum
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]; ring

theorem digitSum_lt {b : Nat} {f : Nat → Nat} (hf : ∀ j, f j < b) (n : Nat) :
    digitSum b f n < b ^ n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    rw [digitSum_succ, pow_succ]
    have h1 : b ^ n * (f n + 1) ≤ b ^ n * b := Nat.mul_le_mul_left _ (hf n)
    rw [Nat.mul_add, mul_one, mul_comm (b ^ n)] at h1
    omega

theorem digitSum_split {b : Nat} (f : Nat → Nat) {k n : Nat} (hk : k ≤ n) :
    digitSum b f n = digitSum b f k + b ^ k * digitSum b (fun j => f (k + j)) (n - k) := by
  conv_lhs => rw [show n = k + (n - k) by omega]
  exact digitSum_add b f k (n - k)

theorem digitSum_mod {b : Nat} {f : Nat → Nat} (hf : ∀ j, f j < b) {k n : Nat} (hk : k ≤ n) :
    digitSum b f n % b ^ k = digitSum b f k := by
  rw [digitSum_split f hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digitSum_lt hf k)]

theorem digitSum_div {b : Nat} {f : Nat → Nat} (hb : 0 < b) (hf : ∀ j, f j < b) {k n : Nat}
    (hk : k ≤ n) : digitSum b f n / b ^ k = digitSum b (fun j => f (k + j)) (n - k) := by
  rw [digitSum_split f hk, Nat.add_mul_div_left _ _ (pow_pos hb k),
    Nat.div_eq_of_lt (digitSum_lt hf k), zero_add]

theorem digitSum_digit {b : Nat} {f : Nat → Nat} (hb : 0 < b) (hf : ∀ j, f j < b) {k n : Nat}
    (hk : k < n) : digitSum b f n / b ^ k % b = f k := by
  rw [digitSum_div hb hf hk.le]
  have h := digitSum_mod (b := b) (f := fun j => f (k + j)) (fun j => hf _) (k := 1)
    (n := n - k) (by omega)
  rw [pow_one] at h
  rw [h]
  simp [digitSum]

/-- The base-`b` digits of `V`, `n` of them, are `V mod b^n`. -/
theorem digitSum_digits {b : Nat} (hb : 0 < b) (V n : Nat) :
    digitSum b (fun j => V / b ^ j % b) n = V % b ^ n := by
  induction n with
  | zero => simp [digitSum, Nat.mod_one]
  | succ n ih => rw [digitSum_succ, ih, pow_succ, Nat.mod_mul]; ring

theorem digitSum_congr (b : Nat) {f g : Nat → Nat} (n : Nat) (h : ∀ j < n, f j = g j) :
    digitSum b f n = digitSum b g n := by
  unfold digitSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem limbSum_eq (l : List Std.U64) (n : Nat) :
    limbSum l n = digitSum (2 ^ 64) (fun j => (l.getD j 0#u64).val) n := by
  unfold limbSum digitSum
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul]

theorem val_eq {N : Std.Usize} (a : Array Std.U64 N) :
    val a = digitSum (2 ^ 64) (fun j => (a.val.getD j 0#u64).val) N.val := limbSum_eq _ _

/-- Limb `k` of a limb array is its value's base-`2^64` digit `k`. -/
theorem limb_eq {N : Std.Usize} (a : Array Std.U64 N) {k : Nat} (hk : k < N.val) :
    (a.val.getD k 0#u64).val = val a / 2 ^ (64 * k) % 2 ^ 64 := by
  rw [val_eq, pow_mul, digitSum_digit (by norm_num) (fun j => u64_lt _) hk]

theorem leNat_list (l : List Std.U8) :
    l.foldr (fun x acc => x.val + 256 * acc) 0 =
      digitSum 256 (fun j => (l.getD j 0#u8).val) l.length := by
  induction l with
  | nil => simp [digitSum]
  | cons x t ih =>
    rw [List.foldr_cons, ih, List.length_cons, add_comm t.length 1, digitSum_add]
    simp [digitSum, List.getD_cons_succ, add_comm 1]

/-- An octet array's value is its base-`256` digits. -/
theorem leNat_eq {n : Std.Usize} (b : Array Std.U8 n) :
    Ecc25519.leNat b = digitSum 256 (fun j => (b.val.getD j 0#u8).val) n.val := by
  unfold Ecc25519.leNat
  rw [leNat_list, b.property]

theorem u8_lt (x : Std.U8) : x.val < 256 := by scalar_tac

theorem leNat_lt {n : Std.Usize} (b : Array Std.U8 n) : Ecc25519.leNat b < 2 ^ (8 * n.val) := by
  rw [leNat_eq, pow_mul]
  exact digitSum_lt (fun j => u8_lt _) _

/-! ## Words -/

theorem fromLEBytes_toNat (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun x acc => x.toNat + 256 * acc) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons x t ih =>
    have hF := (BitVec.fromLEBytes t).isLt
    have hx := x.isLt
    rw [List.foldr_cons, ← ih]
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      List.length_cons]
    generalize (BitVec.fromLEBytes t).toNat = F at hF ⊢
    have hP : (2 : Nat) ^ (8 * (t.length + 1)) = 2 ^ (8 * t.length) * 2 ^ 8 := by
      rw [← pow_add, show 8 * (t.length + 1) = 8 * t.length + 8 by ring]
    rw [hP]
    have hP1 := Nat.one_le_two_pow (n := 8 * t.length)
    have h1 : x.toNat % (2 ^ (8 * t.length) * 2 ^ 8) = x.toNat :=
      Nat.mod_eq_of_lt (by nlinarith)
    have h2 : F % (2 ^ (8 * t.length) * 2 ^ 8) = F := Nat.mod_eq_of_lt (by nlinarith)
    have h3 : F <<< 8 % (2 ^ (8 * t.length) * 2 ^ 8) = 2 ^ 8 * F := by
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by nlinarith)]; ring
    rw [h1, h2, h3, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
    ring

/-- `u64::from_le_bytes` is the octets' little-endian value. -/
theorem from_le_bytes_val (w : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes w).val = Ecc25519.leNat w := by
  unfold core.num.U64.from_le_bytes Ecc25519.leNat
  simp only [UScalar.val, BitVec.toNat_cast]
  rw [fromLEBytes_toNat, List.foldr_map]

theorem toLEBytes_getD {w : Nat} (b : BitVec w) (k : Nat) (hk : 8 * k < w) :
    (b.toLEBytes.getD k 0#8).toNat = b.toNat / 256 ^ k % 256 := by
  induction k generalizing w with
  | zero =>
    rw [BitVec.toLEBytes, if_pos (by omega)]
    simp [BitVec.toNat_setWidth]
  | succ k ih =>
    rw [BitVec.toLEBytes, if_pos (by omega), List.getD_cons_succ,
      ih _ (by omega), BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hb := b.isLt
    have h1 : b.toNat / 2 ^ 8 < 2 ^ (w - 8) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add, show w - 8 + 8 = w by omega]; exact hb
    have e : (2 : Nat) ^ 8 * 256 ^ k = 256 ^ (k + 1) := by ring
    rw [Nat.mod_eq_of_lt h1, Nat.div_div_eq_div_mul, e]

/-- Byte `k` of `u64::to_le_bytes` is the value's base-`256` digit `k`. -/
theorem le_byte (x : Std.U64) (k : Nat) (hk : k < 8) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).getD k 0#u8).val = x.val / 256 ^ k % 256 := by
  have h := toLEBytes_getD x.bv k (by omega)
  have hl : k < x.bv.toLEBytes.length := by simp [BitVec.toLEBytes_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getD_eq_getElem?_getD] at h
  rw [List.getElem?_eq_getElem hl] at h ⊢
  simp only [Option.map_some, Option.getD_some] at h ⊢
  exact h

/-- `mac`: `a + b c + carry` as its low and high words, which a 128-bit sum always holds. -/
@[step] theorem mac_spec (a b c carry : Std.U64) :
    scalar.mac a b c carry ⦃ r => r.1.val + 2^64 * r.2.val = a.val + b.val * c.val + carry.val ⦄ := by
  unfold scalar.mac
  step*

theorem u64_max : UScalar.max .U64 = 2^64 - 1 := by simp [U64.max_eq]

/-- The post of one overflowing addition: the sum and the carry out. -/
theorem add_post (x y s : Std.U64) (b : Bool)
    (h : if x.val + y.val > UScalar.max .U64 then s.val + U64.size = x.val + y.val ∧ b = true
      else s.val = x.val + y.val ∧ b = false) :
    s.val + 2^64 * b.toNat = x.val + y.val := by
  have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
  rw [u64_max, hs] at h
  split_ifs at h <;> obtain ⟨e, rfl⟩ := h <;> simp <;> omega

/-- The posts of two overflowing additions and the carry `first | second` they leave: the sum of
a word, a word and a bit. -/
theorem adc_posts (x y c s1 s2 : Std.U64) (b1 b2 : Bool) (hc : c.val ≤ 1)
    (h1 : if x.val + y.val > UScalar.max .U64 then s1.val + U64.size = x.val + y.val ∧ b1 = true
      else s1.val = x.val + y.val ∧ b1 = false)
    (h2 : if s1.val + c.val > UScalar.max .U64 then s2.val + U64.size = s1.val + c.val ∧ b2 = true
      else s2.val = s1.val + c.val ∧ b2 = false) :
    s2.val + 2^64 * (b1 || b2).toNat = x.val + y.val + c.val := by
  have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
  rw [u64_max, hs] at h1 h2
  have := u64_lt x; have := u64_lt y; have := u64_lt s1; have := u64_lt s2
  split_ifs at h1 h2 <;> obtain ⟨e1, rfl⟩ := h1 <;> obtain ⟨e2, rfl⟩ := h2 <;>
    simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.toNat_true,
      Bool.toNat_false] <;> omega

/-- The posts of two overflowing subtractions and the borrow `first | second` they leave. -/
theorem sbb_posts (x y c s1 s2 : Std.U64) (b1 b2 : Bool) (hc : c.val ≤ 1)
    (h1 : if x.val < y.val then s1.val + y.val = x.val + U64.size ∧ b1 = true
      else s1.val = x.val - y.val ∧ b1 = false)
    (h2 : if s1.val < c.val then s2.val + c.val = s1.val + U64.size ∧ b2 = true
      else s2.val = s1.val - c.val ∧ b2 = false) :
    s2.val + y.val + c.val = x.val + 2^64 * (b1 || b2).toNat := by
  have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
  rw [hs] at h1 h2
  have := u64_lt x; have := u64_lt y; have := u64_lt s1; have := u64_lt s2
  split_ifs at h1 h2 <;> obtain ⟨e1, rfl⟩ := h1 <;> obtain ⟨e2, rfl⟩ := h2 <;>
    simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.toNat_true,
      Bool.toNat_false] <;> omega

/-- `mul_word`: `h c + carry` as its low and high words, for `h` below `2^32`. -/
@[step] theorem mul_word_spec (h c carry : Std.U64) (hh : h.val < 2^32) :
    scalar.mul_word h c carry ⦃ r => r.1.val + 2^64 * r.2.val = h.val * c.val + carry.val ⦄ := by
  unfold scalar.mul_word
  have hH : scalar.HALF.val = 2^32 - 1 := by unfold scalar.HALF; rfl
  have hc := u64_lt c; have hcar := u64_lt carry
  step as ⟨i, hi⟩
  have hiv : i.val = c.val % 2^32 := by
    rw [hi, UScalar.val_and, hH, Nat.and_two_pow_sub_one_eq_mod]
  have hi32 : i.val < 2^32 := by omega
  have hp0 : h.val * i.val ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨low, hlow⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = c.val / 2^32 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  have hi1b : i1.val < 2^32 := by omega
  have hp1 : h.val * i1.val ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = low.val / 2^32 := by rw [hi3, Nat.shiftRight_eq_div_pow]
  have hi3b : i3.val < 2^32 := by have := u64_lt low; omega
  step as ⟨high, hhigh⟩
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = low.val % 2^32 := by
    rw [hi4, UScalar.val_and, hH, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
  have hi6v : i6.val = low.val % 2^32 + 2^32 * (high.val % 2^32) := by
    rw [hi6, UScalar.val_or, hi4v, hi5, hs,
      _root_.ecc_field.or_shift (low.val % 2^32) high.val 32 (by norm_num) (by omega)]
  step as ⟨word, overflow, hw⟩
  step as ⟨i7, hi7⟩
  have hi7v : i7.val = high.val / 2^32 := by rw [hi7, Nat.shiftRight_eq_div_pow]
  step as ⟨i8, hi8⟩
  have := u64_lt high
  have := Bool.toNat_le overflow
  step as ⟨i9, hi9⟩
  have hov := add_post i6 carry word overflow hw
  have hcsplit : h.val * c.val = low.val + 2^32 * i2.val := by
    rw [hlow, hi2, hiv, hi1v]
    conv_lhs => rw [← Nat.mod_add_div c.val (2^32)]
    ring
  show word.val + 2^64 * i9.val = h.val * c.val + carry.val
  rw [hcsplit, hi9, hi8, hi7v]
  omega

/-! ## Limb arrays -/

theorem getElem_getD {α : Type} (l : List α) (k : Nat) (d : α) (h : k < l.length) :
    l[k] = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Limb `k` of a limb array is its value's digit `k`, past the end too, where both are zero. -/
theorem limb_eq' {N : Std.Usize} (a : Array Std.U64 N) (k : Nat) :
    (a.val.getD k 0#u64).val = val a / 2 ^ (64 * k) % 2 ^ 64 := by
  by_cases hk : k < N.val
  · exact limb_eq a hk
  · rw [_root_.ecc_field.getD_past a k (by omega)]
    have h1 := val_lt a
    have h2 : 2 ^ (64 * N.val) ≤ 2 ^ (64 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]
    rfl

/-- One more base-`2^64` digit: `x mod 2^(64 (i + 1))` from `x mod 2^(64 i)`. -/
theorem mod_limb_succ (x i : Nat) :
    x % 2 ^ (64 * (i + 1)) = x % 2 ^ (64 * i) + x / 2 ^ (64 * i) % 2 ^ 64 * 2 ^ (64 * i) := by
  rw [pow_succ_limb, Nat.mod_mul]; ring

theorem pow_limb2 (i : Nat) : (2 : Nat) ^ (64 * (i + 2)) = 2 ^ (64 * i) * 2 ^ 128 := by
  rw [show 64 * (i + 2) = 64 * i + 128 by ring, pow_add]

theorem limbSum_repeat_zero (N : Std.Usize) (k : Nat) :
    limbSum (Array.repeat N 0#u64).val k = 0 := by
  induction k with
  | zero => exact limbSum_zero _
  | succ k ih => rw [limbSum_succ, ih, _root_.ecc_field.getD_repeat_zero]; simp

theorem add_loop_spec {N : Std.Usize} (a b out : Array Std.U64 N) (carry : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ N.val) (hc : carry.val ≤ 1)
    (hinv : limbSum out.val i.val + carry.val * 2^(64*i.val)
      = limbSum a.val i.val + limbSum b.val i.val) :
    scalar.add_loop a b out carry i ⦃ r => ∃ c : Nat, c ≤ 1 ∧
      val r + c * 2^(64*N.val) = val a + val b ⦄ := by
  unfold scalar.add_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧
      limbSum x.1.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val)
        = limbSum a.val x.2.2.val + limbSum b.val x.2.2.val)
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold scalar.add_loop.body
    split
    · step*
      have e := adc_posts i1 i2 carry sum sum1 first second hc sum_post sum1_post
      have hlen : i.val < out.val.length := by simp; scalar_tac
      rw [i1_post, i2_post, getElem_eq_getD, getElem_eq_getD] at e
      refine ⟨by scalar_tac, by rw [carry1_post]; exact Bool.toNat_le _, ?_, by scalar_tac⟩
      rw [a1_post, Array.set_val_eq, i3_post, limbSum_set _ _ _ hlen, limbSum_succ a.val,
        limbSum_succ b.val, carry1_post, pow_succ_limb]
      have h2 := congrArg (· * 2^(64*i.val)) e
      simp only [add_mul] at h2
      linarith
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨carry.val, hc, by simp only [val, ← this]; exact hinv⟩
  · exact ⟨hi, hc, hinv⟩

/-- `add`: the sum over `N` limbs, modulo `2^(64 N)`. -/
theorem add_mod_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    scalar.add a b ⦃ r => val r = (val a + val b) % 2^(64*N.val) ⦄ := by
  unfold scalar.add
  apply spec_mono (add_loop_spec a b _ 0#u64 0#usize (by simp) (by simp)
    (by simp [limbSum_zero]))
  rintro r ⟨c, _, hr⟩
  rw [← hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (val_lt r)]

/-- `add`: `a + b` over `N` limbs, for a sum below `2^(64 N)`. -/
@[step] theorem add_spec {N : Std.Usize} (a b : Array Std.U64 N)
    (h : val a + val b < 2^(64*N.val)) :
    scalar.add a b ⦃ r => val r = val a + val b ⦄ := by
  apply spec_mono (add_mod_spec a b)
  intro r hr
  rw [hr, Nat.mod_eq_of_lt h]

theorem sub_loop_spec {N : Std.Usize} (a b out : Array Std.U64 N) (borrow : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ N.val) (hc : borrow.val ≤ 1)
    (hinv : limbSum out.val i.val + limbSum b.val i.val
      = limbSum a.val i.val + borrow.val * 2^(64*i.val)) :
    scalar.sub_loop a b out borrow i ⦃ r => r.2.val ≤ 1 ∧
      val r.1 + val b = val a + r.2.val * 2^(64*N.val) ⦄ := by
  unfold scalar.sub_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧
      limbSum x.1.val x.2.2.val + limbSum b.val x.2.2.val
        = limbSum a.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val))
  · rintro ⟨out, borrow, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold scalar.sub_loop.body
    split
    · step*
      have e := sbb_posts i1 i2 borrow difference difference1 first second hc difference_post
        difference1_post
      have hlen : i.val < out.val.length := by simp; scalar_tac
      rw [i1_post, i2_post, getElem_eq_getD, getElem_eq_getD] at e
      refine ⟨by scalar_tac, by rw [borrow1_post]; exact Bool.toNat_le _, ?_, by scalar_tac⟩
      rw [a1_post, Array.set_val_eq, i3_post, limbSum_set _ _ _ hlen, limbSum_succ a.val,
        limbSum_succ b.val, borrow1_post, pow_succ_limb]
      have h2 := congrArg (· * 2^(64*i.val)) e
      simp only [add_mul] at h2
      linarith
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact ⟨hc, hinv⟩
  · exact ⟨hi, hc, hinv⟩

/-- `sub`: `a - b` over `N` limbs and the borrow out, set exactly when `a < b`. -/
@[step] theorem sub_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    scalar.sub a b ⦃ r => r.2.val ≤ 1 ∧ val r.1 + val b = val a + r.2.val * 2^(64*N.val) ∧
      (r.2.val = 1 ↔ val a < val b) ⦄ := by
  unfold scalar.sub
  apply spec_mono (sub_loop_spec a b _ 0#u64 0#usize (by simp) (by simp)
    (by simp [limbSum_zero]))
  rintro r ⟨h1, h2⟩
  exact ⟨h1, h2, _root_.ecc_field.borrow_iff a b r.1 r.2 h1 h2⟩

/-! ## Products by `C = L - 2^252` -/

/-- `C = L - 2^252`, the low limbs of `L`: `2^252` is `-C` modulo `L`. -/
abbrev Cnat : Nat := Ecc.Spec.Ed25519.L - 2 ^ 252

theorem Cnat_eq : Cnat = 6346243789798364141 + 2^64 * 1503914060200516822 := by
  unfold Cnat Ecc.Spec.Ed25519.L; norm_num

theorem C_eq : scalar.C = ok (Array.make 2#usize [6346243789798364141#u64, 1503914060200516822#u64]) := by
  unfold scalar.C scalar.L
  simp [Array.make, Array.index_usize]

theorem mul_c_loop_spec {M K : Std.Usize} (b : Array Std.U64 M) (out : Array Std.U64 K)
    (i : Std.Usize) (hK : K.val = M.val + 2) (hi : i.val ≤ M.val)
    (hinv : limbSum out.val (i.val + 2) = limbSum b.val i.val * Cnat) :
    scalar.mul_c_loop b out i ⦃ r => val r = val b * Cnat ⦄ := by
  unfold scalar.mul_c_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 K × Std.Usize) => M.val - x.2.val)
    (fun x => x.2.val ≤ M.val ∧ limbSum x.1.val (x.2.val + 2) = limbSum b.val x.2.val * Cnat)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold scalar.mul_c_loop.body
    split
    · simp only [C_eq, bind_tc_ok]
      step*
      have hlen := out.property
      have hiM : i.val < M.val := by scalar_tac
      have hi3 : i3.val = 6346243789798364141 := by rw [i3_post]; rfl
      have hi6 : i6.val = 1503914060200516822 := by rw [i6_post]; rfl
      rw [i1_post, getElem_eq_getD, i2_post, getElem_eq_getD, hi3] at low_post
      rw [i5_post, getElem_eq_getD, i2_post, getElem_eq_getD, hi6, i4_post] at middle_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have e4 : i4.val = i.val + 1 := by scalar_tac
      have e7 : i7.val = i.val + 2 := by scalar_tac
      rw [a1_post, out2_post, out1_post, Array.set_val_eq, Array.set_val_eq, Array.set_val_eq, e4,
        e7, show i.val + 1 + 2 = (i.val + 2) + 1 by ring,
        limbSum_set _ _ _ (by simp; omega), show i.val + 2 = (i.val + 1) + 1 by ring,
        limbSum_set _ _ _ (by simp; omega), limbSum_set _ _ _ (by simp; omega),
        limbSum_succ b.val]
      rw [show i.val + 2 = (i.val + 1) + 1 by ring, limbSum_succ, limbSum_succ] at hinv
      rw [pow_succ_limb] at hinv ⊢
      rw [show i.val + 1 + 1 = i.val + 2 by ring, pow_limb2, Cnat_eq] at *
      have h1 := congrArg (· * 2^(64*i.val)) low_post
      have h2 := congrArg (· * (2^(64*i.val) * 2^64)) middle_post
      simp only [add_mul] at h1 h2
      linarith
    · have : i.val = M.val := by scalar_tac
      rw [WP.spec_ok]
      show limbSum out.val K.val = limbSum b.val M.val * Cnat
      rw [hK, ← this]
      exact hinv
  · exact ⟨hi, hinv⟩

/-- `mul_c`: `b C` for `b` of `M` limbs, in `K = M + 2` limbs. -/
@[step] theorem mul_c_spec {M : Std.Usize} (K : Std.Usize) (b : Array Std.U64 M)
    (hK : K.val = M.val + 2) :
    scalar.mul_c K b ⦃ r => val r = val b * Cnat ⦄ := by
  unfold scalar.mul_c
  step*
  apply mul_c_loop_spec b _ 0#usize hK (by simp)
  rw [limbSum_repeat_zero]; simp [limbSum_zero]

/-! ## Bits from 252 up and below -/

theorem above_next_spec {K : Std.Usize} (value : Array Std.U64 K) (i1 : Std.Usize) :
    (if i1 < K then do
        let i2 ← Array.index_usize value i1
        let i3 ← 64#u32 - scalar.TOP_SHIFT
        i2 <<< i3
      else ok 0#u64) ⦃ n => n.val = 2 ^ 4 * ((value.val.getD i1.val 0#u64).val % 2 ^ 60) ⦄ := by
  have hT : scalar.TOP_SHIFT = 60#u32 := by unfold scalar.TOP_SHIFT; rfl
  split
  · rw [hT]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨n, hn⟩
    have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
    rw [hn, hi3, hi2, getElem_eq_getD, hs, show 64 - 60 = 4 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 64 = 2 ^ 4 * 2 ^ 60 by norm_num, mul_comm, Nat.mul_mod_mul_left]
  · rw [spec_ok, _root_.ecc_field.getD_past value _ (by scalar_tac)]; rfl

/-- Digit `i` of `V / 2^252` from limbs `3 + i` and `4 + i` of `V`. -/
theorem above_digit {K : Std.Usize} (value : Array Std.U64 K) (i : Nat) :
    val value / 2 ^ 252 / 2 ^ (64 * i) % 2 ^ 64 =
      (value.val.getD (3 + i) 0#u64).val / 2 ^ 60 +
        2 ^ 4 * ((value.val.getD (4 + i) 0#u64).val % 2 ^ 60) := by
  rw [limb_eq' value (3 + i), limb_eq' value (4 + i), Nat.div_div_eq_div_mul, ← pow_add]
  generalize hW : val value / 2 ^ (64 * (3 + i)) = W
  have h1 : val value / 2 ^ (252 + 64 * i) = W / 2 ^ 60 := by
    rw [← hW, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
  have h2 : val value / 2 ^ (64 * (4 + i)) = W / 2 ^ 64 := by
    rw [← hW, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
  rw [h1, h2]
  omega

theorem above_252_loop_spec {K M : Std.Usize} (value : Array Std.U64 K) (out : Array Std.U64 M)
    (i : Std.Usize) (hMK : M.val + 3 ≤ K.val) (hi : i.val ≤ M.val)
    (hinv : limbSum out.val i.val = val value / 2 ^ 252 % 2 ^ (64 * i.val)) :
    scalar.above_252_loop value out i ⦃ r => val r = val value / 2 ^ 252 % 2 ^ (64 * M.val) ⦄ := by
  unfold scalar.above_252_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 M × Std.Usize) => M.val - x.2.val)
    (fun x => x.2.val ≤ M.val ∧ limbSum x.1.val x.2.val = val value / 2 ^ 252 % 2 ^ (64 * x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold scalar.above_252_loop.body
    split
    · have hT : scalar.TOP_SHIFT = 60#u32 := by unfold scalar.TOP_SHIFT; rfl
      step as ⟨i1, hi1⟩
      apply spec_bind (above_next_spec value i1)
      intro next hnext
      rw [hT]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨a, ha⟩
      step as ⟨i6, hi6⟩
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hi4v : i4.val = (value.val.getD (3 + i.val) 0#u64).val / 2 ^ 60 := by
        rw [hi4, Nat.shiftRight_eq_div_pow, hi3, getElem_eq_getD, hi2]
      have hlo : i4.val < 2 ^ 4 := by
        have := u64_lt (value.val.getD (3 + i.val) 0#u64); rw [hi4v]; omega
      have hi5v : i5.val = val value / 2 ^ 252 / 2 ^ (64 * i.val) % 2 ^ 64 := by
        rw [hi5, UScalar.val_or, hnext, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlo,
          above_digit, hi4v, hi1]
        ring_nf
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ha, Array.set_val_eq, hi6, limbSum_set _ _ _ hlen, hinv, hi5v, mod_limb_succ]
    · have : i.val = M.val := by scalar_tac
      rw [WP.spec_ok]
      show limbSum out.val M.val = _
      rw [← this]; exact hinv
  · exact ⟨hi, hinv⟩

/-- `above_252`: `value >> 252` in `M` limbs, for `M ≤ K - 3`; it keeps the low `64 M` bits,
all of them when `M = K - 3`. -/
@[step] theorem above_252_spec {K : Std.Usize} (M : Std.Usize) (value : Array Std.U64 K)
    (hMK : M.val + 3 ≤ K.val) :
    scalar.above_252 M value ⦃ r => val r = val value / 2 ^ 252 % 2 ^ (64 * M.val) ⦄ := by
  unfold scalar.above_252
  step*
  apply above_252_loop_spec value _ 0#usize hMK (by simp)
  simp [limbSum_zero, Nat.mod_one]

theorem val_make5 (x0 x1 x2 x3 x4 : Std.U64) (h : [x0, x1, x2, x3, x4].length = (5#usize).val) :
    val (Array.make 5#usize [x0, x1, x2, x3, x4] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val + 2^256 * x4.val := by
  unfold val
  simp only [show (5#usize).val = 5 by rfl, limbSum_succ, limbSum_zero, Array.make]
  simp
  ring

/-- The low limbs of a value: `val a mod 2^(64 k)`. -/
theorem val_mod_limbs {N : Std.Usize} (a : Array Std.U64 N) (k : Nat) (hk : k ≤ N.val) :
    val a % 2 ^ (64 * k) = limbSum a.val k := by
  rw [val_eq, limbSum_eq, pow_mul, digitSum_mod (fun j => u64_lt _) hk]

/-- `below_252`: `value mod 2^252` in five limbs. -/
@[step] theorem below_252_spec {K : Std.Usize} (value : Array Std.U64 K) (hK : 4 ≤ K.val) :
    scalar.below_252 value ⦃ r => val r = val value % 2 ^ 252 ⦄ := by
  unfold scalar.below_252
  have hT : scalar.TOP_SHIFT = 60#u32 := by unfold scalar.TOP_SHIFT; rfl
  rw [hT]
  step*
  rw [val_make5]
  have hi6v : i6.val = (value.val.getD 3 0#u64).val % 2 ^ 60 := by
    have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
    rw [i6_post, UScalar.val_and, i5_post, i4_post, i3_post, getElem_eq_getD, hs,
      Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by norm_num), Nat.and_two_pow_sub_one_eq_mod]
  have e := val_mod_limbs value 3 (by omega)
  have h3 := limb_eq' value 3
  simp only [limbSum_succ, limbSum_zero] at e
  rw [hi6v, i_post, i1_post, i2_post, getElem_eq_getD, getElem_eq_getD, getElem_eq_getD]
  have := Nat.mod_mul (x := val value) (a := 2 ^ 192) (b := 2 ^ 60)
  rw [← pow_add] at this
  simp only [show (64 : Nat) * 3 = 192 by rfl] at e h3
  rw [this, e, h3, Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 60 ∣ 2 ^ 64)]
  simp
  ring

/-! ## Times 16 -/

theorem times_16_loop_spec {K : Std.Usize} (value out : Array Std.U64 K) (carry : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ K.val) (hc : carry.val < 2 ^ 4)
    (hinv : limbSum out.val i.val + carry.val * 2 ^ (64 * i.val) = 16 * limbSum value.val i.val) :
    scalar.times_16_loop value out carry i ⦃ r => ∃ c : Nat,
      val r + c * 2 ^ (64 * K.val) = 16 * val value ⦄ := by
  unfold scalar.times_16_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 K × Std.U64 × Std.Usize) => K.val - x.2.2.val)
    (fun x => x.2.2.val ≤ K.val ∧ x.2.1.val < 2 ^ 4 ∧
      limbSum x.1.val x.2.2.val + x.2.1.val * 2 ^ (64 * x.2.2.val) = 16 * limbSum value.val x.2.2.val)
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold scalar.times_16_loop.body
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hv : i1.val = (value.val.getD i.val 0#u64).val := by rw [i1_post, getElem_eq_getD]
      have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
      have hi3v : i3.val = carry.val + 2 ^ 4 * (i1.val % 2 ^ 60) := by
        rw [i3_post, UScalar.val_or, i2_post, hs]
        rw [Nat.or_comm]
        exact _root_.ecc_field.or_shift carry.val i1.val 4 (by norm_num) hc
      have hc1 : carry1.val = i1.val / 2 ^ 60 := by
        rw [carry1_post, Nat.shiftRight_eq_div_pow]
      refine ⟨by scalar_tac, by have := u64_lt i1; omega, ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, i4_post, limbSum_set _ _ _ hlen, limbSum_succ value.val,
        pow_succ_limb, hi3v, hc1, ← hv]
      have h2 := congrArg (· * 2 ^ (64 * i.val)) (Nat.mod_add_div i1.val (2 ^ 60))
      simp only [add_mul] at h2
      nlinarith
    · have : i.val = K.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨carry.val, by simp only [val, ← this]; exact hinv⟩
  · exact ⟨hi, hc, hinv⟩

/-- `times_16`: `value 2^4` modulo `2^(64 K)`. -/
theorem times_16_mod_spec {K : Std.Usize} (value : Array Std.U64 K) :
    scalar.times_16 value ⦃ r => val r = 16 * val value % 2 ^ (64 * K.val) ⦄ := by
  unfold scalar.times_16
  apply spec_mono (times_16_loop_spec value _ 0#u64 0#usize (by simp) (by simp)
    (by simp [limbSum_zero]))
  rintro r ⟨c, hr⟩
  rw [← hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (val_lt r)]

/-- `times_16`: `value 2^4` in `K` limbs, for `value` below `2^(64 K - 4)`. -/
@[step] theorem times_16_spec {K : Std.Usize} (value : Array Std.U64 K)
    (h : val value < 2 ^ (64 * K.val - 4)) :
    scalar.times_16 value ⦃ r => val r = 16 * val value ⦄ := by
  apply spec_mono (times_16_mod_spec value)
  intro r hr
  rw [hr]
  by_cases hK : K.val = 0
  · have h0 := val_lt value
    rw [hK] at h0
    have : val value = 0 := by simpa using h0
    rw [this]; simp
  rw [Nat.mod_eq_of_lt]
  calc 16 * val value < 16 * 2 ^ (64 * K.val - 4) := by omega
    _ = 2 ^ (64 * K.val) := by
      rw [show (16 : Nat) = 2 ^ 4 by rfl, ← pow_add]; congr 1; omega

/-! ## Octets -/

theorem getD_set_u8 (l : List Std.U8) (i k : Nat) (x : Std.U8) (hi : i < l.length) :
    (l.set i x).getD k 0#u8 = if k = i then x else l.getD k 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hk : k = i
  · subst hk; simp [hi]
  · rw [if_neg (Ne.symm hk), if_neg hk, ← List.getD_eq_getElem?_getD]

theorem le_limbs_inner_spec {B : Std.Usize} (AT : Std.Usize) (bytes : Array Std.U8 B)
    (i : Std.Usize) (word : Array Std.U8 8#usize) (j : Std.Usize) (hi : i.val < 4)
    (hB : AT.val + 32 ≤ B.val) (hj : j.val ≤ 8)
    (hinv : ∀ k < j.val, word.val.getD k 0#u8 = bytes.val.getD (AT.val + 8 * i.val + k) 0#u8) :
    scalar.le_limbs_loop0_loop0 AT bytes i word j ⦃ w =>
      ∀ k < 8, w.val.getD k 0#u8 = bytes.val.getD (AT.val + 8 * i.val + k) 0#u8 ⦄ := by
  unfold scalar.le_limbs_loop0_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U8 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      ∀ k < x.2.val, x.1.val.getD k 0#u8 = bytes.val.getD (AT.val + 8 * i.val + k) 0#u8)
  · rintro ⟨word, j⟩ ⟨hj, hinv⟩
    simp only at hj hinv ⊢
    unfold scalar.le_limbs_loop0_loop0.body
    split
    · step*
      have hlen : j.val < word.val.length := by simp; scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a_post, Array.set_val_eq, getD_set_u8 _ _ _ _ hlen]
      split
      · rename_i hkj
        rw [i4_post, getElem_getD _ _ 0#u8, i3_post, i2_post, i1_post, hkj]
      · exact hinv k (by scalar_tac)
    · have : j.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      intro k hk
      exact hinv k (by omega)
  · exact ⟨hj, hinv⟩

theorem le_limbs_outer_spec {B : Std.Usize} (AT : Std.Usize) (bytes : Array Std.U8 B)
    (out : Array Std.U64 4#usize) (i : Std.Usize) (hB : AT.val + 32 ≤ B.val) (hi : i.val ≤ 4)
    (hinv : limbSum out.val i.val = Ecc25519.leNat bytes / 2 ^ (8 * AT.val) % 2 ^ (64 * i.val)) :
    scalar.le_limbs_loop0 AT bytes out i ⦃ r =>
      val r = Ecc25519.leNat bytes / 2 ^ (8 * AT.val) % 2 ^ 256 ⦄ := by
  have hL : scalar.LIMBS = 4#usize := by unfold scalar.LIMBS; rfl
  unfold scalar.le_limbs_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ limbSum x.1.val x.2.val =
      Ecc25519.leNat bytes / 2 ^ (8 * AT.val) % 2 ^ (64 * x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold scalar.le_limbs_loop0.body
    rw [hL]
    split
    · have hi4 : i.val < 4 := by scalar_tac
      step with le_limbs_inner_spec AT bytes i _ 0#usize hi4 hB (by simp) (by simp) as ⟨w, hw⟩
      simp only [lift, bind_ok]
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      have hlen : i.val < out.val.length := by simp; scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hw' : Ecc25519.leNat w =
          digitSum 256 (fun k => (bytes.val.getD (AT.val + 8 * i.val + k) 0#u8).val) 8 := by
        rw [leNat_eq]
        show digitSum 256 _ 8 = _
        exact digitSum_congr 256 8 (fun k hk => by simp only [hw k hk])
      have hW : Ecc25519.leNat bytes / 2 ^ (8 * AT.val) / 2 ^ (64 * i.val) % 2 ^ 64 =
          digitSum 256 (fun k => (bytes.val.getD (AT.val + 8 * i.val + k) 0#u8).val) 8 := by
        rw [leNat_eq, Nat.div_div_eq_div_mul, ← pow_add,
          show 8 * AT.val + 64 * i.val = 8 * (AT.val + 8 * i.val) by ring, pow_mul,
          show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num, show (2 : Nat) ^ 8 = 256 by norm_num,
          digitSum_div (by norm_num) (fun j => u8_lt _) (show AT.val + 8 * i.val ≤ B.val by omega),
          digitSum_mod (fun j => u8_lt _) (by omega)]
      rw [ha, Array.set_val_eq, hi2, limbSum_set _ _ _ hlen, hinv, mod_limb_succ,
        from_le_bytes_val, hw', hW]
    · have : i.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      show limbSum out.val 4 = _
      have e : limbSum out.val 4 = limbSum out.val i.val := by rw [this]
      rw [e, hinv, this]
  · exact ⟨hi, hinv⟩

/-- `le_limbs`: the limbs of `bytes[AT..AT + 32]` read little-endian, for `AT + 32 ≤ B`. -/
@[step] theorem le_limbs_spec {B : Std.Usize} (AT : Std.Usize) (bytes : Array Std.U8 B)
    (hB : AT.val + 32 ≤ B.val) :
    scalar.le_limbs AT bytes ⦃ r => val r = Ecc25519.leNat bytes / 2 ^ (8 * AT.val) % 2 ^ 256 ⦄ := by
  unfold scalar.le_limbs
  have hS : scalar.SCALAR_BYTES = 32#usize := by unfold scalar.SCALAR_BYTES; rfl
  rw [hS]
  step*
  apply le_limbs_outer_spec AT bytes _ 0#usize hB (by simp)
  simp [limbSum_zero, Nat.mod_one]

/-- Bits `[a + b, a + b + s)` of `E`, read from its base-`2^64` digit at `a`. -/
theorem limb_bits (E a b s : Nat) (hb : b + s ≤ 64) :
    (E / 2^a % 2^64) / 2^b % 2^s = E / 2^(a + b) % 2^s := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
      (by rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

theorem le_bytes_loop_spec (limbs : Array Std.U64 4#usize) (out : Array Std.U8 32#usize)
    (i : Std.Usize) (hi : i.val ≤ 32)
    (hinv : digitSum 256 (fun k => (out.val.getD k 0#u8).val) i.val = val limbs % 2 ^ (8 * i.val)) :
    scalar.le_bytes_loop limbs out i ⦃ r => Ecc25519.leNat r = val limbs ⦄ := by
  have hS : scalar.SCALAR_BYTES = 32#usize := by unfold scalar.SCALAR_BYTES; rfl
  unfold scalar.le_bytes_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧
      digitSum 256 (fun k => (x.1.val.getD k 0#u8).val) x.2.val = val limbs % 2 ^ (8 * x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold scalar.le_bytes_loop.body
    rw [hS]
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hi32 : i.val < 32 := by scalar_tac
      have hi1v : i1.val = i.val / 8 := by scalar_tac
      have hi3v : i3.val = i.val % 8 := by scalar_tac
      have hbyte : i4.val = val limbs / 2 ^ (8 * i.val) % 2 ^ 8 := by
        rw [i4_post, getElem_getD _ _ 0#u8, a_post, hi3v, le_byte _ _ (by omega), i2_post,
          getElem_eq_getD, hi1v, limb_eq limbs (by simp; omega),
          show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul, limb_bits _ _ _ _ (by omega),
          show 64 * (i.val / 8) + 8 * (i.val % 8) = 8 * i.val by omega]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a1_post, Array.set_val_eq, i5_post, digitSum_succ]
      rw [digitSum_congr 256 i.val (g := fun k => (out.val.getD k 0#u8).val) (fun k hk => by
        rw [getD_set_u8 _ _ _ _ hlen, if_neg (by omega)]), hinv,
        getD_set_u8 _ _ _ _ hlen, if_pos rfl, hbyte,
        show 8 * (i.val + 1) = 8 * i.val + 8 by ring, pow_add, Nat.mod_mul,
        show (256 : Nat) ^ i.val = 2 ^ (8 * i.val) by rw [pow_mul]; rfl]
      ring
    · have : i.val = 32 := by scalar_tac
      rw [WP.spec_ok]
      show Ecc25519.leNat out = val limbs
      rw [leNat_eq]
      show digitSum 256 _ 32 = _
      have e : digitSum 256 (fun k => (out.val.getD k 0#u8).val) 32 =
          digitSum 256 (fun k => (out.val.getD k 0#u8).val) i.val := by rw [this]
      have hl : val limbs < 2 ^ (8 * 32) := by have := val_lt limbs; simpa using this
      rw [e, hinv, this, Nat.mod_eq_of_lt hl]
  · exact ⟨hi, hinv⟩

/-- `le_bytes`: four limbs as 32 little-endian octets. -/
@[step] theorem le_bytes_spec (limbs : Array Std.U64 4#usize) :
    scalar.le_bytes limbs ⦃ r => Ecc25519.leNat r = val limbs ⦄ := by
  unfold scalar.le_bytes
  apply le_bytes_loop_spec limbs _ 0#usize (by simp)
  simp [digitSum_zero, Nat.mod_one]

end scalar

end ecc_25519
