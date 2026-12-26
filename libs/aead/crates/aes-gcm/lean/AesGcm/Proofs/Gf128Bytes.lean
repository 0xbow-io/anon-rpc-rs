import Aead.Spec.Gcm
import Mathlib.Tactic

/-!
# Blocks as integers

SP 800-38D section 6.1's `int(X)` and `[x]_128` on 16-octet blocks: `int` reads a block's octets
most significant first, `ofInt` writes them back, and the two are inverse on `[0, 2^128)`. The
integer's octet `15 - k` is the block's octet `k`, which carries bitwise operations across.
-/

namespace AesGcm.Gf128

open Aead.Spec Aead.Spec.Gcm

/-- The step `beBytesToNum` folds with. -/
def beStep (acc : Nat) (x : UInt8) : Nat := acc * 256 + x.toNat

theorem foldlM_loop_eq {β : Type} (f : β → UInt8 → β) (as : ByteArray) :
    ∀ (i j : Nat) (b : β), j + i = as.size →
      ByteArray.foldlM.loop (m := Id) (fun b x => pure (f b x)) as as.size (Nat.le_refl _) i j b =
        (as.data.toList.drop j).foldl f b
  | 0, j, b, h => by
    unfold ByteArray.foldlM.loop
    have hl : as.data.toList.length = as.size := Array.length_toList
    have hd : as.data.toList.drop j = [] := List.drop_eq_nil_of_le (by omega)
    split <;> simp only [hd, List.foldl_nil] <;> rfl
  | i + 1, j, b, h => by
    unfold ByteArray.foldlM.loop
    have hj : j < as.size := by omega
    have hd : as.data.toList.drop j = as[j] :: as.data.toList.drop (j + 1) := by
      have hl : as.data.toList.length = as.size := Array.length_toList
      rw [List.drop_eq_getElem_cons (by omega)]
      rfl
    simp only [hj, dite_true, hd, List.foldl_cons]
    exact foldlM_loop_eq f as i (j + 1) (f b as[j]) (by omega)

theorem byteArray_foldl_eq {β : Type} (f : β → UInt8 → β) (init : β) (as : ByteArray) :
    as.foldl f init = as.data.toList.foldl f init := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, dite_true, Nat.sub_zero]
  exact foldlM_loop_eq f as as.size 0 init (by omega)

theorem beBytesToNum_eq (b : ByteArray) : beBytesToNum b = b.data.toList.foldl beStep 0 := by
  unfold beBytesToNum
  exact byteArray_foldl_eq _ _ _

theorem foldl_beStep_append (l : List UInt8) (x : UInt8) :
    (l ++ [x]).foldl beStep 0 = l.foldl beStep 0 * 256 + x.toNat := by
  simp [List.foldl_append, beStep]

theorem foldl_beStep_lt (l : List UInt8) : l.foldl beStep 0 < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [foldl_beStep_append, List.length_append, List.length_singleton, pow_succ]
    have := x.toNat_lt
    omega

theorem foldl_beStep_digit (l : List UInt8) (k : Nat) (hk : k < l.length) :
    l.foldl beStep 0 / 256 ^ (l.length - 1 - k) % 256 = (l[k]).toNat := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp at hk
  | append_singleton l x ih =>
    have hx := x.toNat_lt
    rw [foldl_beStep_append]
    simp only [List.length_append, List.length_singleton] at hk ⊢
    by_cases hkl : k = l.length
    · subst hkl
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_singleton]
      omega
    · have hk' : k < l.length := by omega
      rw [List.getElem_append_left hk', ← ih k hk']
      have he : l.length + 1 - 1 - k = (l.length - 1 - k) + 1 := by omega
      rw [he, pow_succ, Nat.mul_comm (256 ^ _) 256, ← Nat.div_div_eq_div_mul,
        show (List.foldl beStep 0 l * 256 + x.toNat) / 256 = List.foldl beStep 0 l by omega]

/-- An octet of a number: its bits `8m` to `8m + 7`. -/
theorem testBit_digit (n m i : Nat) :
    (n / 256 ^ m % 256).testBit i = (decide (i < 8) && n.testBit (8 * m + i)) := by
  have h1 : (256 : Nat) ^ m = 2 ^ (8 * m) := by rw [pow_mul]; norm_num
  have h2 : (256 : Nat) = 2 ^ 8 := by norm_num
  rw [h1, h2, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]

theorem testBit_eq_digit (n j : Nat) :
    n.testBit j = (n / 256 ^ (j / 8) % 256).testBit (j % 8) := by
  rw [testBit_digit]
  have : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  simp [Nat.mod_lt j (by norm_num : 8 > 0), this]

/-- Two numbers below `2^128` with the same sixteen octets are equal. -/
theorem eq_of_digits {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (h : ∀ m < 16, a / 256 ^ m % 256 = b / 256 ^ m % 256) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 128
  · rw [testBit_eq_digit a j, testBit_eq_digit b j, h (j / 8) (by omega)]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem digit_xor (a b m : Nat) :
    (a ^^^ b) / 256 ^ m % 256 = (a / 256 ^ m % 256) ^^^ (b / 256 ^ m % 256) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_digit, Nat.testBit_xor]
  cases decide (i < 8) <;> simp

theorem int_eq (X : Block) : int X = X.toList.foldl beStep 0 := by
  unfold int toBytes
  rw [beBytesToNum_eq]
  rfl

theorem int_lt (X : Block) : int X < 2 ^ 128 := by
  rw [int_eq]
  have := foldl_beStep_lt X.toList
  simpa using this

/-- Octet `15 - k` of `int(X)` is the block's octet `k`. -/
theorem int_digit (X : Block) (k : Nat) (hk : k < 16) :
    int X / 256 ^ (15 - k) % 256 = (X[k]).toNat := by
  rw [int_eq]
  have := foldl_beStep_digit X.toList k (by simpa using hk)
  simpa using this

theorem ofInt_getElem (z k : Nat) (hk : k < 16) :
    ((ofInt z)[k]).toNat = z / 256 ^ (15 - k) % 256 := by
  simp [ofInt]

/-- Section 6.1: `int([x]_128) = x` for `x < 2^128`. -/
theorem int_ofInt (z : Nat) (hz : z < 2 ^ 128) : int (ofInt z) = z := by
  apply eq_of_digits (int_lt _) hz
  intro m hm
  have := int_digit (ofInt z) (15 - m) (by omega)
  rw [show 15 - (15 - m) = m by omega] at this
  rw [this, ofInt_getElem z (15 - m) (by omega), show 15 - (15 - m) = m by omega]

/-- `[int(X)]_128 = X`. -/
theorem ofInt_int (X : Block) : ofInt (int X) = X := by
  apply Vector.ext
  intro k hk
  apply UInt8.toNat_inj.mp
  rw [ofInt_getElem _ k hk, int_digit X k hk]

theorem int_injective : Function.Injective int := by
  intro X Y h
  rw [← ofInt_int X, ← ofInt_int Y, h]

/-- `int` carries the block exclusive-or of section 6.1 to the integers'. -/
theorem int_xor (X Y : Block) : int (Vector.zipWith (· ^^^ ·) X Y) = int X ^^^ int Y := by
  apply eq_of_digits (int_lt _) (Nat.xor_lt_two_pow (int_lt X) (int_lt Y))
  intro m hm
  have := int_digit (Vector.zipWith (· ^^^ ·) X Y) (15 - m) (by omega)
  rw [show 15 - (15 - m) = m by omega] at this
  rw [this, digit_xor]
  have hx := int_digit X (15 - m) (by omega)
  have hy := int_digit Y (15 - m) (by omega)
  rw [show 15 - (15 - m) = m by omega] at hx hy
  rw [hx, hy]
  simp

theorem int_ofInt_zero : int (ofInt 0) = 0 := int_ofInt 0 (by norm_num)

end AesGcm.Gf128
