/-
RFC 4648 Base64, written out on lists: `Encodes a bytes text` says that `text` is the encoding of
`bytes` in alphabet `a`. Symbol `k` encodes the six bits `6k` to `6k + 5` of the bytes read as one
big-endian bit string, with zero bits after the last byte; a padded alphabet then fills the text
with `=` to a multiple of four symbols. The bit arithmetic lemmas below turn the kernel's shifts
and masks into the divisions and remainders of `group`.
-/
import CtBase64.Proofs.Symbol

open Aeneas Aeneas.Std Result

namespace ct_base64

/-- Byte `j` of `bs`, or zero past its end. -/
def byteAt (bs : List Std.U8) (j : Nat) : Nat := if j < bs.length then bs[j]!.val else 0

/-- The six bits that symbol `k` encodes: symbol `k` lies in the block of three bytes `k / 4`. -/
def group (bs : List Std.U8) (k : Nat) : Nat :=
  let x := byteAt bs (3 * (k / 4))
  let y := byteAt bs (3 * (k / 4) + 1)
  let z := byteAt bs (3 * (k / 4) + 2)
  if k % 4 = 0 then x / 4
  else if k % 4 = 1 then x % 4 * 16 + y / 16
  else if k % 4 = 2 then y % 16 * 4 + z / 64
  else z % 64

/-- The number of symbols that `n` bytes need, before padding: `⌈8n / 6⌉`. -/
def symbolCount (n : Nat) : Nat := (4 * n + 2) / 3

/-- The length of the text of `n` bytes: a padded alphabet rounds it up to a multiple of 4. -/
def textLength (a : Alphabet) (n : Nat) : Nat :=
  if a.pad then 4 * ((n + 2) / 3) else symbolCount n

/-- `text` is the RFC 4648 encoding of `bytes` in alphabet `a`. -/
def Encodes (a : Alphabet) (bytes text : List Std.U8) : Prop :=
  text.length = textLength a bytes.length ∧
    ∀ k < text.length,
      text[k]!.val = if k < symbolCount bytes.length then sym a (group bytes k) else 61

/-- The rest of a block after a step that returns `x`. -/
theorem ok_bind {α β : Type} (x : α) {f : α → Result β} {p : WP.Post β} (h : f x ⦃ p ⦄) :
    (do let y ← ok x; f y) ⦃ p ⦄ :=
  WP.spec_bind (Pₘ := (· = x)) ((WP.spec_ok x).mpr rfl) (fun _ hy => hy ▸ h)

/-! Bit arithmetic on bytes and 6-bit values. -/

theorem or_low (x y k : Nat) (hy : y < 2 ^ k) : x * 2 ^ k ||| y = x * 2 ^ k + y := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hy]

theorem and_255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

theorem mod_64 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6

theorem enc0 (x : Nat) (hx : x < 256) : (x >>> 2) % 64 = x / 4 := by
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem enc1 (x y : Nat) (hy : y < 256) :
    ((x <<< 4) % 256 ||| y >>> 4) % 64 = x % 4 * 16 + y / 16 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show x * 2 ^ 4 % 256 = x % 16 * 2 ^ 4 by omega, or_low _ _ _ (by omega)]
  omega

theorem enc2 (y z : Nat) (hz : z < 256) :
    ((y <<< 2) % 256 ||| z >>> 6) % 64 = y % 16 * 4 + z / 64 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show y * 2 ^ 2 % 256 = y % 64 * 2 ^ 2 by omega, or_low _ _ _ (by omega)]
  omega

theorem dec0 (a b : Nat) (ha : a < 64) (hb : b < 64) :
    ((a <<< 2) % 65536 ||| b >>> 4) % 256 = a * 4 + b / 16 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show a * 2 ^ 2 % 65536 = a * 2 ^ 2 by omega, or_low _ _ _ (by omega)]
  omega

theorem dec1 (b c : Nat) (hb : b < 64) (hc : c < 64) :
    ((b <<< 4) % 65536 ||| c >>> 2) % 256 = b % 16 * 16 + c / 4 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show b * 2 ^ 4 % 65536 = b * 2 ^ 4 by omega, or_low _ _ _ (by omega)]
  omega

theorem dec2 (c d : Nat) (hc : c < 64) (hd : d < 64) :
    ((c <<< 6) % 65536 ||| d) % 256 = c % 4 * 64 + d := by
  rw [Nat.shiftLeft_eq, show c * 2 ^ 6 % 65536 = c * 2 ^ 6 by omega, or_low _ _ _ (by omega)]
  omega

end ct_base64
