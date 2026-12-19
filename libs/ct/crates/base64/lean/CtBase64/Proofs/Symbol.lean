/-
The kernel's per-symbol functions (`src/kernel.rs`), proven on the extracted code for every input:
`symbol_of` gives the symbol of a 6-bit value, and `value_of` the value of a symbol, or all ones
for any byte outside the alphabet. Each is first proven equal to a function on `Nat` that repeats
its arithmetic step for step; `decide +kernel` then checks that function on all 64 values or 256
bytes of each alphabet against the alphabet written out in `sym` and `valueOf`.
-/
import CtBase64.Funs

open Aeneas Aeneas.Std Result

namespace ct_base64

theorem u8_size : U8.size = 256 := by simp [U8.size, U8.numBits]
theorem u16_size : U16.size = 65536 := by simp [U16.size, U16.numBits]

/-- The symbol for 62. -/
def Alphabet.s62 : Alphabet → Nat
  | .Standard => 43
  | .UrlUnpadded => 45
  | .StandardUnpadded => 43

/-- The symbol for 63. -/
def Alphabet.s63 : Alphabet → Nat
  | .Standard => 47
  | .UrlUnpadded => 95
  | .StandardUnpadded => 47

/-- Whether the alphabet pads its text with `=`. -/
def Alphabet.pad : Alphabet → Bool
  | .Standard => true
  | .UrlUnpadded => false
  | .StandardUnpadded => false

/-- RFC 4648's table: the symbol of a value below 64, `A` to `Z`, `a` to `z`, `0` to `9`, then
the alphabet's symbols for 62 and 63. -/
def sym (a : Alphabet) (v : Nat) : Nat :=
  if v < 26 then 65 + v
  else if v < 52 then 71 + v
  else if v < 62 then v - 4
  else if v = 62 then a.s62
  else a.s63

/-- The value of byte `b` as a symbol of the alphabet, or `none` for any other byte. -/
def valueOf (a : Alphabet) (b : Nat) : Option Nat :=
  if 65 ≤ b ∧ b ≤ 90 then some (b - 65)
  else if 97 ≤ b ∧ b ≤ 122 then some (b - 71)
  else if 48 ≤ b ∧ b ≤ 57 then some (b + 4)
  else if b = a.s62 then some 62
  else if b = a.s63 then some 63
  else none

theorem sign_table : ∀ n : Nat, n < 256 →
    (((Int.bmod (n : Int) 256) >>> 7) % 256).toNat = if n < 128 then 0 else 255 := by
  decide +kernel

/-- `at_least`'s result on `Nat`, for value `v` and bound `b`. -/
def alNat (v b : Nat) : Nat := if (b + 255 - v) % 256 < 128 then 0 else 255

@[step] theorem at_least_spec (v b : Std.U8) (hb : 1 ≤ b.val) :
    kernel.at_least v b ⦃ r => r.val = alNat v.val b.val ⦄ := by
  unfold kernel.at_least
  step*
  have h1 : i1.val = (b.val + 255 - v.val) % 256 := by
    have hv : v.val < 256 := by scalar_tac
    simp only [i1_post, core.num.U8.wrapping_sub_val_eq, i_post, UScalar.size_UScalarTyU8, u8_size]
    omega
  have hlt : i1.val < 256 := by rw [h1]; omega
  have := sign_table i1.val hlt
  simp only [IScalar.hcast_val_eq, i3_post, i2_post, UScalar.hcast_val_eq] at *
  rw [alNat, ← h1]
  simpa using this

/-- The register barrier is the identity (`FunsExternal.lean`). -/
@[step] theorem in_register_spec (w : Std.U16) : kernel.in_register w ⦃ r => r = w ⦄ := by
  unfold kernel.in_register
  simp [WP.spec_ok]

@[step] theorem low_byte_spec (w : Std.U16) : kernel.low_byte w ⦃ r => r.val = w.val % 256 ⦄ := by
  unfold kernel.low_byte
  step*

/-- `symbol_of`'s arithmetic on `Nat`, for a value `v` below 64. -/
def symNat (v s62 s63 : Nat) : Nat :=
  let w1 := (65 + v) % 256
  let w2 := (w1 + (alNat v 26 &&& 6)) % 256
  let w3 := (w2 + (alNat v 52 &&& 181)) % 256
  let w4 := (w3 + (alNat v 62 &&& (s62 + (256 - 58)) % 256)) % 256
  (w4 + (alNat v 63 &&& ((s63 + (256 - s62)) % 256 + (256 - 1)) % 256)) % 256

@[step] theorem symbol_of_spec (v s62 s63 : Std.U8) :
    kernel.symbol_of v s62 s63 ⦃ r => r.val = symNat (v.val % 64) s62.val s63.val ⦄ := by
  unfold kernel.symbol_of
  step*
  have h63 : value1.val = v.val % 64 := by
    rw [value1_post, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.val 6
  simp_all [symNat, u8_size]

theorem sym_table : ∀ a : Alphabet, ∀ v < 64, symNat v a.s62 a.s63 = sym a v := by
  intro a; cases a <;> decide +kernel

/-- `in_range`'s arithmetic on `Nat`. -/
def inRangeNat (s lo hi : Nat) : Nat :=
  ((lo - 1 + (65536 - s)) % 65536 &&& (s + (65536 - (hi + 1))) % 65536) >>> 8

@[step] theorem in_range_spec (s lo hi : Std.U16) (hlo : 1 ≤ lo.val) (hhi : hi.val < 255) :
    kernel.in_range s lo hi ⦃ r => r.val = inRangeNat s.val lo.val hi.val ⦄ := by
  unfold kernel.in_range
  step*
  simp_all [inRangeNat, u16_size]

/-- `value_of`'s arithmetic on `Nat`, for byte `b`. -/
def valNat (b s62 s63 : Nat) : Nat :=
  ((inRangeNat b 65 90 &&& (b + (65536 - 64)) % 65536
    ||| inRangeNat b 97 122 &&& (b + (65536 - 70)) % 65536
    ||| inRangeNat b 48 57 &&& (b + 5) % 65536
    ||| (inRangeNat b s62 s62 &&& 63 ||| inRangeNat b s63 s63 &&& 64)) + (65536 - 1)) % 65536

@[step] theorem value_of_spec (b s62 s63 : Std.U8) (h62 : 1 ≤ s62.val) (h63 : 1 ≤ s63.val)
    (h62' : s62.val < 255) (h63' : s63.val < 255) :
    kernel.value_of b s62 s63 ⦃ r => r.val = valNat b.val s62.val s63.val ⦄ := by
  unfold kernel.value_of
  have hb : b.val < 65536 := by scalar_tac
  have h62'' : s62.val < 65536 := by scalar_tac
  have h63'' : s63.val < 65536 := by scalar_tac
  step*
  simp_all [valNat, u16_size, UScalar.cast_val_eq, Nat.mod_eq_of_lt]

/-- What `value_of` returns for byte `b`: its value, or all ones. -/
def ValueWord (a : Alphabet) (b w : Nat) : Prop :=
  match valueOf a b with
  | some v => w = v
  | none => w = 65535

instance (a : Alphabet) (b w : Nat) : Decidable (ValueWord a b w) := by
  unfold ValueWord; split <;> infer_instance

theorem val_table : ∀ a : Alphabet, ∀ b < 256, ValueWord a b (valNat b a.s62 a.s63) := by
  intro a; cases a <;> decide +kernel

/-- Every value below 64 has a symbol, and the symbol reads back as the value. -/
theorem valueOf_sym : ∀ a : Alphabet, ∀ v < 64, valueOf a (sym a v) = some v := by
  intro a; cases a <;> decide

/-- A byte that reads as a value is that value's symbol. -/
theorem sym_valueOf : ∀ a : Alphabet, ∀ b < 256, ∀ v, valueOf a b = some v → v < 64 ∧ sym a v = b := by
  intro a b hb v hv
  have h : ∀ b < 256, (valueOf a b).all (fun v => decide (v < 64 ∧ sym a v = b)) = true := by
    cases a <;> decide +kernel
  have := h b hb
  rw [hv] at this
  simpa using this

/-- No symbol is `=`, and every symbol is ASCII. -/
theorem sym_ascii : ∀ a : Alphabet, ∀ v < 64, sym a v ≠ 61 ∧ sym a v < 128 := by
  intro a; cases a <;> decide

end ct_base64
