module
public import WasmSimd128.Intrinsics

/-!
# What each intrinsic does to one lane

The kernel proofs read a `v128` one lane at a time, so each lemma here gives a lane of an
intrinsic's result as a number.
-/

@[expose] public section

namespace WasmSimd128

theorem low_append (h l : BitVec 32) : (h ++ l : BitVec (32 + 32)).extractLsb' 0 32 = l :=
  BitVec.extractLsb'_append_eq_right

theorem high_append (h l : BitVec 32) : (h ++ l : BitVec (32 + 32)).extractLsb' 32 32 = h :=
  BitVec.extractLsb'_append_eq_left

theorem lane32_ofLanes32 (f : Fin 4 → BitVec 32) (k : Fin 4) : (ofLanes32 f).lane32 k = f k :=
  match k with
  | 0 => low_append _ _
  | 1 => high_append _ _
  | 2 => low_append _ _
  | 3 => high_append _ _

theorem lane32_splat (a : BitVec 32) (k : Fin 4) : (u32x4_splat a).lane32 k = a :=
  lane32_ofLanes32 _ k

theorem lane32_add (a b : V128) (k : Fin 4) :
    (i32x4_add a b).lane32 k = a.lane32 k + b.lane32 k := lane32_ofLanes32 _ k

theorem lane32_sub (a b : V128) (k : Fin 4) :
    (i32x4_sub a b).lane32 k = a.lane32 k - b.lane32 k := lane32_ofLanes32 _ k

theorem lane32_mul (a b : V128) (k : Fin 4) :
    (i32x4_mul a b).lane32 k = a.lane32 k * b.lane32 k := lane32_ofLanes32 _ k

theorem lane32_and (a b : V128) (k : Fin 4) :
    (v128_and a b).lane32 k = a.lane32 k &&& b.lane32 k := by
  unfold V128.lane32 v128_and
  ext i hi; simp

theorem lane32_xor (a b : V128) (k : Fin 4) :
    (v128_xor a b).lane32 k = a.lane32 k ^^^ b.lane32 k := by
  unfold V128.lane32 v128_xor
  ext i hi; simp

theorem lane32_shl (a : V128) (amt : BitVec 32) (k : Fin 4) :
    (i32x4_shl a amt).lane32 k = a.lane32 k <<< (amt.toNat % 32) := lane32_ofLanes32 _ k

theorem lane32_shr (a : V128) (amt : BitVec 32) (k : Fin 4) :
    (u32x4_shr a amt).lane32 k = a.lane32 k >>> (amt.toNat % 32) := lane32_ofLanes32 _ k

/-- Two vectors with the same four 32-bit lanes are equal. -/
theorem ext32 (a b : V128) (h : ∀ k : Fin 4, a.lane32 k = b.lane32 k) : a = b := by
  have halves : ∀ x : BitVec 64, x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hl : i < 32
    · simp [hl]
    · simp [hl, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
  funext k
  match k with
  | 0 =>
    have h1 : (a 0).extractLsb' 32 32 = (b 0).extractLsb' 32 32 := h 1
    have h0 : (a 0).extractLsb' 0 32 = (b 0).extractLsb' 0 32 := h 0
    rw [← halves (a 0), ← halves (b 0), h1, h0]
  | 1 =>
    have h3 : (a 1).extractLsb' 32 32 = (b 1).extractLsb' 32 32 := h 3
    have h2 : (a 1).extractLsb' 0 32 = (b 1).extractLsb' 0 32 := h 2
    rw [← halves (a 1), ← halves (b 1), h3, h2]

theorem low_half (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  ext i hi; simp

/-- The even 32-bit lanes of `a`, then `b`: the low half of each of their four 64-bit lanes. -/
theorem lane32_shuffle_low (a b : V128) (k : Fin 4) :
    (i32x4_shuffle 0 2 4 6 a b).lane32 k =
      (if h : k.val < 2 then a ⟨k.val, h⟩ else b ⟨k.val - 2, by omega⟩).setWidth 32 := by
  unfold i32x4_shuffle u32x4
  rw [lane32_ofLanes32]
  match k with
  | 0 => exact low_half _
  | 1 => exact low_half _
  | 2 => exact low_half _
  | 3 => exact low_half _

theorem widening_mul (x y : BitVec 32) :
    (x.setWidth 64 * y.setWidth 64).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide)]
  exact Nat.mod_eq_of_lt BitVec.toNat_mul_toNat_lt

theorem extmul_low (a b : V128) (k : Fin 2) :
    (i64x2_extmul_low_u32x4 a b k).toNat =
      (a.lane32 ⟨k.val, by omega⟩).toNat * (b.lane32 ⟨k.val, by omega⟩).toNat :=
  widening_mul _ _

theorem extmul_high (a b : V128) (k : Fin 2) :
    (i64x2_extmul_high_u32x4 a b k).toNat =
      (a.lane32 ⟨k.val + 2, by omega⟩).toNat * (b.lane32 ⟨k.val + 2, by omega⟩).toNat :=
  widening_mul _ _

end WasmSimd128
