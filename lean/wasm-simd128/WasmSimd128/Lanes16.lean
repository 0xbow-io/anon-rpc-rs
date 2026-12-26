module
public import WasmSimd128.Lanes

/-!
# The 16-bit lanes and the widening intrinsics, one lane at a time

Each lemma gives a lane of an intrinsic's result as a number, for inflate's Adler-32 kernel, whose
sums stay below each lane's width.
-/

@[expose] public section

namespace WasmSimd128

theorem extract_append_lo {m n : Nat} (x : BitVec m) (y : BitVec n) (s l : Nat) (h : s + l ≤ n) :
    (x ++ y).extractLsb' s l = y.extractLsb' s l := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [show s + i < n by omega]

theorem extract_append_hi {m n : Nat} (x : BitVec m) (y : BitVec n) (s l : Nat) (h : n ≤ s) :
    (x ++ y).extractLsb' s l = x.extractLsb' (s - n) l := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [show ¬ s + i < n by omega, show s + i - n = s - n + i by omega]

theorem extract_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  ext i hi; simp

theorem lane16_ofLanes16 (f : Fin 8 → BitVec 16) (k : Fin 8) : (ofLanes16 f).lane16 k = f k := by
  ext i hi
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩
  rotate_left 8
  · omega
  all_goals simp [V128.lane16, ofLanes16, BitVec.getElem_extractLsb']
  all_goals
    rw [← BitVec.getLsbD_eq_getElem hi]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    simp +arith [hi]

theorem lane16_splat (a : BitVec 16) (k : Fin 8) : (u16x8_splat a).lane16 k = a :=
  lane16_ofLanes16 _ k

theorem lane16_add (a b : V128) (k : Fin 8) :
    (i16x8_add a b).lane16 k = a.lane16 k + b.lane16 k := lane16_ofLanes16 _ k

/-- A sum of two octets widened to 16 bits does not wrap. -/
theorem widening_add8 (x y : BitVec 8) :
    (x.setWidth 16 + y.setWidth 16).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide)]
  have := x.isLt; have := y.isLt
  exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at *; omega)

/-- A sum of two 16-bit lanes widened to 32 bits does not wrap. -/
theorem widening_add16 (x y : BitVec 16) :
    (x.setWidth 32 + y.setWidth 32).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide)]
  have := x.isLt; have := y.isLt
  exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at *; omega)

/-- A product of two lanes widened to twice their width does not wrap. -/
theorem widening_mul16 (x y : BitVec 16) :
    (x.setWidth 32 * y.setWidth 32).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide)]
  exact Nat.mod_eq_of_lt BitVec.toNat_mul_toNat_lt

theorem lane16_extadd_pairwise (a : V128) (k : Fin 8) :
    ((i16x8_extadd_pairwise_u8x16 a).lane16 k).toNat =
      (a.octet ⟨2 * k.val, by omega⟩).toNat + (a.octet ⟨2 * k.val + 1, by omega⟩).toNat := by
  rw [i16x8_extadd_pairwise_u8x16, lane16_ofLanes16]; exact widening_add8 _ _

theorem lane16_extend_low (a : V128) (k : Fin 8) :
    ((i16x8_extend_low_u8x16 a).lane16 k).toNat = (a.octet ⟨k.val, by omega⟩).toNat := by
  rw [i16x8_extend_low_u8x16, lane16_ofLanes16, BitVec.toNat_setWidth_of_le (by decide)]

theorem lane16_extend_high (a : V128) (k : Fin 8) :
    ((i16x8_extend_high_u8x16 a).lane16 k).toNat = (a.octet ⟨k.val + 8, by omega⟩).toNat := by
  rw [i16x8_extend_high_u8x16, lane16_ofLanes16, BitVec.toNat_setWidth_of_le (by decide)]

theorem lane32_extadd_pairwise (a : V128) (k : Fin 4) :
    ((i32x4_extadd_pairwise_u16x8 a).lane32 k).toNat =
      (a.lane16 ⟨2 * k.val, by omega⟩).toNat + (a.lane16 ⟨2 * k.val + 1, by omega⟩).toNat := by
  rw [i32x4_extadd_pairwise_u16x8, lane32_ofLanes32]; exact widening_add16 _ _

theorem lane32_extmul_low16 (a b : V128) (k : Fin 4) :
    ((i32x4_extmul_low_u16x8 a b).lane32 k).toNat =
      (a.lane16 ⟨k.val, by omega⟩).toNat * (b.lane16 ⟨k.val, by omega⟩).toNat := by
  rw [i32x4_extmul_low_u16x8, lane32_ofLanes32]; exact widening_mul16 _ _

theorem lane32_extmul_high16 (a b : V128) (k : Fin 4) :
    ((i32x4_extmul_high_u16x8 a b).lane32 k).toNat =
      (a.lane16 ⟨k.val + 4, by omega⟩).toNat * (b.lane16 ⟨k.val + 4, by omega⟩).toNat := by
  rw [i32x4_extmul_high_u16x8, lane32_ofLanes32]; exact widening_mul16 _ _

/-- Octet `i` of `u64x2(lo, hi)`: octet `i` of `lo`, then of `hi`. -/
theorem octet_u64x2 (lo hi : BitVec 64) (i : Fin 16) :
    (u64x2 lo hi).octet i = (if i.val < 8 then lo else hi).extractLsb' (8 * (i.val % 8)) 8 := by
  unfold V128.octet u64x2
  by_cases h : i.val < 8
  · simp only [h, ↓reduceIte, show i.val / 8 = 0 by omega]
  · simp only [h, ↓reduceIte, show i.val / 8 = 1 by omega]

end WasmSimd128
