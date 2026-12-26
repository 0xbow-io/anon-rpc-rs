/-
One lane of the simd128 code in `src/lanes.rs`. A `Lanes4` holds four field elements, one
per 32-bit lane, and `lane k a` is the one in lane `k`, as the one-element radix-`2^25.5` field
holds it. Each theorem here gives a lane of an operation's result from the same lane of its
operands, for every lane at once, so the proofs above read like the one-element field's.
-/
import X25519.Simd128.Funs
import Ecc25519.Wasm32.Proofs.Radix25Mul
import WasmSimd128.Lanes

open Aeneas Aeneas.Std Result

namespace x25519.wasm32.simd128

open _root_.ecc_25519.wasm32

open Ecc25519 hiding Bounded Carried Elem Loose LooseElem Repr limb
open core.core_arch.wasm32.simd128

/-- 32-bit lane `k` of a `v128`, as a natural number. -/
def word (k : Fin 4) (v : v128) : Nat := (WasmSimd128.V128.lane32 v k).toNat

/-- 64-bit lane `k` of the four a `Wide` holds, as a natural number. -/
def wide (k : Fin 4) (w : lanes.Wide) : Nat :=
  (if h : k.val < 2 then w.1 ⟨k.val, h⟩ else w.2 ⟨k.val - 2, by omega⟩ : BitVec 64).toNat

theorem word_lt (k : Fin 4) (v : v128) : word k v < 2 ^ 32 := BitVec.isLt _

theorem wide_lt (k : Fin 4) (w : lanes.Wide) : wide k w < 2 ^ 64 := BitVec.isLt _

/-! ## The intrinsics -/

theorem splat_eq (a : Std.U32) : ∃ r, u32x4_splat a = ok r ∧ ∀ k, word k r = a.val :=
  ⟨_, rfl, fun k => by unfold word; rw [WasmSimd128.lane32_splat]; rfl⟩

theorem i32x4_add_eq (a b : v128) :
    ∃ r, i32x4_add a b = ok r ∧ ∀ k, word k r = (word k a + word k b) % 2 ^ 32 :=
  ⟨_, rfl, fun k => by unfold word; rw [WasmSimd128.lane32_add, BitVec.toNat_add]⟩

theorem i32x4_sub_eq (a b : v128) :
    ∃ r, i32x4_sub a b = ok r ∧ ∀ k, word k r = (2 ^ 32 - word k b + word k a) % 2 ^ 32 :=
  ⟨_, rfl, fun k => by unfold word; rw [WasmSimd128.lane32_sub, BitVec.toNat_sub]⟩

theorem i32x4_mul_eq (a b : v128) :
    ∃ r, i32x4_mul a b = ok r ∧ ∀ k, word k r = word k a * word k b % 2 ^ 32 :=
  ⟨_, rfl, fun k => by unfold word; rw [WasmSimd128.lane32_mul, BitVec.toNat_mul]⟩

/-! ## `Wide` -/

theorem product_eq4 (a b : v128) :
    ∃ r, lanes.Wide.product a b = ok r ∧ ∀ k, wide k r = word k a * word k b := by
  refine ⟨(WasmSimd128.i64x2_extmul_low_u32x4 a b, WasmSimd128.i64x2_extmul_high_u32x4 a b), by
    unfold lanes.Wide.product i64x2_extmul_low_u32x4 i64x2_extmul_high_u32x4
    simp only [bind_ok], fun k => ?_⟩
  unfold wide word
  split
  · exact WasmSimd128.extmul_low a b _
  · rename_i h
    refine (WasmSimd128.extmul_high a b _).trans ?_
    have e : (⟨k.val - 2 + 2, by omega⟩ : Fin 4) = k := Fin.ext (by simp; omega)
    simp only [e]

theorem wide_add_eq (a b : lanes.Wide) :
    ∃ r, lanes.Wide.add a b = ok r ∧ ∀ k, wide k r = (wide k a + wide k b) % 2 ^ 64 := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  refine ⟨(WasmSimd128.i64x2_add a0 b0, WasmSimd128.i64x2_add a1 b1), by
    unfold lanes.Wide.add i64x2_add
    simp only [uncurry_apply_pair, bind_ok], fun k => ?_⟩
  unfold wide
  split <;> exact BitVec.toNat_add _ _

theorem toNat_shr (x : BitVec 64) (n : Std.U32) (hn : n.val < 64) :
    (x >>> (n.bv.toNat % 64)).toNat = x.toNat / 2 ^ n.val := by
  rw [show n.bv.toNat % 64 = n.val from Nat.mod_eq_of_lt hn, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem toNat_shl (x : BitVec 64) (n : Std.U32) (hn : n.val < 64) :
    (x <<< (n.bv.toNat % 64)).toNat = x.toNat * 2 ^ n.val % 2 ^ 64 := by
  rw [show n.bv.toNat % 64 = n.val from Nat.mod_eq_of_lt hn, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]

theorem wide_shr_eq (a : lanes.Wide) (n : Std.U32) (hn : n.val < 64) :
    ∃ r, lanes.Wide.shr a n = ok r ∧ ∀ k, wide k r = wide k a / 2 ^ n.val := by
  obtain ⟨a0, a1⟩ := a
  refine ⟨(WasmSimd128.u64x2_shr a0 n.bv, WasmSimd128.u64x2_shr a1 n.bv), by
    unfold lanes.Wide.shr u64x2_shr
    simp only [uncurry_apply_pair, bind_ok], fun k => ?_⟩
  unfold wide
  split <;> exact toNat_shr _ n hn

theorem wide_shl_eq (a : lanes.Wide) (n : Std.U32) (hn : n.val < 64) :
    ∃ r, lanes.Wide.shl a n = ok r ∧
      ∀ k, wide k r = wide k a * 2 ^ n.val % 2 ^ 64 := by
  obtain ⟨a0, a1⟩ := a
  refine ⟨(WasmSimd128.i64x2_shl a0 n.bv, WasmSimd128.i64x2_shl a1 n.bv), by
    unfold lanes.Wide.shl i64x2_shl
    simp only [uncurry_apply_pair, bind_ok], fun k => ?_⟩
  unfold wide
  split <;> exact toNat_shl _ n hn

/-- `low`, with a mask of `n` ones, is the lane modulo `2^n`. -/
theorem wide_low_eq (a : lanes.Wide) (m : Std.U32) (n : Nat) (hn : n ≤ 32)
    (hm : m.val = 2 ^ n - 1) :
    ∃ r, lanes.Wide.low a m = ok r ∧ ∀ k, word k r = wide k a % 2 ^ n := by
  obtain ⟨a0, a1⟩ := a
  refine ⟨WasmSimd128.v128_and (WasmSimd128.i32x4_shuffle 0 2 4 6 a0 a1)
    (WasmSimd128.u32x4_splat m.bv), by
    have e : i32x4_shuffle 0#usize 2#usize 4#usize 6#usize a0 a1 =
        ok (WasmSimd128.i32x4_shuffle 0 2 4 6 a0 a1) := dite_eq_left (by decide)
    unfold lanes.Wide.low u32x4_splat v128_and
    simp only [uncurry_apply_pair, e, bind_ok], fun k => ?_⟩
  unfold word
  rw [WasmSimd128.lane32_and, WasmSimd128.lane32_splat, BitVec.toNat_and,
    show m.bv.toNat = 2 ^ n - 1 from hm, Nat.and_two_pow_sub_one_eq_mod,
    WasmSimd128.lane32_shuffle_low, BitVec.toNat_setWidth]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hn)

/-! ## Elements -/

/-- The element in lane `k`. -/
def lane (k : Fin 4) (a : lanes.Lanes4) : field.FieldElement :=
  Array.make 10#usize (a.val.map fun v => ⟨WasmSimd128.V128.lane32 v k⟩) (by simp)

theorem limb_lane (k : Fin 4) (a : lanes.Lanes4) (i : Nat) (hi : i < 10) (d : v128) :
    limb (lane k a) i = word k (a.val.getD i d) := by
  have hl : i < a.val.length := by simpa using hi
  unfold limb lane
  rw [show (Array.make 10#usize (a.val.map fun v => (⟨WasmSimd128.V128.lane32 v k⟩ : Std.U32))
    (by simp)).val = a.val.map fun v => ⟨WasmSimd128.V128.lane32 v k⟩ from by simp]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hl]
  rfl

theorem limb_lane_make (k : Fin 4) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : v128) :
    digits (limb (lane k (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]))) =
      word k x0 + 2 ^ 26 * word k x1 + 2 ^ 51 * word k x2 + 2 ^ 77 * word k x3 +
        2 ^ 102 * word k x4 + 2 ^ 128 * word k x5 + 2 ^ 153 * word k x6 + 2 ^ 179 * word k x7 +
        2 ^ 204 * word k x8 + 2 ^ 230 * word k x9 := by
  have h := fun i hi => limb_lane k
    (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) i hi x0
  unfold digits
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega)]
  simp

theorem carried_lane_make (k : Fin 4) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : v128}
    (h0 : word k x0 < 2 ^ 26 + 2 ^ 17) (h1 : word k x1 < 2 ^ 25 + 2 ^ 17)
    (h2 : word k x2 < 2 ^ 26 + 2 ^ 17) (h3 : word k x3 < 2 ^ 25 + 2 ^ 17)
    (h4 : word k x4 < 2 ^ 26 + 2 ^ 17) (h5 : word k x5 < 2 ^ 25 + 2 ^ 17)
    (h6 : word k x6 < 2 ^ 26 + 2 ^ 17) (h7 : word k x7 < 2 ^ 25 + 2 ^ 17)
    (h8 : word k x8 < 2 ^ 26 + 2 ^ 17) (h9 : word k x9 < 2 ^ 25 + 2 ^ 17) :
    Carried (lane k (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9])) := by
  intro i hi
  rw [limb_lane k _ i hi x0]
  interval_cases i <;> simp [wid] <;> omega

/-! ## `carry` -/

theorem mask26_eq : lanes.MASK26 = ok 67108863#u32 := by
  obtain ⟨r, h, e⟩ := spec_eq_ok (m := lanes.MASK26) (P := fun m => m = 67108863#u32)
    (by unfold lanes.MASK26; step*)
  rw [h, e]

theorem mask25_eq : lanes.MASK25 = ok 33554431#u32 := by
  obtain ⟨r, h, e⟩ := spec_eq_ok (m := lanes.MASK25) (P := fun m => m = 33554431#u32)
    (by unfold lanes.MASK25; step*)
  rw [h, e]

/-- One step of `carry`: the carry of column `a` goes into `b`, and `a` keeps its low bits. -/
theorem carry_step (a b : lanes.Wide) (n m : Std.U32) (hn : n.val = 25 ∨ n.val = 26)
    (hm : m.val = 2 ^ n.val - 1) :
    ∃ q b' r, lanes.Wide.shr a n = ok q ∧ lanes.Wide.add b q = ok b' ∧
      lanes.Wide.low a m = ok r ∧ ∀ k, wide k b < 2 ^ 63 →
        wide k b' = wide k b + wide k a / 2 ^ n.val ∧ word k r = wide k a % 2 ^ n.val := by
  obtain ⟨q, eq, hq⟩ := wide_shr_eq a n (by omega)
  obtain ⟨b', eb, hb⟩ := wide_add_eq b q
  obtain ⟨r, er, hr⟩ := wide_low_eq a m n.val (by omega) hm
  refine ⟨q, b', r, eq, eb, er, fun k h => ⟨?_, hr k⟩⟩
  rw [hb, hq]
  have := wide_lt k a
  rcases hn with hn | hn <;> rw [hn] <;> clear * - h this <;> omega

/-- `carry`, in every lane whose column sums are below `2^63`: a carried element of the same
value. -/
theorem carry_spec4 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : lanes.Wide) :
    lanes.Lanes4.carry (Array.make 10#usize [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9])
      ⦃ r => ∀ k, wide k z0 < 2 ^ 63 → wide k z1 < 2 ^ 63 → wide k z2 < 2 ^ 63 →
        wide k z3 < 2 ^ 63 → wide k z4 < 2 ^ 63 → wide k z5 < 2 ^ 63 → wide k z6 < 2 ^ 63 →
        wide k z7 < 2 ^ 63 → wide k z8 < 2 ^ 63 → wide k z9 < 2 ^ 63 →
        Carried (lane k r) ∧ (val25 (lane k r) : F) =
          ((wide k z0 + 2 ^ 26 * wide k z1 + 2 ^ 51 * wide k z2 + 2 ^ 77 * wide k z3 +
            2 ^ 102 * wide k z4 + 2 ^ 128 * wide k z5 + 2 ^ 153 * wide k z6 +
            2 ^ 179 * wide k z7 + 2 ^ 204 * wide k z8 + 2 ^ 230 * wide k z9 : Nat) : F) ⦄ := by
  unfold lanes.Lanes4.carry
  rw [index_make10_0, bind_ok, index_make10_1, bind_ok, index_make10_2, bind_ok, index_make10_3,
    bind_ok, index_make10_4, bind_ok, index_make10_5, bind_ok, index_make10_6, bind_ok,
    index_make10_7, bind_ok, index_make10_8, bind_ok, index_make10_9, bind_ok]
  obtain ⟨q0, y1, r0, e1, e2, e3, h0⟩ := carry_step z0 z1 26#u32 67108863#u32 (.inr rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, mask26_eq, bind_ok, e3, bind_ok]
  obtain ⟨q1, y2, r1, e1, e2, e3, h1⟩ := carry_step y1 z2 25#u32 33554431#u32 (.inl rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, mask25_eq, bind_ok, e3, bind_ok]
  obtain ⟨q2, y3, r2, e1, e2, e3, h2⟩ := carry_step y2 z3 26#u32 67108863#u32 (.inr rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨q3, y4, r3, e1, e2, e3, h3⟩ := carry_step y3 z4 25#u32 33554431#u32 (.inl rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨q4, y5, r4, e1, e2, e3, h4⟩ := carry_step y4 z5 26#u32 67108863#u32 (.inr rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨q5, y6, r5, e1, e2, e3, h5⟩ := carry_step y5 z6 25#u32 33554431#u32 (.inl rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨q6, y7, r6, e1, e2, e3, h6⟩ := carry_step y6 z7 26#u32 67108863#u32 (.inr rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨q7, y8, r7, e1, e2, e3, h7⟩ := carry_step y7 z8 25#u32 33554431#u32 (.inl rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨q8, y9, r8, e1, e2, e3, h8⟩ := carry_step y8 z9 26#u32 67108863#u32 (.inr rfl) rfl
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok]
  obtain ⟨c9, e1, hc9⟩ := wide_shr_eq y9 25#u32 (by decide)
  obtain ⟨r9, e2, h9⟩ := wide_low_eq y9 33554431#u32 25 (by norm_num) rfl
  obtain ⟨s1, e3, hs1⟩ := wide_shl_eq c9 1#u32 (by decide)
  obtain ⟨s2, e4, hs2⟩ := wide_add_eq c9 s1
  obtain ⟨s3, e5, hs3⟩ := wide_shl_eq c9 4#u32 (by decide)
  obtain ⟨s4, e6, hs4⟩ := wide_add_eq s2 s3
  obtain ⟨one, e7, hone⟩ := splat_eq 1#u32
  obtain ⟨s5, e8, hs5⟩ := product_eq4 r0 one
  obtain ⟨s6, e9, hs6⟩ := wide_add_eq s4 s5
  obtain ⟨t0, e10, ht0⟩ := wide_low_eq s6 67108863#u32 26 (by norm_num) rfl
  obtain ⟨s7, e11, hs7⟩ := wide_shr_eq s6 26#u32 (by decide)
  obtain ⟨s8, e12, hs8⟩ := wide_low_eq s7 core.num.U32.MAX 32 (by norm_num) rfl
  obtain ⟨t1, e13, ht1⟩ := i32x4_add_eq r1 s8
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok, e4, bind_ok, e5, bind_ok, e6, bind_ok, e7, bind_ok,
    e8, bind_ok, e9, bind_ok, e10, bind_ok, e11, bind_ok, e12, bind_ok, e13, bind_ok, WP.spec_ok]
  intro k b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  obtain ⟨h0, g0⟩ := h0 k b1
  obtain ⟨h1, g1⟩ := h1 k b2
  obtain ⟨h2, g2⟩ := h2 k b3
  obtain ⟨h3, g3⟩ := h3 k b4
  obtain ⟨h4, g4⟩ := h4 k b5
  obtain ⟨h5, g5⟩ := h5 k b6
  obtain ⟨h6, g6⟩ := h6 k b7
  obtain ⟨h7, g7⟩ := h7 k b8
  obtain ⟨h8, g8⟩ := h8 k b9
  have hc9 := hc9 k; have h9 := h9 k; have hs1 := hs1 k; have hs2 := hs2 k; have hs3 := hs3 k
  have hs4 := hs4 k; have hone := hone k; have hs5 := hs5 k; have hs6 := hs6 k
  have ht0 := ht0 k; have hs7 := hs7 k; have hs8 := hs8 k; have ht1 := ht1 k
  simp only [show (25#u32 : Std.U32).val = 25 from rfl, show (26#u32 : Std.U32).val = 26 from rfl,
    show (1#u32 : Std.U32).val = 1 from rfl, show (4#u32 : Std.U32).val = 4 from rfl]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 g0 g1 g2 g3 g4 g5 g6 g7 g8 hc9 hs1 hs3 hone hs7
  have hy9 : wide k y9 < 2 ^ 63 + 2 ^ 38 := by
    have := wide_lt k y8
    clear * - this h8 b9; omega
  rw [hone, Nat.mul_one] at hs5
  have c : wide k s4 = 19 * wide k c9 := by
    clear * - hc9 hs1 hs2 hs3 hs4 hy9; omega
  have d : wide k s6 = 19 * wide k c9 + word k r0 := by
    clear * - hc9 hs5 hs6 c g0 hy9; omega
  have e : wide k s6 < 2 ^ 43 := by clear * - d hc9 hy9 g0; omega
  have f : word k t1 = word k r1 + wide k s6 / 2 ^ 26 := by
    clear * - ht1 hs8 hs7 e g1; omega
  refine ⟨carried_lane_make k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · clear * - ht0; omega
  · clear * - f g1 e; omega
  · clear * - g2; omega
  · clear * - g3; omega
  · clear * - g4; omega
  · clear * - g5; omega
  · clear * - g6; omega
  · clear * - g7; omega
  · clear * - g8; omega
  · clear * - h9; omega
  · have key : val25 (lane k (Array.make 10#usize [t0, t1, r2, r3, r4, r5, r6, r7, r8, r9])) +
        (2 ^ 255 - 19) * wide k c9 =
        wide k z0 + 2 ^ 26 * wide k z1 + 2 ^ 51 * wide k z2 + 2 ^ 77 * wide k z3 +
          2 ^ 102 * wide k z4 + 2 ^ 128 * wide k z5 + 2 ^ 153 * wide k z6 +
          2 ^ 179 * wide k z7 + 2 ^ 204 * wide k z8 + 2 ^ 230 * wide k z9 := by
      unfold val25
      rw [limb_lane_make]
      clear * - h0 h1 h2 h3 h4 h5 h6 h7 h8 g0 g1 g2 g3 g4 g5 g6 g7 g8 h9 hc9 d f ht0
      omega
    rw [← key]
    have hp : ((2 ^ 255 - 19 : Nat) : F) = 0 := ZMod.natCast_self p
    rw [Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]

end x25519.wasm32.simd128
