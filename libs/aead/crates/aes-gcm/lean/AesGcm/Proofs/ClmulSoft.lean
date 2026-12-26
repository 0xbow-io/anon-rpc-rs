import AesGcm.Funs
import AesGcm.Proofs.ClmulSoftNat

/-!
# GHASH's 64-bit and 128-bit carry-less products

The carry-less multiplications of `src/ghash/soft.rs` and `src/ghash/pmull.rs` compute `clmul`,
the polynomial product over GF(2) that SP 800-38D section 6.3's multiplication reduces:

- `soft::bmul64` returns the low 64 bits of the product of two 64-bit words (`bmul64_spec`);
- `soft::clmul64` returns the whole 127-bit product, given the factors' bit reversals
  (`clmul64_spec`);
- `soft::Key::new` stores what `soft::clmul` reads (`Key_new_spec`, `KeyOf`), and `soft::clmul`
  returns the 256-bit product of two 128-bit words as its high and low halves (`clmul_spec`);
- `pmull::clmul_pmull` returns the same halves through `PMULL` (`clmul_pmull_spec`).

The arithmetic is in `ClmulSoftNat`.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.ClmulSoft

open AesGcm.Clmul

theorem M0_val : ghash.soft.M0.val = mask 0 := by unfold ghash.soft.M0; rfl
theorem M1_val : ghash.soft.M1.val = mask 1 := by unfold ghash.soft.M1; rfl
theorem M2_val : ghash.soft.M2.val = mask 2 := by unfold ghash.soft.M2; rfl
theorem M3_val : ghash.soft.M3.val = mask 3 := by unfold ghash.soft.M3; rfl

/-- `bmul64(x, y)` is the low 64 bits of the carry-less product of `x` and `y`: four integer
multiplications per residue of the bit positions mod 4, the term counts' parities read from the
integer products (SP 800-38D section 6.3's product, before reduction). -/
@[step] theorem bmul64_spec (x y : Std.U64) :
    ghash.soft.bmul64 x y ⦃ r => r.val = clmul 64 x.val y.val % 2 ^ 64 ⦄ := by
  have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  simp only [ghash.soft.bmul64, lift, bind_ok, WP.spec_ok, UScalar.val_or, UScalar.val_and,
    UScalar.val_xor, core.num.U64.wrapping_mul_val_eq, M0_val, M1_val, M2_val, M3_val, hs]
  rw [← bmul64_nat]
  simp only [zcol, mprod]

@[step] theorem reverse_bits_spec (x : Std.U64) :
    core.num.U64.reverse_bits x ⦃ r => r.bv = x.bv.reverse ⦄ := by
  simp [core.num.U64.reverse_bits, WP.spec_ok]

/-- A word's bit reversal, bit by bit. -/
theorem testBit_rev (a b : Std.U64) (h : b.bv = a.bv.reverse) (i : Nat) :
    b.val.testBit i = (decide (i < 64) && a.val.testBit (63 - i)) := by
  have e : ∀ c : Std.U64, c.val = c.bv.toNat := fun _ => rfl
  rw [e b, e a, h, BitVec.testBit_toNat, BitVec.testBit_toNat,
    BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]

theorem u128_size : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]

theorem shl64_lt (v : Nat) (hv : v < 2 ^ 64) : v <<< 64 < 2 ^ 128 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num]
  exact Nat.mul_lt_mul_of_pos_right hv (by positivity)

/-- `clmul64(x, y, x_rev, y_rev)`, with `x_rev` and `y_rev` the bit reversals of `x` and `y`, is
the 127-bit carry-less product of `x` and `y` (SP 800-38D section 6.3's product of 64-bit
polynomials, before reduction). -/
@[step] theorem clmul64_spec (x y x_rev y_rev : Std.U64) (hx : x_rev.bv = x.bv.reverse)
    (hy : y_rev.bv = y.bv.reverse) :
    ghash.soft.clmul64 x y x_rev y_rev ⦃ r => r.val = clmul 64 x.val y.val ⦄ := by
  unfold ghash.soft.clmul64
  step*
  simp only [lift, bind_ok]
  step*
  have hh : high.val < 2 ^ 64 := by scalar_tac
  have hy64 : y.val < 2 ^ 64 := by scalar_tac
  simp only [UScalar.val_or, core.convert.num.FromU128U64.from_val_eq] at i3_post ⊢
  rw [i3_post, u128_size, Nat.mod_eq_of_lt (shl64_lt _ hh), low_post, high_post]
  exact clmul64_nat _ _ _ _ _ hy64 (testBit_rev x x_rev hx) (testBit_rev y y_rev hy)
    (fun t => by rw [testBit_rev i i1 i1_post t, i_post])

theorem reverse_xor (a b : BitVec 64) : (a ^^^ b).reverse = a.reverse ^^^ b.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_reverse]

@[step] theorem halves_spec (x : Std.U128) :
    ghash.soft.halves x ⦃ r => r.1.val = x.val >>> 64 ∧ r.2.val = x.val % 2 ^ 64 ⦄ := by
  unfold ghash.soft.halves
  step*

/-- What `Key::new(h)` stores for `soft::clmul`: `h`'s halves `h1` and `h0`, `h1 ⊕ h0`, and the
bit reversal of each. -/
def KeyOf (k : ghash.soft.Key) (h : Nat) : Prop :=
  ∃ h1 h0 h2 r1 r0 r2 : Std.U64, k.h.val = [h1, h0, h2] ∧ k.h_rev.val = [r1, r0, r2] ∧
    h1.val = h >>> 64 ∧ h0.val = h % 2 ^ 64 ∧ h2.val = h1.val ^^^ h0.val ∧
    r1.bv = h1.bv.reverse ∧ r0.bv = h0.bv.reverse ∧ r2.bv = h2.bv.reverse

/-- `Key::new(h)` stores `h`'s 64-bit halves, their exclusive-or and the three bit reversals. -/
@[step] theorem Key_new_spec (h : Std.U128) : ghash.soft.Key.new h ⦃ k => KeyOf k h.val ⦄ := by
  unfold ghash.soft.Key.new
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]
    at i1_post i3_post i5_post
  rw [i1_post] at i2_post
  rw [i3_post] at i4_post
  rw [i5_post] at i6_post
  exact ⟨h1, h0, i, i2, i4, i6, by simp [Array.make_val], by simp [Array.make_val], h1_post,
    h1_post1, by simp [i_post], i2_post, i4_post, i6_post⟩

/-- `soft::clmul(x, key)`, for a `key` that `Key::new(h)` built, returns the high and low 128-bit
halves of the 256-bit carry-less product of `x` and `h`, by Karatsuba's three 64-bit products
(SP 800-38D section 6.3's product of 128-bit polynomials, before reduction). The product is below
`2^255` (`clmul128_lt`), so the high half is below `2^127`. -/
@[step] theorem clmul_spec (x : Std.U128) (key : ghash.soft.Key) (h : Nat) (hk : KeyOf key h) :
    ghash.soft.clmul x key ⦃ r =>
      r.1.val = clmul 128 x.val h / 2 ^ 128 ∧ r.2.val = clmul 128 x.val h % 2 ^ 128 ⦄ := by
  obtain ⟨h1, h0, h2, r1, r0, r2, ekh, ekr, eh1, eh0, eh2, er1, er0, er2⟩ := hk
  unfold ghash.soft.clmul
  step*
  all_goals try (simp_all [reverse_xor]; done)
  simp only [ekh, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i2_post i4_post
  subst i_post i2_post i4_post
  obtain ⟨k1, k2⟩ := karatsuba x.val h
  rw [← eh1, ← eh0, ← x1_post, ← x1_post1, ← eh2, ← UScalar.val_xor x1 x0, ← x2_post]
    at k1 k2
  rw [← Nat.shiftRight_eq_div_pow, i10_post, UScalar.val_xor, i9_post, i12_post, UScalar.val_xor,
    i11_post, u128_size, middle_post, UScalar.val_xor, i8_post, UScalar.val_xor, i7_post,
    high_post, low_post]
  exact ⟨k1, k2⟩

/-! ## `PolynomialMult`

Arm's `PolynomialMult`, which `PMULL` and so `vmull_p64` run, folds the same exclusive-or of the
shifted second operand over the set bits of the first as `clmul`. This section reads only the
definition's body in `ArmA64.Crypto`. -/

section PolynomialMult

open ArmA64

theorem LSL_zeroExtend_toNat (b : BitVec 64) (i : Nat) (hi : i < 64) :
    (LSL (ZeroExtend 128 b) i).toNat = b.toNat <<< i := by
  have hb := b.isLt
  have hlt : b.toNat <<< i < 2 ^ 128 := by
    rw [Nat.shiftLeft_eq]
    calc b.toNat * 2 ^ i < 2 ^ 64 * 2 ^ i := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ ≤ 2 ^ 64 * 2 ^ 64 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 128 := by norm_num
  have hb2 : b.toNat < 340282366920938463463374607431768211456 := lt_trans hb (by norm_num)
  have hlt2 : b.toNat <<< i < 340282366920938463463374607431768211456 := by
    rw [show (340282366920938463463374607431768211456 : Nat) = 2 ^ 128 by norm_num]; exact hlt
  unfold LSL
  split
  · subst_vars
    simpa [ZeroExtend, BitVec.toNat_setWidth] using hb2
  · simp [LSL_C, ZeroExtend, Zeros, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb2,
      Nat.mod_eq_of_lt hlt2]

/-- `PolynomialMult(op1, op2)` of 64-bit operands is their 127-bit carry-less product (Arm ARM,
`shared/functions/vector/PolynomialMult`). -/
theorem polynomialMult_toNat (a b : BitVec 64) :
    (ArmA64.PolynomialMult a b).toNat = clmul 64 a.toNat b.toNat := by
  have key : ∀ (l : List Nat), (∀ i ∈ l, i < 64) → ∀ (acc : BitVec 128) (n : Nat),
      acc.toNat = n →
      (l.foldl (fun s e => if a.getLsbD e then s ^^^ LSL (ZeroExtend 128 b) e else s)
        acc).toNat =
      l.foldl (fun acc i => if a.toNat.testBit i then acc ^^^ (b.toNat <<< i) else acc) n := by
    intro l
    induction l with
    | nil => intro _ acc n h; simpa using h
    | cons e l ih =>
      intro hl acc n h
      simp only [List.foldl_cons]
      apply ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      rw [BitVec.testBit_toNat]
      split
      · rw [BitVec.toNat_xor, h, LSL_zeroExtend_toNat b e (hl e (by simp))]
      · exact h
  exact key _ (fun i hi => List.mem_range.mp hi) _ _ (by simp [Zeros])

end PolynomialMult

/-- `vmull_p64(a, b)` (`PMULL`) is the 127-bit carry-less product of `a` and `b`. -/
@[step] theorem vmull_p64_spec (a b : Std.U64) :
    core.core_arch.aarch64.neon.generated.vmull_p64 a b ⦃ r =>
      r.val = clmul 64 a.val b.val ⦄ := by
  simp only [core.core_arch.aarch64.neon.generated.vmull_p64, WP.spec_ok]
  exact polynomialMult_toNat a.bv b.bv

/-- `pmull::clmul_pmull(x, h)` returns the high and low 128-bit halves of the 256-bit carry-less
product of `x` and `h`, as `soft::clmul` does (SP 800-38D section 6.3's product of 128-bit
polynomials, before reduction). -/
@[step] theorem clmul_pmull_spec (x h : Std.U128) :
    ghash.pmull.clmul_pmull x h ⦃ r =>
      r.1.val = clmul 128 x.val h.val / 2 ^ 128 ∧
        r.2.val = clmul 128 x.val h.val % 2 ^ 128 ⦄ := by
  unfold ghash.pmull.clmul_pmull
  step*
  obtain ⟨k1, k2⟩ := karatsuba x.val h.val
  rw [← x1_post, ← x1_post1, ← h1_post, ← h1_post1, ← UScalar.val_xor x1 x0, ← i_post,
    ← UScalar.val_xor h1 h0, ← i1_post] at k1 k2
  rw [← Nat.shiftRight_eq_div_pow, i5_post, UScalar.val_xor, i4_post, i7_post, UScalar.val_xor,
    i6_post, u128_size, middle_post, UScalar.val_xor, i3_post, UScalar.val_xor, i2_post, high_post,
    low_post]
  exact ⟨k1, k2⟩

end AesGcm.ClmulSoft
