import AesGcm.Proofs.GhashHash
import AesGcm.Proofs.ClmulSoft
import AesGcm.Proofs.Armv8Encrypt

/-!
# Summed products through `PMULL`

The GHASH of `src/ghash/pmull.rs` adds the products of several blocks before one reduction. This
module reads its registers in the field GF(2^128) of SP 800-38D section 6.3: a register `v` with a
block's high half in lane 0 is `φ (vi v)`, and the three Karatsuba sums are the field element
`sumVal`. `accumulate` adds one product (`accumulate_spec`), `reduce_sums` returns the sum's block
(`reduce_sums_spec`), and `powers` holds `H` to `H^8` (`powers_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Pmull

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128
  AesGcm.GhashHash AesGcm.Armv8

/-! ## The intrinsics -/

@[step] theorem veorq_u64_step (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.veorq_u64 a b ⦃ r => r = a ^^^ b ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.veorq_u64, ArmA64.veorq_u64, EOR_eq]

@[step] theorem vdupq_n_u64_step (v : Std.U64) :
    core.core_arch.arm_shared.neon.generated.vdupq_n_u64 v ⦃ r => r = lanes64 v.bv v.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vdupq_n_u64, ArmA64.vdupq_n_u64, DUP64_lanes]

@[step] theorem vextq_u64_1 (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vextq_u64 1#i32 a b ⦃ r => r = EXT a b (1 * 8) ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vextq_u64, ArmA64.vextq_u64]

@[step] theorem vgetq_lane_u64_0 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 0#i32 a ⦃ r => r.bv = elem a 0 64 ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vgetq_lane_u64, ArmA64.vgetq_lane_u64, UMOV,
    ZeroExtend]

@[step] theorem vgetq_lane_u64_1 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 1#i32 a ⦃ r => r.bv = elem a 1 64 ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vgetq_lane_u64, ArmA64.vgetq_lane_u64, UMOV,
    ZeroExtend]

@[step] theorem vsetq_lane_u64_1 (a : Std.U64) (v : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vsetq_lane_u64 1#i32 a v ⦃ r =>
      r = INS 64 1 v a.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vsetq_lane_u64, ArmA64.vsetq_lane_u64]

@[step] theorem vreinterpretq_p64_u64_step (a : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vreinterpretq_p64_u64 a ⦃ r => r = a ⦄ := by
  simp [core.core_arch.aarch64.neon.generated.vreinterpretq_p64_u64, ArmA64.vreinterpretq]

@[step] theorem vreinterpretq_u64_p128_step (a : Std.U128) :
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_p128 a ⦃ r => r = a.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_p128, ArmA64.vreinterpretq]

@[step] theorem vmull_high_p64_step (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vmull_high_p64 a b ⦃ r =>
      r.val = clmul 64 (elem a 1 64).toNat (elem b 1 64).toNat ⦄ := by
  simp only [core.core_arch.aarch64.neon.generated.vmull_high_p64, WP.spec_ok,
    ArmA64.vmull_high_p64, PMULL]
  exact polynomialMult_toNat _ _

/-! ## Registers as numbers -/

theorem lanes64_eta (v : BitVec 128) : v = lanes64 (elem v 0 64) (elem v 1 64) := by bits

theorem lanes64_toNat (a b : BitVec 64) : (lanes64 a b).toNat = b.toNat * 2 ^ 64 + a.toNat := by
  rw [lanes64, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]

/-- The integer form of a block in a register: its high half is lane 0. -/
def vi (v : BitVec 128) : Nat := (elem v 0 64).toNat * 2 ^ 64 + (elem v 1 64).toNat

theorem vi_lt (v : BitVec 128) : vi v < 2 ^ 128 := by
  have h0 := (elem v 0 64).isLt
  have h1 := (elem v 1 64).isLt
  unfold vi
  omega

theorem elem64_xor (a b : BitVec 128) (i : Nat) :
    elem (a ^^^ b) i 64 = elem a i 64 ^^^ elem b i 64 := by
  simp only [elem]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj]

theorem vi_shr (v : BitVec 128) : vi v >>> 64 = (elem v 0 64).toNat := by
  have h1 := (elem v 1 64).isLt
  rw [Nat.shiftRight_eq_div_pow, vi]
  omega

theorem vi_mod (v : BitVec 128) : vi v % 2 ^ 64 = (elem v 1 64).toNat := by
  have h1 := (elem v 1 64).isLt
  rw [vi]
  omega

theorem halves_xor (a b c d : Nat) (hb : b < 2 ^ 64) (hd : d < 2 ^ 64) :
    (a ^^^ c) * 2 ^ 64 + (b ^^^ d) = (a * 2 ^ 64 + b) ^^^ (c * 2 ^ 64 + d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.mul_comm _ (2 ^ 64), Nat.testBit_xor,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hb hd),
    Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd]
  split <;> rfl

theorem vi_xor (a b : BitVec 128) : vi (a ^^^ b) = vi a ^^^ vi b := by
  unfold vi
  rw [elem64_xor, elem64_xor, BitVec.toNat_xor, BitVec.toNat_xor]
  exact halves_xor _ _ _ _ (BitVec.isLt _) (BitVec.isLt _)

/-! ## The three sums -/

/-- The 256-bit value of the high, low and middle sums, as `reduce_sums` puts them together. -/
def tot (hi lo mm : Nat) : Nat :=
  (hi ^^^ (mm ^^^ hi ^^^ lo) >>> 64) * 2 ^ 128 + (lo ^^^ ((mm ^^^ hi ^^^ lo) <<< 64) % 2 ^ 128)

theorem xor_four (p q r s : Nat) : (p ^^^ q) ^^^ (r ^^^ s) = (p ^^^ r) ^^^ (q ^^^ s) := by ac_rfl

theorem tot_xor (a b c a' b' c' : Nat) (hb : b < 2 ^ 128) (hb' : b' < 2 ^ 128) :
    tot (a ^^^ a') (b ^^^ b') (c ^^^ c') = tot a b c ^^^ tot a' b' c' := by
  have hm : ∀ n : Nat, n % 2 ^ 128 < 2 ^ 128 := fun n => Nat.mod_lt _ (by norm_num)
  unfold tot
  rw [← mul_add_xor _ _ _ _ (Nat.xor_lt_two_pow hb (hm _)) (Nat.xor_lt_two_pow hb' (hm _))]
  have e : (c ^^^ c') ^^^ (a ^^^ a') ^^^ (b ^^^ b') = (c ^^^ a ^^^ b) ^^^ (c' ^^^ a' ^^^ b') := by
    ac_rfl
  rw [e, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow, xor_four a,
    xor_four b]

/-- The three products of Karatsuba's method make the whole product. -/
theorem tot_product (x h : Nat) :
    tot (clmul 64 (x >>> 64) (h >>> 64)) (clmul 64 (x % 2 ^ 64) (h % 2 ^ 64))
      (clmul 64 ((x >>> 64) ^^^ x % 2 ^ 64) ((h >>> 64) ^^^ h % 2 ^ 64)) = clmul 128 x h := by
  obtain ⟨k1, k2⟩ := karatsuba x h
  unfold tot
  rw [k1, k2, Nat.shiftRight_eq_div_pow]
  omega

/-- The field element the three sums stand for. -/
noncomputable def sumVal (s : Array (BitVec 128) 3#usize) : F :=
  AdjoinRoot.mk g (wide (tot (s.val[0]!).toNat (s.val[1]!).toNat (s.val[2]!).toNat))

theorem sumVal_zero (z : BitVec 128) (hz : z = 0) : sumVal (Array.repeat 3#usize z) = 0 := by
  subst hz
  have : tot 0 0 0 = 0 := by decide
  simp [sumVal, Array.repeat_val, this, wide_zero]

/-- A factor: the block's register, and the exclusive-or of its halves in both lanes. -/
def IsFactor (h : BitVec 128 × BitVec 128) : Prop := h.2 = h.1 ^^^ EXT h.1 h.1 (1 * 8)

@[step] theorem factor_spec (x : BitVec 128) :
    ghash.pmull.factor x ⦃ r => r.1 = x ∧ IsFactor r ⦄ := by
  unfold ghash.pmull.factor
  step*
  simp_all [IsFactor]

theorem factor_lane (x : BitVec 128) :
    (elem (x ^^^ EXT x x (1 * 8)) 0 64).toNat = (vi x >>> 64) ^^^ vi x % 2 ^ 64 := by
  rw [vi_shr, vi_mod, elem64_xor, BitVec.toNat_xor]
  congr 2
  conv_lhs => rw [lanes64_eta x, EXT_lanes64, elem_lanes64_0]

/-- `accumulate` adds the product of `x` and `h` to the sums. -/
@[step] theorem accumulate_spec (s : Array (BitVec 128) 3#usize) (x : BitVec 128)
    (h : BitVec 128 × BitVec 128) (hh : IsFactor h) :
    ghash.pmull.accumulate s x h ⦃ r => sumVal r = sumVal s + φ (vi x) * φ (vi h.1) ⦄ := by
  obtain ⟨h0, h1⟩ := h
  simp only [IsFactor] at hh
  subst hh
  have hsl : s.val.length = 3 := by simp
  unfold ghash.pmull.accumulate
  step with factor_spec x as ⟨x1, xm, hx1, hxm⟩
  simp only [IsFactor] at hx1 hxm
  subst hx1
  subst hxm
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨high, hhigh⟩
  step as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  step as ⟨low, hlow⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨middle, hmiddle⟩
  step as ⟨a0, ha0⟩
  step as ⟨b0, hb0⟩
  step as ⟨c0, hc0⟩
  step as ⟨s1, hs1⟩
  step as ⟨a1, ha1⟩
  step as ⟨b1, hb1⟩
  step as ⟨c1, hc1⟩
  step as ⟨s2, hs2⟩
  step as ⟨a2, ha2⟩
  step as ⟨b2, hb2⟩
  step as ⟨c2, hc2⟩
  step as ⟨r, hr⟩
  have e : ∀ c : Std.U64, c.val = c.bv.toNat := fun _ => rfl
  have eh : high.bv.toNat = high.val := rfl
  have el : low.bv.toNat = low.val := rfl
  have em : middle.bv.toNat = middle.val := rfl
  have v0 : high.val = clmul 64 (vi x1 >>> 64) (vi h0 >>> 64) := by
    rw [hhigh, e, e, hi, hi1, vi_shr, vi_shr]
  have v1 : low.val = clmul 64 (vi x1 % 2 ^ 64) (vi h0 % 2 ^ 64) := by
    rw [hlow, hp, hp1, vi_mod, vi_mod]
  have v2 : middle.val = clmul 64 ((vi x1 >>> 64) ^^^ vi x1 % 2 ^ 64)
      ((vi h0 >>> 64) ^^^ vi h0 % 2 ^ 64) := by
    rw [hmiddle, e, e, hi2, hi3, factor_lane, factor_lane]
  have r0 : r.val[0]! = s.val[0]! ^^^ high.bv := by
    simp [hr, hs2, hs1, hc0, ha0, hb0]
  have r1 : r.val[1]! = s.val[1]! ^^^ low.bv := by
    simp [hr, hs2, hs1, hc1, ha1, hb1]
  have r2 : r.val[2]! = s.val[2]! ^^^ middle.bv := by
    simp [hr, hs2, hs1, hc2, ha2, hb2]
  unfold sumVal
  rw [r0, r1, r2, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_xor,
    tot_xor _ _ _ _ _ _ (BitVec.isLt _) (BitVec.isLt _), eh, el, em, v0, v1, v2, tot_product,
    wide_xor, map_add, wide_clmul _ _ (vi_lt _), map_mul]
  rfl

/-- `split(x)` is the register of the block `x`. -/
@[step] theorem split_spec (x : Std.U128) : ghash.pmull.split x ⦃ r => vi r = x.val ⦄ := by
  unfold ghash.pmull.split
  step as ⟨high, low, hh, hl⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [hr, hd, INS64_lanes_1, vi, elem_lanes64_0, elem_lanes64_1]
  show high.val * 2 ^ 64 + low.val = _
  rw [hh, hl, Nat.shiftRight_eq_div_pow]
  omega

theorem join_spec (v : BitVec 128) :
    ghash.pmull.reduce_sums.closure.Insts.CoreOpsFunctionFnTupleuint64x2_tU128.call () v ⦃ r =>
      r.val = v.toNat ⦄ := by
  unfold ghash.pmull.reduce_sums.closure.Insts.CoreOpsFunctionFnTupleuint64x2_tU128.call
  step as ⟨i, hi⟩
  simp only [lift, bind_ok]
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  have hiv : i.val = (elem v 0 64).toNat := by rw [← hi]; rfl
  have hiv2 : i2.val = (elem v 1 64).toNat := by rw [← hi2]; rfl
  have h0 := (elem v 0 64).isLt
  have h1 := (elem v 1 64).isLt
  conv_rhs => rw [lanes64_eta v, lanes64_toNat]
  rw [UScalar.val_or, hi4, core.convert.num.FromU128U64.from_val_eq,
    core.convert.num.FromU128U64.from_val_eq, hiv, hiv2, u128_size,
    Nat.mod_eq_of_lt (shl64_lt _ h1), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h0,
    Nat.shiftLeft_eq]

/-- `reduce_sums` returns the block of the sums' field element. -/
@[step] theorem reduce_sums_spec (s : Array (BitVec 128) 3#usize) :
    ghash.pmull.reduce_sums s ⦃ r => φ r.val = sumVal s ⦄ := by
  have hsl : s.val.length = 3 := by simp
  unfold ghash.pmull.reduce_sums
  step as ⟨z, hz⟩
  step as ⟨c, hc⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨ab, hab⟩
  step as ⟨m, hm⟩
  step as ⟨mh, hmh⟩
  step as ⟨hi, hhi⟩
  step as ⟨ml, hml⟩
  step as ⟨lo, hlo⟩
  step with join_spec hi as ⟨i, hi'⟩
  step with join_spec lo as ⟨i1, hi1⟩
  step with reduce_spec i i1 as ⟨r, hr⟩
  have hz' : z = lanes64 0 0 := by rw [hz]; rfl
  have m0 := (elem m 0 64).isLt
  have m1 := (elem m 1 64).isLt
  have em : m.toNat = (elem m 1 64).toNat * 2 ^ 64 + (elem m 0 64).toNat := by
    conv_lhs => rw [lanes64_eta m, lanes64_toNat]
  have emh : mh.toNat = m.toNat >>> 64 := by
    rw [hmh, hz']
    conv_lhs => rw [lanes64_eta m, EXT_lanes64, lanes64_toNat]
    rw [em, Nat.shiftRight_eq_div_pow]
    simp
    omega
  have eml : ml.toNat = (m.toNat <<< 64) % 2 ^ 128 := by
    rw [hml, hz']
    conv_lhs => rw [lanes64_eta m, EXT_lanes64, lanes64_toNat]
    rw [em, Nat.shiftLeft_eq]
    simp
    omega
  have mm : m.toNat = (s.val[2]!).toNat ^^^ (s.val[0]!).toNat ^^^ (s.val[1]!).toNat := by
    rw [hm, hab, hc, ha, hb, BitVec.toNat_xor, BitVec.toNat_xor, Nat.xor_assoc]
    simp [hsl]
  rw [hr, φ_reduceNat _ _ (by rw [hi1]; exact lo.isLt), hi', hi1, hhi, hlo, BitVec.toNat_xor,
    BitVec.toNat_xor, emh, eml, mm, ha, hb]
  simp [sumVal, tot, hsl]

/-! ## The powers of `H` -/

theorem mul_call (x y : Std.U128) :
    ghash.pmull.powers_pmull.closure.Insts.CoreOpsFunctionFnPairU128U128U128.call () (x, y) ⦃ r =>
      φ r.val = φ x.val * φ y.val ⦄ := by
  unfold ghash.pmull.powers_pmull.closure.Insts.CoreOpsFunctionFnPairU128U128U128.call
  step as ⟨high, low, hh, hl⟩
  step with reduce_spec high low as ⟨r, hr⟩
  have hy : y.val < 2 ^ 128 := by scalar_tac
  have hlow : low.val < 2 ^ 128 := by scalar_tac
  rw [hr, φ_reduceNat _ _ hlow, hh, hl,
    show clmul 128 x.val y.val / 2 ^ 128 * 2 ^ 128 + clmul 128 x.val y.val % 2 ^ 128 =
      clmul 128 x.val y.val by omega, wide_clmul _ _ hy, map_mul]
  rfl

/-- `powers` holds `[H, H^2, ..., H^8]`. -/
def PowersOk (ps : Array Std.U128 8#usize) (h : F) : Prop :=
  ∀ i < 8, φ (ps.val[i]!).val = h ^ (i + 1)

theorem powers_pmull_spec (h : Std.U128) :
    ghash.pmull.powers_pmull h ⦃ ps => PowersOk ps (φ h.val) ∧ ps.val[0]! = h ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold ghash.pmull.powers_pmull
  step as ⟨o1, ho1⟩
  step with mul_call h h as ⟨i, hi⟩
  step as ⟨o2, ho2⟩
  step as ⟨i1, hi1⟩
  step with mul_call i1 h as ⟨i2, hi2⟩
  step as ⟨o3, ho3⟩
  step as ⟨i3, hi3⟩
  step with mul_call i3 i3 as ⟨i4, hi4⟩
  step as ⟨a, ha⟩
  step as ⟨i5, hi5⟩
  have hi5v : i5.val = 4 := by rw [hi5, hA]
  have e1 : i1 = i := by simp [hi1, ho2, ho1]
  have e3 : i3 = i := by simp [hi3, ho3, ho2, ho1]
  subst e1
  subst e3
  have hp : ∀ j < 4, φ (a.val[j]!).val = φ h.val ^ (j + 1) := by
    intro j hj
    interval_cases j
    · simp [ha, ho3, ho2, ho1]
    · simp [ha, ho3, ho2, ho1, hi]; ring
    · simp [ha, ho3, ho2, ho1, hi2, hi]; ring
    · simp [ha, ho3, ho2, ho1, hi4, hi]; ring
  have h0 : a.val[0]! = h := by simp [ha, ho3, ho2, ho1]
  unfold ghash.pmull.powers_pmull_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U128 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => 4 ≤ x.2.val ∧ x.2.val ≤ 8 ∧ x.1.val[0]! = h ∧
      ∀ j < x.2.val, φ (x.1.val[j]!).val = φ h.val ^ (j + 1))
  · rintro ⟨t, k⟩ ⟨hk4, hk8, ht0, ht⟩
    simp only at hk4 hk8 ht0 ht ⊢
    unfold ghash.pmull.powers_pmull_loop.body
    split
    · rename_i hlt
      have hk : k.val < 8 := by rw [← hA]; scalar_tac
      step as ⟨p3, hp3⟩
      step as ⟨j, hj⟩
      step as ⟨q, hq⟩
      step with mul_call p3 q as ⟨v, hv⟩
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [ht1, AesKey.set_getElem!_ne _ _ _ _ (by omega)]; exact ht0
      · intro m hm
        rw [ht1, AesKey.set_getElem! _ _ _ _ (by simpa using hk)]
        split
        · rename_i hmk
          rw [hv, hp3, hq, ← getElem!_pos, ← getElem!_pos, hmk]
          have h3 := ht 3 (by omega)
          have hj' := ht j.val (by omega)
          rw [hj', h3, ← pow_add]
          congr 1
          omega
        · exact ht m (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
      exact ⟨fun j hj => ht j (by omega), ht0⟩
  · exact ⟨by simp [hi5v], by simp [hi5v], h0, by simpa [hi5v] using hp⟩

/-! ## The blocks -/

theorem be64_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (be64 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      ((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat) * 256 +
        b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat := by
  rw [be64, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b7.isLt, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt b6.isLt, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt b5.isLt, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt b4.isLt, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt b3.isLt, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt b2.isLt, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt b1.isLt]
  simp only [Nat.shiftLeft_eq, show 2 ^ 8 = 256 by rfl]

/-- Octets `at_` to `at_ + 15` of `l`, as a block. -/
def octetsAt (l : List Std.U8) (at_ : Nat) : Block :=
  Vector.ofFn fun j => toU8 (l.getD (at_ + j.val) 0#u8)

@[step] theorem load_block_spec (data : Slice Std.U8) (at_ : Std.Usize)
    (h : at_.val + 16 ≤ data.length) :
    ghash.pmull.load_block data at_ ⦃ r => vi r = int (octetsAt data.val at_.val) ⦄ := by
  simp only [ghash.pmull.load_block, h, ↓reduceIte, WP.spec_ok, ld1Octets, ArmA64.vld1q_u8,
    ArmA64.vrev64q_u8, LD1_8, REV64_lanes8]
  rw [vi, elem_lanes64_0, elem_lanes64_1, int_eq]
  have hl : (octetsAt data.val at_.val).toList =
      (List.range 16).map fun j => toU8 (data.val.getD (at_.val + j) 0#u8) := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp [octetsAt]
  rw [hl]
  rw [be64_toNat, be64_toNat]
  simp only [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by rfl,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, beStep, toU8,
    UInt8.toNat_ofBitVec]
  ring

end AesGcm.Pmull
