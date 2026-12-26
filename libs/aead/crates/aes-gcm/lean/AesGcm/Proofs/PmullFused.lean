import AesGcm.Proofs.PmullHash
import AesGcm.Proofs.Gf128Twist

/-!
# GHASH in the fused AES-GCM pass

The fused pass of `src/aes/armv8.rs` hashes a run of eight blocks with `run`
(`src/ghash/pmull.rs`): each block is multiplied by a twisted power of `H` (`twisted`), the four
`PMULL` products of each pair summed into three registers (`product`), and the sum folded to a
block with two `PMULL`s by `x^63 + x^62 + x^57` (`reduce_twisted`). Gf128Twist proves the algebra:
the sums stand for the 256-bit product read one place higher (`twVal`), and the fold returns its
value modulo `g`. So `run` is eight steps of SP 800-38D section 6.4's Algorithm 2 (`run_spec`).
`start` hashes the additional data with the queue of PmullHash and `finish` the length block
(`start_spec`, `finish_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Pmull

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128
  AesGcm.GhashHash Polynomial

/-! ## Registers -/

theorem elem1_toNat (v : BitVec 128) : (elem v 1 64).toNat = v.toNat >>> 64 := by
  have h0 := (elem v 0 64).isLt
  conv_rhs => rw [lanes64_eta v, lanes64_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem elem0_toNat (v : BitVec 128) : (elem v 0 64).toNat = v.toNat % 2 ^ 64 := by
  have h0 := (elem v 0 64).isLt
  conv_rhs => rw [lanes64_eta v, lanes64_toNat]
  omega

theorem elem_swap0 (v : BitVec 128) : elem (EXT v v (1 * 8)) 0 64 = elem v 1 64 := by
  conv_lhs => rw [lanes64_eta v, EXT_lanes64, elem_lanes64_0]

theorem elem_swap1 (v : BitVec 128) : elem (EXT v v (1 * 8)) 1 64 = elem v 0 64 := by
  conv_lhs => rw [lanes64_eta v, EXT_lanes64, elem_lanes64_1]

theorem swap64_eq (q : Nat) (hq : q < 2 ^ 128) : swap64 q = (q % 2 ^ 64) * 2 ^ 64 + q >>> 64 := by
  have hs : q >>> 64 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by norm_num; omega)
  rw [Nat.mul_comm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_mul_add _ hs]
  simp only [swap64, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · simp [hi, show ¬ i ≥ 64 by omega]
  · have hz : q.testBit (64 + i) = false := testBit_ge q hq _ (by omega)
    simp [hi, show i ≥ 64 by omega, hz]

/-- The register `vextq_u64::<1>(v, v)`, its halves exchanged. -/
theorem swap_toNat (v : BitVec 128) : (EXT v v (1 * 8)).toNat = swap64 v.toNat := by
  rw [swap64_eq _ v.isLt]
  conv_lhs => rw [lanes64_eta v, EXT_lanes64, lanes64_toNat]
  rw [elem0_toNat, elem1_toNat]

/-- `vi` of a register whose halves are exchanged is its number. -/
theorem vi_swap (v : BitVec 128) : vi (EXT v v (1 * 8)) = v.toNat := by
  unfold vi
  rw [elem_swap0, elem_swap1, elem1_toNat, elem0_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem zero_lanes : lanes64 (0#u64 : Std.U64).bv (0#u64 : Std.U64).bv = 0 := by
  simp only [lanes64]
  rfl

theorem ext_high_toNat (v : BitVec 128) : (EXT v 0 (1 * 8)).toNat = v.toNat >>> 64 := by
  have hz : (0 : BitVec 128) = lanes64 0 0 := by bits
  conv_lhs => rw [lanes64_eta v, hz, EXT_lanes64, lanes64_toNat]
  rw [elem1_toNat]
  simp

theorem ext_low_toNat (v : BitVec 128) : (EXT 0 v (1 * 8)).toNat = (v.toNat <<< 64) % 2 ^ 128 := by
  have hz : (0 : BitVec 128) = lanes64 0 0 := by bits
  conv_lhs => rw [lanes64_eta v, hz, EXT_lanes64, lanes64_toNat]
  rw [elem0_toNat, Nat.shiftLeft_eq, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num,
    Nat.mul_mod_mul_right]
  simp

/-! ## The three sums -/

/-- The 256-bit value of the high, low and cross sums. -/
def tot2 (hi lo cross : Nat) : Nat :=
  (hi ^^^ cross >>> 64) * 2 ^ 128 + (lo ^^^ (cross <<< 64) % 2 ^ 128)

theorem tot2_xor (a b c a' b' c' : Nat) (hb : b < 2 ^ 128) (hb' : b' < 2 ^ 128) :
    tot2 (a ^^^ a') (b ^^^ b') (c ^^^ c') = tot2 a b c ^^^ tot2 a' b' c' := by
  have hm : ∀ n : Nat, n % 2 ^ 128 < 2 ^ 128 := fun n => Nat.mod_lt _ (by norm_num)
  unfold tot2
  rw [← mul_add_xor _ _ _ _ (Nat.xor_lt_two_pow hb (hm _)) (Nat.xor_lt_two_pow hb' (hm _)),
    Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow, xor_four a,
    xor_four b]

/-- The four products of the halves make the whole product. -/
theorem tot2_product (x t : Nat) :
    tot2 (clmul 64 (x >>> 64) (t >>> 64)) (clmul 64 (x % 2 ^ 64) (t % 2 ^ 64))
      (clmul 64 (x >>> 64) (t % 2 ^ 64) ^^^ clmul 64 (x % 2 ^ 64) (t >>> 64)) = clmul 128 x t := by
  have hlo : clmul 64 (x % 2 ^ 64) (t % 2 ^ 64) < 2 ^ 128 := lt_of_lt_of_le
    (clmul_lt 64 64 _ _ (by norm_num) (Nat.mod_lt _ (by norm_num)))
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize hhi : clmul 64 (x >>> 64) (t >>> 64) = hi
  generalize hl : clmul 64 (x % 2 ^ 64) (t % 2 ^ 64) = lo at hlo
  generalize hm : clmul 64 (x >>> 64) (t % 2 ^ 64) ^^^ clmul 64 (x % 2 ^ 64) (t >>> 64) = mid
  have hc : clmul 128 x t = lo ^^^ (mid <<< 64) ^^^ (hi <<< 128) := by
    rw [clmul128_halves, hhi, hl, hm]
  have a1 : lo >>> 128 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlo
  have a2 : mid <<< 64 >>> 128 = mid >>> 64 := by
    rw [show (128 : Nat) = 64 + 64 from rfl, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
  have e1 : clmul 128 x t >>> 128 = hi ^^^ mid >>> 64 := by
    rw [hc, Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib, a1, a2,
      Nat.shiftLeft_shiftRight, Nat.zero_xor, Nat.xor_comm]
  have e2 : clmul 128 x t % 2 ^ 128 = lo ^^^ (mid <<< 64) % 2 ^ 128 := by
    rw [hc, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hlo, Nat.shiftLeft_eq hi,
      Nat.mul_mod_left, Nat.xor_zero]
  unfold tot2
  rw [← e1, ← e2, Nat.shiftRight_eq_div_pow]
  omega

/-- The field element the sums stand for: their 256-bit value read one place higher, which is
the product of the blocks and the keys the twisted keys stand for. -/
noncomputable def twVal (s : Array (BitVec 128) 3#usize) : F :=
  AdjoinRoot.mk g (wide (tot2 (s.val[0]!).toNat (s.val[1]!).toNat (s.val[2]!).toNat) * X)

theorem twVal_zero (z : BitVec 128) (hz : z = 0) : twVal (Array.repeat 3#usize z) = 0 := by
  subst hz
  have : tot2 0 0 0 = 0 := by decide
  simp [twVal, Array.repeat_val, this, wide_zero]

/-- `product` adds the product of `x` and the key whose twisted register is `t`. -/
theorem product_spec (s : Array (BitVec 128) 3#usize) (x t sw : BitVec 128)
    (hsw : sw = EXT t t (1 * 8)) (hs : (s.val[0]!).toNat < 2 ^ 127) :
    ghash.pmull.product s x t sw ⦃ r => (r.val[0]!).toNat < 2 ^ 127 ∧
      twVal r = twVal s + φ (vi x) * φ (vi t) * AdjoinRoot.root g ⦄ := by
  have hsl : s.val.length = 3 := by simp
  subst hsw
  unfold ghash.pmull.product
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨high, hhigh⟩
  step as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  step as ⟨low, hlow⟩
  step as ⟨i2, hi2⟩
  step as ⟨cross0, hc0⟩
  step as ⟨p2, hp2⟩
  step as ⟨cross1, hc1⟩
  step as ⟨a0, ha0⟩
  step as ⟨b0, hb0⟩
  step as ⟨c0, hcc0⟩
  step as ⟨s1, hs1⟩
  step as ⟨a1, ha1⟩
  step as ⟨b1, hb1⟩
  step as ⟨c1, hcc1⟩
  step as ⟨s2, hs2⟩
  step as ⟨a2, ha2⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩
  step as ⟨c2, hcc2⟩
  step as ⟨r, hr⟩
  have e : ∀ c : Std.U64, c.val = c.bv.toNat := fun _ => rfl
  have eh : high.bv.toNat = high.val := rfl
  have el : low.bv.toNat = low.val := rfl
  have ec0 : cross0.bv.toNat = cross0.val := rfl
  have ec1 : cross1.bv.toNat = cross1.val := rfl
  have v0 : high.val = clmul 64 (vi x >>> 64) (vi t >>> 64) := by
    rw [hhigh, e, e, hi, hi1, vi_shr, vi_shr]
  have v1 : low.val = clmul 64 (vi x % 2 ^ 64) (vi t % 2 ^ 64) := by
    rw [hlow, hp, hp1, vi_mod, vi_mod]
  have v2 : cross0.val = clmul 64 (vi x >>> 64) (vi t % 2 ^ 64) := by
    rw [hc0, e, e, hi, hi2, vi_shr, elem_swap0, vi_mod]
  have v3 : cross1.val = clmul 64 (vi x % 2 ^ 64) (vi t >>> 64) := by
    rw [hc1, hp, hp2, elem_swap1, vi_mod, vi_shr]
  have r0 : r.val[0]! = s.val[0]! ^^^ high.bv := by
    simp [hr, hs2, hs1, hcc0, ha0, hb0]
  have r1 : r.val[1]! = s.val[1]! ^^^ low.bv := by
    simp [hr, hs2, hs1, hcc1, ha1, hb1]
  have r2 : r.val[2]! = s.val[2]! ^^^ (cross0.bv ^^^ cross1.bv) := by
    simp [hr, hs2, hs1, hcc2, ha2, hb2, hb3, hb4]
  have hlt : high.val < 2 ^ 127 := by
    rw [v0]
    exact clmul_lt 64 64 _ _ (by norm_num) (by rw [vi_shr]; exact (elem t 0 64).isLt)
  refine ⟨?_, ?_⟩
  · rw [r0, BitVec.toNat_xor, eh]
    exact Nat.xor_lt_two_pow hs hlt
  · unfold twVal
    rw [r0, r1, r2, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_xor,
      tot2_xor _ _ _ _ _ _ (BitVec.isLt _) (BitVec.isLt _), eh, el, ec0, ec1, v0, v1, v2, v3,
      tot2_product, wide_xor, add_mul, map_add, wide_clmul _ _ (vi_lt _), map_mul, map_mul,
      AdjoinRoot.mk_X]
    rfl

/-- `reduce_twisted` folds the sums to the block of their field element. -/
theorem reduce_twisted_spec (s : Array (BitVec 128) 3#usize) (hs : (s.val[0]!).toNat < 2 ^ 127) :
    ghash.pmull.reduce_twisted s ⦃ r => φ (vi r) = twVal s ⦄ := by
  have hsl : s.val.length = 3 := by simp
  have hF : ghash.pmull.FOLD.bv.toNat = foldK := by unfold ghash.pmull.FOLD; rfl
  unfold ghash.pmull.reduce_twisted
  step as ⟨z, hz⟩
  step as ⟨fold, hfold⟩
  step as ⟨u0, hu0⟩
  step as ⟨u2, hu2⟩
  step as ⟨e2, he2⟩
  step as ⟨high, hhigh⟩
  step as ⟨u1, hu1⟩
  step as ⟨e3, he3⟩
  step as ⟨low, hlow⟩
  step as ⟨e4, he4⟩
  step as ⟨q0, hq0⟩
  step as ⟨q1, hq1⟩
  step as ⟨first, hfirst⟩
  step as ⟨f1, hf1⟩
  step as ⟨e5, he5⟩
  step as ⟨folded, hfolded⟩
  step as ⟨q2, hq2⟩
  step as ⟨second, hsecond⟩
  step as ⟨s1, hs1⟩
  step as ⟨u8, hu8⟩
  step as ⟨out, hout⟩
  step as ⟨r, hr⟩
  have hz0 : z = 0 := by rw [hz]; exact zero_lanes
  subst hz0
  have ha : u0 = s.val[0]! := by rw [hu0]; simp [getElem!_pos, hsl]
  have hb : u1 = s.val[1]! := by rw [hu1]; simp [getElem!_pos, hsl]
  have hm : u2 = s.val[2]! := by rw [hu2]; simp [getElem!_pos, hsl]
  have hb128 : u1.toNat < 2 ^ 128 := BitVec.isLt _
  have hm128 : u2.toNat < 2 ^ 128 := BitVec.isLt _
  have vh : high.toNat = u0.toNat ^^^ u2.toNat >>> 64 := by
    rw [hhigh, he2, BitVec.toNat_xor, ext_high_toNat]
  have vl : low.toNat = u1.toNat ^^^ (u2.toNat <<< 64) % 2 ^ 128 := by
    rw [hlow, he3, BitVec.toNat_xor, ext_low_toNat]
  have hhi : high.toNat < 2 ^ 127 := by
    rw [vh, ha]
    exact Nat.xor_lt_two_pow hs (by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by norm_num; omega))
  have hlo : low.toNat < 2 ^ 128 := BitVec.isLt _
  have hlo64 : low.toNat % 2 ^ 64 = u1.toNat % 2 ^ 64 := by
    rw [vl, Nat.xor_mod_two_pow, Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 64 ∣ 2 ^ 128),
      Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.xor_zero]
  have hfold1 : (elem fold 1 64).toNat = foldK := by
    rw [hfold, elem_lanes64_1, hF]
  have vfirst : first.val = fold64 low.toNat := by
    rw [hfirst, hq0, hq1, he4, elem_swap1, elem0_toNat, hfold1, clmul_foldK]
    unfold fold64
    rw [Nat.mod_mod, hlo64]
  have ef : first.bv.toNat = first.val := rfl
  have es : second.bv.toNat = second.val := rfl
  have vfolded : folded.toNat = low.toNat ^^^ swap64 (fold64 low.toNat) := by
    rw [hfolded, BitVec.toNat_xor, he5, hf1, swap_toNat, ef, vfirst]
  have vsecond : second.val = fold64 (folded.toNat >>> 64) := by
    rw [hsecond, hq2, hq1, elem1_toNat, hfold1, clmul_foldK]
  have vout : out.toNat = tredNat high.toNat low.toNat := by
    rw [hout, hu8, hs1, BitVec.toNat_xor, BitVec.toNat_xor, es, vsecond, vfolded]
    simp only [tredNat, Nat.xor_assoc]
  rw [hr, vi_swap, vout, φ_tred _ _ hlo]
  show AdjoinRoot.mk g (toPoly _) + _ = _
  rw [← map_add, ← wide_mul_X _ _ hhi hlo]
  unfold twVal tot2
  rw [← ha, ← hb, ← hm, ← vh, ← vl]

/-! ## The twisted keys -/

/-- `twist(h)` is `twistNat`. -/
@[step] theorem twist_spec (h : Std.U128) :
    ghash.pmull.twist h ⦃ r => r.val = twistNat h.val ⦄ := by
  unfold ghash.pmull.twist ghash.pmull.TWIST
  step*
  have hb : h.val >>> 127 = 0 ∨ h.val >>> 127 = 1 := by
    have hh : h.val < 2 ^ 128 := by scalar_tac
    have : h.val >>> 127 < 2 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by norm_num; omega)
    omega
  simp_all [twistNat, core.num.U128.wrapping_sub, U128.size, U128.numBits]
  rcases hb with hb | hb <;> simp [hb] <;> rfl

/-- The twisted registers of `H` to `H^8`, and each with its halves exchanged. -/
def TwistedOk (tw : ghash.pmull.Twisted) (h : F) : Prop :=
  ∀ i < 8, φ (vi (tw.h.val[i]!)) * AdjoinRoot.root g = h ^ (i + 1) ∧
    tw.swapped.val[i]! = EXT (tw.h.val[i]!) (tw.h.val[i]!) (1 * 8)

theorem twisted_spec (h : F) (ps : Array Std.U128 8#usize) (hp : PowersOk ps h) :
    ghash.pmull.twisted ps ⦃ tw => TwistedOk tw h ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold ghash.pmull.twisted ghash.pmull.twisted_loop
  step as ⟨z, hz⟩
  apply WP.spec_bind (Pₘ := fun x : Array (BitVec 128) 8#usize × Array (BitVec 128) 8#usize =>
    TwistedOk ⟨x.1, x.2⟩ h)
  · apply loop.spec_decr_nat
      (fun (x : Array (BitVec 128) 8#usize × Array (BitVec 128) 8#usize × Std.Usize) =>
        8 - x.2.2.val)
      (fun x => x.2.2.val ≤ 8 ∧ ∀ i < x.2.2.val,
        φ (vi (x.1.val[i]!)) * AdjoinRoot.root g = h ^ (i + 1) ∧
          x.2.1.val[i]! = EXT (x.1.val[i]!) (x.1.val[i]!) (1 * 8))
    · rintro ⟨a, b, k⟩ ⟨hk8, hab⟩
      replace hk8 : k.val ≤ 8 := hk8
      replace hab : ∀ i < k.val, φ (vi (a.val[i]!)) * AdjoinRoot.root g = h ^ (i + 1) ∧
          b.val[i]! = EXT (a.val[i]!) (a.val[i]!) (1 * 8) := hab
      unfold ghash.pmull.twisted_loop.body
      split
      · rename_i hlt
        have hk : k.val < 8 := by rw [← hA]; scalar_tac
        step as ⟨p, hp'⟩
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        step as ⟨a1, ha1⟩
        step as ⟨w, hw⟩
        step as ⟨b1, hb1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        rw [ha1, hb1, AesKey.set_getElem! _ _ _ _ (by simpa using hk),
          AesKey.set_getElem! _ _ _ _ (by simpa using hk)]
        split
        · rename_i hjk
          refine ⟨?_, hw⟩
          have hpv : p.val < 2 ^ 128 := by scalar_tac
          rw [hv, hu, φ_twist _ hpv, hp', ← getElem!_pos, hjk]
          exact hp k.val hk
        · exact hab j (by omega)
      · simp only [WP.spec_ok]
        have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
        intro j hj
        exact hab j (by omega)
    · exact ⟨by simp, by simp⟩
  · rintro ⟨a, b⟩ hab
    show ok _ ⦃ _ ⦄
    simp only [WP.spec_ok]
    exact hab

/-! ## A run of eight blocks -/

/-- Algorithm 2 over `n` blocks as a sum: `Y_0 · H^n + Σ X_j · H^(n - j)`. -/
theorem horner_sum (h y : F) (l : List Std.U8) (n : Nat) :
    horner h y (firstBlocks l n) =
      y * h ^ n + ∑ j ∈ Finset.range n, ψ (chunk (u8s l) j) * h ^ (n - j) := by
  induction n with
  | zero => simp [horner, firstBlocks]
  | succ n ih =>
    rw [firstBlocks_succ, ih, Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one,
      pow_succ]
    have e : ∑ j ∈ Finset.range n, ψ (chunk (u8s l) j) * h ^ (n + 1 - j) =
        (∑ j ∈ Finset.range n, ψ (chunk (u8s l) j) * h ^ (n - j)) * h := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show n + 1 - j = n - j + 1 by omega, pow_succ, mul_assoc]
    rw [e]
    ring

/-- `run` is eight steps of Algorithm 2 from `y` over `data`'s eight blocks. -/
theorem run_spec (h : F) (tw : ghash.pmull.Twisted) (htw : TwistedOk tw h) (y : BitVec 128)
    (data : Slice Std.U8) (hd : data.length = 128) :
    ghash.pmull.run tw y data ⦃ r => φ (vi r) = horner h (φ (vi y)) (firstBlocks data.val 8) ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold ghash.pmull.run
  step as ⟨i1, hi1⟩
  have hl : Slice.len data = i1 := UScalar.eq_of_val_eq (by simp [hd, hi1, hA])
  simp only [hl, massert, ↓reduceIte, bind_ok]
  step as ⟨z, hz⟩
  have hz0 : z = 0 := by rw [hz]; exact zero_lanes
  -- the loads
  apply WP.spec_bind (Pₘ := fun x : Array (BitVec 128) 8#usize =>
    ∀ k < 8, φ (vi (x.val[k]!)) = ψ (chunk (u8s data.val) k))
  · unfold ghash.pmull.run_loop0
    apply loop.spec_decr_nat
      (fun (x : Array (BitVec 128) 8#usize × Std.Usize) => 8 - x.2.val)
      (fun x => x.2.val ≤ 8 ∧ ∀ k < x.2.val, φ (vi (x.1.val[k]!)) = ψ (chunk (u8s data.val) k))
    · rintro ⟨a, k⟩ ⟨hk8, ha⟩
      simp only at hk8 ha ⊢
      unfold ghash.pmull.run_loop0.body
      split
      · rename_i hlt
        have hk : k.val < 8 := by rw [← hA]; scalar_tac
        step as ⟨o, ho⟩
        step with load_block_spec data o (by rw [ho]; omega) as ⟨v, hv⟩
        step as ⟨a1, ha1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        rw [ha1, AesKey.set_getElem! _ _ _ _ (by simpa using hk)]
        split
        · rename_i hjk
          rw [hv, ho, octetsAt_chunk _ _ k.val (by omega), ← hjk]
          rfl
        · exact ha j (by omega)
      · simp only [WP.spec_ok]
        have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
        intro j hj
        exact ha j (by omega)
    · exact ⟨by simp, by simp⟩
  rintro x hx
  -- the products of blocks 1 to 7
  apply WP.spec_bind (Pₘ := fun p : ghash.pmull.Twisted × Array (BitVec 128) 3#usize =>
    p.1 = tw ∧ (p.2.val[0]!).toNat < 2 ^ 127 ∧
      twVal p.2 + φ (vi (x.val[0]!)) * h ^ 8 =
        ∑ j ∈ Finset.range 8, φ (vi (x.val[j]!)) * h ^ (8 - j))
  · unfold ghash.pmull.run_loop1
    apply loop.spec_decr_nat
      (fun (x : Std.Usize × Array (BitVec 128) 3#usize) => 8 - x.1.val)
      (fun p => 1 ≤ p.1.val ∧ p.1.val ≤ 8 ∧ (p.2.val[0]!).toNat < 2 ^ 127 ∧
        twVal p.2 + φ (vi (x.val[0]!)) * h ^ 8 =
          ∑ j ∈ Finset.range p.1.val, φ (vi (x.val[j]!)) * h ^ (8 - j))
    · rintro ⟨k, s⟩ ⟨hk1, hk8, hs0, hs⟩
      simp only at hk1 hk8 hs0 hs ⊢
      unfold ghash.pmull.run_loop1.body
      split
      · rename_i hlt
        have hk : k.val < 8 := by rw [← hA]; scalar_tac
        step as ⟨xk, hxk⟩
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨t, ht⟩
        step as ⟨i2, hi2⟩
        step as ⟨sw, hsw⟩
        have hi1v : i1.val = 7 - k.val := by rw [hi1, hi, hA]
        have htw' := htw i1.val (by omega)
        have ht' : t = tw.h.val[i1.val]! := by rw [ht, getElem!_pos]
        have hi21 : i2 = i1 := by scalar_tac
        subst hi21
        have hsw' : sw = EXT t t (1 * 8) := by
          rw [hsw, ← getElem!_pos, htw'.2, ← ht']
        step with product_spec s xk t sw hsw' hs0 as ⟨s1, hs10, hs1⟩
        step as ⟨k1, hk1'⟩
        refine ⟨by omega, by omega, hs10, ?_, by omega⟩
        rw [hs1, show k1.val = k.val + 1 by omega, Finset.sum_range_succ, ← hs, ht', mul_assoc,
          htw'.1, hi1v, show xk = x.val[k.val]! by rw [hxk, getElem!_pos],
          show 7 - k.val + 1 = 8 - k.val by omega]
        ring
      · simp only [WP.spec_ok]
        have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
        refine ⟨trivial, hs0, ?_⟩
        rw [hs, show k.val = 8 by omega]
    · refine ⟨by simp, by simp, ?_, ?_⟩
      · simp [Array.repeat_val, hz0]
      · rw [twVal_zero z hz0]
        simp
  rintro ⟨tw1, s⟩ ⟨htw1, hs0, hs⟩
  simp only at htw1 hs0 hs
  subst htw1
  step as ⟨x0, hx0⟩
  step as ⟨u, hu⟩
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = 7 := by rw [hi2, hA]
  step as ⟨t, ht⟩
  step as ⟨sw, hsw⟩
  have htw' := htw i2.val (by omega)
  have ht' : t = tw1.h.val[i2.val]! := by rw [ht, getElem!_pos]
  have hsw' : sw = EXT t t (1 * 8) := by rw [hsw, ← getElem!_pos, htw'.2, ← ht']
  step with product_spec s u t sw hsw' hs0 as ⟨s1, hs10, hs1⟩
  step with reduce_twisted_spec s1 hs10 as ⟨r, hr⟩
  rw [hr, hs1, ht', mul_assoc, htw'.1, hi2v, hu, vi_xor, φ_xor,
    show x0 = x.val[0]! by rw [hx0, getElem!_pos], horner_sum]
  have hsum : ∀ j ∈ Finset.range 8, φ (vi (x.val[j]!)) * h ^ (8 - j) =
      ψ (chunk (u8s data.val) j) * h ^ (8 - j) := by
    intro j hj
    rw [hx j (Finset.mem_range.mp hj)]
  rw [← Finset.sum_congr rfl hsum, ← hs]
  ring

/-! ## Blocks one at a time -/

theorem absorb_fused_loop_spec (h : F) (p0 p : ghash.pmull.Pending) (ha : FactorsOk p0.h h)
    (data : Slice Std.U8) (len o : Std.Usize) (hlen : len.val = data.length)
    (hI : AbsorbInv h p0 p data o.val) :
    ghash.pmull.Pending.absorb_fused_loop p data len o ⦃ r =>
      AbsorbInv h p0 r.1 data r.2.val ∧ data.length < r.2.val + 16 ⦄ := by
  have hmax : data.length ≤ Usize.max := data.property
  unfold ghash.pmull.Pending.absorb_fused_loop
  apply loop.spec_decr_nat
    (fun (x : ghash.pmull.Pending × Std.Usize) => data.length - x.2.val)
    (fun x => AbsorbInv h p0 x.1 data x.2.val)
  · rintro ⟨p, o⟩ hI
    simp only at hI ⊢
    have hol := hI.2.2.2.1
    unfold ghash.pmull.Pending.absorb_fused_loop.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ data.length := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      step with load_block_spec data o h16 as ⟨v, hv⟩
      step with absorb_push h p0 p ha data o hI h16 v hv as ⟨p1, hp1⟩
      step as ⟨o1, ho1⟩
      refine ⟨by rw [ho1]; exact hp1, by omega⟩
    · rename_i hlt
      simp only [WP.spec_ok]
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      exact ⟨hI, by omega⟩
  · exact hI

/-- `absorb_fused` runs Algorithm 2 over `data` padded with zeros to whole blocks, one block at a
time. -/
theorem absorb_fused_spec (h : F) (p : ghash.pmull.Pending) (ha : FactorsOk p.h h)
    (hc : p.count.val < 8) (data : Slice Std.U8) :
    ghash.pmull.Pending.absorb_fused p data ⦃ r => r.h = p.h ∧ r.count.val < 8 ∧
      pval h r = horner h (pval h p) (padBlocks (u8s data.val)) ⦄ := by
  have hmax : data.length ≤ Usize.max := data.property
  have hdl : data.val.length = data.length := rfl
  have hl : (Slice.len data).val = data.length := by simp
  unfold ghash.pmull.Pending.absorb_fused
  step with absorb_fused_loop_spec h p p ha data (Slice.len data) 0#usize hl
    ⟨rfl, hc, by simp, by simp, by simp [horner, firstBlocks]⟩ as ⟨p1, o2, hI2, hlt⟩
  obtain ⟨hh, hc2, ho2, hol2, hp2⟩ := hI2
  split
  · rename_i hlt2
    have hlt2' : o2.val < data.length := by scalar_tac
    step as ⟨i4, hi4⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    step as ⟨sd, hsd, hsdl⟩
    step as ⟨s2, hs2⟩
    simp only [lift, bind_ok]
    step as ⟨v, hv⟩
    have hv' := tail_chunk data o2.val (o2.val / 16) (by omega) (by omega) (back s2)
      (by rw [hback, hs2, hsd]) v hv
    step with push_spec h p1 (by rw [hh]; exact ha) hc2 v as ⟨r, hrh, hrc, hr⟩
    refine ⟨by rw [hrh, hh], hrc, ?_⟩
    rw [hr, hp2, hv', ← firstBlocks_pad,
      show (data.val.length + 15) / 16 = o2.val / 16 + 1 by omega, firstBlocks_succ]
    rfl
  · rename_i hlt2
    have hlt2' : o2.val = data.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hh, hc2, ?_⟩
    rw [hp2, ← firstBlocks_pad, show (data.val.length + 15) / 16 = o2.val / 16 by omega]

/-- The blocks after a whole number of blocks. -/
theorem firstBlocks_drop (l : List Std.U8) (q n : Nat) :
    firstBlocks (l.drop (16 * q)) n = (List.range n).map fun i => chunk (u8s l) (q + i) := by
  unfold firstBlocks
  apply List.map_congr_left
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [chunk, Vector.getElem_ofFn, ← toU8_getD]
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_drop]
  congr 2
  ring

/-- Algorithm 2 over the first `q` blocks and then the rest, padded, is Algorithm 2 over all of
`l` padded. -/
theorem horner_drop (h y : F) (l : List Std.U8) (q : Nat) (hq : 16 * q ≤ l.length) :
    horner h (horner h y (firstBlocks l q)) (padBlocks (u8s (l.drop (16 * q)))) =
      horner h y (padBlocks (u8s l)) := by
  rw [← horner_append, ← firstBlocks_pad, ← firstBlocks_pad, firstBlocks_drop]
  congr 1
  rw [List.length_drop, show (l.length + 15) / 16 = q + (l.length - 16 * q + 15) / 16 by omega]
  simp only [firstBlocks, List.range_add, List.map_append, List.map_map]
  rfl

/-! ## The additional data and the length block -/

/-- `start` hashes the whole runs of the additional data with the twisted powers and the rest
through an empty queue. -/
theorem start_spec (h : F) (ps : Array Std.U128 8#usize) (hp : PowersOk ps h)
    (tw : ghash.pmull.Twisted) (htw : TwistedOk tw h) (aad : Slice Std.U8) :
    ghash.pmull.start ps tw aad ⦃ p => FactorsOk p.h h ∧ p.count.val = 0 ∧
      φ (vi p.y) = horner h 0 (padBlocks (u8s aad.val)) ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  have hmax : aad.length ≤ Usize.max := aad.property
  have hdl : aad.val.length = aad.length := rfl
  unfold ghash.pmull.start
  step as ⟨z, hz⟩
  have hz0 : z = 0 := by rw [hz]; exact zero_lanes
  apply WP.spec_bind (Pₘ := fun a : Array (BitVec 128 × BitVec 128) 8#usize => FactorsOk a h)
  · unfold ghash.pmull.start_loop0
    apply loop.spec_decr_nat
      (fun (x : Array (BitVec 128 × BitVec 128) 8#usize × Std.Usize) => 8 - x.2.val)
      (fun x => x.2.val ≤ 8 ∧
        ∀ i < x.2.val, IsFactor (x.1.val[i]!) ∧ φ (vi (x.1.val[i]!).1) = h ^ (i + 1))
    · rintro ⟨t, k⟩ ⟨hk8, ht⟩
      simp only at hk8 ht ⊢
      unfold ghash.pmull.start_loop0.body
      split
      · rename_i hlt
        have hk : k.val < 8 := by rw [← hA]; scalar_tac
        step as ⟨p, hp'⟩
        step as ⟨u, hu⟩
        step with factor_spec u as ⟨f, hf1, hf⟩
        step as ⟨t1, ht1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        rw [ht1, AesKey.set_getElem! _ _ _ _ (by simpa using hk)]
        split
        · rename_i hjk
          refine ⟨hf, ?_⟩
          rw [hf1, hu, hp', ← getElem!_pos, hjk]
          exact hp k.val hk
        · exact ht j (by omega)
      · simp only [WP.spec_ok]
        have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
        intro j hj
        exact ht j (by omega)
    · exact ⟨by simp, by simp⟩
  rintro a ha
  have hl : (Slice.len aad).val = aad.length := by simp
  apply WP.spec_bind (Pₘ := fun x : BitVec 128 × Std.Usize => x.2.val % 16 = 0 ∧
    x.2.val ≤ aad.length ∧ φ (vi x.1) = horner h 0 (firstBlocks aad.val (x.2.val / 16)))
  · unfold ghash.pmull.start_loop1
    apply loop.spec_decr_nat
      (fun (x : BitVec 128 × Std.Usize) => aad.length - x.2.val)
      (fun x => x.2.val % 16 = 0 ∧ x.2.val ≤ aad.length ∧
        φ (vi x.1) = horner h 0 (firstBlocks aad.val (x.2.val / 16)))
    · rintro ⟨y, o⟩ ⟨h16, hol, hy⟩
      simp only at h16 hol hy ⊢
      unfold ghash.pmull.start_loop1.body
      step as ⟨i, hi⟩
      step as ⟨R, hR⟩
      have hRv : R.val = 128 := by rw [hR, hA]
      split
      · rename_i hge
        have hge' : o.val + 128 ≤ aad.length := by
          have : R.val ≤ i.val := hge
          omega
        step as ⟨i2, hi2⟩
        step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := o, «end» := i2 } aad (by simp only [UScalar.le_equiv]; omega)
          (by simp only; omega) as ⟨s, hs, hsl⟩
        have hsl' : s.length = 128 := by rw [hsl]; omega
        step with run_spec h tw htw y s hsl' as ⟨y1, hy1⟩
        step as ⟨o1, ho1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hy1, hy, hs, hi2, hRv, ho1, hRv, show (o.val + 128) / 16 = o.val / 16 + 8 by omega]
        have e := firstBlocks_slice h 0 aad.val (o.val / 16) 8 (by omega)
        rw [show 16 * (o.val / 16) = o.val by omega, show o.val + 16 * 8 = o.val + 128 by omega]
          at e
        exact e
      · simp only [WP.spec_ok]
        exact ⟨h16, hol, hy⟩
    · refine ⟨by simp, by simp, ?_⟩
      rw [hz0]
      simp only [horner, firstBlocks]
      exact (pval_zero h a (Array.repeat 8#usize 0)).symm.trans (by simp [pval, queue]) |>.symm
  rintro ⟨y, o⟩ ⟨h16, hol, hy⟩
  simp only at h16 hol hy ⊢
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := o } aad
    (by simp only; omega) as ⟨s, hs, hsl⟩
  step with absorb_fused_spec h ⟨a, Array.repeat 8#usize z, 0#usize, y⟩ ha (by simp) s
    as ⟨p, hph, hpc, hpv⟩
  step with flush_spec h p (by rw [hph]; exact ha) (by omega) as ⟨r, hrh, hrc, hry⟩
  refine ⟨by rw [hrh, hph]; exact ha, hrc, ?_⟩
  rw [hry, hpv, hs]
  have e : pval h ⟨a, Array.repeat 8#usize z, 0#usize, y⟩ = φ (vi y) := by simp [pval, queue]
  rw [e, hy]
  have := horner_drop h 0 aad.val (o.val / 16) (by omega)
  rwa [show 16 * (o.val / 16) = o.val by omega] at this

/-- `finish` hashes the length block and returns the hash's number. -/
theorem finish_spec (h : F) (p : ghash.pmull.Pending) (ha : FactorsOk p.h h)
    (hc : p.count.val < 8) (lengths : Std.Array Std.U8 16#usize) :
    ghash.pmull.finish p lengths ⦃ r => φ r.1.val = horner h (pval h p) [blk lengths] ⦄ := by
  unfold ghash.pmull.finish
  step as ⟨sl, hsl⟩
  step with load_block_spec sl 0#usize (by rw [hsl]; simp) as ⟨v, hv⟩
  step with push_spec h p ha hc v as ⟨p2, hp2h, hp2c, hp2v⟩
  step with flush_spec h p2 (by rw [hp2h]; exact ha) (by omega) as ⟨p3, hp3h, hp3c, hp3v⟩
  have hv' := vi_block lengths v (by rw [← hsl]; exact hv)
  step as ⟨i5, hi5⟩
  simp only [lift, bind_ok]
  step as ⟨i7, hi7⟩
  step as ⟨i9, hi9⟩
  have hr := join_vi p3.y i5 i7 i9 hi5 hi7 hi9
  rw [hr, hp3v, hp2v, hv']
  simp [horner]

end AesGcm.Pmull
