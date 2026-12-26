import AesGcm.Proofs.PolyvalPmullField
import AesGcm.Proofs.PmullSum
import AeadCiphers.Proofs.Lanes

/-!
# The PMULL POLYVAL kernel's multiplication

`src/polyval/pmull.rs` keeps a block in a register as RFC 8452 orders it: `LD1` puts octet `i` in
byte `i`, so the register's 128-bit number is the block's little-endian integer
(`load_spec`), whose field value is `rv`. `factors(h)` stores `h` and `d = h · x^-64` (`ν_swapFold`)
as two registers, `(d_0, h_1)` and `(d_1, h_0)` (`factors_spec`). `accumulate` adds the four
`PMULL` products of a block with them to a pair of sums `(rest, fold)` that stands for
`rest + fold · x^-64` (`sv`), which grows by `m · h · x^-128` (`accumulate_spec`), and `reduce`
returns that sum (`reduce_spec`). So `mul(m, h)` is RFC 8452's `dot(m, h)` (`mul_spec`), and
`powers` stores the factors of `H`, `H^2`, ... in POLYVAL's field (`powers_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Into)

namespace AesGcm.PolyvalPmull

open ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128 Aead.Spec

/-! ## Registers as numbers -/

theorem elem1_toNat (v : BitVec 128) : (elem v 1 64).toNat = v.toNat >>> 64 := by
  have h0 := (elem v 0 64).isLt
  conv_rhs => rw [Pmull.lanes64_eta v, Pmull.lanes64_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem elem0_toNat (v : BitVec 128) : (elem v 0 64).toNat = v.toNat % 2 ^ 64 := by
  have h0 := (elem v 0 64).isLt
  conv_rhs => rw [Pmull.lanes64_eta v, Pmull.lanes64_toNat]
  omega

theorem lanes_hi (a b : BitVec 64) : (lanes64 a b).toNat >>> 64 = b.toNat := by
  have := a.isLt
  rw [Pmull.lanes64_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem lanes_lo (a b : BitVec 64) : (lanes64 a b).toNat % 2 ^ 64 = a.toNat := by
  have := a.isLt
  rw [Pmull.lanes64_toNat]
  omega

/-- `vextq_u64::<1>(a, b)`: `a`'s high lane, then `b`'s low lane. -/
theorem ext_toNat (a b : BitVec 128) :
    (EXT a b (1 * 8)).toNat = (b.toNat % 2 ^ 64) * 2 ^ 64 + a.toNat >>> 64 := by
  have := EXT_lanes64 (elem a 0 64) (elem a 1 64) (elem b 0 64) (elem b 1 64)
  rw [← Pmull.lanes64_eta, ← Pmull.lanes64_eta] at this
  rw [this, Pmull.lanes64_toNat, elem0_toNat, elem1_toNat]

theorem swap64_eq (q : Nat) (hq : q < 2 ^ 128) : swap64 q = (q % 2 ^ 64) * 2 ^ 64 + q >>> 64 := by
  have hs : q >>> 64 < 2 ^ 64 := shr64_lt q hq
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

theorem swap_toNat (v : BitVec 128) : (EXT v v (1 * 8)).toNat = swap64 v.toNat := by
  rw [ext_toNat, swap64_eq _ v.isLt]

theorem ext_hi (a b : BitVec 128) : (EXT a b (1 * 8)).toNat >>> 64 = b.toNat % 2 ^ 64 := by
  have := shr64_lt a.toNat a.isLt
  rw [ext_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ext_lo (a b : BitVec 128) : (EXT a b (1 * 8)).toNat % 2 ^ 64 = a.toNat >>> 64 := by
  have := shr64_lt a.toNat a.isLt
  rw [ext_toNat]
  omega

/-- A register's field value: its number read in POLYVAL's bit order. -/
noncomputable def rv (v : BitVec 128) : F := ν v.toNat

theorem rv_xor (a b : BitVec 128) : rv (a ^^^ b) = rv a + rv b := by
  rw [rv, BitVec.toNat_xor, ν_xor]
  rfl

theorem zero_lanes : lanes64 (0#u64 : Std.U64).bv (0#u64 : Std.U64).bv = 0 := by
  simp only [lanes64]
  rfl

theorem rv_zero : rv 0 = 0 := by
  simp [rv, ν_zero]

theorem POLY_toNat : polyval.pmull.POLY.bv.toNat = foldK := by
  unfold polyval.pmull.POLY foldK
  rfl

theorem dupPOLY_lo : (lanes64 polyval.pmull.POLY.bv polyval.pmull.POLY.bv).toNat % 2 ^ 64 = foldK := by
  rw [lanes_lo, POLY_toNat]

/-! ## The products -/

theorem low_spec (a b : BitVec 128) :
    polyval.pmull.low a b ⦃ r => r.toNat = clmul 64 (a.toNat % 2 ^ 64) (b.toNat % 2 ^ 64) ⦄ := by
  unfold polyval.pmull.low
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨r, hr⟩
  rw [hr]
  show i2.val = _
  rw [hi2, ← elem0_toNat, ← elem0_toNat, ← hi, ← hi1]
  rfl

theorem high_spec (a b : BitVec 128) :
    polyval.pmull.high a b ⦃ r => r.toNat = clmul 64 (a.toNat >>> 64) (b.toNat >>> 64) ⦄ := by
  unfold polyval.pmull.high
  step as ⟨pa, hpa⟩
  step as ⟨pb, hpb⟩
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr]
  show i.val = _
  rw [hi, hpa, hpb, elem1_toNat, elem1_toNat]

/-- The pair of sums `(rest, fold)` stands for `rest + fold · x^-64`. -/
noncomputable def sv (s : BitVec 128 × BitVec 128) : F := rv s.1 + ρ ^ 64 * rv s.2

theorem reduce_spec (s : BitVec 128 × BitVec 128) :
    polyval.pmull.reduce s ⦃ out => rv out = sv s ⦄ := by
  obtain ⟨r, f⟩ := s
  unfold polyval.pmull.reduce
  step as ⟨u, hu⟩
  step as ⟨u1, hu1⟩
  step with low_spec f u1 as ⟨u2, hu2⟩
  step as ⟨fo, hfo⟩
  step as ⟨out, hout⟩
  rw [hout, rv_xor, hfo, sv, rv, rv, rv, BitVec.toNat_xor, hu, swap_toNat, hu2, hu1, dupPOLY_lo,
    ν_swapFold _ f.isLt]

/-- `p` and `q` hold the factors of a key whose multiplier is `c`: for `h = (h_0, h_1)` and
`d = h · x^-64 = (d_0, d_1)`, `p = (d_0, h_1)` and `q = (d_1, h_0)`, and `c = h · x^-128`. -/
def FactorsOf (p q : BitVec 128) (c : F) : Prop :=
  (ν (q.toNat >>> 64) + Y ^ 64 * ν (p.toNat >>> 64)) * ρ ^ 128 = c ∧
    (ν (p.toNat % 2 ^ 64) + Y ^ 64 * ν (q.toNat % 2 ^ 64)) * ρ ^ 64 = c

theorem vcopy11_spec (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vcopyq_laneq_u64 1#i32 1#i32 a b ⦃ r =>
      r = lanes64 (elem a 0 64) (elem b 1 64) ⦄ := by
  simp [core.core_arch.aarch64.neon.generated.vcopyq_laneq_u64, ArmA64.vcopyq_laneq_u64,
    ArmA64.INS64]
  bits

theorem factors_spec (h : BitVec 128) :
    polyval.pmull.factors h ⦃ pq => FactorsOf pq.1 pq.2 (rv h * ρ ^ 128) ⦄ := by
  unfold polyval.pmull.factors
  step as ⟨u, hu⟩
  step as ⟨u1, hu1⟩
  step with low_spec h u1 as ⟨u2, hu2⟩
  step as ⟨d, hd⟩
  step with vcopy11_spec d h as ⟨p, hp⟩
  step as ⟨q, hq⟩
  have hdν : ν d.toNat = ρ ^ 64 * ν h.toNat := by
    rw [hd, BitVec.toNat_xor, hu, swap_toNat, hu2, hu1, dupPOLY_lo, ν_swapFold _ h.isLt]
  have p_hi : p.toNat >>> 64 = h.toNat >>> 64 := by rw [hp, lanes_hi, elem1_toNat]
  have p_lo : p.toNat % 2 ^ 64 = d.toNat % 2 ^ 64 := by rw [hp, lanes_lo, elem0_toNat]
  have q_hi : q.toNat >>> 64 = h.toNat % 2 ^ 64 := by rw [hq, ext_hi]
  have q_lo : q.toNat % 2 ^ 64 = d.toNat >>> 64 := by rw [hq, ext_lo]
  refine ⟨?_, ?_⟩
  · rw [q_hi, p_hi, ← ν_halves _ h.isLt]
    rfl
  · rw [p_lo, q_lo, ← ν_halves _ d.isLt, hdν, rv]
    ring

theorem accumulate_spec (s : BitVec 128 × BitVec 128) (m p q : BitVec 128) (c : F)
    (hpq : FactorsOf p q c) :
    polyval.pmull.accumulate s m p q ⦃ s' => sv s' = sv s + rv m * c ⦄ := by
  obtain ⟨r, f⟩ := s
  unfold polyval.pmull.accumulate
  step with high_spec m p as ⟨u, hu⟩
  step with low_spec m q as ⟨u1, hu1⟩
  step as ⟨rest, hrest⟩
  step with low_spec m p as ⟨u2, hu2⟩
  step with high_spec m q as ⟨u3, hu3⟩
  step as ⟨fo, hfo⟩
  step as ⟨u6, hu6⟩
  step as ⟨u7, hu7⟩
  have hm := m.isLt
  have hp := p.isLt
  have hq := q.isLt
  subst hu6 hu7 hrest hfo
  simp only [sv, rv_xor]
  simp only [rv]
  rw [hu, hu1, hu2, hu3,
    ν_clmul _ _ (shr64_lt _ hm) (shr64_lt _ hp), ν_clmul _ _ (mod64_lt _) (mod64_lt _),
    ν_clmul _ _ (mod64_lt _) (mod64_lt _), ν_clmul _ _ (shr64_lt _ hm) (shr64_lt _ hq),
    ν_halves _ hm]
  obtain ⟨h1, h2⟩ := hpq
  have hUV := root_pow_mul_Y_pow 64
  generalize ν (m.toNat % 2 ^ 64) = a0 at *
  generalize ν (m.toNat >>> 64) = a1 at *
  generalize ν (p.toNat % 2 ^ 64) = P0 at *
  generalize ν (p.toNat >>> 64) = P1 at *
  generalize ν (q.toNat % 2 ^ 64) = Q0 at *
  generalize ν (q.toNat >>> 64) = Q1 at *
  linear_combination (Y ^ 64 * a1) * h1 + a0 * h2 -
    (a1 * P1 * (1 + ρ ^ 64 * Y ^ 64) + a0 * Q0 + ρ ^ 64 * a1 * Q1) * hUV

theorem zero_reg_spec :
    core.core_arch.arm_shared.neon.generated.vdupq_n_u64 0#u64 ⦃ r => r = 0 ⦄ := by
  have := Pmull.vdupq_n_u64_step 0#u64
  rw [zero_lanes] at this
  exact this

theorem sv_zero : sv (0, 0) = 0 := by
  simp [sv, rv, ν_zero]

/-- `mul(m, h)` is RFC 8452's `dot(m, h)`. -/
theorem mul_spec (m h : BitVec 128) :
    polyval.pmull.mul m h ⦃ r => rv r = rv m * (rv h * ρ ^ 128) ⦄ := by
  unfold polyval.pmull.mul
  step with factors_spec h as ⟨p, q, hpq⟩
  step with zero_reg_spec as ⟨z, hz⟩
  subst hz
  step with accumulate_spec (0, 0) m p q _ hpq as ⟨s, hs⟩
  step with reduce_spec s as ⟨r, hr⟩
  rw [hr, hs, sv_zero, zero_add]

/-! ## Loads and stores -/

/-- The block a register's bytes make, byte 0 first. -/
def regBytes (v : BitVec 128) : Vector UInt8 16 := Vector.ofFn fun i => ⟨elem v i.val 8⟩

theorem pint_digit (X : Vector UInt8 16) (k : Nat) (hk : k < 16) :
    Polyval.int X / 256 ^ k % 256 = (X[k]).toNat := by
  rw [PolyvalSpec.int_rev]
  have := Gf128.int_digit (PolyvalSpec.rev X) (15 - k) (by omega)
  rw [show 15 - (15 - k) = k by omega] at this
  rw [this]
  simp only [PolyvalSpec.rev, Vector.getElem_reverse]
  congr 2
  omega

theorem toNat_regBytes (v : BitVec 128) : Polyval.int (regBytes v) = v.toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 128
  · rw [Gf128.testBit_eq_digit (Polyval.int _) j, pint_digit _ _ (by omega)]
    simp only [regBytes, Vector.getElem_ofFn, UInt8.toNat_ofBitVec, elem,
      BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have h8 : j % 8 < 8 := Nat.mod_lt j (by norm_num)
    simp only [h8, decide_true, Bool.true_and]
    congr 1
    omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (pint_lt _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem regBytes_inj {a b : BitVec 128} (h : regBytes a = regBytes b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [← toNat_regBytes, h, toNat_regBytes]

theorem regBytes_ld1 (l : List Std.U8) (hl : l.length = 16) :
    regBytes (ld1Octets l 0) = Vector.ofFn fun i => GhashHash.toU8 (l[i.val]'(by omega)) := by
  apply Vector.ext
  intro k hk
  simp only [regBytes, Vector.getElem_ofFn, ld1Octets, ArmA64.vld1q_u8]
  rw [AeadCiphers.Lanes.elem_LD1 _ k hk]
  simp [GhashHash.toU8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < l.length by omega)]

theorem regBytes_load (a : Std.Array Std.U8 16#usize) :
    regBytes (ld1Octets a.val 0) = GhashHash.blk a := by
  rw [regBytes_ld1 _ (by simp)]
  apply Vector.ext
  intro k hk
  rw [GhashHash.blk_getElem _ _ hk]
  simp

theorem load_toNat (a : Std.Array Std.U8 16#usize) :
    (ld1Octets a.val 0).toNat = Polyval.int (GhashHash.blk a) := by
  rw [← regBytes_load, toNat_regBytes]

theorem rv_load (a : Std.Array Std.U8 16#usize) :
    rv (ld1Octets a.val 0) = fv (GhashHash.blk a) := by
  rw [rv, load_toNat]
  rfl

@[step] theorem load_spec (a : Std.Array Std.U8 16#usize) :
    polyval.pmull.load a ⦃ r => r = ld1Octets a.val 0 ⦄ := by
  simp [polyval.pmull.load]

theorem st1_zero_val (x : BitVec 128) :
    st1Into (List.replicate 16 0#u8) 0 x = st1Octets x := by
  rw [st1Into]
  simp

theorem blk_store (x : BitVec 128) (out : Std.Array Std.U8 16#usize)
    (h : out.val = st1Octets x) : GhashHash.blk out = regBytes x := by
  apply Vector.ext
  intro k hk
  rw [GhashHash.blk_getElem _ _ hk]
  simp only [h, st1Octets, regBytes, Vector.getElem_ofFn, List.getElem_map, List.getElem_range,
    GhashHash.toU8]

theorem ld1_store (x : BitVec 128) (out : Std.Array Std.U8 16#usize)
    (h : out.val = st1Octets x) : ld1Octets out.val 0 = x := by
  apply regBytes_inj
  rw [regBytes_load, blk_store x out h]

@[step] theorem store_spec (x : BitVec 128) :
    polyval.pmull.store x ⦃ out => out.val = st1Octets x ⦄ := by
  simp only [polyval.pmull.store, WP.spec_ok, Array.from_val, st1_zero_val]

end AesGcm.PolyvalPmull
