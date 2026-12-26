import X509Verify.Proofs.Signature
import X509.Spec.Mtc.Merkle

/-!
# The arithmetic of subtrees (draft-ietf-plants-merkle-tree-certs-09 §2, §4.1, §4.5.1)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

theorem u64_lt (x : Std.U64) : x.val < 2 ^ 64 := x.hBounds

theorem lt_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  unfold bitWidth
  split
  · omega
  · exact Nat.lt_log2_self

theorem bitWidth_le {n k : Nat} (h : n < 2 ^ k) : bitWidth n ≤ k := by
  unfold bitWidth
  split
  · omega
  · rename_i hn
    have := (Nat.log2_lt hn).mpr h
    omega

theorem bit_width_spec (n : Std.U64) : mtc.bit_width n ⦃ w => w.val = bitWidth n.val ⦄ := by
  have hlog : n.val ≠ 0 → Nat.log2 n.val < 64 := fun h => (Nat.log2_lt h).mpr (u64_lt n)
  have hv : (core.num.U64.leading_zeros n).val = 64 - bitWidth n.val := by
    have hz : n.bv = 0 ↔ n.val = 0 := by rw [← BitVec.toNat_inj]; simp
    unfold core.num.U64.leading_zeros BitVec.leadingZeros bitWidth
    simp only [hz]
    show (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat, show n.bv.toNat = n.val from rfl, ← Nat.log2_eq_log_two]
    by_cases h : n.val = 0
    · simp [h]
    · have := hlog h
      simp only [h, ite_false]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hb : bitWidth n.val ≤ 64 := bitWidth_le (u64_lt n)
  unfold mtc.bit_width
  simp only [lift, bind_ok]
  rw [show core.num.U64.BITS = 64#u32 from rfl]
  step as ⟨w, hw⟩
  omega

theorem bitCeil_next (n : Nat) : n.nextPowerOfTwo = bitCeil n := by
  rw [Nat.nextPowerOfTwo_eq_iff]
  unfold bitCeil
  split
  · rename_i h
    refine ⟨h, ⟨0, rfl⟩, ?_⟩
    rintro _ _ ⟨j, rfl⟩
    exact Nat.one_le_two_pow
  · rename_i h
    have hne : n - 1 ≠ 0 := by omega
    refine ⟨?_, ⟨_, rfl⟩, ?_⟩
    · have := @Nat.lt_log2_self (n - 1); omega
    · rintro _ hk ⟨j, rfl⟩
      have : Nat.log2 (n - 1) < j := (Nat.log2_lt hne).mpr (by omega)
      exact Nat.pow_le_pow_right (by decide) this

theorem bitCeil_le {n : Nat} (h : n < 2 ^ 64) : bitCeil n ≤ 2 ^ 64 := by
  rw [← bitCeil_next]
  exact Nat.nextPowerOfTwo_le (by omega) ⟨64, rfl⟩

theorem u64_max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]

/-- **`valid_subtree` is §4.1's condition.** -/
theorem valid_subtree_spec (start stop : Std.U64) :
    mtc.valid_subtree start stop ⦃ b => b = validSubtree start.val stop.val ⦄ := by
  unfold mtc.valid_subtree validSubtree
  split
  · rename_i h
    have : ¬ start.val ≤ stop.val := by scalar_tac
    simp [WP.spec_ok, this]
  · rename_i h
    have hle : start.val ≤ stop.val := by scalar_tac
    have hs := u64_lt start
    have hc := bitCeil_le (n := stop.val - start.val) (by have := u64_lt stop; omega)
    step as ⟨i, hi⟩
    unfold mtc.bit_ceil core.num.U64.checked_next_power_of_two
    rw [show i.val = stop.val - start.val by omega, bitCeil_next, u64_max]
    split
    · rename_i hb
      simp only [bind_ok]
      refine WP.spec_mono (core.num.U64.is_multiple_of.spec _ _) ?_
      intro b hb'
      rw [Bool.eq_iff_iff, hb', show (⟨BitVec.ofNat _ (bitCeil (stop.val - start.val))⟩ : Std.U64).val =
        bitCeil (stop.val - start.val) from by
          show (BitVec.ofNat 64 _).toNat = _
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
      simp [hle]
    · rename_i hb
      have he : bitCeil (stop.val - start.val) = 2 ^ 64 := by omega
      simp only [bind_ok, WP.spec_ok, he, Nat.mod_eq_of_lt hs, hle, true_and, decide_eq_decide]
      constructor
      · rintro rfl; rfl
      · intro h; exact UScalar.eq_of_val_eq h

theorem and_not_mask (a m : Std.U64) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (a &&& ~~~ m).val = a.val - a.val % 2 ^ k := by
  have h : a.val - a.val % 2 ^ k = 2 ^ k * (a.val / 2 ^ k) := by
    have := Nat.div_add_mod a.val (2 ^ k); omega
  rw [h]
  show (a.bv &&& ~~~ m.bv).toNat = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_not, ← BitVec.testBit_toNat,
    ← BitVec.testBit_toNat, show m.bv.toNat = 2 ^ k - 1 from hm, show a.bv.toNat = a.val from rfl,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · have : k ≤ i := by omega
    simp only [this, decide_true, Bool.true_and, hi, decide_false, Bool.not_false, Bool.and_true,
      Nat.sub_add_cancel this]
    by_cases h64 : i < 64
    · simp [h64]
    · have : a.val < 2 ^ i := Nat.lt_of_lt_of_le (u64_lt a) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow this, h64]

/-- **`covering_subtrees` is §4.5.1's `find_subtrees`.** -/
theorem covering_subtrees_spec (start stop : Std.U64) :
    mtc.covering_subtrees start stop ⦃ r =>
      ((r.1.1.val, r.1.2.val), (r.2.1.val, r.2.2.val)) = coveringSubtrees start.val stop.val ⦄ := by
  unfold mtc.covering_subtrees coveringSubtrees
  simp only [lift, bind_ok]
  have hs : (core.num.U64.saturating_sub stop start).val = stop.val - start.val := by
    show (BitVec.ofNat 64 (stop.val - start.val)).toNat = _
    have := u64_lt stop
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  split
  · rename_i h
    have : stop.val - start.val ≤ 1 := by rw [← hs]; scalar_tac
    simp [WP.spec_ok, this]
  · rename_i h
    have h1 : ¬ stop.val - start.val ≤ 1 := by rw [← hs]; scalar_tac
    have h64 := u64_lt stop
    rw [ite_eq_right h1]
    have h2 : 1 < stop.val := by omega
    step as ⟨last, hlast⟩
    have hx : (start ^^^ last).val = start.val ^^^ (stop.val - 1) := by
      rw [UScalar.val_xor, hlast]
    refine WP.spec_bind (bit_width_spec _) ?_
    intro w hw
    rw [hx] at hw
    have hne : start.val ^^^ (stop.val - 1) ≠ 0 := by
      intro h0; have := Nat.xor_eq_zero_iff.mp h0; omega
    have hw1 : 1 ≤ w.val := by rw [hw]; unfold bitWidth; rw [ite_eq_right hne]; omega
    have hw2 : w.val ≤ 64 := by rw [hw, ← hx]; exact bitWidth_le (u64_lt _)
    step as ⟨split, hsplit⟩
    have shl : ∀ k : Std.U32, k.val ≤ 63 → (1#u64 <<< k : Result Std.U64) ⦃ r => r.val = 2 ^ k.val ⦄ := by
      intro k hk
      refine WP.spec_mono (U64.ShiftLeft_spec 1#u64 k (by simpa using (by omega : k.val < 64))) ?_
      intro r hr
      have : 2 ^ k.val < U64.size := by
        rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      rw [hr.1]
      simp only [Nat.shiftLeft_eq]
      rw [show (1#u64 : Std.U64).val = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt this]
    refine WP.spec_bind (shl split (by omega)) ?_
    intro i3 hi3
    have := Nat.one_le_two_pow (n := split.val)
    step as ⟨mask, hmask⟩
    have hmask' : mask.val = 2 ^ split.val - 1 := by omega
    have hsp : split.val = bitWidth (start.val ^^^ (stop.val - 1)) - 1 := by omega
    have hand : (start &&& mask).val = start.val &&& mask.val := UScalar.val_and _ _
    have hle : (start &&& mask).val ≤ mask.val := by rw [hand]; exact Nat.and_le_right
    step as ⟨i6, hi6⟩
    refine WP.spec_bind (bit_width_spec _) ?_
    intro ls hls
    have hls' : ls.val ≤ split.val := by
      rw [hls]; apply bitWidth_le; omega
    refine WP.spec_bind (shl ls (by omega)) ?_
    intro i7 hi7
    have := Nat.one_le_two_pow (n := ls.val)
    step as ⟨i8, hi8⟩
    rw [and_not_mask start i8 ls.val (by omega), and_not_mask last mask split.val hmask', hlast,
      ← hsp, hls, show i6.val = (2 ^ split.val - 1) - (start.val &&& (2 ^ split.val - 1)) by
        rw [← hmask', ← hand]; omega]
    exact ⟨rfl, rfl, rfl⟩

end X509Verify
