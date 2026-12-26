import ArmA64.ChecksumIntrinsics
import ArmA64.CrcLanes
import ArmA64.Lanes

/-!
# The Adler-32 instructions lane by lane

The NEON Adler-32 kernel in inflate keeps its sums in the lanes of 128-bit registers. `lane v w e`
is lane `e` of `w` bits of `v` as a number. Each theorem here says what one intrinsic's
instruction model leaves in a lane, as arithmetic on the operands' lanes, so the kernel proof never
looks below a lane. `elem_forLoop` is the one fact about the pseudocode's loops they rest on: a
loop writing each element from that element's old value leaves element `j` as its function of
`j`'s first value.
-/

namespace ArmA64

/-- Lane `e` of `w` bits of a register, as a number. -/
def lane {N : Nat} (v : BitVec N) (w e : Nat) : Nat := (elem v e w).toNat

theorem lane_lt {N : Nat} (v : BitVec N) (w e : Nat) : lane v w e < 2 ^ w := (elem v e w).isLt

theorem elem_setElem {N : Nat} (r : BitVec N) (e j w : Nat) (v : BitVec w)
    (he : (e + 1) * w ≤ N) (hj : (j + 1) * w ≤ N) :
    elem (setElem r e w v) j w = if j = e then v else elem r j w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hjw : j * w + i < N := by rw [Nat.add_mul] at hj; omega
  simp only [elem, setElem, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_setSlice]
  by_cases hje : j = e
  · subst hje
    simp only [↓reduceIte]
    rw [if_pos ⟨by omega, by omega, hjw⟩]
    congr 1; omega
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [if_neg]
    intro ⟨h1, h2, _⟩
    rcases Nat.lt_or_gt_of_ne hje with h | h
    · have : (j + 1) * w ≤ e * w := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul] at this; omega
    · have : (e + 1) * w ≤ j * w := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul] at this; omega

/-- A loop writing element `e` from that element's old value leaves element `j` as `G j` of its
first value, below `k`, and untouched at or above `k`. -/
theorem elem_forLoop {N : Nat} (k w : Nat) (G : Nat → BitVec w → BitVec w) (init : BitVec N)
    (hk : k * w ≤ N) : ∀ j, (j + 1) * w ≤ N →
    elem (forLoop k (fun e r => setElem r e w (G e (elem r e w))) init) j w =
      if j < k then G j (elem init j w) else elem init j w := by
  induction k with
  | zero => intro j _; simp [forLoop]
  | succ k ih =>
    intro j hj
    rw [forLoop_succ, elem_setElem _ _ _ _ _ (by rw [Nat.add_mul] at hk ⊢; omega) hj,
      ih (by rw [Nat.add_mul] at hk; omega) k (by rw [Nat.add_mul] at hk ⊢; omega)]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [if_neg hjk, ih (by rw [Nat.add_mul] at hk; omega) j hj]
      by_cases h : j < k
      · simp [h, show j < k + 1 by omega]
      · simp [h, show ¬ j < k + 1 by omega]

theorem elem_forLoop_lt {N : Nat} (k w : Nat) (G : Nat → BitVec w → BitVec w) (init : BitVec N)
    (hk : k * w ≤ N) (j : Nat) (hj : j < k) :
    elem (forLoop k (fun e r => setElem r e w (G e (elem r e w))) init) j w =
      G j (elem init j w) := by
  rw [elem_forLoop k w G init hk j (by
    have : (j + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hj
    omega), if_pos hj]

theorem elem_elem {N : Nat} (x : BitVec N) (p W e w : Nat) (h : (e + 1) * w ≤ W) :
    elem (elem x p W) e w = x.extractLsb' (p * W + e * w) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [elem, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have : e * w + i < W := by rw [Nat.add_mul] at h; omega
  simp only [this, decide_true, Bool.true_and]
  congr 1; omega

theorem elem_eq {N : Nat} (x : BitVec N) (e w : Nat) : elem x e w = x.extractLsb' (e * w) w := rfl

theorem elem_zeroExtend (b : BitVec 64) (e w : Nat) (h : (e + 1) * w ≤ 64) :
    elem (ZeroExtend 128 b) e w = elem b e w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : e * w + i < 64 := by rw [Nat.add_mul] at h; omega
  simp [elem, ZeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, this,
    show e * w + i < 128 by omega]

theorem setElem_full (z v : BitVec 64) : setElem z 0 64 v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [setElem, getLsbD_setSlice, if_pos ⟨by omega, by omega, hi⟩]; simp

theorem vget_low_eq (a : BitVec 128) : vget_low a = elem a 0 64 := by
  have h1 : DUPScalar 64 0 a = ZeroExtend 128 (elem a 0 64) := by
    unfold DUPScalar
    simp only []
    rw [show forLoop 1 (fun e result => setElem result e 64 (elem a 0 64)) (Zeros 64) =
      setElem (Zeros 64) 0 64 (elem a 0 64) from rfl, setElem_full]
  rw [vget_low, h1, elem_zeroExtend _ _ _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [elem, BitVec.getLsbD_extractLsb', hi]

theorem elem_vget_low (a : BitVec 128) (e w : Nat) (h : (e + 1) * w ≤ 64) :
    elem (vget_low a) e w = elem a e w := by
  rw [vget_low_eq, elem_elem _ _ _ _ _ h, elem_eq]; simp

theorem elem_ZeroExtend_vget_low (a : BitVec 128) (e w : Nat) (h : (e + 1) * w ≤ 64) :
    elem (ZeroExtend 128 (vget_low a)) e w = elem a e w := by
  rw [elem_zeroExtend _ _ _ h, elem_vget_low _ _ _ h]

theorem Vpart_elem (m : BitVec 128) (part e w : Nat) (h : (e + 1) * w ≤ 64) (hw : 0 < w)
    (q : Nat) (hq : q * w = part * 64 + e * w) :
    elem (Vpart m part) e w = elem m q w := by
  rw [Vpart, elem_elem _ _ _ _ _ h, elem_eq, hq]

/-! ## Each instruction's lanes -/

theorem lane_vaddq_u32 (a b : BitVec 128) (e : Nat) (he : e < 4) :
    lane (vaddq_u32 a b) 32 e = (lane a 32 e + lane b 32 e) % 2 ^ 32 := by
  unfold lane vaddq_u32 ADD
  rw [elem_forLoop_lt 4 32 (fun e _ => elem a e 32 + elem b e 32) _ (by omega) e he]
  simp [BitVec.toNat_add]

theorem lane_vpaddlq_u8 (a : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vpaddlq_u8 a) 16 e = lane a 8 (2 * e) + lane a 8 (2 * e + 1) := by
  unfold lane vpaddlq_u8 UADDLP PairwiseLong
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [elem_forLoop_lt 8 16 (fun e _ => BitVec.ofNat 16 ((elem a (2 * e) 8).toNat +
    (elem a (2 * e + 1) 8).toNat)) _ (by omega) e he]
  have h1 := (elem a (2 * e) 8).isLt
  have h2 := (elem a (2 * e + 1) 8).isLt
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem lane_vpadalq_u8 (a b : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vpadalq_u8 a b) 16 e =
      (lane a 16 e + lane b 8 (2 * e) + lane b 8 (2 * e + 1)) % 2 ^ 16 := by
  unfold lane vpadalq_u8 UADALP PairwiseLong
  simp only [↓reduceIte, Nat.add_zero]
  rw [elem_forLoop_lt 8 16 (fun e x => x + BitVec.ofNat 16 ((elem b (2 * e) 8).toNat +
    (elem b (2 * e + 1) 8).toNat)) _ (by omega) e he]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  congr 1; omega

theorem lane_vpadalq_u16 (a b : BitVec 128) (e : Nat) (he : e < 4) :
    lane (vpadalq_u16 a b) 32 e =
      (lane a 32 e + lane b 16 (2 * e) + lane b 16 (2 * e + 1)) % 2 ^ 32 := by
  unfold lane vpadalq_u16 UADALP PairwiseLong
  simp only [↓reduceIte, Nat.add_zero]
  rw [elem_forLoop_lt 4 32 (fun e x => x + BitVec.ofNat 32 ((elem b (2 * e) 16).toNat +
    (elem b (2 * e + 1) 16).toNat)) _ (by omega) e he]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  congr 1; omega

theorem lane_vaddw_u8 (a b : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vaddw_u8 a (vget_low b)) 16 e = (lane a 16 e + lane b 8 e) % 2 ^ 16 := by
  unfold lane vaddw_u8 UADDW
  rw [elem_forLoop_lt 8 16 (fun e _ => BitVec.ofNat 16 ((elem a e 16).toNat +
    (elem (Vpart (ZeroExtend 128 (vget_low b)) 0) e 8).toNat)) _ (by omega) e he]
  rw [Vpart_elem _ 0 e 8 (by omega) (by omega) e (by omega),
    elem_ZeroExtend_vget_low _ _ _ (by omega)]
  simp

theorem lane_vaddw_high_u8 (a b : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vaddw_high_u8 a b) 16 e = (lane a 16 e + lane b 8 (8 + e)) % 2 ^ 16 := by
  unfold lane vaddw_high_u8 UADDW
  rw [elem_forLoop_lt 8 16 (fun e _ => BitVec.ofNat 16 ((elem a e 16).toNat +
    (elem (Vpart b 1) e 8).toNat)) _ (by omega) e he]
  rw [Vpart_elem _ 1 e 8 (by omega) (by omega) (8 + e) (by omega)]
  simp

theorem lane_vmovl_u8 (a : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vmovl_u8 (vget_low a)) 16 e = lane a 8 e := by
  unfold lane vmovl_u8 UXTL USHLL
  rw [elem_forLoop_lt 8 16 (fun e _ => BitVec.ofNat 16
    ((elem (Vpart (ZeroExtend 128 (vget_low a)) 0) e 8).toNat <<< 0)) _ (by omega) e he]
  rw [Vpart_elem _ 0 e 8 (by omega) (by omega) e (by omega),
    elem_ZeroExtend_vget_low _ _ _ (by omega)]
  have := (elem a e 8).isLt
  simp only [Nat.shiftLeft_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem lane_vmovl_high_u8 (a : BitVec 128) (e : Nat) (he : e < 8) :
    lane (vmovl_high_u8 a) 16 e = lane a 8 (8 + e) := by
  unfold lane vmovl_high_u8 UXTL USHLL
  rw [elem_forLoop_lt 8 16 (fun e _ => BitVec.ofNat 16 ((elem (Vpart a 1) e 8).toNat <<< 0)) _
    (by omega) e he]
  rw [Vpart_elem _ 1 e 8 (by omega) (by omega) (8 + e) (by omega)]
  have := (elem a (8 + e) 8).isLt
  simp only [Nat.shiftLeft_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem lane_vmlal_u16 (d b c : BitVec 128) (e : Nat) (he : e < 4) :
    lane (vmlal_u16 d (vget_low b) (vget_low c)) 32 e =
      (lane d 32 e + lane b 16 e * lane c 16 e) % 2 ^ 32 := by
  unfold lane vmlal_u16 UMLAL
  rw [elem_forLoop_lt 4 32 (fun e _ => elem d e 32 + BitVec.ofNat 32
    ((elem (Vpart (ZeroExtend 128 (vget_low b)) 0) e 16).toNat *
      (elem (Vpart (ZeroExtend 128 (vget_low c)) 0) e 16).toNat)) _ (by omega) e he]
  rw [Vpart_elem _ 0 e 16 (by omega) (by omega) e (by omega),
    Vpart_elem _ 0 e 16 (by omega) (by omega) e (by omega),
    elem_ZeroExtend_vget_low _ _ _ (by omega), elem_ZeroExtend_vget_low _ _ _ (by omega)]
  simp [BitVec.toNat_add]

theorem lane_vmlal_high_u16 (d b c : BitVec 128) (e : Nat) (he : e < 4) :
    lane (vmlal_high_u16 d b c) 32 e =
      (lane d 32 e + lane b 16 (4 + e) * lane c 16 (4 + e)) % 2 ^ 32 := by
  unfold lane vmlal_high_u16 UMLAL
  rw [elem_forLoop_lt 4 32 (fun e _ => elem d e 32 + BitVec.ofNat 32
    ((elem (Vpart b 1) e 16).toNat * (elem (Vpart c 1) e 16).toNat)) _ (by omega) e he]
  rw [Vpart_elem _ 1 e 16 (by omega) (by omega) (4 + e) (by omega),
    Vpart_elem _ 1 e 16 (by omega) (by omega) (4 + e) (by omega)]
  simp [BitVec.toNat_add]

theorem lane_vshlq_n_u32 (a : BitVec 128) (e : Nat) (he : e < 4) :
    lane (vshlq_n_u32 5 a) 32 e = lane a 32 e * 32 % 2 ^ 32 := by
  unfold lane vshlq_n_u32 SHL
  rw [elem_forLoop_lt 4 32 (fun e _ => LSL (elem a e 32) 5) _ (by omega) e he]
  rw [LSL_eq _ _ (by omega)]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem lane_vdupq_n_u32 (v : BitVec 32) (e : Nat) (he : e < 4) :
    lane (vdupq_n_u32 v) 32 e = v.toNat := by
  unfold lane vdupq_n_u32 DUP
  rw [elem_forLoop_lt 4 32 (fun _ _ => v) _ (by omega) e he]

theorem lane_vdupq_n_u16 (v : BitVec 16) (e : Nat) (he : e < 8) :
    lane (vdupq_n_u16 v) 16 e = v.toNat := by
  unfold lane vdupq_n_u16 DUP
  rw [elem_forLoop_lt 8 16 (fun _ _ => v) _ (by omega) e he]

theorem lane_vld1q_u8 (mem : Nat → BitVec 8) (e : Nat) (he : e < 16) :
    lane (vld1q_u8 mem) 8 e = (mem e).toNat := by
  unfold lane vld1q_u8 LD1
  rw [elem_forLoop_lt 16 8 (fun e _ => mem e) _ (by omega) e he]

theorem vaddvq_u32_toNat (a : BitVec 128) :
    (vaddvq_u32 a).toNat =
      (lane a 32 0 + lane a 32 1 + lane a 32 2 + lane a 32 3) % 2 ^ 32 := by
  unfold vaddvq_u32 ADDV lane
  simp only [ReduceAdd, elem_eq, BitVec.toNat_add, Nat.reduceMul, Nat.reducePow, Nat.mul_one,
    Nat.zero_add, Nat.zero_mul, Nat.one_mul, Nat.reduceAdd]
  omega

end ArmA64
