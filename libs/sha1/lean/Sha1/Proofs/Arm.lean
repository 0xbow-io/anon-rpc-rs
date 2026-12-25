import Sha1.Proofs.Compress
import ArmA64.Sha1Lanes

/-!
# The SHA-1 instructions against the specification

The instruction models in `lean/arm-a64` (`ArmA64`) are Arm's pseudocode on bit vectors; the
specification computes on `UInt32`. `L a b c d` is the register holding the words `a` to `d` in
lanes 0 to 3, `AB v` the register of the working variables `a` to `d`, and `Wq M g` the schedule
words `W_{4g}` to `W_{4g+3}`. `SHA1C`, `SHA1P` or `SHA1M` with `W + K` in the four lanes runs
four of the specification's rounds, and `SHA1H` of `a` gives the `e` they end with (`group`).
`SHA1SU0` then `SHA1SU1` on the sixteen schedule words from `W_{4g}` gives the next four
(`schedule`).
-/

open Sha2.Spec ArmA64

namespace Sha1.Arm

/-- The register with the 32-bit words `a`, `b`, `c`, `d` in lanes 0 to 3. -/
def L (a b c d : UInt32) : BitVec 128 := lanes32 a.toBitVec b.toBitVec c.toBitVec d.toBitVec

/-- The working variables `a` to `d` as the kernel's register holds them. -/
def AB (v : Spec.Vars) : BitVec 128 := L v.a v.b v.c v.d

/-- The schedule words `W_{4g}` to `W_{4g+3}` of block `M`. -/
def Wq (M : Block32) (g : Nat) : BitVec 128 :=
  L (sch M (4 * g)) (sch M (4 * g + 1)) (sch M (4 * g + 2)) (sch M (4 * g + 3))

/-- The specification's working variables as the instructions hold them. -/
def toV (v : Spec.Vars) : Vars5 :=
  ⟨v.a.toBitVec, v.b.toBitVec, v.c.toBitVec, v.d.toBitVec, v.e.toBitVec⟩

/-- `ROTL^n` is ROL by `n`; `m` names `n` as the pseudocode's integer. -/
theorem rotl32_eq (x n : UInt32) (m : Nat) (hm : n.toNat = m) (h0 : 0 < m) (h : m < 32) :
    (Spec.rotl32 n x).toBitVec = ROL x.toBitVec m := by
  subst hm
  rw [ROL_eq _ _ h0 h]
  have e1 : (n.toBitVec % 32).toNat = n.toNat := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((32 - n).toBitVec % 32).toNat = 32 - n.toNat := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt32.toBitVec_sub]; omega
  simp only [Spec.rotl32, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft, BitVec.rotateLeft_def, BitVec.ushiftRight_eq',
    BitVec.shiftLeft_eq', e1, e2, Nat.mod_eq_of_lt h]

theorem rotl5 (x : UInt32) : (Spec.rotl32 5 x).toBitVec = ROL x.toBitVec 5 :=
  rotl32_eq x 5 5 rfl (by decide) (by decide)
theorem rotl30 (x : UInt32) : (Spec.rotl32 30 x).toBitVec = ROL x.toBitVec 30 :=
  rotl32_eq x 30 30 rfl (by decide) (by decide)
theorem rotl1 (x : UInt32) : (Spec.rotl32 1 x).toBitVec = ROL x.toBitVec 1 :=
  rotl32_eq x 1 1 rfl (by decide) (by decide)

/-- `SHAchoose` computes `Ch` as `((y ⊕ z) ∧ x) ⊕ z`. -/
theorem choose_eq (x y z : UInt32) :
    SHAchoose x.toBitVec y.toBitVec z.toBitVec = (Spec.Ch x y z).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SHAchoose, Spec.Ch, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

/-- `SHAparity` is `Parity`. -/
theorem parity_eq (x y z : UInt32) :
    SHAparity x.toBitVec y.toBitVec z.toBitVec = (Spec.Parity x y z).toBitVec := by
  simp only [SHAparity, Spec.Parity, UInt32.toBitVec_xor]

/-- `SHAmajority` computes `Maj` as `(x ∧ y) ∨ ((x ∨ y) ∧ z)`. -/
theorem majority_eq (x y z : UInt32) :
    SHAmajority x.toBitVec y.toBitVec z.toBitVec = (Spec.Maj x y z).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SHAmajority, Spec.Maj, UInt32.toBitVec_xor, UInt32.toBitVec_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

/-- The instruction function of the round group `t` is in, as the kernel's `match PART` picks
it: `SHA1C` for part 0, `SHA1M` for part 2, `SHA1P` otherwise. -/
def fOf (t : Nat) : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 :=
  if t / 20 = 0 then SHAchoose else if t / 20 = 2 then SHAmajority else SHAparity

theorem fOf_eq (t : Nat) (ht : t < 80) (x y z : UInt32) :
    fOf t x.toBitVec y.toBitVec z.toBitVec = (Spec.f t x y z).toBitVec := by
  unfold fOf Spec.f
  by_cases h0 : t ≤ 19
  · simp [show t / 20 = 0 by omega, h0, choose_eq]
  · by_cases h1 : t ≤ 39
    · simp [show t / 20 = 1 by omega, h0, h1, parity_eq]
    · by_cases h2 : t ≤ 59
      · simp [show t / 20 = 2 by omega, h0, h1, h2, majority_eq]
      · simp [show t / 20 = 3 by omega, h0, h1, h2, parity_eq]

theorem fOf_grp (g j : Nat) (hj : j < 4) : fOf (4 * g + j) = fOf (4 * g) := by
  unfold fOf
  rw [show (4 * g + j) / 20 = 4 * g / 20 by omega]

theorem K_grp (g j : Nat) (hj : j < 4) : Spec.K (4 * g + j) = Spec.K (4 * g) := by
  unfold Spec.K
  split_ifs <;> first | rfl | omega

/-- One iteration of `SHA1hash`'s loop with `wk = W_t + K_t` is the specification's round `t`. -/
theorem round_eq (t : Nat) (ht : t < 80) (v : Spec.Vars) (w : UInt32) :
    (toV v).round (fOf t) (w + Spec.K t).toBitVec = toV (Spec.round t v w) := by
  simp only [Vars5.round, toV, Spec.round, fOf_eq t ht, ← rotl5, ← rotl30,
    ← UInt32.toBitVec_add, Vars5.mk.injEq, UInt32.toBitVec_inj, and_true]
  ac_rfl

theorem vadd_L (a b c d e f g h : UInt32) :
    vaddq_u32 (L a b c d) (L e f g h) = L (a + e) (b + f) (c + g) (d + h) := by
  simp only [vaddq_u32, L, ADD32_lanes, UInt32.toBitVec_add]

theorem dup_L (k : UInt32) : vdupq_n_u32 k.toBitVec = L k k k k := by
  simp only [vdupq_n_u32, L, DUP32_lanes]

/-- The instruction of the round group `4 g` is in, on `W + K`, runs the specification's rounds
`4 g` to `4 g + 3`, and `SHA1H` of the `a` they start from is the `e` they end with. -/
theorem group (H : Spec.HashValue) (M : Block32) (g : Nat) (hg : g < 20) :
    let v := Spec.rounds (4 * g) H M
    let wk := vaddq_u32 (Wq M g) (L (Spec.K (4 * g)) (Spec.K (4 * g)) (Spec.K (4 * g))
      (Spec.K (4 * g)))
    SHA1hash (fOf (4 * g)) (AB v) v.e.toBitVec wk = AB (Spec.rounds (4 * g + 4) H M) ∧
      SHA1H v.a.toBitVec = (Spec.rounds (4 * g + 4) H M).e.toBitVec := by
  intro v wk
  have st : ∀ j, j < 4 → (toV (Spec.rounds (4 * g + j) H M)).round (fOf (4 * g))
      (sch M (4 * g + j) + Spec.K (4 * g)).toBitVec = toV (Spec.rounds (4 * g + j + 1) H M) := by
    intro j hj
    rw [← fOf_grp g j hj, ← K_grp g j hj, round_eq _ (by omega),
      rounds_succ H M (4 * g + j) (by omega)]
  have hr : (toV v).round4 (fOf (4 * g)) (sch M (4 * g) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 1) + Spec.K (4 * g)).toBitVec (sch M (4 * g + 2) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 3) + Spec.K (4 * g)).toBitVec = toV (Spec.rounds (4 * g + 4) H M) := by
    have s0 := st 0 (by decide)
    have s1 := st 1 (by decide)
    have s2 := st 2 (by decide)
    have s3 := st 3 (by decide)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at s0 s1 s2 s3
    simp only [Vars5.round4, v, s0, s1, s2, s3]
  have hw : wk = lanes32 (sch M (4 * g) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 1) + Spec.K (4 * g)).toBitVec (sch M (4 * g + 2) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 3) + Spec.K (4 * g)).toBitVec := by
    simp only [wk, Wq, vadd_L]
    rfl
  rw [hw]
  constructor
  · have := SHA1hash_lanes (fOf (4 * g)) (toV v) (sch M (4 * g) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 1) + Spec.K (4 * g)).toBitVec (sch M (4 * g + 2) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 3) + Spec.K (4 * g)).toBitVec
    rw [hr] at this
    exact this
  · have := SHA1H_round4 (fOf (4 * g)) (toV v) (sch M (4 * g) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 1) + Spec.K (4 * g)).toBitVec (sch M (4 * g + 2) + Spec.K (4 * g)).toBitVec
      (sch M (4 * g + 3) + Spec.K (4 * g)).toBitVec
    rw [hr] at this
    exact this

theorem ROL_xor (x y : BitVec 32) : ROL (x ^^^ y) 1 = ROL x 1 ^^^ ROL y 1 := by
  rw [ROL_eq _ _ (by decide) (by decide), ROL_eq _ _ (by decide) (by decide),
    ROL_eq _ _ (by decide) (by decide)]
  bits

theorem ROL2_xor (x y : BitVec 32) : ROL (x ^^^ y) 2 = ROL x 2 ^^^ ROL y 2 := by
  rw [ROL_eq _ _ (by decide) (by decide), ROL_eq _ _ (by decide) (by decide),
    ROL_eq _ _ (by decide) (by decide)]
  bits

theorem ROL_ROL (x : BitVec 32) : ROL (ROL x 1) 1 = ROL x 2 := by
  rw [ROL_eq _ _ (by decide) (by decide), ROL_eq _ _ (by decide) (by decide),
    ROL_eq _ _ (by decide) (by decide)]
  bits

/-- `SHA1SU0` then `SHA1SU1` on the sixteen words from `W_{4g}` give `W_{4g+16}` to
`W_{4g+19}`. -/
theorem schedule (M : Block32) (g : Nat) :
    vsha1su1q_u32 (vsha1su0q_u32 (Wq M g) (Wq M (g + 1)) (Wq M (g + 2))) (Wq M (g + 3)) =
      Wq M (g + 4) := by
  have e : ∀ j, sch M (4 * g + j + 16) = Spec.rotl32 1 (sch M (4 * g + j + 13) ^^^
      sch M (4 * g + j + 8) ^^^ sch M (4 * g + j + 2) ^^^ sch M (4 * g + j)) := fun j => by
    rw [sch_ge M (4 * g + j + 16) (by omega)]
    simp only [show 4 * g + j + 16 - 3 = 4 * g + j + 13 by omega,
      show 4 * g + j + 16 - 8 = 4 * g + j + 8 by omega,
      show 4 * g + j + 16 - 14 = 4 * g + j + 2 by omega,
      show 4 * g + j + 16 - 16 = 4 * g + j by omega]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e0 e1 e2 e3
  simp only [Wq, L, vsha1su0q_u32, vsha1su1q_u32, SHA1SU0_lanes, SHA1SU1_lanes,
    show 4 * (g + 1) = 4 * g + 4 by omega, show 4 * (g + 2) = 4 * g + 8 by omega,
    show 4 * (g + 3) = 4 * g + 12 by omega, show 4 * (g + 4) = 4 * g + 16 by omega,
    Nat.add_assoc, Nat.reduceAdd]
  rw [e3, e2, e1, e0]
  simp only [rotl1, UInt32.toBitVec_xor, BitVec.xor_zero, ROL_xor, ROL2_xor, ROL_ROL]
  congr 1 <;> ac_rfl

end Sha1.Arm
