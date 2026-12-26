import Sha2Hmac.Proofs.Portable256
import ArmA64.Lanes

/-!
# The SHA-256 instructions against the specification

The instruction models in `lean/arm-a64` (`ArmA64`) are Arm's pseudocode on bit vectors; the
specification (`libs/sha2/lean`) computes on `UInt32`. `L a b c d` is the register holding the
words `a` to `d` in lanes 0 to 3. Four SHA256H/SHA256H2 rounds with `K + W` in the four lanes are
four of the specification's rounds (`group4`), and SHA256SU0 then SHA256SU1 on the last sixteen
schedule words gives the next four (`schedule4`).
-/

open Sha2.Spec ArmA64

namespace Sha2Hmac.Arm256

/-- The register with the 32-bit words `a`, `b`, `c`, `d` in lanes 0 to 3. -/
def L (a b c d : UInt32) : BitVec 128 := lanes32 a.toBitVec b.toBitVec c.toBitVec d.toBitVec

/-- The specification's working variables as the instructions hold them. -/
def toV (v : Sha256.Vars) : Vars32 :=
  ⟨v.a.toBitVec, v.b.toBitVec, v.c.toBitVec, v.d.toBitVec, v.e.toBitVec, v.f.toBitVec,
    v.g.toBitVec, v.h.toBitVec⟩

/-- `ROTR^n` is ROR by `n`; `m` names `n` as the pseudocode's integer. -/
theorem rotr32_eq (x n : UInt32) (m : Nat) (hm : n.toNat = m) (h0 : 0 < m) (h : m < 32) :
    (rotr32 n x).toBitVec = ROR x.toBitVec m := by
  subst hm
  rw [ROR_eq _ _ h0 h]
  have e1 : (n.toBitVec % 32).toNat = n.toNat := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((32 - n).toBitVec % 32).toNat = 32 - n.toNat := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt32.toBitVec_sub]; omega
  simp only [rotr32, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
    BitVec.rotateRight_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', e1, e2,
    Nat.mod_eq_of_lt h]

/-- `SHR^n` is LSR by `n`. -/
theorem shr32_eq (x n : UInt32) (m : Nat) (hm : n.toNat = m) (h0 : 0 < m) (h : m < 32) :
    (shr32 n x).toBitVec = LSR x.toBitVec m := by
  subst hm
  rw [LSR_eq _ _ h0]
  have e1 : (n.toBitVec % 32).toNat = n.toNat := by
    simp [BitVec.toNat_umod]; omega
  simp only [shr32, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', e1]

theorem Sigma0_eq (x : UInt32) : SHA256hashSIGMA0 x.toBitVec = (Sha256.Sigma0 x).toBitVec := by
  simp only [SHA256hashSIGMA0, Sha256.Sigma0, UInt32.toBitVec_xor]
  rw [rotr32_eq x 2 2 rfl (by decide) (by decide), rotr32_eq x 13 13 rfl (by decide) (by decide),
    rotr32_eq x 22 22 rfl (by decide) (by decide)]

theorem Sigma1_eq (x : UInt32) : SHA256hashSIGMA1 x.toBitVec = (Sha256.Sigma1 x).toBitVec := by
  simp only [SHA256hashSIGMA1, Sha256.Sigma1, UInt32.toBitVec_xor]
  rw [rotr32_eq x 6 6 rfl (by decide) (by decide), rotr32_eq x 11 11 rfl (by decide) (by decide),
    rotr32_eq x 25 25 rfl (by decide) (by decide)]

theorem sigma0_eq (x : UInt32) : sigma0_32 x.toBitVec = (Sha256.sigma0 x).toBitVec := by
  simp only [sigma0_32, Sha256.sigma0, UInt32.toBitVec_xor]
  rw [rotr32_eq x 7 7 rfl (by decide) (by decide), rotr32_eq x 18 18 rfl (by decide) (by decide),
    shr32_eq x 3 3 rfl (by decide) (by decide)]

theorem sigma1_eq (x : UInt32) : sigma1_32 x.toBitVec = (Sha256.sigma1 x).toBitVec := by
  simp only [sigma1_32, Sha256.sigma1, UInt32.toBitVec_xor]
  rw [rotr32_eq x 17 17 rfl (by decide) (by decide), rotr32_eq x 19 19 rfl (by decide) (by decide),
    shr32_eq x 10 10 rfl (by decide) (by decide)]

/-- `SHAchoose` computes `Ch` as `((y ⊕ z) ∧ x) ⊕ z`. -/
theorem choose_eq (x y z : UInt32) :
    SHAchoose x.toBitVec y.toBitVec z.toBitVec = (Sha256.Ch x y z).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SHAchoose, Sha256.Ch, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

/-- `SHAmajority` computes `Maj` as `(x ∧ y) ∨ ((x ∨ y) ∧ z)`. -/
theorem majority_eq (x y z : UInt32) :
    SHAmajority x.toBitVec y.toBitVec z.toBitVec = (Sha256.Maj x y z).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SHAmajority, Sha256.Maj, UInt32.toBitVec_xor, UInt32.toBitVec_and,
    UInt32.toBitVec_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

/-- One iteration of `SHA256hash`'s loop with `kw = K_t + W_t` is the specification's round. -/
theorem round_eq (v : Sha256.Vars) (k w kw : UInt32) (h : kw = k + w) :
    (toV v).round kw.toBitVec = toV (Sha256.round v k w) := by
  subst h
  simp only [Vars32.round, toV, Sha256.round, Sigma0_eq, Sigma1_eq, choose_eq, majority_eq,
    ← UInt32.toBitVec_add, Vars32.mk.injEq, UInt32.toBitVec_inj, and_true, true_and]
  constructor <;> ac_rfl

/-- Four rounds from `v` with the constants `k0` to `k3` and words `w0` to `w3`. -/
def round4 (v : Sha256.Vars) (k0 k1 k2 k3 w0 w1 w2 w3 : UInt32) : Sha256.Vars :=
  Sha256.round (Sha256.round (Sha256.round (Sha256.round v k0 w0) k1 w1) k2 w2) k3 w3

theorem vadd_L (a b c d e f g h : UInt32) :
    vaddq_u32 (L a b c d) (L e f g h) = L (a + e) (b + f) (c + g) (d + h) := by
  simp only [vaddq_u32, L, ADD32_lanes, UInt32.toBitVec_add]

/-- SHA256H and SHA256H2 on `W + K` run four of the specification's rounds. -/
theorem group4 (v : Sha256.Vars) (k0 k1 k2 k3 w0 w1 w2 w3 : UInt32) :
    let wk := vaddq_u32 (L w0 w1 w2 w3) (L k0 k1 k2 k3)
    let r := round4 v k0 k1 k2 k3 w0 w1 w2 w3
    vsha256hq_u32 (L v.a v.b v.c v.d) (L v.e v.f v.g v.h) wk = L r.a r.b r.c r.d ∧
      vsha256h2q_u32 (L v.e v.f v.g v.h) (L v.a v.b v.c v.d) wk = L r.e r.f r.g r.h := by
  intro wk r
  have hr : (toV v).round4 (w0 + k0).toBitVec (w1 + k1).toBitVec (w2 + k2).toBitVec
      (w3 + k3).toBitVec = toV r := by
    simp only [Vars32.round4, r, round4,
      round_eq _ _ _ _ (UInt32.add_comm w0 k0), round_eq _ _ _ _ (UInt32.add_comm w1 k1),
      round_eq _ _ _ _ (UInt32.add_comm w2 k2), round_eq _ _ _ _ (UInt32.add_comm w3 k3)]
  have h1 := SHA256H_lanes (toV v) (w0 + k0).toBitVec (w1 + k1).toBitVec (w2 + k2).toBitVec
    (w3 + k3).toBitVec
  have h2 := SHA256H2_lanes (toV v) (w0 + k0).toBitVec (w1 + k1).toBitVec (w2 + k2).toBitVec
    (w3 + k3).toBitVec
  simp only [hr] at h1 h2
  simp only [wk, vadd_L, vsha256hq_u32, vsha256h2q_u32]
  exact ⟨h1, h2⟩

/-- SHA256SU0 then SHA256SU1 on the sixteen words from `W_t` give `W_{t+16}` to `W_{t+19}`. -/
theorem schedule4 (M : Block32) (t : Nat) :
    let W := C256.sch M
    vsha256su1q_u32
        (vsha256su0q_u32 (L (W t) (W (t + 1)) (W (t + 2)) (W (t + 3)))
          (L (W (t + 4)) (W (t + 5)) (W (t + 6)) (W (t + 7))))
        (L (W (t + 8)) (W (t + 9)) (W (t + 10)) (W (t + 11)))
        (L (W (t + 12)) (W (t + 13)) (W (t + 14)) (W (t + 15))) =
      L (W (t + 16)) (W (t + 17)) (W (t + 18)) (W (t + 19)) := by
  intro W
  have e : ∀ j, W (t + j + 16) = Sha256.sigma1 (W (t + j + 14)) + W (t + j + 9) +
      Sha256.sigma0 (W (t + j + 1)) + W (t + j) := fun j => by
    simp only [W]
    rw [C256.sch_ge M (t + j + 16) (by omega)]
    simp only [show t + j + 16 - 2 = t + j + 14 by omega, show t + j + 16 - 7 = t + j + 9 by omega,
      show t + j + 16 - 15 = t + j + 1 by omega, show t + j + 16 - 16 = t + j by omega]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e0 e1 e2 e3
  have h16 : Sha256.sigma1 (W (t + 14)) + (Sha256.sigma0 (W (t + 1)) + W t) + W (t + 9) =
      W (t + 16) := by
    rw [e0]; ac_rfl
  have h17 : Sha256.sigma1 (W (t + 15)) + (Sha256.sigma0 (W (t + 2)) + W (t + 1)) + W (t + 10) =
      W (t + 17) := by
    rw [e1]; ac_rfl
  have h18 : Sha256.sigma1 (W (t + 16)) + (Sha256.sigma0 (W (t + 3)) + W (t + 2)) + W (t + 11) =
      W (t + 18) := by
    rw [e2]; ac_rfl
  have h19 : Sha256.sigma1 (W (t + 17)) + (Sha256.sigma0 (W (t + 4)) + W (t + 3)) + W (t + 12) =
      W (t + 19) := by
    rw [e3]; ac_rfl
  simp only [vsha256su0q_u32, vsha256su1q_u32, L, SHA256SU0_lanes, SHA256SU1_lanes]
  simp only [sigma0_eq, sigma1_eq, ← UInt32.toBitVec_add, h16, h17, h18, h19]

end Sha2Hmac.Arm256
