import Sha2Hmac.Proofs.Portable512
import Sha2Hmac.Proofs.Arm256

/-!
# The SHA-512 instructions against the specification

`L a b` is the register holding the 64-bit words `a` and `b` in lanes 0 and 1. The kernel's pair
of rounds (`rounds2!` in `src/hw/aarch64.rs`: SHA512H, SHA512H2 and two additions) takes the state
pairs `(a, b)`, `(c, d)`, `(e, f)`, `(g, h)` to the pairs two of the specification's rounds later
(`rounds2`), and SHA512SU0 then SHA512SU1 give the next two schedule words (`schedule2`).
-/

open Sha2.Spec ArmA64

namespace Sha2Hmac.Arm512

/-- The register with the 64-bit words `a` and `b` in lanes 0 and 1. -/
def L (a b : UInt64) : BitVec 128 := lanes64 a.toBitVec b.toBitVec

/-- `ROTR^n` is ROR by `n`; `m` names `n` as the pseudocode's integer. -/
theorem rotr64_eq (x n : UInt64) (m : Nat) (hm : n.toNat = m) (h0 : 0 < m) (h : m < 64) :
    (rotr64 n x).toBitVec = ROR x.toBitVec m := by
  subst hm
  rw [ROR_eq _ _ h0 h]
  have e1 : (n.toBitVec % 64).toNat = n.toNat := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((64 - n).toBitVec % 64).toNat = 64 - n.toNat := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt64.toBitVec_sub]; omega
  simp only [rotr64, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
    BitVec.rotateRight_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', e1, e2,
    Nat.mod_eq_of_lt h]

/-- SHA512SU0's and SHA512SU1's `'0000000' :: x[63:7]` and `'000000' :: x[63:6]` are the shifts
`SHR^7` and `SHR^6`. -/
theorem shr7_eq (x : UInt64) : (0#7 ++ slice x.toBitVec 63 7) = (shr64 7 x).toBitVec := by
  have : (shr64 7 x).toBitVec = x.toBitVec >>> 7 := rfl
  rw [this]
  bits

theorem shr6_eq (x : UInt64) : (0#6 ++ slice x.toBitVec 63 6) = (shr64 6 x).toBitVec := by
  have : (shr64 6 x).toBitVec = x.toBitVec >>> 6 := rfl
  rw [this]
  bits

theorem Sigma0_eq (x : UInt64) : Sigma0_64 x.toBitVec = (Sha512.Sigma0 x).toBitVec := by
  simp only [Sigma0_64, Sha512.Sigma0, UInt64.toBitVec_xor]
  rw [rotr64_eq x 28 28 rfl (by decide) (by decide), rotr64_eq x 34 34 rfl (by decide) (by decide),
    rotr64_eq x 39 39 rfl (by decide) (by decide)]

theorem Sigma1_eq (x : UInt64) : Sigma1_64 x.toBitVec = (Sha512.Sigma1 x).toBitVec := by
  simp only [Sigma1_64, Sha512.Sigma1, UInt64.toBitVec_xor]
  rw [rotr64_eq x 14 14 rfl (by decide) (by decide), rotr64_eq x 18 18 rfl (by decide) (by decide),
    rotr64_eq x 41 41 rfl (by decide) (by decide)]

theorem sigma0_eq (x : UInt64) : sigma0_64 x.toBitVec = (Sha512.sigma0 x).toBitVec := by
  simp only [sigma0_64, Sha512.sigma0, UInt64.toBitVec_xor, shr7_eq]
  rw [rotr64_eq x 1 1 rfl (by decide) (by decide), rotr64_eq x 8 8 rfl (by decide) (by decide)]

theorem sigma1_eq (x : UInt64) : sigma1_64 x.toBitVec = (Sha512.sigma1 x).toBitVec := by
  simp only [sigma1_64, Sha512.sigma1, UInt64.toBitVec_xor, shr6_eq]
  rw [rotr64_eq x 19 19 rfl (by decide) (by decide), rotr64_eq x 61 61 rfl (by decide) (by decide)]

/-- SHA512H's choice, `(y ∧ x) ⊕ (¬y ∧ z)`, is `Ch(y, x, z)`. -/
theorem choose_eq (x y z : UInt64) :
    ((y.toBitVec &&& x.toBitVec) ^^^ (~~~y.toBitVec &&& z.toBitVec)) =
      (Sha512.Ch y x z).toBitVec := by
  simp only [Sha512.Ch, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not]

/-- `Maj` is symmetric; SHA512H2 takes `SHAmajority(c, b, a)` where the specification has
`Maj(a, b, c)`. -/
theorem maj_rev (a b c : UInt64) : Sha512.Maj c b a = Sha512.Maj a b c := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sha512.Maj, UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

/-- `SHAmajority` computes `Maj` as `(x ∧ y) ∨ ((x ∨ y) ∧ z)`. -/
theorem majority_abc (a b c : UInt64) :
    SHAmajority a.toBitVec b.toBitVec c.toBitVec = (Sha512.Maj a b c).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SHAmajority, Sha512.Maj, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

theorem vadd_L (a b c d : UInt64) : vaddq_u64 (L a b) (L c d) = L (a + c) (b + d) := by
  simp only [vaddq_u64, L, ADD64_lanes, UInt64.toBitVec_add]

theorem vext_L (a b c d : UInt64) : vextq_u64 1 (L a b) (L c d) = L b c := by
  simp only [vextq_u64, L, EXT_lanes64]

/-- Two rounds from `v`. -/
def round2 (v : Sha512.Vars) (k0 k1 w0 w1 : UInt64) : Sha512.Vars :=
  Sha512.round (Sha512.round v k0 w0) k1 w1

/-- `rounds2!`: with the message pair `L w0 w1` and constant pair `L k0 k1`, the new `gh`
register holds the new `(a, b)` and the new `cd` the new `(e, f)`; the old `ab` and `ef` are the
new `(c, d)` and `(g, h)`. -/
theorem rounds2 (v : Sha512.Vars) (k0 k1 w0 w1 : UInt64) :
    let kw := vaddq_u64 (L w0 w1) (L k0 k1)
    let sum := vaddq_u64 (vextq_u64 1 kw kw) (L v.g v.h)
    let partial_ := vsha512hq_u64 sum (vextq_u64 1 (L v.e v.f) (L v.g v.h))
      (vextq_u64 1 (L v.c v.d) (L v.e v.f))
    let r := round2 v k0 k1 w0 w1
    vsha512h2q_u64 partial_ (L v.c v.d) (L v.a v.b) = L r.a r.b ∧
      vaddq_u64 (L v.c v.d) partial_ = L r.e r.f ∧
      L v.a v.b = L r.c r.d ∧ L v.e v.f = L r.g r.h := by
  intro kw sum partial_ r
  -- The two rounds' `T1`, with the first round's new `e` and `a`.
  let v1 := Sha512.round v k0 w0
  let t0 := v.h + Sha512.Sigma1 v.e + Sha512.Ch v.e v.f v.g + k0 + w0
  let t1 := v1.h + Sha512.Sigma1 v1.e + Sha512.Ch v1.e v1.f v1.g + k1 + w1
  have he1 : t0 + v.d = v1.e := by
    simp only [v1, t0, Sha512.round]; ac_rfl
  have ht0 : Sha512.Ch v.e v.f v.g + Sha512.Sigma1 v.e + (w0 + k0 + v.h) = t0 := by
    simp only [t0]; ac_rfl
  have ht1 : Sha512.Ch v1.e v.e v.f + Sha512.Sigma1 v1.e + (w1 + k1 + v.g) = t1 := by
    simp only [t1, v1, Sha512.round]; ac_rfl
  have ha1 : Sha512.Maj v.c v.b v.a + Sha512.Sigma0 v.a + t0 = v1.a := by
    simp only [v1, t0, Sha512.round, maj_rev]; ac_rfl
  have hkw : kw = L (w0 + k0) (w1 + k1) := vadd_L _ _ _ _
  have hsum : sum = L (w1 + k1 + v.g) (w0 + k0 + v.h) := by
    simp only [sum, hkw, vext_L, vadd_L]
  have hp : partial_ = L t1 t0 := by
    simp only [partial_, hsum, vext_L]
    simp only [vsha512hq_u64, L, SHA512H_lanes]
    simp only [Sigma1_eq, choose_eq, ← UInt64.toBitVec_add, he1, ht0, ht1]
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp only [hp, vsha512h2q_u64, L, SHA512H2_lanes]
    simp only [Sigma0_eq, majority_abc, ← UInt64.toBitVec_add, ha1]
    have ha2 : Sha512.Maj v1.a v.a v.b + Sha512.Sigma0 v1.a + t1 = r.a := by
      simp only [r, round2, v1, t1, Sha512.round]; ac_rfl
    simp only [ha2]
    rfl
  · simp only [hp, vadd_L]
    have he2 : v.c + t1 = r.e := by
      simp only [r, round2, v1, t1, Sha512.round]
    have he1' : v.d + t0 = r.f := by
      simp only [r, round2, t0, Sha512.round]
    rw [he2, he1']

/-- SHA512SU0 then SHA512SU1 on the pairs at `t`, `t + 2`, `t + 8`, `t + 10` and `t + 14` give
`W_{t+16}` and `W_{t+17}`. -/
theorem schedule2 (M : Block64) (t : Nat) :
    let W := C512.sch M
    vsha512su1q_u64 (vsha512su0q_u64 (L (W t) (W (t + 1))) (L (W (t + 2)) (W (t + 3))))
        (L (W (t + 14)) (W (t + 15)))
        (vextq_u64 1 (L (W (t + 8)) (W (t + 9))) (L (W (t + 10)) (W (t + 11)))) =
      L (W (t + 16)) (W (t + 17)) := by
  intro W
  have e : ∀ j, W (t + j + 16) = Sha512.sigma1 (W (t + j + 14)) + W (t + j + 9) +
      Sha512.sigma0 (W (t + j + 1)) + W (t + j) := fun j => by
    simp only [W]
    rw [C512.sch_ge M (t + j + 16) (by omega)]
    simp only [show t + j + 16 - 2 = t + j + 14 by omega, show t + j + 16 - 7 = t + j + 9 by omega,
      show t + j + 16 - 15 = t + j + 1 by omega, show t + j + 16 - 16 = t + j by omega]
  have e0 := e 0
  have e1 := e 1
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e0 e1
  have h16 : W t + Sha512.sigma0 (W (t + 1)) + Sha512.sigma1 (W (t + 14)) + W (t + 9) =
      W (t + 16) := by
    rw [e0]; ac_rfl
  have h17 : W (t + 1) + Sha512.sigma0 (W (t + 2)) + Sha512.sigma1 (W (t + 15)) + W (t + 10) =
      W (t + 17) := by
    rw [e1]; ac_rfl
  simp only [vext_L]
  simp only [vsha512su0q_u64, vsha512su1q_u64, L, SHA512SU0_lanes, SHA512SU1_lanes]
  simp only [sigma0_eq, sigma1_eq, ← UInt64.toBitVec_add, h16, h17]

end Sha2Hmac.Arm512
