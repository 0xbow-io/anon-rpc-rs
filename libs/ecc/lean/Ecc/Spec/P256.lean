import Ecc.Spec.NominalGroup

/-!
# P-256

The domain parameters of curve P-256 from SP 800-186 §3.2.1.3, which FIPS 186-5 §6.1.1 approves
for ECDSA and SP 800-56A Rev. 3 for key establishment, its base field `F_p` and scalar field
`F_n`, and its nominal group from `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1
(MLKEM768-P256's `Group_T`).
-/

namespace Ecc.Spec.P256

/-- SP 800-186 §3.2.1.3: `p = 2^256 − 2^224 + 2^192 + 2^96 − 1`. -/
def p : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- SP 800-186 §3.2.1.3: the order `n` of `G`, a prime. -/
def n : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- SP 800-186 §3.2.1.3: `a = −3`, listed as `p − 3`. -/
def a : Nat := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc

/-- SP 800-186 §3.2.1.3: `b`. -/
def b : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- SP 800-186 §3.2.1.3: `G_x`. -/
def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- SP 800-186 §3.2.1.3: `G_y`. -/
def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- The P-256 domain parameters `T = (p, a, b, G, n, h)` with cofactor `h = 1`
(SP 800-186 §3.2.1.3). -/
def curve : Curve where
  p := p
  a := a
  b := b
  gx := gx
  gy := gy
  n := n
  h := 1
  p_mod_four := by decide

instance : NeZero p := ⟨by decide⟩

instance : NeZero n := ⟨by decide⟩

/-- The base field `F_p` of P-256. -/
abbrev Fp := Ecc.Spec.Fp p

/-- The scalar field `F_n` of P-256. -/
abbrev Fn := Ecc.Spec.Fp n

/-- The P-256 nominal group of `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1, with its group
constants `Nseed = 128`, `Nscalar = 32`, `Nelem = 65` and `Nss = 32`. `Nseed` is larger than
`Nscalar` because P-256's order is far enough below `2^256` that `RandomScalar` rejects a 32-octet
window with probability about `2^−32` (§3.1.1). -/
def nominalGroup : NominalGroup := NominalGroup.ofCurve curve 128

end Ecc.Spec.P256
