import Ecc.Spec.Ecdh

/-!
# P-384

The domain parameters of curve P-384 from SP 800-186 §3.2.1.4, which FIPS 186-5 §6.1.1 approves
for ECDSA and SP 800-56A Rev. 3 for key establishment, with its base field `F_p` and scalar field
`F_n`.
-/

namespace Ecc.Spec.P384

/-- SP 800-186 §3.2.1.4: `p = 2^384 − 2^128 − 2^96 + 2^32 − 1`. -/
def p : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff

/-- SP 800-186 §3.2.1.4: the order `n` of `G`, a prime. -/
def n : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973

/-- SP 800-186 §3.2.1.4: `a = −3`, listed as `p − 3`. -/
def a : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc

/-- SP 800-186 §3.2.1.4: `b`. -/
def b : Nat := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

/-- SP 800-186 §3.2.1.4: `G_x`. -/
def gx : Nat := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7

/-- SP 800-186 §3.2.1.4: `G_y`. -/
def gy : Nat := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f

/-- The P-384 domain parameters `T = (p, a, b, G, n, h)` with cofactor `h = 1`
(SP 800-186 §3.2.1.4). -/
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

/-- The base field `F_p` of P-384. -/
abbrev Fp := Ecc.Spec.Fp p

/-- The scalar field `F_n` of P-384, the integers modulo the order of `G`. -/
abbrev Fn := Ecc.Spec.Fp n

end Ecc.Spec.P384
