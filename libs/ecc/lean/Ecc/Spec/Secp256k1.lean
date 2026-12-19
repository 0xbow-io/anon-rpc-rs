import Ecc.Spec.Ecdh

/-!
# secp256k1

The domain parameters of secp256k1 from SEC 2 v2.0 §2.4.1, the Koblitz curve
`y² = x³ + 7` over `F_p` that Bitcoin and the EVM sign with, and its base field `F_p` and scalar
field `F_n`. SEC 2 gives the parameters as hexadecimal octet strings; they are integers here.
-/

namespace Ecc.Spec.Secp256k1

/-- SEC 2 v2.0 §2.4.1: `p = 2^256 − 2^32 − 2^9 − 2^8 − 2^7 − 2^6 − 2^4 − 1`. -/
def p : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f

/-- SEC 2 v2.0 §2.4.1: the order `n` of `G`, a prime. -/
def n : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

/-- SEC 2 v2.0 §2.4.1: `a = 0`. -/
def a : Nat := 0

/-- SEC 2 v2.0 §2.4.1: `b = 7`. -/
def b : Nat := 7

/-- SEC 2 v2.0 §2.4.1: `G_x`, from the uncompressed form of `G`. -/
def gx : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

/-- SEC 2 v2.0 §2.4.1: `G_y`, from the uncompressed form of `G`. -/
def gy : Nat := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

/-- The secp256k1 domain parameters `T = (p, a, b, G, n, h)` with cofactor `h = 1`
(SEC 2 v2.0 §2.4.1). -/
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

/-- The base field `F_p` of secp256k1. -/
abbrev Fp := Ecc.Spec.Fp p

/-- The scalar field `F_n` of secp256k1. -/
abbrev Fn := Ecc.Spec.Fp n

end Ecc.Spec.Secp256k1
