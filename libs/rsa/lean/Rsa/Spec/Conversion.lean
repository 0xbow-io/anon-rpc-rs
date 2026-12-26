import Sha2

/-!
# Data conversion primitives (RFC 8017 section 4)

I2OSP is the SHA-2 library's `Sha2.Spec.i2osp`, transcribed there from section 4.1 for MGF1
(appendix B.2.1); this package uses that definition so MGF1 and RSA share one I2OSP.
-/

namespace Rsa.Spec

/-- `I2OSP(x, xLen)` (section 4.1): `none` is "integer too large" (`x ≥ 256^xLen`), otherwise the
`xLen` octets of `x`, most significant first. -/
abbrev i2osp (x xLen : Nat) : Option ByteArray := Sha2.Spec.i2osp x xLen

/-- `OS2IP(X)` (section 4.2). Step 1: `X_1 X_2 … X_xLen` are the octets of `X` from first to
last, and `x_{xLen-i}` is the integer value of `X_i`. Step 2:
`x = x_{xLen-1} 256^{xLen-1} + x_{xLen-2} 256^{xLen-2} + … + x_1 256 + x_0`, computed here in
Horner form from the first octet. Step 3: output `x`. -/
def os2ip (X : ByteArray) : Nat := X.foldl (fun x b => x * 256 + b.toNat) 0

end Rsa.Spec
