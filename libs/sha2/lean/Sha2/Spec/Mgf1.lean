import Sha2.Spec.Hmac

/-!
# MGF1 (RFC 8017 appendix B.2.1)

`Hash` is `H.hash` and `hLen` is `H.L`. FIPS 205's SHA-2 parameter sets use MGF1 with SHA-256 and
SHA-512 (FIPS 205 section 11.2).
-/

namespace Sha2.Spec

/-- `I2OSP(x, xLen)` (RFC 8017 section 4.1). Step 1: if `x ≥ 256^xLen`, output "integer too
large" (`none`) and stop. Step 2: write `x = x_{xLen-1} 256^{xLen-1} + … + x_1 256 + x_0` with
`0 ≤ x_i < 256`. Step 3: the octet `X_i` has the value `x_{xLen-i}` for `1 ≤ i ≤ xLen`, so the
first octet is the most significant. Step 4: output `X_1 X_2 … X_xLen`. -/
def i2osp (x xLen : Nat) : Option ByteArray :=
  if x ≥ 256 ^ xLen then none
  else some ⟨Array.ofFn (n := xLen) fun i => UInt8.ofNat (x / 256 ^ (xLen - 1 - i.val) % 256)⟩

/-- `MGF1(mgfSeed, maskLen)` (RFC 8017 appendix B.2.1). Step 1: if `maskLen > 2^32 hLen`, output
"mask too long" (`none`) and stop. Step 2: `T` is the empty octet string. Step 3: for `counter`
from 0 to `⌈maskLen / hLen⌉ - 1`, (A) `C = I2OSP(counter, 4)` and (B) `T = T || Hash(mgfSeed || C)`.
Step 4: output the leading `maskLen` octets of `T`. -/
def mgf1 (H : HashFunction) (mgfSeed : ByteArray) (maskLen : Nat) : Option ByteArray := do
  if maskLen > 2 ^ 32 * H.L then none
  let T ← (List.range ((maskLen + H.L - 1) / H.L)).foldlM
    (fun T counter => do
      let C ← i2osp counter 4
      pure (T ++ H.hash (mgfSeed ++ C)))
    ByteArray.empty
  pure (T.extract 0 maskLen)

end Sha2.Spec
