/-
`carry_over_rsa_armv7`: a theorem of the host's proofs, carried by `EccField.Transport` to the
32-bit ARM build's extraction (`RsaVerify.Transport.config`). The two extractions are the namespaces
`rsa_verify` and `rsa_verify.armv7`.
-/
import RsaVerify.Transport
import RsaVerify.Armv7.Funs

open Lean Elab Command

namespace RsaVerify.Armv7.Transport

elab "carry_over_rsa_armv7 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver (RsaVerify.Transport.config `armv7 `Armv7) theorems)

end RsaVerify.Armv7.Transport
