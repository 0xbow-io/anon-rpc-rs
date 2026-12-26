/-
`carry_over_rsa_i686`: a theorem of the host's proofs, carried by `EccField.Transport` to the i686
build's extraction (`RsaVerify.Transport.config`). The two extractions are the namespaces
`rsa_verify` and `rsa_verify.i686`.
-/
import RsaVerify.Transport
import RsaVerify.I686.Funs

open Lean Elab Command

namespace RsaVerify.I686.Transport

elab "carry_over_rsa_i686 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver (RsaVerify.Transport.config `i686 `I686) theorems)

end RsaVerify.I686.Transport
