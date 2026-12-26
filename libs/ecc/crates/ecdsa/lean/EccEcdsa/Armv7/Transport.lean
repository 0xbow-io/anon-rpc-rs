/-
`carry_over_ecdsa_armv7`: a theorem about the host extraction, carried to the 32-bit ARM extraction
by `EccEcdsa.Transport`. The command has a name of its own, so that a module can import those of
other targets and packages beside it.
-/
import EccEcdsa.Transport
import EccEcdsa.Armv7.Funs
import Sha2Hmac.Proofs.Armv7

open Lean Elab Command

namespace EccEcdsa.Armv7.Transport

def config : EccField.Transport.Config := EccEcdsa.Transport.config `armv7 `Armv7 `armv7

elab "carry_over_ecdsa_armv7 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccEcdsa.Armv7.Transport
