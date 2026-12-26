/-
`carry_over_ecdsa_i686`: a theorem about the host extraction, carried to the i686 extraction by
`EccEcdsa.Transport`. The command has a name of its own, so that a module can import those of other
targets and packages beside it.
-/
import EccEcdsa.Transport
import EccEcdsa.I686.Funs
import Sha2Hmac.Proofs.I686

open Lean Elab Command

namespace EccEcdsa.I686.Transport

def config : EccField.Transport.Config := EccEcdsa.Transport.config `i686 `I686 `i686

elab "carry_over_ecdsa_i686 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccEcdsa.I686.Transport
