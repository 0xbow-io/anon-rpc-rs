/-
`carry_over_ecdsa_x86`: a theorem about the host extraction, carried to the x86_64 extraction
by `EccEcdsa.Transport`. The command has a name of its own, so that a module can import those of
other targets and packages beside it.
-/
import EccEcdsa.Transport
import EccEcdsa.X86.Funs
import Sha2Hmac.Proofs.X86

open Lean Elab Command

namespace EccEcdsa.X86.Transport

def config : EccField.Transport.Config := EccEcdsa.Transport.config `x86 `X86 `x86

elab "carry_over_ecdsa_x86 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccEcdsa.X86.Transport
