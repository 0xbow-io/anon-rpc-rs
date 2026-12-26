/-
`carry_over_p384_armv7`: a theorem about the host extraction, carried to the 32-bit ARM extraction
by `EccEcdsa.Transport.curve`, over ecc-field's and ecc-ecdsa's 32-bit ARM theorems. The two
extractions are the namespaces `ecc_p384` and `ecc_p384.armv7`.
-/
import EccField.Proofs.Armv7
import EccEcdsa.Proofs.Armv7
import EccP384.Armv7.Funs

open Lean Elab Command

namespace EccP384.Armv7.Transport

/-- The extractions and the hand-written externals have counterparts of their own, so nothing is
carried over from them. -/
def config : EccField.Transport.Config :=
  EccEcdsa.Transport.curve (`EccP384, `ecc_p384) `armv7 `Armv7
    [`EccP384.Types, `EccP384.Funs, `EccP384.FunsExternal]

elab "carry_over_p384_armv7 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccP384.Armv7.Transport
