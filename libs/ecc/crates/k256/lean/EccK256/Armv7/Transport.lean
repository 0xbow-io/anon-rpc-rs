/-
`carry_over_k256_armv7`: a theorem about the host extraction, carried to the 32-bit ARM extraction
by `EccEcdsa.Transport.curve`, over ecc-field's and ecc-ecdsa's 32-bit ARM theorems. The two
extractions are the namespaces `ecc_k256` and `ecc_k256.armv7`.
-/
import EccField.Proofs.Armv7
import EccEcdsa.Proofs.Armv7
import EccK256.Armv7.Funs

open Lean Elab Command

namespace EccK256.Armv7.Transport

/-- The extractions and the hand-written externals have counterparts of their own, so nothing is
carried over from them. -/
def config : EccField.Transport.Config :=
  EccEcdsa.Transport.curve (`EccK256, `ecc_k256) `armv7 `Armv7
    [`EccK256.Types, `EccK256.Funs, `EccK256.FunsExternal]

elab "carry_over_k256_armv7 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccK256.Armv7.Transport
