/-
`carry_over_k256_i686`: a theorem about the host extraction, carried to the i686 extraction by
`EccEcdsa.Transport.curve`, over ecc-field's and ecc-ecdsa's i686 theorems. The two extractions are
the namespaces `ecc_k256` and `ecc_k256.i686`.
-/
import EccField.Proofs.I686
import EccEcdsa.Proofs.I686
import EccK256.I686.Funs

open Lean Elab Command

namespace EccK256.I686.Transport

/-- The extractions and the hand-written externals have counterparts of their own, so nothing is
carried over from them. -/
def config : EccField.Transport.Config :=
  EccEcdsa.Transport.curve (`EccK256, `ecc_k256) `i686 `I686
    [`EccK256.Types, `EccK256.Funs, `EccK256.FunsExternal]

elab "carry_over_k256_i686 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccK256.I686.Transport
