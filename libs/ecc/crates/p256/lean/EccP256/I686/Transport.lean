/-
`carry_over_p256_i686`: a theorem about the host extraction, carried to the i686 extraction by
`EccEcdsa.Transport.curve`, over ecc-field's and ecc-ecdsa's i686 theorems. The two extractions are
the namespaces `ecc_p256` and `ecc_p256.i686`.
-/
import EccField.Proofs.I686
import EccEcdsa.Proofs.I686
import EccP256.I686.Funs

open Lean Elab Command

namespace EccP256.I686.Transport

/-- The extractions and the hand-written externals have counterparts of their own, so nothing is
carried over from them. -/
def config : EccField.Transport.Config :=
  EccEcdsa.Transport.curve (`EccP256, `ecc_p256) `i686 `I686
    [`EccP256.Types, `EccP256.Funs, `EccP256.FunsExternal]

elab "carry_over_p256_i686 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccP256.I686.Transport
