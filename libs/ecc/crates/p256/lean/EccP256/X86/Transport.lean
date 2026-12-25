/-
`carry_over_p256_x86`: a theorem about the host extraction, carried to the x86_64 extraction
by `EccEcdsa.Transport.curve`, over ecc-field's and ecc-ecdsa's x86_64 theorems. The two
extractions are the namespaces `ecc_p256` and `ecc_p256.x86`.
-/
import EccField.Proofs.X86
import EccEcdsa.Proofs.X86
import EccP256.X86.Funs

open Lean Elab Command

namespace EccP256.X86.Transport

/-- The extractions and the hand-written externals have counterparts of their own, so nothing is
carried over from them. -/
def config : EccField.Transport.Config :=
  EccEcdsa.Transport.curve (`EccP256, `ecc_p256) `x86 `X86
    [`EccP256.Types, `EccP256.Funs, `EccP256.FunsExternal]

elab "carry_over_p256_x86 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccP256.X86.Transport
