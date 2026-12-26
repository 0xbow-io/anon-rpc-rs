/-
`carry_over`: a theorem about the host extraction, carried to the WebAssembly extraction by
`EccEcdsa.Transport.curve`, over ecc-field's and ecc-ecdsa's WebAssembly theorems. The two
extractions are the namespaces `ecc_p384` and `ecc_p384.wasm32`.
-/
import EccField.Proofs.Wasm32
import EccEcdsa.Proofs.Wasm32
import EccP384.Wasm32.Funs

open Lean Elab Command

namespace EccP384.Wasm32.Transport

/-- The extractions and the hand-written externals have counterparts of their own, so nothing is
carried over from them. -/
def config : EccField.Transport.Config :=
  EccEcdsa.Transport.curve (`EccP384, `ecc_p384) `wasm32 `Wasm32
    [`EccP384.Types, `EccP384.Funs, `EccP384.FunsExternal]

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccP384.Wasm32.Transport
