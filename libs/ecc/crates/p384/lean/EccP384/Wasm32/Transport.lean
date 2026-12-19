/-
`carry_over`: a theorem about the host extraction, carried to the WebAssembly extraction by
`EccField.Transport`. The two extractions are the namespaces `ecc_p384` and `ecc_p384.wasm32`.
-/
import EccField.Proofs.Wasm32
import EccP384.Wasm32.Funs

open Lean Elab Command

namespace EccP384.Wasm32.Transport

/-- The extractions have counterparts of their own, so nothing is carried over from them. -/
def config : EccField.Transport.Config :=
  EccField.Transport.wasm32 (`EccP384, `ecc_p384) [(`EccField, `ecc_field)]
    [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `EccP384.Types, `EccP384.Funs,
      `EccP384.FunsExternal]

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccP384.Wasm32.Transport
