/-
`carry_over`: a theorem about the host extraction, carried to the WebAssembly extraction by
`EccField.Transport`. The two extractions are the namespaces `ecc_k256` and `ecc_k256.wasm32`.
-/
import EccField.Proofs.Wasm32
import EccK256.Wasm32.Funs

open Lean Elab Command

namespace EccK256.Wasm32.Transport

/-- The extractions have counterparts of their own, so nothing is carried over from them. -/
def config : EccField.Transport.Config :=
  EccField.Transport.wasm32 (`EccK256, `ecc_k256) [(`EccField, `ecc_field)]
    [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `EccK256.Types, `EccK256.Funs,
      `EccK256.FunsExternal]

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccK256.Wasm32.Transport
