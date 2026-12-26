/-
`carry_over`: a theorem about the host extraction, carried to the WebAssembly extraction by
`EccField.Transport`. The two extractions are the namespaces `ecc_field` and `ecc_field.wasm32`.
-/
import EccField.Transport
import EccField.Wasm32.Funs

open Lean Elab Command

namespace EccField.Wasm32.Transport

/-- The extraction itself and the proofs of the code that `#[cfg]` selects have counterparts in
`EccField.Proofs.Wasm32Words`, so nothing is carried over from them. -/
def config : EccField.Transport.Config :=
  EccField.Transport.wasm32 (`EccField, `ecc_field) []
    [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont]

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccField.Wasm32.Transport
