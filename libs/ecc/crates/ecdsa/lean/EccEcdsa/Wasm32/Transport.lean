/-
`carry_over_ecdsa_wasm32`: a theorem about the host extraction, carried to the wasm32 extraction
with `simd128` by `EccEcdsa.Transport`. The command has a name of its own, so that a module can
import those of other targets and packages beside it.
-/
import EccEcdsa.Transport
import EccEcdsa.Wasm32.Funs
import Sha2Hmac.Proofs.Simd128

open Lean Elab Command

namespace EccEcdsa.Wasm32.Transport

def config : EccField.Transport.Config := EccEcdsa.Transport.config `wasm32 `Wasm32 `simd128

elab "carry_over_ecdsa_wasm32 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccEcdsa.Wasm32.Transport
