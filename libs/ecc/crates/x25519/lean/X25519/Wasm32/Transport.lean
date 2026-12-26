/-
`carry_over`: a theorem of the 64-bit proofs, carried to the WebAssembly extraction by
`EccField.Transport`.

The two extractions are the same definitions under the namespaces `x25519` and `x25519.wasm32`.
ecc-25519's names stand for that crate's WebAssembly counterparts
(`Ecc25519.Wasm32.Transport.counterpart?`), whose theorems its package proves for wasm32.
`X25519.Wasm32.Proofs.Backend` proves by hand the two facts about the backend that this crate's
proofs read, and `X25519.Wasm32.Proofs.CarryOver` writes out the statements of the public
theorems.
-/
import Ecc25519.Wasm32.Transport
import X25519.Wasm32.Funs

open Lean Elab Command

namespace X25519.Wasm32.Transport

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : EccField.Transport.Config :=
  let base := EccField.Transport.wasm32 (`X25519, `x25519)
    [(`Ecc25519, `ecc_25519), (`EccField, `ecc_field)]
    [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types, `Ecc25519.Funs,
      `Ecc25519.Proofs.Radix51, `X25519.Types, `X25519.Funs]
  { base with
    counterpart := fun n =>
      if (`x25519).isPrefixOf n then
        Ecc25519.Wasm32.Transport.component (n.replacePrefix `x25519 `x25519.wasm32)
      else (Ecc25519.Wasm32.Transport.counterpart? n).getD (base.counterpart n) }

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end X25519.Wasm32.Transport
