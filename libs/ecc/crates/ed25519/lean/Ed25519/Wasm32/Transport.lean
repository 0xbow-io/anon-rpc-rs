/-
`carry_over`: a theorem of the 64-bit proofs, carried to the WebAssembly extraction by
`EccField.Transport`.

The two extractions are the same definitions under the namespaces `ed25519` and `ed25519.wasm32`.
ecc-25519's names stand for that crate's WebAssembly counterparts
(`Ecc25519.Wasm32.Transport.counterpart?`), whose theorems its package proves for wasm32.
`sha512` gives sha2-hmac's SHA-512, which is another build on wasm32, and the theorems the host
proofs apply to it, which `Ed25519.Wasm32.FunsExternal` and `Ed25519.Wasm32.Proofs.Sha512` give
for wasm32's build. `Ed25519.Wasm32.Proofs.CarryOver` writes out the statements of the public
theorems.
-/
import Ecc25519.Wasm32.Transport
import Ed25519.Wasm32.Funs

open Lean Elab Command

namespace Ed25519.Wasm32.Transport

/-- sha2-hmac's SHA-512 and the theorems the host proofs apply to it. -/
def sha512 : NameMap Name :=
  (([`new, `update, `finalize].map (`sha2_hmac.sha512.Sha512 ++ ·)).map
      (fun n => (n, `ed25519.wasm32 ++ n)) ++
    [`sha512_new_spec, `sha512_update_spec, `sha512_finalize_spec].map
      (fun n => (`Sha2Hmac.C512 ++ n, `ed25519.wasm32 ++ n))).foldl
    (fun m (a, b) => m.insert a b) {}

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : EccField.Transport.Config :=
  let base := EccField.Transport.wasm32 (`Ed25519, `ed25519)
    [(`Ecc25519, `ecc_25519), (`EccField, `ecc_field)]
    [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types, `Ecc25519.Funs,
      `Ecc25519.Proofs.Radix51, `Ed25519.Types, `Ed25519.Funs]
  { base with
    isHostConst := sha512.contains
    counterpart := fun n =>
      if let some m := sha512.find? n then m
      else if (`ed25519).isPrefixOf n then
        Ecc25519.Wasm32.Transport.component (n.replacePrefix `ed25519 `ed25519.wasm32)
      else (Ecc25519.Wasm32.Transport.counterpart? n).getD (base.counterpart n) }

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end Ed25519.Wasm32.Transport
