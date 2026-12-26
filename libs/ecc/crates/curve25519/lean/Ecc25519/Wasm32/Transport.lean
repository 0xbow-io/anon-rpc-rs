/-
`carry_over`: a theorem of the 64-bit proofs, carried to the WebAssembly extraction by
`EccField.Transport`.

Above the field the two extractions are the same definitions under the namespaces `ecc_25519` and
`ecc_25519.wasm32`. Below it the backends differ, so `representation` gives the definitions and
`component` the modules that stand for the host's, and `Ecc25519.Wasm32.Proofs` proves the
backend's theorems by hand. `Ecc25519.Wasm32.Proofs.CarryOver` writes out the statements of the
public theorems. The x25519 and ed25519 packages carry their theorems over with `counterpart?`
for this crate's names.
-/
import EccField.Proofs.Wasm32
import Ecc25519.Wasm32.Funs

open Lean Elab Command

namespace Ecc25519.Wasm32.Transport

/-- The host proofs' definitions about the representation, in `Ecc25519.Proofs.Basic`, that
`Ecc25519.Wasm32.Proofs.Basic` defines for ten limbs. -/
def representation : NameMap Name :=
  [(`limb, `limb), (`val51, `val25), (`Bounded, `Bounded), (`Carried, `Carried),
    (`Loose, `Loose), (`Repr, `Repr), (`Elem, `Elem), (`LooseElem, `LooseElem)].foldl
    (fun m (a, b) => m.insert (`Ecc25519 ++ a) (`ecc_25519.wasm32 ++ b)) {}

/-- The wasm32 module of a host module, where the two are named apart. -/
def component : Name → Name
  | .str p "radix51" => .str (component p) "radix25"
  | .str p "dit_state" => .str (component p) "no_dit"
  | .str p s => .str (component p) s
  | .num p n => .num (component p) n
  | .anonymous => .anonymous

/-- The wasm32 counterpart of a host name of this crate, or `none` for another crate's. -/
def counterpart? (n : Name) : Option Name :=
  if let some m := representation.find? n then some m
  else if (`ecc_25519).isPrefixOf n then
    some (component (n.replacePrefix `ecc_25519 `ecc_25519.wasm32))
  else if (`Ecc25519).isPrefixOf n then some (n.replacePrefix `Ecc25519 `ecc_25519.wasm32)
  else none

/-- The extractions and the proofs about the host's representation have counterparts by hand, so
nothing is carried over from them. -/
def config : EccField.Transport.Config :=
  let base := EccField.Transport.wasm32 (`Ecc25519, `ecc_25519) [(`EccField, `ecc_field)]
    [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types, `Ecc25519.Funs,
      `Ecc25519.Proofs.Radix51]
  { base with counterpart := fun n => (counterpart? n).getD (base.counterpart n) }

elab "carry_over " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end Ecc25519.Wasm32.Transport
