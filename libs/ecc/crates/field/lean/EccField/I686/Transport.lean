/-
`carry_over_i686`: a theorem about the host extraction, carried to the i686 extraction by
`EccField.Transport`. The two extractions are the namespaces `ecc_field` and `ecc_field.i686`. The
command has a name of its own, so that a module can import this one beside the WebAssembly
`carry_over`.
-/
import EccField.Transport
import EccField.I686.Funs

open Lean Elab Command

namespace EccField.I686.Transport

/-- A module of the host extraction or its proofs: outside the transports and the other targets'
extractions and proofs. -/
def isHost (m : Name) : Bool :=
  (`EccField).isPrefixOf m && m != `EccField.Transport &&
    !m.components.any fun c => c.toString.startsWith "Wasm32" || c.toString.startsWith "I686" ||
      c.toString.startsWith "Armv7" ||
      c.toString.startsWith "X86"

/-- The extraction itself and `mont`'s dispatch, which reads the limb counts `#[cfg]` sets, have
counterparts in `EccField.Proofs.I686Words`, so nothing is carried over from them. -/
def config : EccField.Transport.Config where
  isHost := isHost
  isByHand := [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont].contains
  counterpart n :=
    if (`ecc_field).isPrefixOf n then n.replacePrefix `ecc_field `ecc_field.i686
    else if (`EccField).isPrefixOf n then n.replacePrefix `EccField `EccField.I686
    else n
  isTarget := (`EccField.I686).isPrefixOf
  namespaceOf _ := .anonymous

elab "carry_over_i686 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccField.I686.Transport
