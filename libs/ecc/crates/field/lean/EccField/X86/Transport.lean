/-
`carry_over_field_x86`: a theorem about the host extraction, carried to the x86 extraction by
`EccField.Transport`. The two extractions are the namespaces `ecc_field` and `ecc_field.x86`. The
command has a name of its own, so that a module can import this one beside the WebAssembly
`carry_over`.
-/
import EccField.Transport
import EccField.X86.Funs

open Lean Elab Command

namespace EccField.X86.Transport

/-- A module of the host extraction or its proofs: outside the transports and the other targets'
extractions and proofs. -/
def isHost (m : Name) : Bool :=
  (`EccField).isPrefixOf m && m != `EccField.Transport &&
    !m.components.any fun c => c.toString.startsWith "Wasm32" || c.toString.startsWith "X86" ||
      c.toString.startsWith "Armv7"

/-- The extraction itself has its counterpart by hand. x86_64 sets the same limb counts as the host, so
`mont` and its proofs carry over as they are. -/
def config : EccField.Transport.Config where
  isHost := isHost
  isByHand := [`EccField.Types, `EccField.Funs].contains
  counterpart n :=
    if (`ecc_field).isPrefixOf n then n.replacePrefix `ecc_field `ecc_field.x86
    else if (`EccField).isPrefixOf n then n.replacePrefix `EccField `EccField.X86
    else n
  isTarget := (`EccField.X86).isPrefixOf
  namespaceOf _ := .anonymous

elab "carry_over_field_x86 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end EccField.X86.Transport
