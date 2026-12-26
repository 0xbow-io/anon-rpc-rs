/-
The x86_64 extraction's theorems, by `EccField.Transport`.

x86_64 compiles the host's code: the 64-bit field (`field::radix51`, chosen by the pointer width)
and the scalar arithmetic as the host does (chosen by the architecture). So the two extractions are
the same definitions under the namespaces `ecc_25519` and `ecc_25519.x86`, but for ecc-field's DIT
guard, which is the one for a target without DIT (`component`), and `carry_over_25519_x86` carries
each host proof over. ecc-field's code is its own x86_64 extraction's (`ecc_field.x86`). The x25519
and ed25519 packages carry their theorems over with `counterpart?` for this crate's names.
-/
import EccField.Proofs.X86
import Ecc25519.X86.Funs

open Lean Elab Command

namespace Ecc25519.X86.Transport

/-- The x86_64 name of a host name of this crate: the DIT guard's module is named apart. -/
def component : Name → Name
  | .str p "dit_state" => .str (component p) "no_dit"
  | .str p s => .str (component p) s
  | .num p n => .num (component p) n
  | .anonymous => .anonymous

/-- The x86_64 counterpart of a host name of this crate, or `none` for another crate's. The host
proofs' own definitions, in the namespace `Ecc25519`, go under `ecc_25519.x86` as the wasm32 ones
do. -/
def counterpart? (n : Name) : Option Name :=
  if (`ecc_25519).isPrefixOf n then some (component (n.replacePrefix `ecc_25519 `ecc_25519.x86))
  else if (`Ecc25519).isPrefixOf n then some (n.replacePrefix `Ecc25519 `ecc_25519.x86)
  else none

/-- Whether a module has another target's or this target's code or proofs. -/
def isTargetSpecific (m : Name) : Bool :=
  m.components.any fun c => ["Wasm32", "Simd128", "Armv7", "I686", "X86"].any (c.toString.startsWith ·)

/-- The host's proofs. The extractions have counterparts by hand, and so does ecc-field's `mont`,
which its own package carries over to x86_64 (`EccField.Proofs.X86Carried`). -/
def config : EccField.Transport.Config where
  isHost m := [`Ecc25519, `EccField].any (·.isPrefixOf m) &&
    m != `EccField.Transport && !isTargetSpecific m
  isByHand := [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types,
    `Ecc25519.Funs].contains
  counterpart n :=
    if let some m := counterpart? n then m
    else if (`ecc_field).isPrefixOf n then n.replacePrefix `ecc_field `ecc_field.x86
    else if (`EccField).isPrefixOf n then n.replacePrefix `EccField `EccField.X86
    else n
  isTarget := (`Ecc25519.X86).isPrefixOf
  namespaceOf m := if (`Ecc25519).isPrefixOf m then .anonymous else `ecc_25519.x86

elab "carry_over_25519_x86 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end Ecc25519.X86.Transport
