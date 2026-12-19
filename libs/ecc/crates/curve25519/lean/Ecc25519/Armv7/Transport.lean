/-
The 32-bit ARM extraction's two sources of theorems, by `EccField.Transport`.

32-bit ARM compiles the field as wasm32 does (`field::radix25`, chosen by the pointer width) and the
scalar arithmetic as the host does (`scalar::mac` and `to_scalar`, chosen by the architecture).
So `carry_field_armv7` carries the wasm32 backend's theorems (`Ecc25519.Wasm32.Proofs`) from
`ecc_25519.wasm32` to `ecc_25519.armv7`, the code being the same, and `carry_over_armv7` then
carries the host's proofs above the field and of the scalar arithmetic over to `ecc_25519.armv7`,
with those field theorems in place of the host's, as `Ecc25519.Wasm32.Transport` does for wasm32.
ecc-field's code is its own 32-bit ARM extraction's (`ecc_field.armv7`). The x25519 and ed25519
packages carry their theorems over with `counterpart?` for this crate's names.
-/
import EccField.Proofs.Armv7
import Ecc25519.Armv7.Funs
import Ecc25519.Wasm32.Transport

open Lean Elab Command

namespace Ecc25519.Armv7.Transport

/-- The 32-bit ARM counterpart of a host name of this crate, or `none` for another crate's: the
wasm32 counterpart (`Ecc25519.Wasm32.Transport.counterpart?`), under `ecc_25519.armv7`. -/
def counterpart? (n : Name) : Option Name :=
  (Ecc25519.Wasm32.Transport.counterpart? n).map (·.replacePrefix `ecc_25519.wasm32 `ecc_25519.armv7)

/-- Whether a module has another target's or this target's code or proofs. -/
def isTargetSpecific (m : Name) : Bool :=
  m.components.any fun c => c.toString.startsWith "Wasm32" || c.toString.startsWith "Armv7"

/-- The host's proofs, carried with the field's theorems from wasm32. ecc-field's code has its 32-bit
ARM counterpart, and ecc-field's `mont`, whose dispatch reads the limb counts, is proven by hand
there (`EccField.Proofs.Armv7Words`). -/
def config : EccField.Transport.Config where
  isHost m := [`Ecc25519, `EccField].any (·.isPrefixOf m) &&
    m != `EccField.Transport && !isTargetSpecific m
  isByHand := [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types,
    `Ecc25519.Funs, `Ecc25519.Proofs.Radix51].contains
  counterpart n :=
    if let some m := counterpart? n then m
    else if (`ecc_field).isPrefixOf n then n.replacePrefix `ecc_field `ecc_field.armv7
    else if (`EccField).isPrefixOf n then n.replacePrefix `EccField `EccField.Armv7
    else n
  isTarget := (`Ecc25519.Armv7).isPrefixOf
  namespaceOf m := if (`Ecc25519).isPrefixOf m then .anonymous else `ecc_25519.armv7

/-- The wasm32 backend's theorems, carried to the same code under `ecc_25519.armv7`. The wasm32
extraction is by hand here, as the host's is above. -/
def fieldConfig : EccField.Transport.Config where
  isHost m := (`Ecc25519.Wasm32).isPrefixOf m && m != `Ecc25519.Wasm32.Transport
  isByHand := [`Ecc25519.Wasm32.Types, `Ecc25519.Wasm32.Funs, `Ecc25519.Wasm32.TypesExternal,
    `Ecc25519.Wasm32.FunsExternal].contains
  counterpart n :=
    if (`ecc_25519.wasm32).isPrefixOf n then n.replacePrefix `ecc_25519.wasm32 `ecc_25519.armv7
    else if (`ecc_field.wasm32).isPrefixOf n then n.replacePrefix `ecc_field.wasm32 `ecc_field.armv7
    else n
  isTarget := (`Ecc25519.Armv7).isPrefixOf
  namespaceOf _ := .anonymous

elab "carry_over_armv7 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

/-- The 32-bit ARM name of a wasm32 name of this crate. -/
def armv7Name (n : Name) : Name := n.replacePrefix `ecc_25519.wasm32 `ecc_25519.armv7

/-- Carries each named wasm32 declaration that is about the backend's code. One about none, such
as a limb's value or a lemma on the limbs' widths, holds as it is, and gets its 32-bit ARM name as
an alias, so that `counterpart?` finds every name under `ecc_25519.armv7`. -/
elab "carry_field_armv7 " names:ident+ : command => liftTermElabM do
  EccField.Transport.checkBindings fieldConfig
  let action : EccField.Transport.M Unit := do
    for id in names do
      let n ← realizeGlobalConstNoOverload id
      let m := armv7Name n
      unless (← EccField.Transport.visit n) == n && !(← getEnv).contains m do continue
      let info ← getConstInfo n
      let value := mkConst n (info.levelParams.map .param)
      let base : ConstantVal := ⟨m, info.levelParams, info.type⟩
      match info with
      | .thmInfo _ => addDecl (.thmDecl ⟨base, value, [m]⟩)
      | .defnInfo d =>
        addDecl (.defnDecl ⟨base, value, .abbrev, d.safety, [m]⟩)
        setReducibilityStatus m .reducible
      | _ => throwError "carry_field_armv7: {n} is neither a theorem nor a definition"
    logInfo m!"carry_field_armv7: {(← getThe EccField.Transport.State).added} declarations added"
  (action.run fieldConfig).run' {}

end Ecc25519.Armv7.Transport
