/-
`carry_over_x25519_i686`: a theorem of the 64-bit proofs, carried to the i686 extraction by
`EccField.Transport`.

The two extractions are the same definitions under the namespaces `x25519` and `x25519.i686`.
ecc-25519's names stand for that crate's i686 counterparts
(`Ecc25519.I686.Transport.counterpart?`), whose theorems its package proves for i686, and
ecc-field's for its own (`ecc_field.i686`). `X25519.I686.Proofs.Backend` proves by hand the two
facts about the backend that this crate's proofs read, and `X25519.I686.Proofs.CarryOver` writes
out the statements of the public theorems.
-/
import Ecc25519.I686.Transport
import X25519.I686.Funs

open Lean Elab Command

namespace X25519.I686.Transport

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : EccField.Transport.Config where
  isHost m := [`X25519, `Ecc25519, `EccField].any (·.isPrefixOf m) &&
    m != `EccField.Transport && !Ecc25519.I686.Transport.isTargetSpecific m
  isByHand := [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types,
    `Ecc25519.Funs, `Ecc25519.Proofs.Radix51, `X25519.Types, `X25519.Funs].contains
  counterpart n :=
    if (`x25519).isPrefixOf n then
      Ecc25519.Wasm32.Transport.component (n.replacePrefix `x25519 `x25519.i686)
    else Ecc25519.I686.Transport.config.counterpart n
  isTarget := (`X25519.I686).isPrefixOf
  namespaceOf m := if (`X25519).isPrefixOf m then .anonymous else `x25519.i686

elab "carry_over_x25519_i686 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end X25519.I686.Transport
