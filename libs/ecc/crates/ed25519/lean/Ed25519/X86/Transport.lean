/-
`carry_over_x86`: a theorem of the host proofs, carried to the x86_64 extraction by
`EccField.Transport`.

The two extractions are the same definitions under the namespaces `ed25519` and `ed25519.x86`.
ecc-25519's names stand for that crate's x86_64 counterparts
(`Ecc25519.X86.Transport.counterpart?`), whose theorems its package proves for x86_64, all
carried from the host. ecc-field's names stand for
its own (`ecc_field.x86`). `sha512` gives sha2-hmac's SHA-512, which is another build on
x86_64, and the theorems the host proofs apply to it, which `Ed25519.X86.FunsExternal` and
`Ed25519.X86.Proofs.Sha512` give for that build. `Ed25519.X86.Proofs.CarryOver` writes out the
statements of the public theorems.
-/
import Ecc25519.X86.Transport
import Ed25519.X86.Funs

open Lean Elab Command

namespace Ed25519.X86.Transport

/-- sha2-hmac's SHA-512 and the theorems the host proofs apply to it. -/
def sha512 : NameMap Name :=
  (([`new, `update, `finalize].map (`sha2_hmac.sha512.Sha512 ++ ·)).map
      (fun n => (n, `ed25519.x86 ++ n)) ++
    [`sha512_new_spec, `sha512_update_spec, `sha512_finalize_spec].map
      (fun n => (`Sha2Hmac.C512 ++ n, `ed25519.x86 ++ n))).foldl
    (fun m (a, b) => m.insert a b) {}

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : EccField.Transport.Config where
  isHost m := [`Ed25519, `Ecc25519, `EccField].any (·.isPrefixOf m) &&
    m != `EccField.Transport && !Ecc25519.X86.Transport.isTargetSpecific m
  isHostConst := sha512.contains
  isByHand := [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `Ecc25519.Types,
    `Ecc25519.Funs, `Ed25519.Types, `Ed25519.Funs].contains
  counterpart n :=
    if let some m := sha512.find? n then m
    else if (`ed25519).isPrefixOf n then
      Ecc25519.X86.Transport.component (n.replacePrefix `ed25519 `ed25519.x86)
    else Ecc25519.X86.Transport.config.counterpart n
  isTarget := (`Ed25519.X86).isPrefixOf
  namespaceOf m := if (`Ed25519).isPrefixOf m then .anonymous else `ed25519.x86

elab "carry_over_x86 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end Ed25519.X86.Transport
