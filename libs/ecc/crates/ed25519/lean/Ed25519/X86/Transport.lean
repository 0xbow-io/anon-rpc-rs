/-
`carry_over_x86`: a theorem of the host's proofs, carried to the x86_64 extraction by
`EccField.Transport`.

The two extractions are the same definitions under the namespaces `ed25519` and `ed25519.x86`.
ecc-25519 and ecc-field compile the host's code on x86_64, so their names stand for themselves,
but ecc-field's DIT guard is the one for a target without DIT (`component`). `sha512` gives
sha2-hmac's SHA-512, which is another build on x86_64, and the theorems the host proofs apply to
it, which `Ed25519.X86.FunsExternal` and `Ed25519.X86.Proofs.Sha512` give for x86_64's build.
`Ed25519.X86.Proofs.CarryOver` writes out the statements of the public theorems.
-/
import EccField.Transport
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

/-- The x86_64 name of a host name of this crate: the DIT guard's module is named apart. -/
def component : Name → Name
  | .str p "dit_state" => .str (component p) "no_dit"
  | .str p s => .str (component p) s
  | .num p n => .num (component p) n
  | .anonymous => .anonymous

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : EccField.Transport.Config where
  isHost m := (`Ed25519).isPrefixOf m && m != `Ed25519.X86.Transport &&
    !m.components.any fun c => ["Wasm32", "Simd128", "Armv7", "X86"].contains c.toString
  isHostConst := sha512.contains
  isByHand := [`Ed25519.Types, `Ed25519.Funs].contains
  counterpart n :=
    if let some m := sha512.find? n then m
    else if (`ed25519).isPrefixOf n then component (n.replacePrefix `ed25519 `ed25519.x86)
    else if (`Ed25519).isPrefixOf n then n.replacePrefix `Ed25519 `Ed25519.X86
    else n
  isTarget := (`Ed25519.X86).isPrefixOf
  namespaceOf m := if (`Ed25519).isPrefixOf m then .anonymous else `ed25519.x86

elab "carry_over_x86 " theorems:ident+ : command =>
  liftTermElabM (EccField.Transport.carryOver config theorems)

end Ed25519.X86.Transport
