/-
`carry_over` for ecc-ecdsa: the host's theorems, carried by `EccField.Transport` to another
target's extraction of the crate.

The crate has no `#[cfg]`, so its extractions are the same definitions under `ecc_ecdsa` and
`ecc_ecdsa.<target>`. What differs is what they call: sha2-hmac's HMAC and SHA-256, which the
target's externals bind to that crate's build for the target. There the flag that chooses the
paired loops differs from the host's, and sha2-hmac's package proves the HMAC laws of its SHA-256
for the target (`lawful_sha256`), which the host's proofs take as `Sha2Hmac.C256.lawful256`.
`curve` does the same for a curve crate over ecc-field and this crate.
-/
import EccField.Transport

open Lean

namespace EccEcdsa.Transport

/-- A module of the host extraction or its proofs: outside the transport and the other targets'
extractions and proofs. -/
def isHost (m : Name) : Bool :=
  (`EccEcdsa).isPrefixOf m && m != `EccEcdsa.Transport &&
    !m.components.any fun c => ["Wasm32", "Armv7", "I686"].any (c.toString.startsWith ·)

/-- The target whose namespace is `ecc_ecdsa.t` and whose modules are `EccEcdsa.T`, over
sha2-hmac's build `sha2_hmac.s`. The extraction and the hand-written externals have counterparts by
hand, so nothing is carried over from them. -/
def config (t T s : Name) : EccField.Transport.Config where
  isHost := isHost
  isHostConst n := n == `Sha2Hmac.C256.lawful256 ||
    ((`sha2_hmac).isPrefixOf n && !(`sha2_hmac ++ s).isPrefixOf n)
  isByHand := [`EccEcdsa.Types, `EccEcdsa.Funs, `EccEcdsa.FunsExternal].contains
  counterpart n :=
    if n == `Sha2Hmac.C256.lawful256 then `sha2_hmac ++ s ++ `lawful_sha256
    else if (`ecc_ecdsa).isPrefixOf n then n.replacePrefix `ecc_ecdsa (`ecc_ecdsa ++ t)
    else if (`sha2_hmac).isPrefixOf n then n.replacePrefix `sha2_hmac (`sha2_hmac ++ s)
    else if (`EccEcdsa).isPrefixOf n then n.replacePrefix `EccEcdsa (`EccEcdsa ++ T)
    else n
  isTarget := (`EccEcdsa ++ T).isPrefixOf
  namespaceOf _ := .anonymous

/-- A curve crate's target extraction, over ecc-field's and this crate's for the same target. The
curve `(Lib, code)` has its host extraction in the namespace `code` and the target's in `code.t`,
under `Lib.T`; ecc-field's and this crate's target theorems come from their own packages. `byHand`
lists the curve's modules whose counterparts the target has by hand. -/
def curve (own : Name × Name) (t T : Name) (byHand : List Name) : EccField.Transport.Config where
  isHost m := [own.1, `EccField, `EccEcdsa].any (·.isPrefixOf m) &&
    ![own.1 ++ `Transport, `EccField.Transport, `EccEcdsa.Transport].contains m &&
    !m.components.any fun c => ["Wasm32", "Armv7", "I686", "X86"].any (c.toString.startsWith ·)
  isByHand := ([`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `EccEcdsa.Types,
    `EccEcdsa.Funs, `EccEcdsa.FunsExternal] ++ byHand).contains
  counterpart n :=
    if own.2.isPrefixOf n then n.replacePrefix own.2 (own.2 ++ t)
    else if (`ecc_field).isPrefixOf n then n.replacePrefix `ecc_field (`ecc_field ++ t)
    else if (`ecc_ecdsa).isPrefixOf n then n.replacePrefix `ecc_ecdsa (`ecc_ecdsa ++ t)
    else if own.1.isPrefixOf n then n.replacePrefix own.1 (own.1 ++ T)
    else if (`EccField).isPrefixOf n then n.replacePrefix `EccField (`EccField ++ T)
    else if (`EccEcdsa).isPrefixOf n then n.replacePrefix `EccEcdsa (`EccEcdsa ++ T)
    else n
  isTarget := (own.1 ++ T).isPrefixOf
  namespaceOf m := if own.1.isPrefixOf m then .anonymous else own.2 ++ t

end EccEcdsa.Transport
