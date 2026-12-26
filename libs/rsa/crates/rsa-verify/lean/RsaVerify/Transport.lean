/-
`carry_over` for rsa-verify: the host's theorems, carried by `EccField.Transport` to another
target's extraction of the crate.

The crate has no `#[cfg]`, so its two extractions are the same definitions under `rsa_verify` and
`rsa_verify.<target>`. What differs is what they call: ecc-field's `wide::pow_vartime`, whose
target extraction ecc-field's package proves for itself (`ecc_field.<target>`), and sha2-hmac's
hashers, which the target's externals bind to that crate's build for the target. sha2-hmac's
package proves each of its builds' functions equal to the host's, so the theorems the host's proofs
apply to the hashers hold of the target's (`Proofs/<Target>Sha2.lean`), under the names `sha2`
gives them here.
-/
import EccField.Transport

open Lean

namespace RsaVerify.Transport

/-- sha2-hmac's six hashers, by module and type. -/
def hashers : List (Name × Name × String) :=
  [(`sha256, `Sha224, "sha224"), (`sha256, `Sha256, "sha256"), (`sha512, `Sha384, "sha384"),
    (`sha512, `Sha512, "sha512"), (`sha512, `Sha512_224, "sha512_224"),
    (`sha512, `Sha512_256, "sha512_256")]

/-- The hashers' functions and the theorems the host's proofs apply to them, each with the name it
has in the target's namespace `ns`. -/
def sha2 (ns : Name) : NameMap Name := Id.run do
  let mut m : NameMap Name := {}
  for (mod, ty, name) in hashers do
    let proofs := if mod == `sha256 then `Sha2Hmac.C256 else `Sha2Hmac.C512
    for f in [`new, `update, `finalize] do
      let n := `sha2_hmac ++ mod ++ ty ++ f
      m := m.insert n (ns ++ n)
      let t := Name.mkSimple s!"{name}_{f}_spec"
      m := m.insert (proofs ++ t) (ns ++ t)
  return m

/-- A module of the host extractions or their proofs: rsa-verify's and ecc-field's, outside the
transports and the other targets' extractions and proofs. -/
def isHost (m : Name) : Bool :=
  [`RsaVerify, `EccField].any (·.isPrefixOf m) && m != `EccField.Transport &&
    m != `RsaVerify.Transport &&
    !m.components.any fun c => ["Wasm32", "Armv7", "I686", "X86"].any (c.toString.startsWith ·)

/-- The target whose namespace is `rsa_verify.t` and whose modules are `RsaVerify.T`, over
ecc-field's `ecc_field.t` and `EccField.T`. The extractions and the hand-written externals have
counterparts by hand, so nothing is carried over from them. -/
def config (t T : Name) : EccField.Transport.Config where
  isHost := isHost
  isHostConst := (sha2 (`rsa_verify ++ t)).contains
  isByHand := [`EccField.Types, `EccField.Funs, `EccField.Proofs.Mont, `RsaVerify.Types,
    `RsaVerify.Funs, `RsaVerify.FunsExternal].contains
  counterpart n :=
    if let some m := (sha2 (`rsa_verify ++ t)).find? n then m
    else if (`rsa_verify).isPrefixOf n then n.replacePrefix `rsa_verify (`rsa_verify ++ t)
    else if (`ecc_field).isPrefixOf n then n.replacePrefix `ecc_field (`ecc_field ++ t)
    else if (`RsaVerify).isPrefixOf n then n.replacePrefix `RsaVerify (`RsaVerify ++ T)
    else if (`EccField).isPrefixOf n then n.replacePrefix `EccField (`EccField ++ T)
    else n
  isTarget := (`RsaVerify ++ T).isPrefixOf
  namespaceOf m := if (`RsaVerify).isPrefixOf m then .anonymous else `rsa_verify ++ t

end RsaVerify.Transport
