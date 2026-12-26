/-
`carry_over_floor_i686`: a theorem of the host's proofs, carried to the i686 extractions of
tls-client-floor and tls-client by `TlsTarget.carryOver`.

The floor's and tls-client's extractions are the same definitions under the namespaces
`tls_client_floor`, `tls_client` and their `.i686`, but for ecc-field's DIT guard, which i686
compiles as `no_dit`. Each primitive is its crate's i686 extraction, and stands for the host's by
its package's own theorems for the target:

- x509-verify, ml-kem, ml-dsa-verify and sha2-hmac prove their functions equal to the host's, so
  their theorems are cast along those equations; sha2-hmac's trait instances are lawful by its own
  theorems for i686.
- The curves, ed25519, x25519 and rsa-verify carry their proofs over, so their target's theorems
  are found under the names their transports give them.
- aes-gcm and chacha20-poly1305 restate theorems for their i686 extractions, with no premise, so
  the carried theorems take none beyond the host's.
-/
import TlsClient.Carry.Transport
import TlsClientFloor.I686.Funs
import TlsClient.I686.Proofs.Carried
import EccField.I686.Transport
import EccEcdsa.I686.Transport
import EccP256.I686.Transport
import EccP384.I686.Transport
import Ecc25519.I686.Transport
import X25519.I686.Transport
import Ed25519.I686.Transport
import RsaVerify.Transport

open Lean Elab Command TlsTarget

namespace TlsClientFloor.I686.Transport

/-- `n` with the namespace `h` in front replaced by `t`, if `n` is in `h`. -/
def swap (h t n : Name) : Option Name :=
  if h.isPrefixOf n && !t.isPrefixOf n then some (n.replacePrefix h t) else none

/-- Whether `n` is a proof the elaborator added, such as a literal's bound. -/
def isLiteralProof (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- The other packages' constants that the target has its own of, by the package's module. -/
def targetOf (home n : Name) : Option Name :=
  let by_ (pkg : Name) (f : Name → Name) : Option Name :=
    if pkg.isPrefixOf home && !isTargetSpecific home then
      let m := f n
      if m == n then none else some m
    else none
  -- sha2-hmac's instances for i686 are lawful by its own theorems.
  if n == `Sha2Hmac.C256.lawful256 then some `sha2_hmac.i686.lawful_sha256
  else if n == `Sha2Hmac.C512.lawful_sha384 then some `sha2_hmac.i686.lawful_sha384
  else (by_ `Sha2Hmac fun n => (swap `sha2_hmac `sha2_hmac.i686 n).getD n) <|>
  (by_ `X509Verify fun n => (swap `x509_verify `x509_verify.i686 n).getD n) <|>
  (by_ `MlKemCrate fun n => (swap `ml_kem `ml_kem.i686 n).getD n) <|>
  (by_ `MlDsaVerify fun n => (swap `ml_dsa_verify `ml_dsa_verify.i686 n).getD n) <|>
  -- An elaborator's proof, such as a literal's bound, has no counterpart by name: the i686
  -- extraction numbers them apart from the host's, and the host's holds as stated.
  (by_ `AesGcm fun n => if isLiteralProof n then n else ((swap `aes_gcm `aes_gcm.i686 n) <|>
    (swap `AesGcm.GcmAead `AesGcm.I686Gcm n)).getD n) <|>
  (by_ `Chacha20Poly1305 fun n => ((swap `chacha20_poly1305 `chacha20_poly1305.i686 n) <|>
    (swap `Chacha20Poly1305.Aead `Chacha20Poly1305.I686Aead n)).getD n) <|>
  (by_ `Ed25519 Ed25519.I686.Transport.config.counterpart) <|>
  (by_ `X25519 X25519.I686.Transport.config.counterpart) <|>
  (by_ `Ecc25519 Ecc25519.I686.Transport.config.counterpart) <|>
  (by_ `RsaVerify (RsaVerify.Transport.config `i686 `I686).counterpart) <|>
  (by_ `EccP256 EccP256.I686.Transport.config.counterpart) <|>
  (by_ `EccP384 EccP384.I686.Transport.config.counterpart) <|>
  (by_ `EccEcdsa EccEcdsa.I686.Transport.config.counterpart) <|>
  (by_ `EccField EccField.I686.Transport.config.counterpart)

/-- The TLS packages' own extractions have counterparts by hand, so nothing is carried from them. -/
def config : Config where
  isHost m := ((`TlsClient).isPrefixOf m || (`TlsClientFloor).isPrefixOf m) && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal, `TlsClientFloor.Types, `TlsClientFloor.Funs,
    `TlsClientFloor.TypesExternal, `TlsClientFloor.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client_floor).isPrefixOf n then
      n.replacePrefix `tls_client_floor `tls_client_floor.i686
    else if (`tls_client).isPrefixOf n then
      noDit (n.replacePrefix `tls_client `tls_client.i686)
    else if (`TlsClientFloor).isPrefixOf n then n.replacePrefix `TlsClientFloor `TlsClientFloor.I686
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.I686
    -- The floor's proofs of other crates' facts, under the target's floor namespace.
    else `TlsClientFloor.I686 ++ n
  targetOf := targetOf
  elsewhere := [`ecc_p256.i686, `ecc_p384.i686, `ecc_ecdsa.i686, `ecc_25519.i686, `x25519.i686,
    `ed25519.i686, `rsa_verify.i686, `tls_client.i686]
  isTarget := (`TlsClientFloor.I686).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m || (`TlsClientFloor).isPrefixOf m then .anonymous
    else `tls_client_floor.i686

elab "carry_over_floor_i686 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end TlsClientFloor.I686.Transport
