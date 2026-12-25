/-
`carry_over_floor_x86`: a theorem of the host's proofs, carried to the x86_64 extractions of
tls-client-floor and tls-client by `TlsTarget.carryOver`.

The floor's and tls-client's extractions are the same definitions under the namespaces
`tls_client_floor`, `tls_client` and their `.x86`, but for ecc-field's DIT guard, which x86_64
compiles as `no_dit`. Each primitive is its crate's x86_64 extraction, and stands for the host's by
its package's own theorems for the target:

- x509-verify, ml-kem, ml-dsa-verify, rsa-verify and sha2-hmac prove their functions equal to the
  host's, so their theorems are cast along those equations; sha2-hmac's trait instances are lawful
  by its own theorems for x86_64.
- The curves, ed25519 and x25519 carry their proofs over, so their target's theorems are found
  under the names their transports give them.
- aes-gcm and chacha20-poly1305 restate theorems for their x86_64 extractions, with no premise, so
  the carried theorems take none beyond the host's.
-/
import TlsClient.Carry.Transport
import TlsClientFloor.X86.Funs
import TlsClient.X86.Proofs.Carried
import EccField.X86.Transport
import EccEcdsa.X86.Transport
import EccP256.X86.Transport
import EccP384.X86.Transport
import Ecc25519.X86.Transport
import X25519.X86.Transport
import Ed25519.X86.Transport
import RsaVerify.Transport

open Lean Elab Command TlsTarget

namespace TlsClientFloor.X86.Transport

/-- `n` with the namespace `h` in front replaced by `t`, if `n` is in `h`. -/
def swap (h t n : Name) : Option Name :=
  if h.isPrefixOf n && !t.isPrefixOf n then some (n.replacePrefix h t) else none

/-- The other packages' constants that the target has its own of, by the package's module. -/
def targetOf (home n : Name) : Option Name :=
  let by_ (pkg : Name) (f : Name → Name) : Option Name :=
    if pkg.isPrefixOf home && !isTargetSpecific home then
      let m := f n
      if m == n then none else some m
    else none
  -- sha2-hmac's instances for x86_64 are lawful by its own theorems.
  if n == `Sha2Hmac.C256.lawful256 then some `sha2_hmac.x86.lawful_sha256
  else if n == `Sha2Hmac.C512.lawful_sha384 then some `sha2_hmac.x86.lawful_sha384
  else (by_ `Sha2Hmac fun n => (swap `sha2_hmac `sha2_hmac.x86 n).getD n) <|>
  (by_ `X509Verify fun n => (swap `x509_verify `x509_verify.x86 n).getD n) <|>
  (by_ `MlKemCrate fun n => (swap `ml_kem `ml_kem.x86 n).getD n) <|>
  (by_ `MlDsaVerify fun n => (swap `ml_dsa_verify `ml_dsa_verify.x86 n).getD n) <|>
  (by_ `AesGcm fun n => ((swap `aes_gcm `aes_gcm.x86 n) <|>
    (swap `AesGcm.GcmAead `AesGcm.X86 n)).getD n) <|>
  (by_ `Chacha20Poly1305 fun n => ((swap `chacha20_poly1305 `chacha20_poly1305.x86 n) <|>
    (swap `Chacha20Poly1305.Aead `Chacha20Poly1305.X86Aead n)).getD n) <|>
  (by_ `Ed25519 Ed25519.X86.Transport.config.counterpart) <|>
  (by_ `X25519 X25519.X86.Transport.config.counterpart) <|>
  (by_ `Ecc25519 Ecc25519.X86.Transport.config.counterpart) <|>
  (by_ `RsaVerify (RsaVerify.Transport.config `x86 `X86).counterpart) <|>
  (by_ `EccP256 EccP256.X86.Transport.config.counterpart) <|>
  (by_ `EccP384 EccP384.X86.Transport.config.counterpart) <|>
  (by_ `EccEcdsa EccEcdsa.X86.Transport.config.counterpart) <|>
  (by_ `EccField EccField.X86.Transport.config.counterpart)

/-- The TLS packages' own extractions have counterparts by hand, so nothing is carried from them. -/
def config : Config where
  isHost m := ((`TlsClient).isPrefixOf m || (`TlsClientFloor).isPrefixOf m) && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal, `TlsClientFloor.Types, `TlsClientFloor.Funs,
    `TlsClientFloor.TypesExternal, `TlsClientFloor.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client_floor).isPrefixOf n then
      n.replacePrefix `tls_client_floor `tls_client_floor.x86
    else if (`tls_client).isPrefixOf n then
      noDit (n.replacePrefix `tls_client `tls_client.x86)
    else if (`TlsClientFloor).isPrefixOf n then n.replacePrefix `TlsClientFloor `TlsClientFloor.X86
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.X86
    -- The floor's proofs of other crates' facts, under the target's floor namespace.
    else `TlsClientFloor.X86 ++ n
  targetOf := targetOf
  elsewhere := [`ecc_p256.x86, `ecc_p384.x86, `ecc_ecdsa.x86, `ecc_25519.x86, `x25519.x86,
    `ed25519.x86, `rsa_verify.x86, `tls_client.x86]
  isTarget := (`TlsClientFloor.X86).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m || (`TlsClientFloor).isPrefixOf m then .anonymous
    else `tls_client_floor.x86

elab "carry_over_floor_x86 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end TlsClientFloor.X86.Transport
