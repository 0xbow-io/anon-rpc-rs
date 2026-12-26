/-
`carry_over_floor_wasm32`: a theorem of the host's proofs, carried to the wasm32 extractions of
tls-client-floor and tls-client by `TlsTarget.carryOver`.

The floor's and tls-client's extractions are the same definitions under the namespaces
`tls_client_floor`, `tls_client` and their `.wasm32`, but for ecc-field's DIT guard, which wasm32
compiles as `no_dit`. Each primitive is its crate's wasm32 extraction with `simd128`, and stands
for the host's by its package's own theorems for the target:

- x509-verify, ml-kem, ml-dsa-verify and sha2-hmac prove their functions equal to the host's, so
  their theorems are cast along those equations; sha2-hmac's trait instances, which differ, are
  lawful by its own theorems for `simd128`.
- The curves, ed25519, x25519 and rsa-verify carry their proofs over, so their target's theorems
  are found under the names their transports give them.
- aes-gcm and chacha20-poly1305 restate theorems for their wasm32 extractions. chacha20-poly1305's
  take `h32 : System.Platform.numBits = 32`, so the carried theorems that use them take it too.
-/
import TlsClient.Carry.Transport
import TlsClientFloor.Wasm32.Funs
import TlsClient.Wasm32.Proofs.Carried
import EccField.Wasm32.Transport
import EccEcdsa.Wasm32.Transport
import EccP256.Wasm32.Transport
import EccP384.Wasm32.Transport
import Ecc25519.Wasm32.Transport
import X25519.Wasm32.Transport
import RsaVerify.Wasm32.Transport

open Lean Elab Command TlsTarget

namespace TlsClientFloor.Wasm32.Transport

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
  -- sha2-hmac's instances for `simd128` are lawful by its own theorems.
  if n == `Sha2Hmac.C256.lawful256 then some `sha2_hmac.simd128.lawful_sha256
  else if n == `Sha2Hmac.C512.lawful_sha384 then some `sha2_hmac.simd128.lawful_sha384
  else (by_ `Sha2Hmac fun n => (swap `sha2_hmac `sha2_hmac.simd128 n).getD n) <|>
  (by_ `X509Verify fun n => (swap `x509_verify `x509_verify.wasm32 n).getD n) <|>
  (by_ `MlKemCrate fun n => (swap `ml_kem `ml_kem.wasm32 n).getD n) <|>
  (by_ `MlDsaVerify fun n => (swap `ml_dsa_verify `ml_dsa_verify.wasm32 n).getD n) <|>
  (by_ `AesGcm fun n => ((swap `aes_gcm `aes_gcm.wasm32 n) <|>
    (swap `AesGcm.GcmAead `AesGcm.Wasm32Gcm n)).getD n) <|>
  (by_ `Chacha20Poly1305 fun n => ((swap `chacha20_poly1305 `chacha20_poly1305.wasm32 n) <|>
    (swap `Chacha20Poly1305.Aead `Chacha20Poly1305.Wasm32Aead n)).getD n) <|>
  (by_ `Ed25519 fun n => (swap `ed25519 `ed25519.wasm32.simd128 n).getD n) <|>
  (by_ `X25519 X25519.Wasm32.Transport.config.counterpart) <|>
  (by_ `Ecc25519 Ecc25519.Wasm32.Transport.config.counterpart) <|>
  (by_ `RsaVerify (RsaVerify.Transport.config `wasm32 `Wasm32).counterpart) <|>
  (by_ `EccP256 EccP256.Wasm32.Transport.config.counterpart) <|>
  (by_ `EccP384 EccP384.Wasm32.Transport.config.counterpart) <|>
  (by_ `EccEcdsa EccEcdsa.Wasm32.Transport.config.counterpart) <|>
  (by_ `EccField EccField.Wasm32.Transport.config.counterpart)

/-- The TLS packages' own extractions have counterparts by hand, so nothing is carried from them. -/
def config : Config where
  isHost m := ((`TlsClient).isPrefixOf m || (`TlsClientFloor).isPrefixOf m) && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal, `TlsClientFloor.Types, `TlsClientFloor.Funs,
    `TlsClientFloor.TypesExternal, `TlsClientFloor.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client_floor).isPrefixOf n then
      n.replacePrefix `tls_client_floor `tls_client_floor.wasm32
    else if (`tls_client).isPrefixOf n then
      noDit (n.replacePrefix `tls_client `tls_client.wasm32)
    else if (`TlsClientFloor).isPrefixOf n then n.replacePrefix `TlsClientFloor `TlsClientFloor.Wasm32
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.Wasm32
    -- The floor's proofs of other crates' facts, under the target's floor namespace.
    else `TlsClientFloor.Wasm32 ++ n
  targetOf := targetOf
  elsewhere := [`ecc_p256.wasm32, `ecc_p384.wasm32, `ecc_ecdsa.wasm32, `ecc_25519.wasm32,
    `x25519.wasm32, `ed25519.wasm32, `rsa_verify.wasm32, `tls_client.wasm32]
  isTarget := (`TlsClientFloor.Wasm32).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m || (`TlsClientFloor).isPrefixOf m then .anonymous
    else `tls_client_floor.wasm32

elab "carry_over_floor_wasm32 " theorems:ident+ : command =>
  liftTermElabM do carryOver config theorems (some (← `(System.Platform.numBits = 32)))

end TlsClientFloor.Wasm32.Transport
