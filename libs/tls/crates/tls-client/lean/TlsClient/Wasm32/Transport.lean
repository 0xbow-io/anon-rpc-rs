/-
`carry_over_tls_wasm32`: a theorem of the host's proofs, carried to the wasm32 extraction by
`TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `tls_client` and
`tls_client.wasm32`, but for ecc-field's DIT guard, which wasm32 compiles as `no_dit` (`noDit`).
x509-verify's functions are its wasm32 extraction's, which its package proves equal to the host's
(`X509Verify.Proofs.Wasm32`), so its theorems are cast along those equations.
-/
import TlsClient.Carry.Transport
import TlsClient.Wasm32.Funs
import X509Verify.Proofs.Wasm32

open Lean Elab Command TlsTarget

namespace TlsClient.Wasm32.Transport

/-- The crates whose wasm32 functions their packages prove equal to the host's. -/
def equal : Equal := [(`x509_verify, `x509_verify.wasm32)]

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : Config where
  isHost m := (`TlsClient).isPrefixOf m && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client).isPrefixOf n then noDit (n.replacePrefix `tls_client `tls_client.wasm32)
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.Wasm32
    else n
  targetOf _ := equal.find
  isTarget := (`TlsClient.Wasm32).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m then .anonymous else `tls_client.wasm32

elab "carry_over_tls_wasm32 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end TlsClient.Wasm32.Transport
