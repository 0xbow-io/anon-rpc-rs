/-
`carry_over_tls_armv7`: a theorem of the host's proofs, carried to the armv7 extraction by
`TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `tls_client` and
`tls_client.armv7`, but for ecc-field's DIT guard, which armv7 compiles as `no_dit` (`noDit`).
x509-verify's functions are its armv7 extraction's, which its package proves equal to the host's
(`X509Verify.Proofs.Armv7`), so its theorems are cast along those equations.
-/
import TlsClient.Carry.Transport
import TlsClient.Armv7.Funs
import X509Verify.Proofs.Armv7

open Lean Elab Command TlsTarget

namespace TlsClient.Armv7.Transport

/-- The crates whose armv7 functions their packages prove equal to the host's. -/
def equal : Equal := [(`x509_verify, `x509_verify.armv7)]

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : Config where
  isHost m := (`TlsClient).isPrefixOf m && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client).isPrefixOf n then noDit (n.replacePrefix `tls_client `tls_client.armv7)
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.Armv7
    else n
  targetOf _ := equal.find
  isTarget := (`TlsClient.Armv7).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m then .anonymous else `tls_client.armv7

elab "carry_over_tls_armv7 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end TlsClient.Armv7.Transport
