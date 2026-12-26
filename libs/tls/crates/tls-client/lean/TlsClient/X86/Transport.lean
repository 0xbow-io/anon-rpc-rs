/-
`carry_over_tls_x86`: a theorem of the host's proofs, carried to the x86_64 extraction by
`TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `tls_client` and
`tls_client.x86`, but for ecc-field's DIT guard, which x86_64 compiles as `no_dit` (`noDit`).
x509-verify's functions are its x86_64 extraction's, which its package proves equal to the host's
(`X509Verify.Proofs.X86`), so its theorems are cast along those equations.
-/
import TlsClient.Carry.Transport
import TlsClient.X86.Funs
import X509Verify.Proofs.X86

open Lean Elab Command TlsTarget

namespace TlsClient.X86.Transport

/-- The crates whose x86 functions their packages prove equal to the host's. -/
def equal : Equal := [(`x509_verify, `x509_verify.x86)]

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : Config where
  isHost m := (`TlsClient).isPrefixOf m && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client).isPrefixOf n then noDit (n.replacePrefix `tls_client `tls_client.x86)
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.X86
    else n
  targetOf _ := equal.find
  isTarget := (`TlsClient.X86).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m then .anonymous else `tls_client.x86

elab "carry_over_tls_x86 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end TlsClient.X86.Transport
