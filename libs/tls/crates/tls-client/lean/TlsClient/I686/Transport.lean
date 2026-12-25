/-
`carry_over_tls_i686`: a theorem of the host's proofs, carried to the i686 extraction by
`TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `tls_client` and
`tls_client.i686`, but for ecc-field's DIT guard, which i686 compiles as `no_dit` (`noDit`).
x509-verify's functions are its i686 extraction's, which its package proves equal to the host's
(`X509Verify.Proofs.I686`), so its theorems are cast along those equations.
-/
import TlsClient.Carry.Transport
import TlsClient.I686.Funs
import X509Verify.Proofs.I686

open Lean Elab Command TlsTarget

namespace TlsClient.I686.Transport

/-- The crates whose i686 functions their packages prove equal to the host's. -/
def equal : Equal := [(`x509_verify, `x509_verify.i686)]

/-- The extractions have counterparts by hand, so nothing is carried over from them. -/
def config : Config where
  isHost m := (`TlsClient).isPrefixOf m && !isTargetSpecific m
  isByHand := [`TlsClient.Types, `TlsClient.Funs, `TlsClient.TypesExternal,
    `TlsClient.FunsExternal].contains
  counterpart _ n :=
    if (`tls_client).isPrefixOf n then noDit (n.replacePrefix `tls_client `tls_client.i686)
    else if (`TlsClient).isPrefixOf n then n.replacePrefix `TlsClient `TlsClient.I686
    else n
  targetOf _ := equal.find
  isTarget := (`TlsClient.I686).isPrefixOf
  namespaceOf m := if (`TlsClient).isPrefixOf m then .anonymous else `tls_client.i686

elab "carry_over_tls_i686 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end TlsClient.I686.Transport
