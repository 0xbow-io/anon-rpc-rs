import TlsClientFloor.Proofs.Dual12
import TlsClient.Proofs.Sent

/-!
# The first flight of the client the SDK ships

`shipped_dual_sent` is `dual_sent` for `Client::with_tls12` over `Floor<E>`: the first record is
the ClientHello that the caller's configuration and server name give.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.SessionP TlsClient.Ccs12P TlsClient.DualP

/-- **The shipped dual client's first flight.** A public client from `Client::with_tls12` over
`Floor<E>`, after any calls, queued first the record of `dualBuilt` for its configuration and
server name: the `server_name` extension holds the DNS name and is absent for an IP address, the
groups and the TLS 1.3 suites are the configured ones in order, the ALPN extension lists the
configured protocols, and each key share is a public value the floor drew. -/
theorem shipped_dual_sent {E S : Type} {e : Entropy E}
    {sinst : _root_.tls_client.verify.ServerVerifier S} {p : Floor E}
    {config : _root_.tls_client.client.Config
      (_root_.tls_client.verify.Either _root_.tls_client.roots.RootStore S)}
    {server : _root_.tls_client.client.ServerName}
    {v : _root_.tls_client.versions.Client (Floor E) _ hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {hello rcv dlv : ByteArray} (hf : EntropyLaw e p.entropy)
    (hguard : VersionsP.DitReturns) (hdit : DitHolds)
    (hv : HeldD (floorPrf e) (authenticator e (storeInst sinst)) p config server v hello rcv dlv) :
    ∃ o pubs s12 c, hello = Tls.Spec.encodeRecord 22 0x0301 c ∧
      Tls.Spec.encodeClientHello (dualBuilt
        ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩
        o (entriesOf o pubs) none s12) = .ok c ∧
      pubs.length = o.n_shares.val ∧ (∀ q ∈ pubs, 1 ≤ q.size) ∧
      (o.suites.val.take o.n_suites.val).map (·.val) =
        config.cipher_suites.val.map (fun x => (SuiteP.specSuite x).code) ∧
      (o.groups.val.take o.n_groups.val).map (·.val) =
        config.groups.val.map (fun x => (AgreeP.specGroup x).code) :=
  dual_sent hguard (gen_law e p hf) hdit hv

end TlsClientFloor
