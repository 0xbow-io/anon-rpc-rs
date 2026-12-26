import TlsClientFloor.Proofs.Public
import TlsClientFloor.Proofs.Prf
import TlsClientFloor.Proofs.Record12
import TlsClient.Proofs.DualHeld
import TlsClient.Proofs.Auth12
import TlsClient.Proofs.Construct

/-!
# The client the SDK ships, with TLS 1.2

`Client::with_tls12` over `Floor<E>`, with the shipped trust store, offers TLS 1.3 and TLS 1.2.
The floor meets the laws that tls-client's TLS 1.2 theorems take (`laws12`): RFC 5246 section 5's
PRF on its hash, RFC 5288's and RFC 7905's record AEADs, and RFC 5246 section 7.4.3's
ServerKeyExchange signatures under the chain's key. `shipped_dual` is `dual_connected` for this
client: once connected, the session is authenticated by RFC 8446 or by RFC 5246, and the server's
chain is one that RFC 5280's path validation accepts under the RootStore's anchors, or that the
second store accepts. Until then the caller has read no application data.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor
open X509.Spec X509.Spec.Der
open X509Verify

namespace TlsClientFloor

open TlsClient TlsClient.SessionP TlsClient.TrustP TlsClient.Msgs12P TlsClient.Ccs12P
  TlsClient.DualP

/-- The TLS 1.2 specification's server authentication for a client's configuration: X.509 by
`answer` at the configured time for the server's name, with RFC 5246 section 7.4.3's signatures. -/
abbrev auth12 {T : Type} (answer : Answer) (config : _root_.tls_client.client.Config T)
    (server : _root_.tls_client.client.ServerName) : Tls.Spec.Authentication X509.Spec.PublicKey :=
  authentication12 answer (dateTime config.time) (refOfServer server)

section
variable {E T : Type} {e : Entropy E} {p : Floor E}
  {tinst : _root_.tls_client.verify.ServerVerifier T} {answer : Answer}
  {config : _root_.tls_client.client.Config T} {server : _root_.tls_client.client.ServerName}

/-- Every law the TLS 1.2 client needs, from the floor's primitives, for each 1.2 offer. -/
theorem laws12 (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (hdit : DitHolds) (o : _root_.tls_client.tls12.handshake.Offer12) (f : List Std.U8) :
    Laws12 (floorPrf e) (authenticator e tinst)
      ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ HashAbs
      (cfg12Of (auth12 answer config server) config.alpn o f) KeyRel where
  dit := hdit
  hash := hash_law e p
  gen := gen_law e p hf
  auth := auth_law12 (inst := floor e)
    (env := ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩) ht
    (VerifyP.sound p)
  prf := prf_law e p
  key := key_law12 e p

/-- `Client::new` over `Floor<E>` (`started`) fails only with `Config` for a reason of
`ConfigWhy13`, with `Provider` after the floor returned an error, or with `BufferFull` when the
ClientHello's records don't fit (`CErr13`). -/
theorem started_err (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (cached : Option _root_.tls_client.group.NamedGroup) :
    _root_.tls_client.client.Client.new (floor e) (authenticator e tinst) p config server cached
      ⦃ r => match r with
        | .Ok x => ∃ h c ch, FirstHello config h ∧ h.messages = [ch] ∧
            Runs (floor e) (authenticator e tinst) HashAbs (specConfig answer config server) h x c
              ByteArray.empty ByteArray.empty ∧
            PlainRecords 0x0301 ch (bs x.connection.io.out.val)
        | .Err err => DualP.CErr13 (floor e) ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ 0 err ⦄ := by
  refine WP.spec_mono (DualP.new_err_spec p config server cached (laws hf ht) (gen_law e p hf)) ?_
  intro r hr
  cases r <;> exact hr

/-- `Client::with_tls12` over `Floor<E>` is the specification's client before any octet, or fails
only with `Config` for a reason of `ConfigWhy`, or with `Provider` after the floor returned an error
(`CErr`). -/
theorem begun_err (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (hguard : VersionsP.DitReturns) (hdit : DitHolds)
    (cached : Option _root_.tls_client.group.NamedGroup) :
    _root_.tls_client.versions.Client.with_tls12 (floorPrf e) (authenticator e tinst) p config server
      cached ⦃ r => match r with
        | .Ok x => ∃ d, x = ⟨.Dual d⟩ ∧ DualP.Begun (floorPrf e) (authenticator e tinst) HashAbs
            (specConfig answer config server) (auth12 answer config server) KeyRel d.core
        | .Err err => DualP.CErr (floor e) ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ err ⦄ := by
  refine WP.spec_mono (DualP.with_tls12_err_spec hguard p config server cached (laws hf ht)
    (laws12 hf ht hdit) (gen_law e p hf) hdit) ?_
  intro r hr
  cases r <;> exact hr

/-- `Client::with_tls12` over `Floor<E>` gives a client on a configuration that meets none of
`ConfigWhy`'s conditions, when the floor does not fail. -/
theorem begun_ok (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (hguard : VersionsP.DitReturns) (hdit : DitHolds)
    (cached : Option _root_.tls_client.group.NamedGroup)
    (ha : DualP.AlpnOk config.alpn) (hn : DualP.NameOk server) (ho : DualP.OfferValid config)
    (hg : ∃ g ∈ config.groups.val, DualP.Ecdhe g)
    (hh : ∀ m, DualP.Drawn12 (⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ :
        _root_.tls_client.handshake.Env (Floor E) T) m →
      ∃ c, Tls.Spec.encodeClientHello m = .ok c ∧ c.size ≤ 2 ^ 14)
    (hp : ¬ ProviderFails (floor e) p) :
    _root_.tls_client.versions.Client.with_tls12 (floorPrf e) (authenticator e tinst) p config server
      cached ⦃ r => ∃ x, r = .Ok x ∧ ∃ d, x = ⟨.Dual d⟩ ∧ DualP.Begun (floorPrf e)
        (authenticator e tinst) HashAbs (specConfig answer config server) (auth12 answer config server)
        KeyRel d.core ⦄ :=
  DualP.with_tls12_ok hguard p config server cached (laws hf ht) (laws12 hf ht hdit)
    (gen_law e p hf) hdit ha hn ho hg hh hp

end

/-! ## The server's chain -/

/-- A TLS 1.3 handshake that `Authentic` holds of presented a chain that `answer` accepts. -/
theorem chain13 {T : Type} {answer : Answer} {config : _root_.tls_client.client.Config T}
    {server : _root_.tls_client.client.ServerName} {h : Tls.Spec.Hello} {est : Tls.Spec.Established}
    (h2 : Authentic (specConfig answer config server) h est) :
    ∃ (chain : Tls.Spec.Certificate) (ee : Bytes) (inters : List Bytes),
      presented chain = ee :: inters ∧
      answer ee inters (dateTime config.time) (refOfServer server) = .ok () := by
  obtain ⟨n, fin, ver, e0, sent, ⟨before, cert, cv, chain, key, v, -, -, -, ha, -⟩, -⟩ := h2
  have ha : authenticateChain answer (dateTime config.time)
      (refOfServer server) ((chain.entries.map (·.certData)).map ofByteArray) = .ok key := ha
  rw [List.map_map] at ha
  cases hp : presented chain with
  | nil =>
    rw [show chain.entries.map (ofByteArray ∘ (·.certData)) = [] from hp] at ha
    cases ha
  | cons ee inters =>
    rw [show chain.entries.map (ofByteArray ∘ (·.certData)) = ee :: inters from hp] at ha
    refine ⟨chain, ee, inters, hp, ?_⟩
    unfold authenticateChain at ha
    simp only at ha
    generalize answer ee inters (dateTime config.time) (refOfServer server) = a at ha ⊢
    cases a with
    | ok u => rfl
    | error x => cases ha

/-- A ServerKeyExchange that passes RFC 5246 section 7.4.3's checks came after a chain that
`authenticate` accepts. -/
theorem check_authenticates {K : Type} {auth : Tls.Spec.Authentication K} {groups schemes : List Nat}
    {suite : Nat} {chain : List ByteArray} {cr sr msg : ByteArray}
    {r : Tls.Spec.NamedGroup × ByteArray}
    (h : Tls.Spec.Tls12.checkServerKeyExchange auth groups schemes suite chain cr sr msg = .ok r) :
    ∃ k, auth.authenticate chain = .ok k := by
  unfold Tls.Spec.Tls12.checkServerKeyExchange at h
  obtain ⟨-, -, h⟩ := bind_inv h
  obtain ⟨ske, -, h⟩ := bind_inv h
  split at h
  · obtain ⟨-, -, h⟩ := bind_inv h
    obtain ⟨k, hk, -⟩ := bind_inv h
    exact ⟨k, hk⟩
  · cases h

/-- A TLS 1.2 handshake that `Authentic12` holds of, under X.509 authentication by `answer`,
had a Certificate message whose chain `answer` accepts (RFC 5246 section 7.4.2). -/
theorem chain12 {answer : Answer} {time : DateTime} {ref : ReferenceId}
    {cfg12 : Tls.Spec.Tls12.Config12 X509.Spec.PublicKey} {acc : Tls.Spec.Tls12.Accepted}
    {f : Tls.Spec.Tls12.Flight} (hauth : cfg12.auth = authentication12 answer time ref)
    (h : Tls.Spec.Tls12.Authentic12 cfg12 acc f) :
    ∃ (cert : ByteArray) (chain : List ByteArray) (ee : Bytes) (inters : List Bytes),
      Tls.Spec.Tls12.onCertificate12 cert = .ok chain ∧ chain.map ofByteArray = ee :: inters ∧
      answer ee inters time ref = .ok () := by
  obtain ⟨t, fin, ⟨pub, pre, t0, done, req, ⟨sh, cert, ske, mid, rest, chain, g, point, key, hsh, hc, hk,
    hag, ht⟩, -⟩, -⟩ := h
  obtain ⟨k, ha⟩ := check_authenticates hk
  rw [hauth] at ha
  have ha : authenticateChain answer time ref (chain.map ofByteArray) = .ok k := ha
  cases hp : chain.map ofByteArray with
  | nil =>
    rw [hp] at ha
    cases ha
  | cons ee inters =>
    rw [hp] at ha
    refine ⟨cert, chain, ee, inters, hc, hp, ?_⟩
    unfold authenticateChain at ha
    simp only at ha
    generalize answer ee inters time ref = a at ha ⊢
    cases a with
    | ok u => rfl
    | error x => cases ha

/-! ## No application data before the handshake -/

theorem append_empty {a b : ByteArray} (h : a ++ b = ByteArray.empty) : a = ByteArray.empty := by
  have := congrArg ByteArray.size h
  simp only [ByteArray.size_append, ByteArray.size_empty] at this
  exact ByteArray.size_eq_zero_iff.mp (by omega)

/-- `is_connected` of a dual client whose phase reports `Connected`. -/
theorem connected_of_status {P V H K E D H' K' E' D' : Type}
    {inst : _root_.tls_client.provider.Provider P H K E D}
    {vinst : _root_.tls_client.verify.Authenticator V P H' K' E' D'}
    {d : _root_.tls_client.versions.dual.Dual P V H K E D}
    (h : _root_.tls_client.versions.dual.Core.status inst vinst d.core =
      ok _root_.tls_client.client.Status.Connected) :
    _root_.tls_client.versions.Client.is_connected inst vinst ⟨.Dual d⟩ = ok true := by
  show (do
      let s ← _root_.tls_client.versions.dual.Core.status inst vinst d.core
      _root_.tls_client.client.Status.Insts.CoreCmpPartialEqStatus.eq s
        _root_.tls_client.client.Status.Connected) = ok true
  rw [h, bind_ok]
  first
    | rfl
    | simp [_root_.tls_client.client.Status.Insts.CoreCmpPartialEqStatus.eq,
        _root_.tls_client.client.Status.read_discriminant]

/-- A dual client that the specification's state `st` refines and that doesn't report it is
connected has given the caller no application data: the specification's client receives none
before its handshake (RFC 8446 section 2, RFC 5246 section 7.4.9). -/
theorem view_unconnected {P V H K E D Pk : Type}
    {pinst : _root_.tls_client.prf.PrfProvider P H K E D}
    {vinst : _root_.tls_client.verify.Authenticator V P H K E D}
    {Abs : _root_.tls_client.suite.HashAlg → List Std.U8 → H → Prop}
    {cfg : Tls.Spec.ClientConfig Pk} {cfg12 : Tls.Spec.Tls12.Config12 Pk} {hV hD : Tls.Spec.Hello}
    {d : _root_.tls_client.versions.dual.Dual P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : ViewAt pinst Abs cfg cfg12 hV hD d.core seen dlv st)
    (hc : _root_.tls_client.versions.Client.is_connected pinst.providerProviderInst vinst
      ⟨.Dual d⟩ ≠ ok true) :
    dlv = ByteArray.empty := by
  cases st with
  | inl c =>
    rcases hv with ⟨-, -, -, -, -, -, -, -, hdl⟩ |
      ⟨conn, sn, h2, k0, c13, pre, post, b, hph, -, -, hd, -, hsim⟩
    · exact hdl
    have hr : c13.received = ByteArray.empty ∨ ∃ e, c13.session = .connected e := by
      rcases hsim with ⟨hs, hr⟩ | ⟨-, -, -, rfl, hr⟩
      · rcases run_received hr.2 with h | ⟨e, he⟩
        · left; rw [← hs.received]; exact h
        · right
          have hss := hs.session
          rw [he] at hss
          cases h13 : c13.session <;> rw [h13] at hss <;> first | exact hss.elim | exact ⟨_, rfl⟩
      · exact run_received hr
    obtain ⟨y, hy⟩ : ∃ y, c13.received = dlv ++ y := by
      rcases hd.run with ⟨-, -, -, hrec, -⟩ | ⟨-, data, hrec, -⟩
      · exact ⟨ByteArray.empty, by rw [hrec]; simp⟩
      · exact ⟨data, hrec⟩
    rcases hr with h | ⟨e, he⟩
    · exact append_empty (hy.symm.trans h)
    exfalso
    apply hc
    obtain ⟨st0, ws, hl0, -, hh⟩ := hd.between.live
    have hhs := handshaking_spec hh
    rw [he] at hhs
    obtain ⟨cs, rfl⟩ : ∃ cs, st0 = .Connected cs := by
      cases st0 <;> first | exact ⟨_, rfl⟩ | (simp [isConnected, Tls.Spec.Session.handshaking] at hhs)
    apply connected_of_status
    simp only [_root_.tls_client.versions.dual.Core.status, hph,
      _root_.tls_client.connection.Connection.status, hl0]
  | inr c =>
    obtain ⟨conn, sn, o0, l0, b, hph, -, hd, -, hr⟩ := hv
    obtain ⟨y, hy⟩ : ∃ y, c.received = dlv ++ y := by
      rcases hd.run with ⟨-, -, -, hrec, -⟩ | ⟨-, data, hrec, -⟩
      · exact ⟨ByteArray.empty, by rw [hrec]; simp⟩
      · exact ⟨data, hrec⟩
    rcases Auth12P.run_received12 hr.2 with h | ⟨acc, f, hs⟩
    · exact append_empty (hy.symm.trans h)
    exfalso
    apply hc
    obtain ⟨st0, hl0, hrep⟩ := hd.between.live
    rw [hs] at hrep
    obtain ⟨cc, rfl⟩ : ∃ cc, st0 = .Connected cc := by
      cases st0 <;> first | exact ⟨_, rfl⟩ | exact hrep.elim
    apply connected_of_status
    simp only [_root_.tls_client.versions.dual.Core.status, hph,
      _root_.tls_client.tls12.connection.Connection12.status, hl0]

/-! ## The shipped dual client -/

/-- **The client the SDK ships, with TLS 1.2, end to end.** A public client from
`Client::with_tls12` over `Floor<E>` and a store of `roots` then `second`, after any calls, queued
first the record of a dual ClientHello `hD` (RFC 8446 section 4.1.2 with RFC 5246 section 7.4.1.2's
offer). Once `is_connected` returns `true`, the server's octets `rcv` take the dual
specification's client to a connected state `st` that the client refines (`ViewAt`), and either

- `st` is a TLS 1.3 session that RFC 8446 section 4.4 authenticated (`Authentic`, at `hD` or, under
  a rule of `Alt13`, at the 1.3 view `hV` of the first hello), or
- `st` is a TLS 1.2 session that RFC 5246 sections 7.4.2, 7.4.3 and 7.4.9 authenticated
  (`Authentic12`),

and in both the server's chain is one that RFC 5280's path validation accepts under `anchors` for
the configured name at the configured time, or that the second store accepts. Until then, while
`error` reports none, the caller has read no application data. -/
theorem shipped_dual {E S : Type} {e : Entropy E}
    {sinst : _root_.tls_client.verify.ServerVerifier S} {p : Floor E} {answer : Answer}
    {anchors : List TrustAnchor}
    {config : _root_.tls_client.client.Config
      (_root_.tls_client.verify.Either _root_.tls_client.roots.RootStore S)}
    {server : _root_.tls_client.client.ServerName}
    {v : _root_.tls_client.versions.Client (Floor E) _ hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {hello rcv dlv : ByteArray} (hf : EntropyLaw e p.entropy)
    (hr : RootsRep config.verifier.first anchors)
    (hroom : config.verifier.first.prepared.val.length + config.verifier.first.list.val.length ≤
      Usize.max)
    (hs : TrustLaw sinst config.verifier.second answer)
    (hguard : VersionsP.DitReturns) (hdit : DitHolds)
    (hv : HeldD (floorPrf e) (authenticator e (storeInst sinst)) p config server v hello rcv dlv) :
    (_root_.tls_client.versions.Client.is_connected (floor e) (authenticator e (storeInst sinst))
        v = ok true →
      ∃ d hV hD cfg12 m seen st, v = ⟨.Dual d⟩ ∧ HelloSim hV hD ∧
        Tls.Spec.encodeClientHello hD.hello = .ok m ∧ hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
        (∃ a o l, cfg12 = cfg12Of (auth12 (either (verifyServer anchors) answer) config server) a o l ∧
          bs l = m ∧ a.val.map (fun s => bs s.val) =
            (specConfig (either (verifyServer anchors) answer) config server).alpn) ∧
        rcv = bs seen ∧
        ViewAt (floorPrf e) HashAbs (specConfig (either (verifyServer anchors) answer) config server)
          cfg12 hV hD d.core seen dlv st ∧
        ((∃ c est, st = .inl c ∧ c.session = .connected est ∧
            (Authentic (specConfig (either (verifyServer anchors) answer) config server) hD est ∨
              (Alt13 (specConfig (either (verifyServer anchors) answer) config server) hV seen ∧
                Authentic (specConfig (either (verifyServer anchors) answer) config server) hV
                  est)) ∧
            ∃ (chain : Tls.Spec.Certificate) (ee : Bytes) (inters : List Bytes),
              presented chain = ee :: inters ∧
              (verifyServer anchors ee inters (dateTime config.time) (refOfServer server) = .ok () ∨
                answer ee inters (dateTime config.time) (refOfServer server) = .ok ())) ∨
          ∃ c acc f, st = .inr c ∧ c.session = .connected acc f ∧
            Tls.Spec.Tls12.Authentic12 cfg12 acc f ∧
            ∃ (cert : ByteArray) (chain : List ByteArray) (ee : Bytes) (inters : List Bytes),
              Tls.Spec.Tls12.onCertificate12 cert = .ok chain ∧ chain.map ofByteArray = ee :: inters ∧
              (verifyServer anchors ee inters (dateTime config.time) (refOfServer server) = .ok () ∨
                answer ee inters (dateTime config.time) (refOfServer server) = .ok ()))) ∧
    (_root_.tls_client.versions.Client.is_connected (floor e) (authenticator e (storeInst sinst))
        v ≠ ok true →
      _root_.tls_client.versions.Client.error (floor e) (authenticator e (storeInst sinst)) v =
        ok none → dlv = ByteArray.empty) := by
  have ht : TrustLaw (storeInst sinst) config.verifier (either (verifyServer anchors) answer) :=
    store_law hr hroom hs
  have law := fun henv => laws (config := config) (server := server) hf ht henv
  have law12 := laws12 (config := config) (server := server) hf ht hdit
  have glaw := gen_law e p hf
  refine ⟨fun hc => ?_, fun hc hn => ?_⟩
  · obtain ⟨d, hV, hD, cfg12, m, seen, st, rfl, hsim, henc, hhello, hcfg, hrcv, hst, hauth⟩ :=
      dual_connected (pinst := floorPrf e) (vinst := authenticator e (storeInst sinst)) hguard law
        law12 glaw hdit hv hc
    refine ⟨d, hV, hD, cfg12, m, seen, st, rfl, hsim, henc, hhello, hcfg, hrcv, hst, ?_⟩
    rcases hauth with ⟨c, est, h1, h2, h3⟩ | ⟨c, acc, f, h1, h2, h3⟩
    · refine Or.inl ⟨c, est, h1, h2, h3, ?_⟩
      have ha : ∃ h, Authentic (specConfig (either (verifyServer anchors) answer) config server)
          h est := by
        rcases h3 with h | ⟨-, h⟩
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨h, ha⟩ := ha
      obtain ⟨chain, ee, inters, hp, hok⟩ := chain13 ha
      exact ⟨chain, ee, inters, hp, either_ok.mp hok⟩
    · refine Or.inr ⟨c, acc, f, h1, h2, h3, ?_⟩
      obtain ⟨a, o, l, hc12, -, -⟩ := hcfg
      obtain ⟨cert, chain, ee, inters, hce, hp, hok⟩ :=
        chain12 (answer := either (verifyServer anchors) answer) (time := dateTime config.time)
          (ref := refOfServer server) (by subst hc12; rfl) h3
      exact ⟨cert, chain, ee, inters, hce, hp, either_ok.mp hok⟩
  · obtain ⟨d, hV, hD, cfg12, m, seen, rfl, -, -, -, -, -, hok, -⟩ :=
      dual_held (pinst := floorPrf e) (vinst := authenticator e (storeInst sinst)) hguard law law12
        glaw hdit hv
    obtain ⟨-, st, hst⟩ := hok hn
    exact view_unconnected hst hc

end TlsClientFloor
