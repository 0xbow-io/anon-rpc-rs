import TlsClientFloor.Proofs.Hash
import TlsClientFloor.Proofs.Kem
import TlsClientFloor.Proofs.Verify
import TlsClient.Proofs.Authentication

/-!
# The client the SDK ships

`Client` over `Floor<E>`, with a trust store that tries its `RootStore` first and a second store
after it. `started` and `connected` are tls-client's theorems for this client, with every primitive's
law discharged by its crate's proofs. What they still assume:

- `EntropyLaw`: the entropy source returns and fills the buffer it is given, and the ML-KEM seeds
  it gives stay within SampleNTT's bound.
- The prepared and the added roots of the first store together fit in one vector. A store with
  only one of the two meets this by its type.
- `TrustLaw` for the second store. `RootStore` meets it, so a system whose anchors are read into
  one needs nothing more.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor
open X509.Spec X509.Spec.Der
open X509Verify

namespace TlsClientFloor

open TlsClient TlsClient.SessionP TlsClient.AgreeP TlsClient.MessageP TlsClient.TrustP
  TlsClient.CodecP

/-- The client's `Authenticator`: X.509 under a trust store. -/
abbrev authenticator {E T : Type} (e : Entropy E) (tinst : _root_.tls_client.verify.ServerVerifier
    T) :=
  _root_.tls_client.verify.Authenticator.Blanket (floor e) tinst

/-- The specification's configuration for a client's: X.509 authentication by `answer` at the
configured time for the server's name, and what the ClientHello offers. -/
def specConfig {T : Type} (answer : Answer) (config : _root_.tls_client.client.Config T)
    (server : _root_.tls_client.client.ServerName) :
    Tls.Spec.ClientConfig X509.Spec.PublicKey where
  auth := authentication answer (dateTime config.time) (refOfServer server)
  alpn := config.alpn.val.map fun a => bs a.val
  signatureAlgorithms := _root_.tls_client.verify.OFFERED_SCHEMES.val.map (·.val)

section
variable {E T : Type} {e : Entropy E} {p : Floor E}
  {tinst : _root_.tls_client.verify.ServerVerifier T} {answer : Answer}
  {config : _root_.tls_client.client.Config T} {server : _root_.tls_client.client.ServerName}

/-- Every law the composed client needs, from the floor's primitives. -/
theorem laws (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (henv : EnvOk ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩) :
    Laws (floor e) (authenticator e tinst) HashAbs ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩
      (specConfig answer config server) where
  envOk := henv
  hmac := hmac_law e p
  hash := hash_law e p
  key := key_law e p
  gen := gen_law e p hf
  auth := ⟨_, auth_law (inst := floor e) (env := ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩) ht (VerifyP.sound p)⟩
  alpn := rfl
  schemes := by simp [specConfig, Array.to_slice]

/-- `Client::new` queues a ClientHello and is the specification's client before any octet from the
server, or refuses its caller's configuration, or reports that the entropy source failed. -/
theorem started (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (cached : Option _root_.tls_client.group.NamedGroup) :
    _root_.tls_client.client.Client.new (floor e) (authenticator e tinst) p config server cached
      ⦃ r => match r with
        | .Ok x => ∃ h c ch, FirstHello config h ∧ h.messages = [ch] ∧
            Runs (floor e) (authenticator e tinst) HashAbs (specConfig answer config server) h x c
              ByteArray.empty ByteArray.empty ∧
            PlainRecords 0x0301 ch (bs x.connection.io.out.val)
        | .Err e => LocalErr e ⦄ := by
  refine WP.spec_mono (SessionP.new_spec p config server cached (laws hf ht) (gen_law e p hf)) ?_
  intro r hr
  cases r <;> exact hr

end

/-- A Certificate message's chain, as X.509's octets. -/
def presented (c : Tls.Spec.Certificate) : List Bytes := c.entries.map fun x => ofByteArray
  x.certData

/-- The shipped trust store: `roots`, then `second`. The client holds it behind an `Arc`. -/
abbrev storeInst {S : Type} (sinst : _root_.tls_client.verify.ServerVerifier S) :=
  _root_.tls_client.alloc.sync.Arc.Insts.Tls_clientVerifyServerVerifier
    (_root_.tls_client.verify.Either.Insts.Tls_clientVerifyServerVerifier
      _root_.tls_client.roots.RootStore.Insts.Tls_clientVerifyServerVerifier sinst)

/-- The shipped trust store accepts what path validation accepts under the anchors of `roots`, and
what `second` accepts. -/
theorem store_law {S : Type} {sinst : _root_.tls_client.verify.ServerVerifier S} {answer : Answer}
    {roots : _root_.tls_client.roots.RootStore} {anchors : List TrustAnchor} {second : S}
    (hr : RootsRep roots anchors)
    (hroom : roots.prepared.val.length + roots.list.val.length ≤ Usize.max)
    (hs : TrustLaw sinst second answer) :
    TrustLaw (storeInst sinst) ⟨roots, second⟩ (either (verifyServer anchors) answer) :=
  arc_law (either_law (roots_law hr hroom) hs)

/-- **The shipped client authenticates its server.** When `is_connected` returns `true`, RFC 9846's
client is connected after the same octets, reads and writes under the same traffic secrets, and the
handshake authenticated the server (`Authentic`). In particular the server presented a chain that
X.509 path validation accepts under `anchors` for the configured name at the configured time, or
that the second store accepts. -/
theorem connected {E T : Type} {e : Entropy E} {tinst : _root_.tls_client.verify.ServerVerifier T}
    {answer : Answer} {anchors : List TrustAnchor}
    {config : _root_.tls_client.client.Config T} {server : _root_.tls_client.client.ServerName}
    {h : Tls.Spec.Hello}
    {x : _root_.tls_client.client.Client (Floor E) T hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {c : Tls.Spec.Connection} {rcv dlv : ByteArray}
    (hx : Runs (floor e) (authenticator e tinst) HashAbs
      (specConfig (either (verifyServer anchors) answer) config server) h x c rcv dlv)
    (hc : _root_.tls_client.client.Client.is_connected (floor e) (authenticator e tinst) x =
      ok true) :
    ∃ est, c.session = .connected est ∧
      Authentic (specConfig (either (verifyServer anchors) answer) config server) h est ∧
      (∃ b rest, rcv = b ++ rest ∧ Tls.Spec.Run
        (specConfig (either (verifyServer anchors) answer) config server) h b c) ∧
      (∃ r w ws, x.connection.io.read = some r ∧
        DirRep (floor e) est.suite est.serverApp c.seq r ∧
        x.connection.io.write = some w ∧ DirRep (floor e) est.suite est.clientApp ws w) ∧
      ∃ (chain : Tls.Spec.Certificate) (ee : Bytes) (inters : List Bytes),
        presented chain = ee :: inters ∧
        (verifyServer anchors ee inters (dateTime config.time) (refOfServer server) = .ok () ∨
          answer ee inters (dateTime config.time) (refOfServer server) = .ok ()) := by
  obtain ⟨est, h1, h2, h3, h4, -⟩ := connected_spec hx hc
  refine ⟨est, h1, h2, h3, h4, ?_⟩
  obtain ⟨n, fin, ver, e0, sent, ⟨before, cert, cv, chain, key, v, -, -, -, ha, -⟩, -⟩ := h2
  have ha : authenticateChain (either (verifyServer anchors) answer) (dateTime config.time)
      (refOfServer server) ((chain.entries.map (·.certData)).map ofByteArray) = .ok key := ha
  rw [List.map_map] at ha
  cases hp : presented chain with
  | nil =>
    rw [show chain.entries.map (ofByteArray ∘ (·.certData)) = [] from hp] at ha
    cases ha
  | cons ee inters =>
    rw [show chain.entries.map (ofByteArray ∘ (·.certData)) = ee :: inters from hp] at ha
    refine ⟨chain, ee, inters, hp, either_ok.mp ?_⟩
    unfold authenticateChain at ha
    simp only at ha
    generalize either (verifyServer anchors) answer ee inters (dateTime config.time)
      (refOfServer server) = a at ha ⊢
    cases a with
    | ok u => rfl
    | error x => cases ha

/-! ## Every client the caller can hold -/

/-- `x` is what `Client::new` and then any calls on it return, when the calls took `rcv` from the
server and gave the caller `dlv`. `close` ends the client, and so does a call that fails it: by
`failed_spec`, every later call returns the same error. -/
inductive Used {E T : Type} (e : Entropy E) (tinst : _root_.tls_client.verify.ServerVerifier T)
    (p : Floor E) (config : _root_.tls_client.client.Config T)
    (server : _root_.tls_client.client.ServerName) :
    _root_.tls_client.client.Client (Floor E) T hash.Hash record.Key kex.EcdhKey kex.KemKey →
      ByteArray → ByteArray → Prop where
  | new {cached x} (h : _root_.tls_client.client.Client.new (floor e) (authenticator e tinst) p
      config server cached = ok (.Ok x)) :
      Used e tinst p config server x ByteArray.empty ByteArray.empty
  | input {x rcv dlv data n y} (hx : Used e tinst p config server x rcv dlv)
      (h : _root_.tls_client.client.Client.input (floor e) (authenticator e tinst) x data =
        ok (.Ok n, y)) :
      Used e tinst p config server y (rcv ++ bs (data.val.take n.val)) dlv
  | write {x rcv dlv data r y} (hx : Used e tinst p config server x rcv dlv)
      (h : _root_.tls_client.client.Client.write (floor e) (authenticator e tinst) x data =
        ok (r, y)) (hr : (∃ n, r = .Ok n) ∨
        r = .Err .BufferFull ∧ ∀ e, y.connection.phase ≠ .Failed e) :
      Used e tinst p config server y rcv dlv
  | read {x rcv dlv out n y out'} (hx : Used e tinst p config server x rcv dlv)
      (h : _root_.tls_client.client.Client.read (floor e) (authenticator e tinst) x out =
        ok (.Ok n, y, out')) :
      Used e tinst p config server y rcv (dlv ++ bs (out'.val.take n.val))
  | consume {x rcv dlv n y} (hx : Used e tinst p config server x rcv dlv)
      (hn : n.val ≤ x.connection.io.out.val.length)
      (h : _root_.tls_client.client.Client.consume_output (floor e) (authenticator e tinst) x n =
        ok y) :
      Used e tinst p config server y rcv dlv
  | release {x rcv dlv y} (hx : Used e tinst p config server x rcv dlv)
      (h : _root_.tls_client.client.Client.release_buffers (floor e) (authenticator e tinst) x =
        ok y) :
      Used e tinst p config server y rcv dlv

theorem of_ok {α : Type} {m : Result α} {a : α} {q : α → Prop} (h : m = ok a) (hs : m ⦃ q ⦄) :
    q a := by
  rw [h, WP.spec_ok] at hs; exact hs

/-- RFC 9846's client follows every client the caller can hold. -/
theorem used_runs {E T : Type} {e : Entropy E} {tinst : _root_.tls_client.verify.ServerVerifier T}
    {p : Floor E} {answer : Answer} {config : _root_.tls_client.client.Config T}
    {server : _root_.tls_client.client.ServerName}
    {x : _root_.tls_client.client.Client (Floor E) T hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {rcv dlv : ByteArray} (hf : EntropyLaw e p.entropy) (ht : TrustLaw tinst config.verifier answer)
    (hx : Used e tinst p config server x rcv dlv) :
    ∃ h c, FirstHello config h ∧ Runs (floor e) (authenticator e tinst) HashAbs
      (specConfig answer config server) h x c rcv dlv := by
  induction hx with
  | @new cached x h =>
    obtain ⟨h, c, _, h1, -, h2, -⟩ := of_ok h (started (server := server) hf ht cached)
    exact ⟨h, c, h1, h2⟩
  | input _ h ih =>
    obtain ⟨h', c, h1, h2⟩ := ih
    obtain ⟨-, -, ⟨c', h3⟩, -⟩ := of_ok h (client_input_spec h2 _)
    exact ⟨h', c', h1, h3⟩
  | write _ h hr ih =>
    obtain ⟨h', c, h1, h2⟩ := ih
    have h3 := of_ok h (client_write_spec h2 _)
    rcases hr with ⟨n, rfl⟩ | ⟨rfl, hl⟩
    · obtain ⟨-, -, _, _, _, _, -, h3, -⟩ := h3
      exact ⟨h', _, h1, h3⟩
    · rcases h3 with ⟨h3, -⟩ | ⟨-, _, _, h3, -⟩ | ⟨-, -, -, -, h3, -⟩
      · cases h3
      · exact ⟨h', _, h1, h3⟩
      · exact absurd h3 (hl _)
  | read _ h ih =>
    obtain ⟨h', c, h1, h2⟩ := ih
    obtain ⟨n, hn, -, -, -, -, h3⟩ := of_ok h (client_read_spec h2 _)
    cases hn
    exact ⟨h', c, h1, h3⟩
  | consume _ hn h ih =>
    obtain ⟨h', c, h1, h2⟩ := ih
    exact ⟨h', c, h1, (of_ok h (client_consume_spec h2 _ hn)).1⟩
  | release _ h ih =>
    rw [client_release_buffers_spec] at h
    obtain rfl := Result.ok_injective h
    exact ih

/-- **The client the SDK ships, end to end.** A client over `Floor<E>` and a store of `roots` then
`second`, after any calls, that reports it is connected: the server's octets make RFC 9846's client
connected under the same secrets, the handshake authenticated the server, and the server's chain
is one that RFC 5280's path validation accepts under `anchors`, or that the second store accepts.
Until then the caller has read no application data. -/
theorem shipped {E S : Type} {e : Entropy E} {sinst : _root_.tls_client.verify.ServerVerifier S}
    {p : Floor E} {answer : Answer} {anchors : List TrustAnchor}
    {config : _root_.tls_client.client.Config
      (_root_.tls_client.verify.Either _root_.tls_client.roots.RootStore S)}
    {server : _root_.tls_client.client.ServerName}
    {x : _root_.tls_client.client.Client (Floor E) _ hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {rcv dlv : ByteArray} (hf : EntropyLaw e p.entropy)
    (hr : RootsRep config.verifier.first anchors)
    (hroom : config.verifier.first.prepared.val.length + config.verifier.first.list.val.length ≤
      Usize.max)
    (hs : TrustLaw sinst config.verifier.second answer)
    (hx : Used e (storeInst sinst) p config server x rcv dlv) :
    (_root_.tls_client.client.Client.is_connected (floor e) (authenticator e (storeInst sinst)) x =
        ok true → ∃ h c est, FirstHello config h ∧ c.session = .connected est ∧
      Authentic (specConfig (either (verifyServer anchors) answer) config server) h est ∧
      (∃ b rest, rcv = b ++ rest ∧ Tls.Spec.Run
        (specConfig (either (verifyServer anchors) answer) config server) h b c) ∧
      (∃ r w ws, x.connection.io.read = some r ∧
        DirRep (floor e) est.suite est.serverApp c.seq r ∧
        x.connection.io.write = some w ∧ DirRep (floor e) est.suite est.clientApp ws w) ∧
      ∃ (chain : Tls.Spec.Certificate) (ee : Bytes) (inters : List Bytes),
        presented chain = ee :: inters ∧
        (verifyServer anchors ee inters (dateTime config.time) (refOfServer server) = .ok () ∨
          answer ee inters (dateTime config.time) (refOfServer server) = .ok ())) ∧
    (_root_.tls_client.client.Client.is_connected (floor e) (authenticator e (storeInst sinst)) x ≠
        ok true → dlv = ByteArray.empty) := by
  obtain ⟨h, c, h1, h2⟩ := used_runs hf (store_law hr hroom hs) hx
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨est, h3⟩ := connected h2 hc
    exact ⟨h, c, est, h1, h3⟩
  · refine unconnected_spec h2 ?_
    cases hh : c.session.handshaking with
    | true => rfl
    | false => exact absurd (by rw [connected_iff h2, hh]; rfl) hc

end TlsClientFloor
