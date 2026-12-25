import TlsClientFloor.Proofs.Shipped
import TlsClient.Proofs.Versions

/-!
# The exported `Client`, end to end

`Held` is every public `Client` over `Floor<E>` that `Client::new` and then any calls to `input`,
`write`, `read`, `consume_output` and `release_buffers` return. Each one holds, as its TLS 1.3
client, a `client::Client` that the same calls return (`held_used`). So `shipped` holds of the
public client too (`shipped_public`). Both take only that the opaque DIT guard's `set`
returns (`DitReturns`).
-/

open Aeneas Aeneas.Std Result
open tls_client_floor
open X509.Spec X509.Spec.Der
open X509Verify

namespace TlsClientFloor

open TlsClient TlsClient.SessionP TlsClient.AgreeP TlsClient.MessageP TlsClient.TrustP
  TlsClient.VersionsP TlsClient.EncodeP

/-- The public clients the caller can hold: what `Client::new` returns, and what each call on one
of them returns. A `write` that fails counts only for `BufferFull` on a client that reports no
error, as for `Used`, and `consume_output` takes at most the octets `output` returned. -/
inductive Held {E T : Type} (e : Entropy E) (tinst : _root_.tls_client.verify.ServerVerifier T)
    (p : Floor E) (config : _root_.tls_client.client.Config T)
    (server : _root_.tls_client.client.ServerName) :
    _root_.tls_client.versions.Client (Floor E) T hash.Hash record.Key kex.EcdhKey kex.KemKey →
      ByteArray → ByteArray → Prop where
  | new {cached v} (h : _root_.tls_client.versions.Client.new (floor e) (authenticator e tinst) p
      config server cached = ok (.Ok v)) :
      Held e tinst p config server v ByteArray.empty ByteArray.empty
  | input {v rcv dlv data n w} (hv : Held e tinst p config server v rcv dlv)
      (h : _root_.tls_client.versions.Client.input (floorPrf e) (authenticator e tinst) v data =
        ok (.Ok n, w)) :
      Held e tinst p config server w (rcv ++ bs (data.val.take n.val)) dlv
  | write {v rcv dlv data r w} (hv : Held e tinst p config server v rcv dlv)
      (h : _root_.tls_client.versions.Client.write (floor e) (authenticator e tinst) v data =
        ok (r, w)) (hr : (∃ n, r = .Ok n) ∨ r = .Err .BufferFull ∧
        _root_.tls_client.versions.Client.error (floor e) (authenticator e tinst) w = ok none) :
      Held e tinst p config server w rcv dlv
  | read {v rcv dlv out n w out'} (hv : Held e tinst p config server v rcv dlv)
      (h : _root_.tls_client.versions.Client.read (floor e) (authenticator e tinst) v out =
        ok (.Ok n, w, out')) :
      Held e tinst p config server w rcv (dlv ++ bs (out'.val.take n.val))
  | consume {v rcv dlv n w o} (hv : Held e tinst p config server v rcv dlv)
      (ho : _root_.tls_client.versions.Client.output (floor e) (authenticator e tinst) v = ok o)
      (hn : n.val ≤ o.val.length)
      (h : _root_.tls_client.versions.Client.consume_output (floor e) (authenticator e tinst) v n =
        ok w) :
      Held e tinst p config server w rcv dlv
  | release {v rcv dlv w} (hv : Held e tinst p config server v rcv dlv)
      (h : _root_.tls_client.versions.Client.release_buffers (floor e) (authenticator e tinst) v =
        ok w) :
      Held e tinst p config server w rcv dlv

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

/-- `error` reports none exactly when the connection has not failed. -/
theorem error_none {P V H K E D H' K' E' D' : Type}
    (inst : _root_.tls_client.provider.Provider P H K E D)
    (vinst : _root_.tls_client.verify.Authenticator V P H' K' E' D')
    (x : _root_.tls_client.client.Client P V H K E D)
    (h : _root_.tls_client.client.Client.error inst vinst x = ok none) :
    ∀ err, x.connection.phase ≠ .Failed err := by
  intro err hf
  unfold _root_.tls_client.client.Client.error _root_.tls_client.connection.Connection.error at h
  rw [hf] at h
  exact absurd (ok_inj h) (by simp)

/-- `output` is the connection's queued octets. -/
theorem output_val {P V H K E D H' K' E' D' : Type}
    (inst : _root_.tls_client.provider.Provider P H K E D)
    (vinst : _root_.tls_client.verify.Authenticator V P H' K' E' D')
    (x : _root_.tls_client.client.Client P V H K E D) {o : Slice Std.U8}
    (h : _root_.tls_client.client.Client.output inst vinst x = ok o) :
    o.val.length = x.connection.io.out.val.length := by
  unfold _root_.tls_client.client.Client.output _root_.tls_client.connection.Connection.output
    at h
  rw [← ok_inj h]
  simp [alloc.vec.Vec.deref]

/-- Every public client the caller holds is a TLS 1.3 client that `Used` covers. -/
theorem held_used {E T : Type} {e : Entropy E} {tinst : _root_.tls_client.verify.ServerVerifier T}
    {p : Floor E} {config : _root_.tls_client.client.Config T}
    {server : _root_.tls_client.client.ServerName}
    {v : _root_.tls_client.versions.Client (Floor E) T hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {rcv dlv : ByteArray} (hdit : DitReturns)
    (hv : Held e tinst p config server v rcv dlv) :
    ∃ x, v = tls13 x ∧ Used e tinst p config server x rcv dlv := by
  induction hv with
  | @new cached v h =>
    rw [VersionsP.new_eq _ _ hdit] at h
    obtain ⟨r, hr, hk⟩ := bind_ok_run h
    cases r with
    | Ok x =>
      have hv : core.result.Result.Ok (tls13 x) = core.result.Result.Ok v := ok_inj hk
      obtain rfl : tls13 x = v := by injection hv
      exact ⟨x, rfl, .new hr⟩
    | Err err =>
      have hv : core.result.Result.Err err = core.result.Result.Ok v := ok_inj hk
      cases hv
  | input _ h ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    rw [VersionsP.input_eq _ hdit] at h
    obtain ⟨⟨r, y⟩, hr, hk⟩ := bind_ok_run h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hk)
    exact ⟨y, rfl, .input hx hr⟩
  | write _ h hr ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    rw [VersionsP.write_eq _ _ hdit] at h
    obtain ⟨⟨r', y⟩, hr', hk⟩ := bind_ok_run h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hk)
    refine ⟨y, rfl, .write hx hr' ?_⟩
    rcases hr with hn | ⟨hb, he⟩
    · exact Or.inl hn
    · rw [VersionsP.error_eq] at he
      exact Or.inr ⟨hb, error_none _ _ y he⟩
  | read _ h ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    rw [VersionsP.read_eq _ _ hdit] at h
    obtain ⟨⟨r, y, o⟩, hr, hk⟩ := bind_ok_run h
    obtain ⟨rfl, hyo⟩ := Prod.mk.inj (ok_inj hk)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyo
    exact ⟨y, rfl, .read hx hr⟩
  | consume _ ho hn h ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    rw [VersionsP.output_eq] at ho
    rw [VersionsP.consume_output_eq] at h
    obtain ⟨y, hy, hk⟩ := bind_ok_run h
    obtain rfl := ok_inj hk
    exact ⟨y, rfl, .consume hx (by rw [← output_val _ _ x ho]; exact hn) hy⟩
  | release _ h ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    rw [VersionsP.release_buffers_eq _ _ hdit] at h
    obtain ⟨y, hy, hk⟩ := bind_ok_run h
    obtain rfl := ok_inj hk
    exact ⟨y, rfl, .release hx hy⟩

/-- **The exported client, end to end.** `shipped` for the public `Client` from `Client::new`: once
`is_connected` returns `true`, the server's octets make RFC 9846's client connected under the same
secrets, the handshake authenticated the server, and its chain is one that RFC 5280's path
validation accepts under `anchors`, or that the second store accepts. Until then the caller has
read no application data. -/
theorem shipped_public {E S : Type} {e : Entropy E}
    {sinst : _root_.tls_client.verify.ServerVerifier S} {p : Floor E} {answer : Answer}
    {anchors : List TrustAnchor}
    {config : _root_.tls_client.client.Config
      (_root_.tls_client.verify.Either _root_.tls_client.roots.RootStore S)}
    {server : _root_.tls_client.client.ServerName}
    {v : _root_.tls_client.versions.Client (Floor E) _ hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {rcv dlv : ByteArray} (hf : EntropyLaw e p.entropy)
    (hr : RootsRep config.verifier.first anchors)
    (hroom : config.verifier.first.prepared.val.length + config.verifier.first.list.val.length ≤
      Usize.max)
    (hs : TrustLaw sinst config.verifier.second answer)
    (hdit : DitReturns) (hv : Held e (storeInst sinst) p config server v rcv dlv) :
    ∃ x, v = tls13 x ∧
    (_root_.tls_client.versions.Client.is_connected (floor e) (authenticator e (storeInst sinst))
        v =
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
    (_root_.tls_client.versions.Client.is_connected (floor e) (authenticator e (storeInst sinst))
        v ≠
        ok true → dlv = ByteArray.empty) := by
  obtain ⟨x, rfl, hx⟩ := held_used hdit hv
  refine ⟨x, rfl, ?_⟩
  rw [VersionsP.is_connected_eq]
  exact shipped hf hr hroom hs hx

end TlsClientFloor
