import TlsClient.Proofs.DualHeld

/-!
# The dual client's public facts

What `version`, `peer_closed` and the application data waiting to be read say about the state
`st` that `dual_held` gives: the version that the first ServerHello chose (RFC 8446 section
4.2.1, RFC 5246 section 7.4.1.3), the server's `close_notify` (RFC 8446 section 6.1, RFC 5246
section 7.2.1), and the specification's received application data, which is what the caller has
read followed by what waits.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.InboxP
open TlsClient.Msgs12P TlsClient.Ccs12P TlsClient.Drv12P TlsClient.Rec12P

variable {P V H K E D Pk : Type}

/-- Whether the specification's client has read the server's `close_notify`. -/
def stClosed : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12 → Bool
  | .inl c => c.closed
  | .inr c => c.closed

/-- The application data that the specification's client has received. -/
def stReceived : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12 → ByteArray
  | .inl c => c.received
  | .inr c => c.received

/-- The application data that waits in the client for `read`. -/
def Waiting : versions.dual.Phase P H K E D → ByteArray
  | .Tls13 c => bs ((c.rx.val.take c.plain_end.val).drop c.plain_at.val)
  | .Tls12 c => bs ((c.rx.val.take c.plain_end.val).drop c.plain_at.val)
  | _ => ByteArray.empty

theorem drop_idle (l : List Std.U8) (n : Nat) : (l.take n).drop n = [] := by
  simp

section
variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}

/-- A state that `ViewAt` gives: `peer_closed` is its `closed`, and its received application data
is what the caller read followed by what waits. -/
theorem view_facts {inst : provider.Provider P H K E D} {x : versions.dual.Core P V H K E D}
    {seen : List Std.U8} {dlv : ByteArray} {cfg12 : Tls.Spec.Tls12.Config12 Pk}
    {hV hD : Tls.Spec.Hello} {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : ViewAt pinst Abs cfg cfg12 hV hD x seen dlv st) :
    versions.dual.Core.peer_closed inst vinst x = ok (stClosed st) ∧
      stReceived st = dlv ++ Waiting x.phase := by
  unfold versions.dual.Core.peer_closed
  cases st with
  | inl c =>
    rcases hv with ⟨hl, a, seq, hph, -, -, rfl, -, hdl⟩ |
      ⟨conn, sn, h2, _, c13, pre, post, b, hph, -, -, hd, -, hsim⟩
    · rw [hph]
      subst hdl
      refine ⟨rfl, ?_⟩
      simp [stReceived, preConn, Waiting]
    · rw [hph]
      dsimp only
      have hcl : c.closed = c13.closed ∧ c.received = c13.received := by
        rcases hsim with ⟨hs, -⟩ | ⟨-, -, -, rfl, -⟩
        · exact ⟨hs.closed, hs.received⟩
        · exact ⟨rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · unfold connection.Connection.impl.peer_closed
        rw [hd.between.closed]
        simp only [stClosed, hcl.1]
      · simp only [stReceived, Waiting, hcl.2]
        rcases hd.run with ⟨hidle, -, -, hrec, -⟩ | ⟨-, data, hrec, -, -, hdata⟩
        · rw [hrec, hidle, drop_idle]; simp
        · rw [hrec, hdata]
  | inr c =>
    obtain ⟨conn, sn, o0, l0, b, hph, -, hd, -, -⟩ := hv
    rw [hph]
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold tls12.connection.Connection12.impl.peer_closed
      rw [hd.between.closed]
      rfl
    · simp only [stReceived, Waiting]
      rcases hd.run with ⟨hidle, -, -, hrec, -⟩ | ⟨-, data, hrec, -, -, hdata⟩
      · rw [hrec, hidle, drop_idle]; simp
      · rw [hrec, hdata]

/-- The version `version` reports once the client is connected: TLS 1.3 (0x0304) on a TLS 1.3
phase, TLS 1.2 (0x0303) on a TLS 1.2 phase. -/
theorem version_connected {inst : provider.Provider P H K E D} {d : versions.dual.Dual P V H K E D}
    (h : versions.Client.is_connected inst vinst ⟨.Dual d⟩ = ok true) :
    (versions.Client.version inst vinst ⟨.Dual d⟩ = ok (some messages.TLS13) ∧
        ∃ c, d.core.phase = .Tls13 c) ∨
      (versions.Client.version inst vinst ⟨.Dual d⟩ = ok (some messages.TLS12) ∧
        ∃ c, d.core.phase = .Tls12 c) := by
  have hv : versions.Client.version inst vinst ⟨.Dual d⟩ =
      versions.dual.Core.version inst vinst d.core := rfl
  rw [hv]
  unfold versions.dual.Core.version
  rcases connected_phase h with ⟨c, cs, h1, h2, h3⟩ | ⟨c, cc, h1, h2⟩
  · refine Or.inl ⟨?_, c, h1⟩
    rw [h1]
    dsimp only
    unfold connection.Connection.is_connected connection.Connection.status
    rw [h2]
    cases cs <;> simp_all [isConnected, client.Status.Insts.CoreCmpPartialEqStatus.eq,
      client.Status.read_discriminant]
  · refine Or.inr ⟨?_, c, h1⟩
    rw [h1]
    dsimp only
    unfold tls12.connection.Connection12.connected
    rw [h2]
    simp

/-- **The dual client's public facts.** For every client from `Client::with_tls12` that has not
failed, the state `st` of `dual_held`: `peer_closed` is `st`'s `closed`, true only after the
server's `close_notify`; `st`'s received application data is what the caller has read followed
by what waits to be read; and once `is_connected` is true, `version` is 0x0304 with `st` a TLS 1.3
connection, or 0x0303 with `st` a TLS 1.2 connection. -/
theorem dual_facts {p : P} {config : client.Config V} {server : client.ServerName}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : versions.Client P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldD pinst vinst p config server v hello rcv dlv)
    (hok : versions.Client.error pinst.providerProviderInst vinst v = ok none) :
    ∃ d hV hD cfg12 seen st, v = ⟨.Dual d⟩ ∧ rcv = bs seen ∧
      ViewAt pinst Abs cfg cfg12 hV hD d.core seen dlv st ∧
      versions.Client.peer_closed pinst.providerProviderInst vinst v = ok (stClosed st) ∧
      stReceived st = dlv ++ Waiting d.core.phase ∧
      (versions.Client.is_connected pinst.providerProviderInst vinst v = ok true →
        (versions.Client.version pinst.providerProviderInst vinst v = ok (some messages.TLS13) ∧
            ∃ c, st = .inl c) ∨
          (versions.Client.version pinst.providerProviderInst vinst v = ok (some messages.TLS12) ∧
            ∃ c, st = .inr c)) := by
  obtain ⟨d, hV, hD, cfg12, m, seen, rfl, -, -, -, -, -, hacc, -⟩ :=
    dual_held hguard law law12 glaw hdit hv
  obtain ⟨hrcv, st, hst⟩ := hacc hok
  obtain ⟨hpc, hrec⟩ := view_facts (inst := pinst.providerProviderInst) (vinst := vinst) hst
  refine ⟨d, hV, hD, cfg12, seen, st, rfl, hrcv, hst, hpc, hrec, fun hc => ?_⟩
  rcases version_connected hc with ⟨hver, c, hph⟩ | ⟨hver, c, hph⟩
  · refine Or.inl ⟨hver, ?_⟩
    cases st with
    | inl c' => exact ⟨c', rfl⟩
    | inr c' =>
      obtain ⟨conn, -, -, -, -, h4, -⟩ := hst
      rw [hph] at h4; cases h4
  · refine Or.inr ⟨hver, ?_⟩
    cases st with
    | inr c' => exact ⟨c', rfl⟩
    | inl c' =>
      rcases hst with ⟨hl, -, -, h4, -⟩ | ⟨conn, -, -, -, -, -, -, -, h4, -⟩
      · rw [hph] at h4; cases h4
      · rw [hph] at h4; cases h4

end

end TlsClient.DualP
