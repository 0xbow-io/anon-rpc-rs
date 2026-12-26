import TlsClient.Proofs.DualFacts

/-!
# The dual client's accessors once connected

What `is_connected`, `suite_code` and `alpn_protocol` say about the state `st` that `ViewAt`
gives. `is_connected` is true exactly when `st` is connected; then `suite_code` is the code of
`st`'s suite (RFC 8446 section 4.1.3, RFC 5246 section 7.4.1.3) and `alpn_protocol` is its
application protocol (RFC 7301 section 3.1): the TLS 1.3 session's, or the TLS 1.2 accepted
ServerHello's.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.InboxP TlsClient.SuiteP
open TlsClient.ChecksP TlsClient.HkdfP
open TlsClient.Msgs12P TlsClient.Ccs12P TlsClient.Drv12P TlsClient.Rec12P TlsClient.Step12P

variable {P V H K E D Pk : Type}

/-- Whether the specification's client has finished its handshake: RFC 8446 section 4.4.4's
server Finished, or RFC 5246 section 7.4.9's. -/
def stConnected : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12 → Bool
  | .inl c => !c.session.handshaking
  | .inr c => !c.session.negotiating

/-- The code of the suite of a connected specification client: the TLS 1.3 session's, or the
TLS 1.2 accepted ServerHello's. -/
def stSuite : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12 → Option Nat
  | .inl c => match c.session with
    | .connected e => some e.suite.code
    | _ => none
  | .inr c => match c.session with
    | .connected acc _ => some acc.cipherSuite
    | _ => none

/-- The application protocol of a connected specification client (RFC 7301 section 3.1). -/
def stAlpn : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12 → Option ByteArray
  | .inl c => match c.session with
    | .connected e => e.alpn
    | _ => none
  | .inr c => match c.session with
    | .connected acc _ => acc.alpn
    | _ => none

theorem code12_spec (s : tls12.CipherSuite12) :
    ∃ i, tls12.CipherSuite12.code s = ok i ∧ i.val = Hello12P.code12 s := by
  cases s <;> exact ⟨_, rfl, rfl⟩

theorem alpn_get {alpn : Slice (Slice Std.U8)} {i : Std.Usize} {a : Slice Std.U8}
    (h : alpn.val[i.val]? = some a) :
    (do
      let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Slice Std.U8)) alpn i
      core.option.OptionShared0T.copied (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) o1) =
      ok (some a) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, core.option.OptionShared0T.copied,
    bind_ok]
  rw [Slice.getElem?_Usize_eq, h]

/-- `SessSim` keeps whether the handshake has finished, and a connected session's `Established`. -/
theorem sim_connected {s s' : Tls.Spec.Session} (h : SessSim s s') :
    (∀ e, s = .connected e → s' = .connected e) ∧ s'.handshaking = s.handshaking := by
  cases s <;> cases s' <;> simp_all [SessSim, Tls.Spec.Session.handshaking]

section
variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}

/-- A dual client that the specification's state `st` refines (`ViewAt`) reports `Connected`
exactly when `st` is connected, and then its suite code and application protocol are `st`'s. -/
theorem view_accessors {inst : provider.Provider P H K E D} {x : versions.dual.Core P V H K E D}
    {seen : List Std.U8} {dlv : ByteArray} {cfg12 : Tls.Spec.Tls12.Config12 Pk}
    {hV hD : Tls.Spec.Hello} {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : ViewAt pinst Abs cfg cfg12 hV hD x seen dlv st) :
    (versions.dual.Core.status inst vinst x = ok client.Status.Connected ↔ stConnected st = true) ∧
    (stConnected st = true →
      (∃ i, versions.dual.Core.suite_code inst vinst x = ok (some i) ∧ stSuite st = some i.val) ∧
      ∃ a, versions.dual.Core.alpn_protocol inst vinst x = ok a ∧
        a.map (fun s => bs s.val) = stAlpn st) := by
  cases st with
  | inl c =>
    rcases hv with ⟨hl, a, seq, hph, -, -, rfl, -, -⟩ |
      ⟨conn, sn, h2, k0, c13, pre, post, b, hph, -, -, hd, -, hsim⟩
    · have hn : stConnected (.inl (preConn hD seq hl.inbox.hs.val)) = false := rfl
      simp only [hn, Bool.false_eq_true, iff_false, false_implies, and_true]
      unfold versions.dual.Core.status
      rw [hph]
      simp
    · have hs : (∀ e, c13.session = .connected e → c.session = .connected e) ∧
          c.session.handshaking = c13.session.handshaking := by
        rcases hsim with ⟨hs, -⟩ | ⟨-, -, -, rfl, -⟩
        · exact sim_connected hs.session
        · exact ⟨fun _ h => h, rfl⟩
      obtain ⟨st0, ws, hl0, -, hh⟩ := hd.between.live
      have hhs := handshaking_spec hh
      cases hcs : c13.session with
      | connected e =>
        rw [hcs] at hh
        obtain ⟨cn, rfl, he, -⟩ := hh
        have hce := hs.1 e hcs
        have hc : stConnected (.inl c) = true := by
          simp [stConnected, hce, Tls.Spec.Session.handshaking]
        simp only [hc, iff_true, true_implies]
        refine ⟨?_, ?_, ?_⟩
        · unfold versions.dual.Core.status connection.Connection.status
          rw [hph]; dsimp only; rw [hl0]
        · obtain ⟨i, hi, hiv⟩ := ok_of_spec (code_spec cn.suite)
          refine ⟨i, ?_, ?_⟩
          · unfold versions.dual.Core.suite_code connection.Connection.connected
            rw [hph]; dsimp only; rw [hl0]
            simp [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, hi]
          · simp [stSuite, hce, hiv, he.suite]
        · unfold versions.dual.Core.alpn_protocol connection.Connection.connected
          rw [hph]; dsimp only; rw [hl0]
          have ha := he.alpn
          simp only [stAlpn, hce]
          cases hal : cn.alpn with
          | none =>
            rw [hal] at ha
            exact ⟨none, by simp [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
              tls_client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              hal], ha.symm⟩
          | some i =>
            rw [hal] at ha
            obtain ⟨a, k1, k2⟩ := ha
            refine ⟨some a, ?_, k2.symm⟩
            simp only [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, hal,
              bind_ok]
            exact alpn_get k1
      | _ =>
        have hc : stConnected (.inl c) = false := by
          show (!c.session.handshaking) = false
          rw [hs.2, hcs]; rfl
        simp only [hc, Bool.false_eq_true, iff_false, false_implies, and_true]
        rw [hcs] at hhs
        unfold versions.dual.Core.status connection.Connection.status
        rw [hph]; dsimp only; rw [hl0]
        cases st0 <;> simp_all [isConnected, Tls.Spec.Session.handshaking]
  | inr c =>
    obtain ⟨conn, sn, o0, l0, b, hph, -, hd, -, -⟩ := hv
    obtain ⟨st0, hl0, hrep⟩ := hd.between.live
    cases hcs : c.session with
    | connected acc f =>
      rw [hcs] at hrep
      obtain ⟨cc, rfl⟩ : ∃ cc, st0 = .Connected cc := by
        cases st0 <;> first | exact ⟨_, rfl⟩ | exact hrep.elim
      obtain ⟨hsu, hal⟩ := hrep
      have hc : stConnected (.inr c) = true := by simp [stConnected, hcs, Tls.Spec.Tls12.Session12.negotiating]
      simp only [hc, iff_true, true_implies]
      refine ⟨?_, ?_, ?_⟩
      · unfold versions.dual.Core.status tls12.connection.Connection12.status
        rw [hph]; dsimp only; rw [hl0]
      · obtain ⟨i, hi, hiv⟩ := code12_spec cc.suite
        refine ⟨i, ?_, ?_⟩
        · unfold versions.dual.Core.suite_code tls12.connection.Connection12.connected
          rw [hph]; dsimp only; rw [hl0]
          simp [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, hi]
        · simp [stSuite, hcs, hiv, hsu]
      · unfold versions.dual.Core.alpn_protocol tls12.connection.Connection12.connected
        rw [hph]; dsimp only; rw [hl0]
        simp only [stAlpn, hcs]
        cases hc1 : cc.alpn with
        | none =>
          rw [hc1] at hal
          cases ha : acc.alpn with
          | none =>
            exact ⟨none, by simp [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
              tls_client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              hc1], rfl⟩
          | some _ => rw [ha] at hal; exact hal.elim
        | some i =>
          rw [hc1] at hal
          cases ha : acc.alpn with
          | none => rw [ha] at hal; exact hal.elim
          | some nm =>
            rw [ha] at hal
            obtain ⟨a, k1, k2⟩ := hal
            refine ⟨some a, ?_, by simp [k2]⟩
            simp only [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch, hc1,
              bind_ok]
            exact alpn_get k1
    | _ =>
      have hc : stConnected (.inr c) = false := by simp [stConnected, hcs, Tls.Spec.Tls12.Session12.negotiating]
      simp only [hc, Bool.false_eq_true, iff_false, false_implies, and_true]
      unfold versions.dual.Core.status tls12.connection.Connection12.status
      rw [hph]; dsimp only; rw [hl0]
      rw [hcs] at hrep
      cases st0 <;> first | exact hrep.elim | simp [client.Status.Insts.CoreCmpPartialEqStatus.eq]

/-- What an `Ok n` of `Core::write` from `x` to `y` put in the output, for the specification's
state `st`: the records that carry the first `n` octets of `data` under the client's keys of `st`'s
session, at the sequence number of the client's write state, which moves one on. -/
def WroteAt (pinst : prf.PrfProvider P H K E D) (st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12)
    (x y : versions.dual.Core P V H K E D) (data : Slice Std.U8) (n : Std.Usize) : Prop :=
      (∃ c e e' ws seq o conn conn', st = .inl c ∧ c.session = .connected e ∧
        x.phase = .Tls13 conn ∧ y.phase = .Tls13 conn' ∧ ws ≤ keyUpdateAfter ∧
        SentAt e e' ws seq (bs (data.val.take n.val)) o ∧
        bs conn'.io.out.val = bs conn.io.out.val ++ o ∧
        (∃ p, conn.io.write = some p ∧ DirRep pinst.providerProviderInst e.suite e.clientApp ws p) ∧
        ∃ p', conn'.io.write = some p' ∧
          DirRep pinst.providerProviderInst e'.suite e'.clientApp (seq + 1) p') ∨
      (∃ c acc f seq r conn conn', st = .inr c ∧ c.session = .connected acc f ∧
        x.phase = .Tls12 conn ∧ y.phase = .Tls12 conn' ∧
        Tls.Spec.Tls12.protectRecord12 (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv seq
          (Tls.Spec.Tls12.explicitNonce (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq)
          .applicationData (bs (data.val.take n.val)) = some r ∧
        bs conn'.out.val = bs conn.out.val ++ r ∧
        (∃ p, conn.write = some p ∧ Protect12P.ProtRep12 pinst.providerProviderInst.RecordKeyInst
          (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq p) ∧
        ∃ p', conn'.write = some p' ∧ Protect12P.ProtRep12 pinst.providerProviderInst.RecordKeyInst
          (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
          (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase (seq + 1) p')

/-- `Core::write` of a dual client that the specification's state `st` refines (`ViewAt`): an `Ok n`
put in the output the records that carry the first `n` octets, under the client's keys of `st`'s
session at the sequence number of the client's write state, which moves one on. For TLS 1.3 that
is RFC 8446 section 5's record under `client_application_traffic_secret_N`, after a KeyUpdate
when section 5.5's limit is reached (`SentAt`); for TLS 1.2, RFC 5246 section 6.2.3.3's record
under the flight's `client_write_key` (section 6.3). -/
theorem view_write {inst : provider.Provider P H K E D} {x : versions.dual.Core P V H K E D}
    {seen : List Std.U8} {dlv : ByteArray} {cfg12 : Tls.Spec.Tls12.Config12 Pk}
    {hV hD : Tls.Spec.Hello} {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : ViewAt pinst Abs cfg cfg12 hV hD x seen dlv st)
    (law : HkdfP.HmacLaw pinst.providerProviderInst x.provider)
    (klaw : KeyLaw pinst.providerProviderInst x.provider) (hdit : DitHolds)
    (data : Slice Std.U8) :
    versions.dual.Core.write pinst.providerProviderInst vinst x data ⦃ y => ∀ n, y.1 = .Ok n →
      WroteAt pinst st x y.2 data n ⦄ := by
  unfold versions.dual.Core.write
  cases st with
  | inl c =>
    rcases hv with ⟨hl, a, seq, hph, -⟩ |
      ⟨conn, sn, h2, k0, c13, pre, post, b, hph, -, -, hd, -, hsim⟩
    · rw [hph]; simp only [WP.spec_ok]; intro n hn; cases hn
    · have hs : ∀ e, c13.session = .connected e → c.session = .connected e := by
        rcases hsim with ⟨hs, -⟩ | ⟨-, -, -, rfl, -⟩
        · exact (sim_connected hs.session).1
        · exact fun _ h => h
      rw [hph]
      dsimp only
      apply WP.spec_bind (write_seq_spec law klaw hd data)
      rintro ⟨r, c1⟩ hy
      show (ok (r, _)) ⦃ _ ⦄
      rw [WP.spec_ok]
      intro n hn
      cases hn
      obtain ⟨-, -, e, e', ws, sq, o, k1, -, k2, k3, k4, k5, k6⟩ := hy
      unfold WroteAt
      exact Or.inl ⟨c, e, e', ws, sq, o, conn, c1, rfl, hs e k1, hph, rfl, k2, k3, k4, k5, k6⟩
  | inr c =>
    obtain ⟨conn, sn, o0, l0, b, hph, -, hd, -, -⟩ := hv
    rw [hph]
    dsimp only
    apply WP.spec_bind (Drv12P.write12_seq_spec hdit hd data)
    rintro ⟨r, c1⟩ hy
    show (ok (r, _)) ⦃ _ ⦄
    rw [WP.spec_ok]
    intro n hn
    cases hn
    obtain ⟨-, -, -, acc, f, sq, rr, k1, k2, k3, k4, k5⟩ := hy
    unfold WroteAt
    exact Or.inr ⟨c, acc, f, sq, rr, conn, c1, rfl, k1, hph, rfl, k2, k3, k4, k5⟩

/-- `is_connected` of a dual client is whether its phase reports `Connected`. -/
theorem is_connected_dual {inst : provider.Provider P H K E D}
    {d : versions.dual.Dual P V H K E D} :
    versions.Client.is_connected inst vinst ⟨.Dual d⟩ = ok true ↔
      versions.dual.Core.status inst vinst d.core = ok client.Status.Connected := by
  show (do
      let s ← versions.dual.Core.status inst vinst d.core
      client.Status.Insts.CoreCmpPartialEqStatus.eq s client.Status.Connected) = ok true ↔ _
  constructor
  · intro h
    rcases connected_phase h with ⟨c, cs, h1, h2, h3⟩ | ⟨c, cc, h1, h2⟩
    · cases cs <;> simp only [isConnected, Bool.false_eq_true] at h3
      simp only [versions.dual.Core.status, h1, connection.Connection.status, h2]
    · simp only [versions.dual.Core.status, h1, tls12.connection.Connection12.status, h2]
  · intro h
    rw [h, bind_ok]
    first
      | rfl
      | simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant]

/-- **The dual client's accessors.** For every client from `Client::with_tls12` that has not
failed, the state `st` of `dual_held`: `is_connected` is true exactly when `st` has finished its
handshake, and then `suite_code` is the code of `st`'s suite and `alpn_protocol` its application
protocol, those of the TLS 1.3 session (RFC 8446 section 4.1.3, 4.4.4) or of the TLS 1.2
accepted ServerHello (RFC 5246 section 7.4.1.3, RFC 7301 section 3.1). -/
theorem dual_accessors {cfg : Tls.Spec.ClientConfig Pk} {auth : Tls.Spec.Authentication Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop}
    {p : P} {config : client.Config V} {server : client.ServerName}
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
      (versions.Client.is_connected pinst.providerProviderInst vinst v = ok true ↔
        stConnected st = true) ∧
      (stConnected st = true →
        (∃ i, versions.Client.suite_code pinst.providerProviderInst vinst v = ok (some i) ∧
          stSuite st = some i.val) ∧
        ∃ a, versions.Client.alpn_protocol pinst.providerProviderInst vinst v = ok a ∧
          a.map (fun s => bs s.val) = stAlpn st) := by
  obtain ⟨d, hV, hD, cfg12, m, seen, rfl, -, -, -, -, -, hacc, -⟩ :=
    dual_held hguard law law12 glaw hdit hv
  obtain ⟨hrcv, st, hst⟩ := hacc hok
  obtain ⟨hiff, hget⟩ := view_accessors (inst := pinst.providerProviderInst) (vinst := vinst) hst
  exact ⟨d, hV, hD, cfg12, seen, st, rfl, hrcv, hst, is_connected_dual.trans hiff, hget⟩

/-- **The dual client's writes.** For every client from `Client::with_tls12` that has not failed,
the state `st` of `dual_held`: an `Ok n` of `write` puts in the output the records that carry the
first `n` octets under the client's keys of `st`'s session, at the sequence number of the client's
write state, which moves one on (`WroteAt`): RFC 8446 section 5's records under
`client_application_traffic_secret_N`, or RFC 5246 section 6.2.3.3's under the flight's
`client_write_key`. -/
theorem dual_write {cfg : Tls.Spec.ClientConfig Pk} {auth : Tls.Spec.Authentication Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop}
    {p : P} {config : client.Config V} {server : client.ServerName}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v w : versions.Client P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldD pinst vinst p config server v hello rcv dlv)
    (hok : versions.Client.error pinst.providerProviderInst vinst v = ok none)
    {data : Slice Std.U8} {n : Std.Usize}
    (hw : versions.Client.write pinst.providerProviderInst vinst v data = ok (.Ok n, w)) :
    ∃ d d' hV hD cfg12 seen st, v = ⟨.Dual d⟩ ∧ w = ⟨.Dual d'⟩ ∧ rcv = bs seen ∧
      ViewAt pinst Abs cfg cfg12 hV hD d.core seen dlv st ∧ WroteAt pinst st d.core d'.core data n := by
  obtain ⟨d, hV, hD, cfg12, m, seen, rfl, -, -, -, -, -, hacc, -⟩ :=
    dual_held hguard law law12 glaw hdit hv
  obtain ⟨hrcv, st, hst⟩ := hacc hok
  obtain ⟨d1, hV1, hD1, c1, m1, s1, h1, -, -, -, hinv, -⟩ := held_inv hguard law law12 glaw hdit hv
  have e1 : d1 = d := by cases h1; rfl
  rw [e1] at hinv
  obtain ⟨-, sn, -, hl, -⟩ := hinv
  rw [write_dual hguard] at hw
  obtain ⟨⟨r, y2⟩, hc, hy⟩ := ok_of_spec
    (view_write (inst := pinst.providerProviderInst) (vinst := vinst) hst hl.hmac hl.key hdit data)
  rw [hc, bind_ok] at hw
  change ok (r, (⟨.Dual ⟨y2⟩⟩ : versions.Client P V H K E D)) = ok (.Ok n, w) at hw
  simp only [ok.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  exact ⟨d, ⟨y2⟩, hV, hD, cfg12, seen, st, rfl, rfl, hrcv, hst, hy n rfl⟩

end

/-! ## Every arm of `ViewAt` can hold

`Fixed13` has its example in DualMeaning.lean. For the others, the specification's part of the
arm, on octets for which it holds. -/

/-- The first arm, before the inbox chooses: a record that isn't all there (`PartLen`), and the
specification's client in its first `WAIT_SH` after no whole record. -/
example (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk) (h : Tls.Spec.Hello) :
    PartLen [22#u8, 3#u8, 3#u8, 0#u8, 42#u8, 2#u8] ∧
      Tls.Spec.Dual.Runs cfg h cfg12 (bs ([22#u8, 3#u8, 3#u8, 0#u8, 42#u8, 2#u8].take 0))
        (.inl (preConn h 0 [])) :=
  ⟨Or.inr (by decide), by simpa [preConn] using Tls.Spec.Dual.runs_start cfg h cfg12⟩

/-- The TLS 1.3 arm's `Dual.Runs`: a `user_canceled` warning (RFC 8446 section 6.1)
keeps the client that TLS 1.3 chose in `WAIT_SH`, as after a header that fixes TLS 1.3 (the
`Fixed13` example). -/
example (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk) (h : Tls.Spec.Hello) :
    ∃ c, c.session = .waitSh h ∧
      Tls.Spec.Dual.Runs cfg h cfg12 (Tls.Spec.encodeRecord 21 0x0303 ⟨#[1, 90]⟩) (.inl c) := by
  have hr := Tls.Spec.Run.record (r := { type := 21, version := 0x0303, fragment := ⟨#[1, 90]⟩ })
    (Tls.Spec.Run.start (cfg := cfg) (h := h)) rfl
    (Tls.Spec.Receives.userCanceled (x := ⟨#[1, 90]⟩) (by decide)
      (by unfold Tls.Spec.Connection.openRecord; simp only [Tls.Spec.Session.serverSecret]; rfl) rfl
      (by decide) (by decide))
  rw [ByteArray.empty_append] at hr
  refine ⟨_, ?_, by decide +kernel, hr⟩
  rfl

/-- `Alt13`, alternative 18: a `change_cipher_spec` record whose octet isn't 1 (RFC 8446
section 5). -/
example (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) :
    Alt13 cfg h [20#u8, 3#u8, 3#u8, 0#u8, 1#u8, 2#u8] ∧
      Tls.Spec.Run cfg h ByteArray.empty (preConn h 0 []) := by
  refine ⟨⟨[20#u8, 3#u8, 3#u8, 0#u8, 1#u8, 2#u8], [], [], [], [20#u8, 3#u8, 3#u8, 0#u8, 1#u8, 2#u8],
    ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, 0#usize, 0#usize⟩,
    (List.append_nil _).symm, rfl, Plain.nil, pre_start cfg h, Or.inl ⟨?_, ?_, ?_, rfl, ?_⟩⟩, ?_⟩
  · unfold WholeRec recLen; decide
  · unfold recType; decide
  · unfold recLen; decide
  · simp
  · simpa [preConn] using (Tls.Spec.Run.start : Tls.Spec.Run cfg h ByteArray.empty _)

/-- A TLS 1.2 ServerHello with "extended_master_secret" (RFC 7627 section 5.1): type 2,
`server_version` 0x0303, a zero random, an empty session id, suite 0xC02F and null compression. -/
def shEms : ByteArray :=
  ⟨#[2, 0, 0, 44, 3, 3] ++ (List.replicate 32 (0 : UInt8)).toArray ++
    #[0, 0xC0, 0x2F, 0, 0, 4, 0, 23, 0, 0]⟩

/-- What the client keeps from `shEms`. -/
def accEms : Tls.Spec.Tls12.Accepted :=
  { cipherSuite := 0xC02F, serverRandom := ⟨(List.replicate 32 (0 : UInt8)).toArray⟩,
    statusAcked := false, alpn := none }

set_option maxRecDepth 100000 in
/-- The TLS 1.2 arm: an offer of suite 0xC02F takes `shEms` in its record, which chooses TLS 1.2,
to `waitCertificate` (RFC 5246 section 7.4.1.3). -/
example (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk) (h : Tls.Spec.Hello)
    (ho : cfg12.offer = ⟨[0xC02F], false, false, []⟩) :
    ∃ c, c.session = .waitCertificate accEms (cfg12.clientHello ++ shEms) ∧
      Tls.Spec.Dual.Runs cfg h cfg12 (Tls.Spec.encodeRecord 22 0x0303 shEms) (.inr c) := by
  have hacc : Tls.Spec.Tls12.onServerHello cfg12.offer shEms = .ok accEms := by
    rw [ho]; rfl
  have hs : Tls.Spec.Tls12.clientStep12 cfg12 (fun _ => ⟨ByteArray.empty, ByteArray.empty⟩)
      .waitServerHello shEms =
      .ok (.waitCertificate accEms (cfg12.clientHello ++ shEms), .nothing) := by
    unfold Tls.Spec.Tls12.clientStep12
    have h0 : shEms[0]!.toNat = Tls.Spec.HandshakeType.serverHello := by decide
    simp only [h0, ite_true, hacc]
    rfl
  have hr := Tls.Spec.Tls12.Run12.record (cfg := cfg12)
    (r := { type := 22, version := 0x0303, fragment := shEms }) Tls.Spec.Tls12.Run12.start rfl
    (Tls.Spec.Tls12.Receives12.handshake (x := shEms) (by decide) (by decide)
      (Tls.Spec.Tls12.Reads12.message (msg := shEms) (rest := ByteArray.empty)
        (Tls.Spec.Tls12.Reads12.refl _) (by simp [Tls.Spec.Tls12.Conn12.start])
        (by unfold Tls.Spec.IsMessage; decide) _ hs)
      (Or.inl (by simp)))
  rw [ByteArray.empty_append] at hr
  refine ⟨_, ?_, by decide +kernel, hr⟩
  rfl

end TlsClient.DualP
