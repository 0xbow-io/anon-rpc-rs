import TlsClient.Proofs.DualCore
import TlsClient.Proofs.Client
import TlsClient.Proofs.Versions

/-!
# `Client::with_tls12`

The public client that offers TLS 1.3 and TLS 1.2: `with_tls12` queues the dual ClientHello and
`input` keeps `CoreInv` over the server's octets in pieces of any length.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP
open TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- The first flight and the phase that waits for the server: the 1.3 view `hV` and the dual
hello `hD` of the ClientHello in `out`. -/
def Begun (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (auth : Tls.Spec.Authentication Pk) (rel : x509_verify.signature.PublicKey → Pk → Prop)
    (x : versions.dual.Core P V H K E D) : Prop :=
  ∃ hV hD cfg12 hl, x.phase = .Hello hl ∧
    Tls.Spec.encodeClientHello hD.hello = .ok (bs hl.first.val) ∧
    bs hl.out.val = Tls.Spec.encodeRecord 22 0x0301 (bs hl.first.val) ∧
    CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x [] ByteArray.empty

/-- `Core::new`: the dual first flight, or an error of the configuration or of the provider. -/
theorem core_new_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    versions.dual.Core.new pinst vinst p config server cached ⦃ r => match r with
      | .Ok x => Begun pinst vinst Abs cfg auth rel x
      | .Err e => LocalErr e ⦄ := by
  have hconf : LocalErr .Config := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  unfold versions.dual.Core.new
  step with protocols_spec config.alpn as ⟨b, hb⟩
  by_cases hb1 : b = true
  swap
  · rw [ite_of_neg hb1, WP.spec_ok]; exact hconf
  rw [ite_of_pos hb1]
  step with name_valid_spec server as ⟨b', hb'⟩
  by_cases hb2 : b' = true
  swap
  · rw [ite_of_neg hb2, WP.spec_ok]; exact hconf
  rw [ite_of_pos hb2]
  obtain ⟨h1, h2⟩ := hb hb1
  obtain ⟨h3, h4⟩ := hb' hb2
  have henv : EnvOk (⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ : handshake.Env P V) :=
    ⟨fun n hn => ⟨(h3 n hn).1, (h3 n hn).2.trans (by norm_num)⟩, h1, h2⟩
  simp only [lift, bind_ok]
  step with start_spec (vinst := vinst) henv Abs glaw hdit cached as ⟨r, hr⟩
  cases r with
  | Err e => question; exact hr
  | Ok hl =>
    question
    step with owned_name_spec server (fun d hd => (h3 d hd).2) h4 as ⟨o, ho⟩
    obtain ⟨hV, hD, hst⟩ := hr
    refine ⟨hV, hD, cfg12Of auth config.alpn hl.offer_12 hl.first.val, hl, rfl, hst.core.sent.1,
      hst.out, hst.core.sim, server, ho, law henv, law12 _ _, hst.core,
      ⟨ByteArray.empty, by rw [ByteArray.empty_append]; exact hst.out⟩, rfl, hst.inbox.1, rfl, ⟨0, ?_⟩,
      ⟨0, ?_⟩⟩
    · rw [hst.inbox.2]; exact undecided_empty cfg hV
    · rw [hst.inbox.2]; exact undecided_empty cfg hD

/-- `Client::with_tls12`: a client that offers TLS 1.3 and TLS 1.2 and has queued the dual
ClientHello, or an error of the configuration or of the provider. -/
theorem with_tls12_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hguard : VersionsP.DitReturns) (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    versions.Client.with_tls12 pinst vinst p config server cached ⦃ r => match r with
      | .Ok x => ∃ d, x = ⟨.Dual d⟩ ∧ Begun pinst vinst Abs cfg auth rel d.core
      | .Err e => LocalErr e ⦄ := by
  obtain ⟨g, hg⟩ := hguard
  unfold versions.Client.with_tls12 versions.dual.Dual.new
  rw [hg, bind_ok]
  step with core_new_spec (vinst := vinst) (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel) p
    config server cached law law12 glaw hdit as ⟨r, hr⟩
  cases r with
  | Err e => question; question; exact hr
  | Ok x => question; question; exact ⟨⟨x⟩, rfl, hr⟩

/-- `Client::input` of the client that `with_tls12` made: `Core::step`. -/
theorem input_dual_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}
    (hguard : VersionsP.DitReturns) {d : versions.dual.Dual P V H K E D} {seen : List Std.U8}
    {dlv : ByteArray} (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD d.core seen dlv)
    (data : Slice Std.U8) :
    versions.Client.input pinst vinst ⟨.Dual d⟩ data ⦃ y => ∃ d', y.2 = ⟨.Dual d'⟩ ∧
      CoreOut pinst vinst Abs cfg cfg12 auth rel hV hD seen dlv data.val (y.1, d'.core) ⦄ := by
  obtain ⟨g, hg⟩ := hguard
  have hd : versions.dual.Dual.input pinst vinst d data ⦃ y =>
      CoreOut pinst vinst Abs cfg cfg12 auth rel hV hD seen dlv data.val (y.1, y.2.core) ⦄ := by
    unfold versions.dual.Dual.input
    apply WP.spec_bind (core_step_spec hx data)
    rintro ⟨r, c⟩ hy
    try simp only [uncurry_apply_pair]
    try simp only [WP.spec_ok]
    exact hy
  unfold versions.Client.input
  rw [hg, bind_ok]
  dsimp only
  apply WP.spec_bind hd
  rintro ⟨r, d1⟩ hy
  try simp only [uncurry_apply_pair]
  try simp only [WP.spec_ok]
  exact ⟨d1, rfl, hy⟩

end TlsClient.DualP
