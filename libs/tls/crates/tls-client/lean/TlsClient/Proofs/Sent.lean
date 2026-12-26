import TlsClient.Proofs.LinkHeld
import TlsClient.Proofs.DualHeld

/-!
# The first flight each client sends

`dual_held` and `link_held` say that a client's first octets are the record of a ClientHello that
encodes. `dual_sent` and `link_sent` say which: the hello that the caller's configuration and server
name give.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP
open TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- `Core::new` keeps the first flight that `versions::dual::start` drew for the caller's
provider, configuration and server name. -/
theorem core_new_started {pinst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H K E D} (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup) (glaw : GenLaw pinst.providerProviderInst p)
    (hdit : DitHolds) :
    versions.dual.Core.new pinst vinst p config server cached ⦃ r => match r with
      | .Ok x => ∃ hl hV hD, x.phase = .Hello hl ∧ Started pinst.providerProviderInst Abs
          ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ hl hV hD
      | .Err _ => True ⦄ := by
  unfold versions.dual.Core.new
  step with protocols_spec config.alpn as ⟨b, hb⟩
  by_cases hb1 : b = true
  swap
  · rw [ite_of_neg hb1, WP.spec_ok]; trivial
  rw [ite_of_pos hb1]
  step with name_valid_spec server as ⟨b', hb'⟩
  by_cases hb2 : b' = true
  swap
  · rw [ite_of_neg hb2, WP.spec_ok]; trivial
  rw [ite_of_pos hb2]
  obtain ⟨h1, h2⟩ := hb hb1
  obtain ⟨h3, h4⟩ := hb' hb2
  have henv : EnvOk (⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ : handshake.Env P V) :=
    ⟨fun n hn => ⟨(h3 n hn).1, (h3 n hn).2.trans (by norm_num)⟩, h1, h2⟩
  simp only [lift, bind_ok]
  step with start_spec (vinst := vinst) henv Abs glaw hdit cached as ⟨r, hr⟩
  cases r with
  | Err e => question
  | Ok hl =>
    question
    step with owned_name_spec server (fun d hd => (h3 d hd).2) h4 as ⟨o, ho⟩
    obtain ⟨hV, hD, hst⟩ := hr
    exact ⟨hl, hV, hD, rfl, hst⟩

theorem with_tls12_started {pinst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H K E D} (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (hguard : VersionsP.DitReturns) (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup) (glaw : GenLaw pinst.providerProviderInst p)
    (hdit : DitHolds) :
    versions.Client.with_tls12 pinst vinst p config server cached ⦃ r => match r with
      | .Ok x => ∃ d hl hV hD, x = ⟨.Dual d⟩ ∧ d.core.phase = .Hello hl ∧
          Started pinst.providerProviderInst Abs
            ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ hl hV hD
      | .Err _ => True ⦄ := by
  obtain ⟨g, hg⟩ := hguard
  unfold versions.Client.with_tls12 versions.dual.Dual.new
  rw [hg, bind_ok]
  step with core_new_started (vinst := vinst) Abs p config server cached glaw hdit as ⟨r, hr⟩
  cases r with
  | Err e => question; question
  | Ok x =>
    question; question
    obtain ⟨hl, hV, hD, h1, h2⟩ := hr
    exact ⟨⟨x⟩, hl, hV, hD, rfl, h1, h2⟩

/-- **The dual client's first flight.** Every client the caller can hold from `Client::with_tls12`
queued first the record of `dualBuilt` for its configuration and server name (RFC 8446 section
4.1.2 with RFC 5246 section 7.4.1.2's offer):

- the `server_name` extension holds the DNS name, and is absent for an IP address (`dnsOf`);
- `supported_groups` lists the configured groups and the cipher suites start with the configured
  TLS 1.3 suites, in the configured order;
- the ALPN extension lists the configured protocols, and is absent when there are none;
- the offer's signature schemes are `OFFERED_SCHEMES`, with one key share per share group of the
  offer, each a public value the provider drew, and no cookie. -/
theorem dual_sent {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {p : P} {config : client.Config V} {server : client.ServerName}
    (hguard : VersionsP.DitReturns) (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : versions.Client P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldD pinst vinst p config server v hello rcv dlv) :
    ∃ o pubs s12 c, hello = Tls.Spec.encodeRecord 22 0x0301 c ∧
      Tls.Spec.encodeClientHello (dualBuilt ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩
        o (entriesOf o pubs) none s12) = .ok c ∧
      pubs.length = o.n_shares.val ∧ (∀ q ∈ pubs, 1 ≤ q.size) ∧
      (o.suites.val.take o.n_suites.val).map (·.val) =
        config.cipher_suites.val.map (fun x => (SuiteP.specSuite x).code) ∧
      (o.groups.val.take o.n_groups.val).map (·.val) =
        config.groups.val.map (fun x => (AgreeP.specGroup x).code) := by
  induction hv with
  | @new cached v o h ho =>
    have hs := spec_at h (with_tls12_started (vinst := vinst) (fun _ _ _ => True) hguard p config
      server cached glaw hdit)
    obtain ⟨d, hl, hV, hD, rfl, hph, hst⟩ := hs
    rw [output_dual] at ho
    unfold versions.dual.Core.output at ho
    rw [hph] at ho
    have ho' : alloc.vec.Vec.deref hl.out = o := Result.ok_injective ho
    obtain ⟨pu, pubs, -, -, hlen, hpos, hvh, hdh⟩ := hst.core.drawn
    have hsu := hst.core.suites
    have hgr := hst.core.groups
    rw [hvh] at hsu hgr
    refine ⟨hl.drawn.offer, pubs, _, _, ?_, by rw [← hdh]; exact hst.core.sent.1, hlen, hpos, hsu,
      ?_⟩
    · rw [← ho', deref_val, hst.out]
    · rw [← hgr]
      cases hs : dnsOf (⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ :
          handshake.Env P V).server <;>
        (simp only [Tls.Spec.Offer.ofClientHello, builtHello, hs, Tls.Spec.findExtension,
          List.find?_cons, List.nil_append, List.cons_append, List.singleton_append]
         rfl)
  | input _ _ ih => exact ih
  | write _ _ _ ih => exact ih
  | read _ _ ih => exact ih
  | consume _ _ ih => exact ih
  | release _ _ ih => exact ih

end TlsClient.DualP

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- **The link client's first flight.** Every link client the caller can hold from
`LinkClient::new` queued first the record of the link ClientHello `linkHelloOf lh` in the
extension order of its seed (with no cookie), where `lh` names the caller's `server_name`, has no
cookie, and offers one X25519 share (group 29) of 32 octets: the public value of the X25519 key
that the client keeps from the provider's key generation. -/
theorem link_sent {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    {p : P} {config : link.LinkConfig V} {server_name : Slice Std.U8}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : link.LinkClient P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldL pinst vinst p config server_name v hello rcv dlv) :
    ∃ m lh seed key sh, hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
      Tls.Spec.encodeClientHello (linkHelloOf lh (linkOrder seed false)) = .ok m ∧
      lh.server_name.val = server_name.val ∧ lh.cookie = none ∧ lh.share_group.val = 29 ∧
      Generated pinst.providerProviderInst sh (.x25519, key) (bs lh.share.val) ∧
      (bs lh.share.val).size = 32 := by
  induction hv with
  | @new v o h ho =>
    have hs := spec_at h (link_new_spec (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel)
      hguard p config server_name law law12 glaw hdit)
    obtain ⟨-, -, hname, hV, hD, cfg12, hl, hlk, -, hout, -, hx⟩ := hs
    unfold link.LinkClient.output at ho
    rw [hlk] at ho
    have ho' : alloc.vec.Vec.deref hl.out = o := Result.ok_injective ho
    obtain ⟨-, -, sn, hsn, -, -, -, hpi⟩ := hx
    rw [hlk] at hpi
    have hc := hpi.1
    obtain ⟨lh, hof, hdh, -⟩ := hc.lh
    obtain ⟨key, -, hgen⟩ := hc.key
    have hsh : bs lh.share.val = bs (hl.public.val.take hl.public_len.val) := by rw [hof.share]
    refine ⟨bs hl.first.val, lh, hl.order_seed, key, hl.share, ?_, ?_, ?_, hof.cookie, hof.group,
      by rw [hsh]; exact hgen, ?_⟩
    · rw [← ho', deref_val, hout]
    · rw [← hdh]; exact hc.sent.1
    · rw [hof.sni, hsn, hname]
    · rw [hsh]; exact x25519_share_size hgen.2.1
  | input _ _ ih => exact ih
  | write _ _ _ ih => exact ih
  | read _ _ ih => exact ih
  | consume _ _ ih => exact ih

end TlsClient.LinkP
