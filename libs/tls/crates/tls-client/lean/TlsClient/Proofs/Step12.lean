import TlsClient.Proofs.Dispatch12
import Tls.Spec.Connection12

/-!
# The TLS 1.2 client's handshake step against the specification (RFC 5246 section 7.3)

`StateRep12` says that a Rust state is the specification's `Session12`: the same accepted
parameters, a transcript hash of the specification's transcript, the same chain, public value,
premaster and master secrets. `dispatch_step12` then reads `dispatch_spec12` as
`Tls.Spec.Tls12.clientStep12`: on a message the specification takes, the Rust takes it into the
next state and sends what the specification sends; on one it refuses, the Rust refuses with the
same alert. The Rust refuses three kinds of messages that the specification takes, each named in
`MsgAlt12`: a HelloRequest before the handshake is done, a Certificate of more than 17 entries,
and a failure of the provider, the authenticator or the output buffer.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Step12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP TlsClient.Send12P TlsClient.Hello12P TlsClient.Cert12P
  TlsClient.Ske12P TlsClient.Req12P TlsClient.Flight12P TlsClient.ScheduleP TlsClient.MachineP
  TlsClient.Offer12P TlsClient.SuiteP TlsClient.PrfP TlsClient.Dispatch12P
open Tls.Spec.Tls12 (RecordAead Session12 Sent12 Accepted Config12 clientStep12)

variable {P V H K E D H' K' E' D' Pk : Type}

/-! ## The suites -/

theorem suite_hash (cs : tls12.CipherSuite12) :
    specHash (alg12 cs) = Tls.Spec.Tls12.suiteHash (code12 cs) := by
  cases cs <;> simp [specHash, alg12, code12, Tls.Spec.Tls12.suiteHash]

theorem suite_aead (cs : tls12.CipherSuite12) :
    aead12 cs = Tls.Spec.Tls12.suiteAead (code12 cs) := by
  cases cs <;> simp [aead12, specAead, code12, Tls.Spec.Tls12.suiteAead]

theorem suite_keys (cs : tls12.CipherSuite12) :
    Tls.Spec.Tls12.suiteKeys (code12 cs) = (keyLen12 cs, ivLen12 cs, nonceLen12 cs) := by
  have := lens12 cs
  rw [this.1, this.2.1, this.2.2, suite_aead]; rfl

theorem suite_length (cs : tls12.CipherSuite12) :
    keyLength12 cs = Tls.Spec.Tls12.keyBlockLength (code12 cs) := by
  cases cs <;> rfl

/-! ## The states -/

/-- The transcript bound of a state `k` messages past the ClientHello: the ClientHello is under
`2^20` octets and each message under `2^17` (a body of at most 65535, section 7.4). -/
def bnd (k : Nat) : Nat := 2 ^ 20 + k * 2 ^ 17

/-- The parameters of the specification's client that the connection's offer fixes. -/
structure CfgRep12 (cfg : Config12 Pk) (alpn : Slice (Slice Std.U8))
    (o : tls12.handshake.Offer12) : Prop where
  offer : cfg.offer = specOffer o alpn
  random : cfg.clientRandom = bs o.client_random.val
  groups : cfg.groups = groupsOf o
  schemes : cfg.schemes = schemesOf o.schemes
  ok : Offer12Ok o
  nGroups : o.n_groups.val ≤ 3

/-- A handshake's base: the accepted ServerHello `acc` and a hash of the transcript `t`. -/
def BaseRep (Abs : suite.HashAlg → List Std.U8 → H → Prop) (alpn : Slice (Slice Std.U8))
    (offer : tls12.handshake.Offer12) (b : tls12.handshake.Base P H K E D) (acc : Accepted)
    (t : ByteArray) (bound : Nat) : Prop :=
  code12 b.suite = acc.cipherSuite ∧ bs b.server_random.val = acc.serverRandom ∧
    b.status_acked = acc.statusAcked ∧ AlpnRel alpn b.alpn acc.alpn ∧
    b.client_random = offer.client_random ∧ b.transcript.alg = alg12 b.suite ∧
    ∃ m, bs m = t ∧ m.length < bound ∧ Abs b.transcript.alg m b.transcript.hash

/-- A state after ServerKeyExchange: the public value and the premaster secret. -/
def DoneRep (Abs : suite.HashAlg → List Std.U8 → H → Prop) (alpn : Slice (Slice Std.U8))
    (offer : tls12.handshake.Offer12) (w : tls12.handshake.WaitDone P H K E D) (acc : Accepted)
    (pub pre t : ByteArray) (req : Bool) (bound : Nat) : Prop :=
  BaseRep Abs alpn offer w.base acc t bound ∧ w.certificate_requested = req ∧
    bs (w.public.val.take w.public_len.val) = pub ∧
    bs (w.pre_master.bytes.val.take w.pre_master.len.val) = pre ∧
    w.public_len.val ≤ 97 ∧ w.pre_master.len.val ≤ 80

/-- A state after the client's flight: the master secret. -/
def FinRep (Abs : suite.HashAlg → List Std.U8 → H → Prop) (alpn : Slice (Slice Std.U8))
    (offer : tls12.handshake.Offer12) (w : tls12.handshake.WaitFinished P H K E D) (acc : Accepted)
    (f : Tls.Spec.Tls12.Flight) (t : ByteArray) : Prop :=
  BaseRep Abs alpn offer w.base acc t (bnd 7) ∧ bs w.master.bytes.val = f.master ∧
    w.master.len.val = 48

/-- The Rust state `st` is the specification's session `s`. -/
def StateRep12 (Abs : suite.HashAlg → List Std.U8 → H → Prop) (alpn : Slice (Slice Std.U8))
    (cfg : Config12 Pk) (offer : tls12.handshake.Offer12) :
    tls12.handshake.State12 P H K E D → Session12 → Prop
  | .WaitServerHello ch, .waitServerHello => bs ch.val = cfg.clientHello ∧ ch.val.length < 2 ^ 20
  | .WaitCertificate b, .waitCertificate acc t => BaseRep Abs alpn offer b acc t (bnd 1)
  | .WaitKeyExchange w, .waitKeyExchange acc chain pending t =>
      BaseRep Abs alpn offer w.base acc t (if pending then bnd 2 else bnd 3) ∧
      w.status_pending = pending ∧
      SpansOk (alloc.vec.Vec.deref w.certificate) w.spans (chain.map (⟨·, []⟩)) ∧ chain ≠ []
  | .WaitDoneOrRequest w, .waitDoneOrRequest acc pub pre t =>
      DoneRep Abs alpn offer w acc pub pre t false (bnd 4)
  | .WaitDone w, .waitDone acc pub pre t => DoneRep Abs alpn offer w acc pub pre t true (bnd 5)
  | .WaitChangeCipherSpec w, .waitChangeCipherSpec acc f t => FinRep Abs alpn offer w acc f t
  | .WaitFinished w, .waitFinished acc f t => FinRep Abs alpn offer w acc f t
  | .Connected c, .connected acc _ => code12 c.suite = acc.cipherSuite ∧ AlpnRel alpn c.alpn acc.alpn
  | _, _ => False

/-! ## The specification's step by message type -/

section Spec
variable {cfg : Config12 Pk} {fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey} {msg : ByteArray}

/-- The types each session takes, besides a HelloRequest. -/
def expected : Session12 → List Nat
  | .waitServerHello => [2]
  | .waitCertificate _ _ => [11]
  | .waitKeyExchange _ _ _ _ => [22, 12]
  | .waitDoneOrRequest _ _ _ _ => [13, 14]
  | .waitDone _ _ _ _ => [14]
  | .waitChangeCipherSpec _ _ _ => []
  | .waitFinished _ _ _ => [20]
  | .connected _ _ => [0]

/-- Section 7.4.1.1: a HelloRequest while negotiating is ignored. -/
theorem step_hello_request {s : Session12} (h : msg[0]!.toNat = 0) (hn : s.negotiating = true) :
    clientStep12 cfg fresh s msg = .ok (s, .nothing) := by
  cases s <;> simp_all [clientStep12, Tls.Spec.Tls12.helloRequest, Session12.negotiating,
    Tls.Spec.HandshakeType.serverHello, Tls.Spec.HandshakeType.certificate,
    Tls.Spec.HandshakeType.certificateRequest, Tls.Spec.HandshakeType.finished,
    Tls.Spec.Tls12.certificateStatusType, Tls.Spec.Tls12.serverKeyExchangeType,
    Tls.Spec.Tls12.serverHelloDoneType] <;> rfl

/-- Any other type out of section 7.3's order is `unexpected_message`. -/
theorem step_other {s : Session12} (h0 : msg[0]!.toNat ≠ 0) (h : msg[0]!.toNat ∉ expected s) :
    clientStep12 cfg fresh s msg = .error .unexpectedMessage := by
  cases s <;> simp_all [clientStep12, expected, Tls.Spec.Tls12.helloRequest,
    Tls.Spec.HandshakeType.serverHello, Tls.Spec.HandshakeType.certificate,
    Tls.Spec.HandshakeType.certificateRequest, Tls.Spec.HandshakeType.finished,
    Tls.Spec.Tls12.certificateStatusType, Tls.Spec.Tls12.serverKeyExchangeType,
    Tls.Spec.Tls12.serverHelloDoneType] <;> rfl

end Spec

theorem cert_ne {msg : ByteArray} {chain : List ByteArray}
    (h : Tls.Spec.Tls12.onCertificate12 msg = .ok chain) : chain ≠ [] := by
  intro h0
  subst h0
  unfold Tls.Spec.Tls12.onCertificate12 at h
  by_cases h4 : 4 ≤ msg.size
  · simp only [Tls.Spec.ensure, h4, decide_true, ite_true] at h
    cases hr : (Tls.Spec.Tls12.decodeCertificate12).run (msg.extract 4 msg.size) with
    | error e => simp [hr] at h; cases h
    | ok c =>
      simp only [hr] at h
      simp at h
      obtain ⟨⟨x, hx⟩, rfl⟩ := h
      simp at hx
  · simp [Tls.Spec.ensure, h4] at h; cases h

theorem type_eq (msg : Slice Std.U8) (h : 0 < msg.length) :
    (bs msg.val)[0]!.toNat = msgType msg := by
  unfold msgType; rw [bs_get0 _ h, w8_toNat]

/-! ## What a step sends, and the Rust's own refusals -/

/-- The client's flight after ServerHelloDone, queued as RFC 5246 sections 6.1 and 7.1 have it:
the messages before ChangeCipherSpec in a `TLSPlaintext`, the ChangeCipherSpec, and Finished
protected under the client's keys at sequence number 0; then the client writes at sequence number
1 and holds the server's keys for its ChangeCipherSpec. -/
def FlightSent (I : provider.RecordKey K) (acc : Accepted) (f : Tls.Spec.Tls12.Flight)
    (self c' : tls12.connection.Connection12 P H K E D) : Prop :=
  c'.out.val.length ≤ outCap ∧
    c' = { self with out := c'.out, write := c'.write, pending_read := c'.pending_read } ∧
    ∃ r, Tls.Spec.Tls12.protectRecord12 (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv 0
        (Tls.Spec.Tls12.explicitNonce (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase 0)
        .handshake f.finished = some r ∧
      bs c'.out.val = bs self.out.val ++ Tls.Spec.encodeRecord 22 0x0303 f.beforeCcs ++
        Tls.Spec.encodeRecord 20 0x0303 (Tls.Spec.u8 1) ++ r ∧
      (∃ w, c'.write = some w ∧ ProtRep12 I (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase 1 w) ∧
      (∃ pr, c'.pending_read = some pr ∧ ProtRep12 I (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).serverKey
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).serverIv
        (bs (List.replicate (Tls.Spec.Tls12.suiteAead acc.cipherSuite).recordIvLength 0#u8)) 0 pr)

/-- What the Rust queues for the specification's `sent`, the step having led to `s'`. -/
def SentBy (I : provider.RecordKey K) (s' : Session12)
    (self c' : tls12.connection.Connection12 P H K E D) : Sent12 → Prop
  | .nothing => c' = self
  | .flight f => match s' with
    | .waitChangeCipherSpec acc _ _ => FlightSent I acc f self c'
    | _ => False
  | .noRenegotiation => AlertQueued I self c' 1#u8 100#u8

/-- The octets of the specification's flight `f` in the output: its plaintext record, the
ChangeCipherSpec record and the protected Finished. -/
def flightOctets12 (acc : Accepted) (f : Tls.Spec.Tls12.Flight) : Nat :=
  (5 + f.beforeCcs.size) + 6 +
    (5 + (Tls.Spec.Tls12.suiteAead acc.cipherSuite).recordIvLength + f.finished.size + 16)

/-- The messages the specification takes and the Rust refuses, each with its condition and alert,
`used` being the octets in the output buffer when the message comes; `full` marks OutputFull.
- HelloRequestMidHandshake: a HelloRequest before the server's Finished, which section 7.4.1.1 has
  the client ignore, gives `unexpected_message`.
- CertificateChainBound: a Certificate whose first 18 entries decode gives `bad_certificate`, the
  client keeping at most 17.
- ProviderFailure: the provider or the authenticator returns `Err` (`LocalErr`).
- OutputFull: the flight that the specification sends after ServerHelloDone doesn't fit in the
  output buffer next to the `used` octets that the caller hasn't taken; `BufferFull`, with no
  alert. This is a limit of the client's own buffer, not a reading of RFC 5246, and it can't
  happen to a caller that takes the output before each input (`Drv12P.drained_no_output_full`). -/
inductive MsgAlt12 (cfg : Config12 Pk) (F : error.Error → Prop) (s : Session12) (msg : ByteArray)
    (used : Nat) :
    error.Error → Bool → Prop where
  | helloRequest {e : error.Error} (h0 : msg[0]!.toNat = 0) (hn : s.negotiating = true)
      (he : errAlert e = some .unexpectedMessage) : MsgAlt12 cfg F s msg used e false
  | chainBound {acc : Accepted} {t : ByteArray} {e : error.Error}
      (hs : s = .waitCertificate acc t) (ht : msg[0]!.toNat = 11)
      (hl : ListTooLong12 (msg.extract 4 msg.size)) (he : TooLong e) :
      MsgAlt12 cfg F s msg used e false
  | providerFailure {e : error.Error} (he : F e) : MsgAlt12 cfg F s msg used e false
  | flightFails {acc : Accepted} {f : Tls.Spec.Tls12.Flight} {t : ByteArray}
      (hs : ∀ fresh, clientStep12 cfg fresh s msg = .ok (.waitChangeCipherSpec acc f t, .flight f))
      (hp : Tls.Spec.Tls12.protectRecord12 (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
        (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv 0
        (Tls.Spec.Tls12.explicitNonce (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase 0)
        .handshake f.finished = none) :
      MsgAlt12 cfg F s msg used .Provider false
  | outputFull {acc : Accepted} {f : Tls.Spec.Tls12.Flight} {t : ByteArray}
      (hs : ∀ fresh, clientStep12 cfg fresh s msg = .ok (.waitChangeCipherSpec acc f t, .flight f))
      (hfull : outCap < used + flightOctets12 acc f) (hsmall : flightOctets12 acc f ≤ 200) :
      MsgAlt12 cfg F s msg used .BufferFull true

/-- What `dispatch` gives against `clientStep12` from the session `s`: the specification's step,
with the state and what is sent; or the specification's refusal with its alert, the connection
unchanged; or one of `MsgAlt12`. -/
def StepOut12 (I : provider.RecordKey K) (F : error.Error → Prop) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk)
    (self : tls12.connection.Connection12 P H K E D) (s : Session12) (msg : Slice Std.U8)
    (x : core.result.Result (tls12.handshake.State12 P H K E D) error.Error ×
      tls12.connection.Connection12 P H K E D) : Prop :=
  match x.1 with
  | .Ok st' => ∃ fresh s' sent, clientStep12 cfg fresh s (bs msg.val) = .ok (s', sent) ∧
      StateRep12 Abs alpn cfg self.offer st' s' ∧ SentBy I s' self x.2 sent
  | .Err e => (x.2 = self ∧ ((∃ fresh a, clientStep12 cfg fresh s (bs msg.val) = .error a ∧
        errAlert e = some a) ∨ ∃ full, MsgAlt12 cfg F s (bs msg.val) self.out.val.length e full)) ∨
      ((∃ full, MsgAlt12 cfg F s (bs msg.val) self.out.val.length e full) ∧ x.2.out.val.length ≤ outCap ∧
        x.2 = { self with out := x.2.out, write := x.2.write, pending_read := x.2.pending_read } ∧
        (WriteRep I self → WriteRep I x.2))

/-- A key for the specification's step where the Rust draws none. -/
def noKey : Tls.Spec.NamedGroup → Tls.Spec.ClientKey := fun _ => ⟨ByteArray.empty, ByteArray.empty⟩

theorem unexpected_step {I : provider.RecordKey K} {F : error.Error → Prop} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk}
    {self : tls12.connection.Connection12 P H K E D} {s : Session12} {msg : Slice Std.U8}
    {x : core.result.Result (tls12.handshake.State12 P H K E D) error.Error ×
      tls12.connection.Connection12 P H K E D}
    (hx : Unexpected self x) (hn : s.negotiating = true ∨ (bs msg.val)[0]!.toNat ≠ 0)
    (hty : (bs msg.val)[0]!.toNat ∉ expected s) : StepOut12 I F Abs alpn cfg self s msg x := by
  obtain ⟨r, c'⟩ := x
  obtain ⟨h2, e, h1, he⟩ := hx
  simp only [StepOut12, h1]
  refine Or.inl ⟨h2, ?_⟩
  by_cases h0 : (bs msg.val)[0]!.toNat = 0
  · rcases hn with hn | hn
    · exact Or.inr ⟨_, .helloRequest h0 hn he⟩
    · exact absurd h0 hn
  · exact Or.inl ⟨noKey, _, step_other h0 hty, he⟩

theorem block_keys (kb : tls12.handshake.KeyBlock) (f : Tls.Spec.Tls12.Flight)
    (h : bs (kb.bytes.val.take (keyLength12 kb.suite)) = f.keyBlock) :
    blockKeys kb = Tls.Spec.Tls12.flightKeys (code12 kb.suite) f := by
  simp only [blockKeys, Tls.Spec.Tls12.flightKeys, suite_keys, h]

/-- The flight `flightOf` computes is the specification's `flightAfter`. -/
theorem flight_eq {Abs : suite.HashAlg → List Std.U8 → H → Prop} {alpn : Slice (Slice Std.U8)}
    {cfg : Config12 Pk} {offer : tls12.handshake.Offer12} (hcfg : CfgRep12 cfg alpn offer)
    {w : tls12.handshake.WaitDone P H K E D} {acc : Accepted} {pub pre t : ByteArray} {req : Bool}
    {bound : Nat} (hd : DoneRep Abs alpn offer w acc pub pre t req bound) {m : List Std.U8}
    (hm : bs m = t) (msg : Slice Std.U8) :
    flightOf w m msg = Tls.Spec.Tls12.flightAfter cfg acc req pub pre t (bs msg.val) := by
  obtain ⟨⟨hc, hr, -, -, hcr, -⟩, hreq, hpub, hpre, -⟩ := hd
  simp only [flightOf, Tls.Spec.Tls12.flightAfter, suite_hash, hc, bs_append, hm, hreq, hpub, hpre,
    hr, hcr, hcfg.random, suite_length]

theorem on_done (msg : ByteArray) (h : msg.size = 4) : Tls.Spec.Tls12.onServerHelloDone msg = .ok () := by
  simp [Tls.Spec.Tls12.onServerHelloDone, Tls.Spec.ensure, h]; rfl

theorem on_done_err (msg : ByteArray) (h : msg.size ≠ 4) :
    Tls.Spec.Tls12.onServerHelloDone msg = .error .decodeError := by
  simp [Tls.Spec.Tls12.onServerHelloDone, Tls.Spec.ensure, h]; rfl

/-- ServerHelloDone from a state after ServerKeyExchange: the flight of `flightAfter`, queued. -/
theorem flown_step {I : provider.RecordKey K} {F : error.Error → Prop} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk}
    {self : tls12.connection.Connection12 P H K E D} {s : Session12} {msg : Slice Std.U8}
    {w : tls12.handshake.WaitDone P H K E D} {acc : Accepted} {pub pre t : ByteArray} {req : Bool}
    {m : List Std.U8} (hcfg : CfgRep12 cfg alpn self.offer)
    (hd : DoneRep Abs alpn self.offer w acc pub pre t req (bnd 5)) (hm : bs m = t)
    (hml : m.length < bnd 5) (hmax : msg.length ≤ 4 + 65535)
    (hstep : ∀ fresh, clientStep12 cfg fresh s (bs msg.val) =
      (Tls.Spec.Tls12.onServerHelloDone (bs msg.val)).bind fun _ =>
        let f := Tls.Spec.Tls12.flightAfter cfg acc req pub pre t (bs msg.val)
        .ok (.waitChangeCipherSpec acc f (t ++ bs msg.val ++ f.beforeCcs ++ f.finished), .flight f))
    {x : core.result.Result (tls12.handshake.State12 P H K E D) error.Error ×
      tls12.connection.Connection12 P H K E D} (hx : Flown I F Abs self w m msg x) :
    StepOut12 I F Abs alpn cfg self s msg x := by
  obtain ⟨r, c'⟩ := x
  obtain ⟨r0, hr0, hx⟩ := hx
  have hfe := flight_eq hcfg hd hm msg
  obtain ⟨⟨hc, hr, hs, ha, hcr, halg, -⟩, hreq, hpub, hpre, hpl, -⟩ := hd
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨h4, he⟩ := hr0
    exact Or.inl ⟨rfl, Or.inl ⟨noKey, _, by rw [hstep, on_done_err _ (by simpa using h4)]; rfl, he⟩⟩
  | Ok v =>
  obtain ⟨next, fl⟩ := v
  cases next <;> simp only [DoneOut] at hr0
  rename_i w'
  obtain ⟨h4, hbc, hfin, hks, hkb, hms, hml48, -, hwb, hwalg, habs⟩ := hr0
  rw [hfe] at hbc hfin hkb hms
  obtain ⟨u, hu, hux⟩ := hx
  simp only [SentFlight] at hu
  obtain ⟨u1, u2, u3⟩ := hu
  cases u with
  | Err e =>
    simp only at hux
    subst hux
    obtain ⟨he, hw⟩ := u3
    refine Or.inr ⟨?_, u1, u2, hw⟩
    rcases he with ⟨rfl, hfull⟩ | hF | ⟨rfl, hnone⟩
    rotate_left
    · exact ⟨false, .providerFailure hF⟩
    · have hbk : blockKeys fl.keys = Tls.Spec.Tls12.flightKeys acc.cipherSuite
          (Tls.Spec.Tls12.flightAfter cfg acc req pub pre t (bs msg.val)) := by
        rw [block_keys fl.keys _ (by rw [hks]; exact hkb), hks, hc]
      have ha12 : aead12 fl.keys.suite = Tls.Spec.Tls12.suiteAead acc.cipherSuite := by
        rw [suite_aead, hks, hc]
      rw [hbk, ha12] at hnone
      exact ⟨false, .flightFails (fun fresh => by rw [hstep, on_done _ (by simpa using h4)]; rfl)
        (by rw [← hfin]; exact hnone)⟩
    · have ha12 : aead12 fl.keys.suite = Tls.Spec.Tls12.suiteAead acc.cipherSuite := by
        rw [suite_aead, hks, hc]
      have hb := congrArg ByteArray.size hbc
      have hf := congrArg ByteArray.size hfin
      have hb2 := before_size (Tls.Spec.Tls12.suiteHash acc.cipherSuite) (t ++ bs msg.val) req pub
        pre acc.serverRandom cfg.clientRandom (Tls.Spec.Tls12.keyBlockLength acc.cipherSuite)
      have hpz : pub.size ≤ 97 := by rw [← hpub, bs_size, List.length_take]; omega
      have hfl : fl.finished.val.length = 16 := by simp
      simp only [Tls.Spec.Tls12.flightAfter, bs_size] at hb hf
      have hiv : (Tls.Spec.Tls12.suiteAead acc.cipherSuite).recordIvLength ≤ 8 := by
        rcases record_iv (Tls.Spec.Tls12.suiteAead acc.cipherSuite) with h | h <;> omega
      have hoct : flightOctets12 acc (Tls.Spec.Tls12.flightAfter cfg acc req pub pre t (bs msg.val)) =
          flightLen12 fl := by
        unfold flightOctets12 flightLen12
        simp only [Tls.Spec.Tls12.flightAfter] at hb hf ⊢
        rw [ha12]; omega
      refine ⟨true, .outputFull (fun fresh => by rw [hstep, on_done _ (by simpa using h4)]; rfl)
        (by rw [hoct]; exact hfull) ?_⟩
      unfold flightOctets12
      simp only [Tls.Spec.Tls12.flightAfter] at hb hf ⊢
      omega
  | Ok u =>
  simp only at hux
  subst hux
  have hbk : blockKeys fl.keys = Tls.Spec.Tls12.flightKeys acc.cipherSuite
      (Tls.Spec.Tls12.flightAfter cfg acc req pub pre t (bs msg.val)) := by
    rw [block_keys fl.keys _ (by rw [hks]; exact hkb), hks, hc]
  have ha12 : aead12 fl.keys.suite = Tls.Spec.Tls12.suiteAead acc.cipherSuite := by
    rw [suite_aead, hks, hc]
  obtain ⟨rr, hrr, hout, hwr, hpr⟩ := u3
  rw [hbk, ha12] at hrr hwr hpr
  refine ⟨noKey, _, _, by rw [hstep, on_done _ (by simpa using h4)]; rfl, ?_, ?_⟩
  · refine ⟨⟨by rw [hwb]; exact hc, by rw [hwb]; exact hr, by rw [hwb]; exact hs,
      by rw [hwb]; exact ha, by rw [hwb]; exact hcr, by rw [hwalg, hwb]; exact halg,
      m ++ msg.val ++ fl.before_ccs.val ++ fl.finished.val, ?_, ?_, habs⟩, hms, hml48⟩
    · rw [bs_append, bs_append, bs_append, hm, hbc, hfin]
    · have hb := congrArg ByteArray.size hbc
      have hb2 := before_size (Tls.Spec.Tls12.suiteHash acc.cipherSuite) (t ++ bs msg.val) req pub
        pre acc.serverRandom cfg.clientRandom (Tls.Spec.Tls12.keyBlockLength acc.cipherSuite)
      have hpz : pub.size ≤ 97 := by rw [← hpub, bs_size, List.length_take]; omega
      simp only [Tls.Spec.Tls12.flightAfter, bs_size] at hb
      have hfl : fl.finished.val.length = 16 := by simp
      have hmx : msg.val.length ≤ 4 + 65535 := hmax
      simp only [List.length_append, bnd] at hml ⊢
      omega
  · refine ⟨u1, u2, rr, by rw [← hfin]; simpa [Array.to_slice] using hrr, ?_, hwr, hpr⟩
    rw [hout, hbc]

/-! ## The step -/

set_option maxHeartbeats 4000000 in
/-- **`dispatch` is `clientStep12`.** From a state that is the specification's session `s`, on a
whole message of section 7.4's form, the Rust takes the specification's step and queues what it
sends, or refuses as the specification does with its alert, or refuses by one of `MsgAlt12`. -/
theorem dispatch_step12 {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hdit : DitHolds) (hlaw : HashLaw inst.providerProviderInst env.p Abs)
    (glaw : GenLaw inst.providerProviderInst env.p)
    (hauth : AuthLaw12 inst.providerProviderInst vinst env cfg.auth rel) (plaw : PrfLaw inst env.p)
    (klaw : KeyLaw12 inst.providerProviderInst env.p)
    (self : tls12.connection.Connection12 P H K E D) (hout : self.out.val.length ≤ outCap)
    (hwr : WriteRep inst.providerProviderInst.RecordKeyInst self)
    (hcfg : CfgRep12 cfg env.config.alpn self.offer)
    (state : tls12.handshake.State12 P H K E D) (s : Session12)
    (hrep : StateRep12 Abs env.config.alpn cfg self.offer state s)
    (msg : Slice Std.U8) (h4 : 4 ≤ msg.length) (hmax : msg.length ≤ 4 + 65535) :
    tls12.connection.Connection12.dispatch inst vinst self env state msg ⦃ x =>
      StepOut12 inst.providerProviderInst.RecordKeyInst (Ske12P.Why12 inst.providerProviderInst vinst env)
        Abs env.config.alpn cfg self s msg x ⦄ := by
  have hty := type_eq msg (by omega)
  have hmsg : msg.length + 40 < 2 ^ 24 := by omega
  have hml : msg.val.length = msg.length := rfl
  cases state <;> cases s <;> simp only [StateRep12] at hrep <;> try exact hrep.elim
  case WaitServerHello.waitServerHello ch =>
    obtain ⟨hch, hchl⟩ := hrep
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitServerHello ch) [] [] (by simp only [Inv12]; omega) msg h4
      hmsg (by simp))
    rintro ⟨r, c'⟩ hx
    simp only [DispOut] at hx
    split_ifs at hx with h2
    · obtain ⟨hc', hh⟩ := hx
      have ht2 : (bs msg.val)[0]!.toNat = 2 := by rw [hty, h2]
      have hstep : ∀ fresh, clientStep12 cfg fresh .waitServerHello (bs msg.val) =
          (Tls.Spec.Tls12.onServerHello (specOffer self.offer env.config.alpn) (bs msg.val)).bind
            fun acc => .ok (.waitCertificate acc (cfg.clientHello ++ bs msg.val), .nothing) := by
        intro fresh
        simp only [clientStep12, ht2, Tls.Spec.HandshakeType.serverHello, ite_true, hcfg.offer]
        rfl
      cases hon : Tls.Spec.Tls12.onServerHello (specOffer self.offer env.config.alpn) (bs msg.val)
        with
      | error a =>
        rw [hon] at hh
        cases r with
        | Ok st => cases st <;> simp only [HelloOut] at hh
        | Err e =>
          simp only [HelloOut] at hh
          exact Or.inl ⟨hc', Or.inl ⟨noKey, a, by rw [hstep, hon]; rfl, hh⟩⟩
      | ok acc =>
        rw [hon] at hh
        cases r with
        | Err e => simp only [HelloOut] at hh
        | Ok st =>
        cases st <;> simp only [HelloOut] at hh
        rename_i b
        obtain ⟨hc, hr, hs, ha, hcr, hhash, habs⟩ := hh
        refine ⟨noKey, .waitCertificate acc (cfg.clientHello ++ bs msg.val), .nothing,
          by rw [hstep, hon]; rfl, ?_, hc'⟩
        rw [hash_eq, Result.ok.injEq] at hhash
        refine ⟨hc, hr, hs, ha, hcr, hhash.symm, ch.val ++ msg.val, ?_, ?_, ?_⟩
        · rw [bs_append, hch]
        · simp only [List.length_append, bnd]; omega
        · rwa [TlsClient.SessionP.deref_val] at habs
    · exact unexpected_step hx (Or.inl rfl) (by
        simp only [expected, List.mem_singleton]; rw [hty]; exact h2)
  case WaitCertificate.waitCertificate b acc t =>
    obtain ⟨hc, hr, hs, ha, hcr, halg, m, hm, hml', habs⟩ := hrep
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitCertificate b) m [] habs msg h4 hmsg (by
        simp only [bnd] at hml'; omega))
    rintro ⟨r, c'⟩ hx
    simp only [DispOut] at hx
    split_ifs at hx with h2
    · obtain ⟨hc', hh⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 11 := by rw [hty, h2]
      have hstep : ∀ fresh, clientStep12 cfg fresh (.waitCertificate acc t) (bs msg.val) =
          (Tls.Spec.Tls12.onCertificate12 (bs msg.val)).bind
            fun chain => .ok (.waitKeyExchange acc chain acc.statusAcked (t ++ bs msg.val), .nothing) := by
        intro fresh
        simp only [clientStep12, ht, Tls.Spec.HandshakeType.certificate, ite_true]
        rfl
      cases r with
      | Err e =>
        simp only [CertOut] at hh
        rcases hh with ⟨a, hon, he⟩ | ⟨hT, -, hL⟩
        · exact Or.inl ⟨hc', Or.inl ⟨noKey, a, by rw [hstep, hon]; rfl, he⟩⟩
        · exact Or.inl ⟨hc', Or.inr ⟨_, .chainBound rfl ht hL hT⟩⟩
      | Ok st =>
        obtain ⟨chain, w, hon, rfl, hwb, hwalg, hwabs, hsp, -, hspans⟩ := hh
        have hne : chain ≠ [] := cert_ne hon
        refine ⟨noKey, .waitKeyExchange acc chain acc.statusAcked (t ++ bs msg.val), .nothing,
          by rw [hstep, hon]; rfl, ⟨⟨by rw [hwb]; exact hc,
          by rw [hwb]; exact hr, by rw [hwb]; exact hs, by rw [hwb]; exact ha, by rw [hwb]; exact hcr,
          by rw [hwalg, hwb]; exact halg, m ++ msg.val, by rw [bs_append, hm], ?_,
          by rw [hwalg]; exact hwabs⟩, by rw [hsp, hs], hspans, hne⟩, hc'⟩
        have hmx : msg.val.length ≤ 4 + 65535 := hmax
        simp only [bnd] at hml'
        split <;> simp only [List.length_append, bnd] <;> omega
    · exact unexpected_step hx (Or.inl rfl) (by
        simp only [expected, List.mem_singleton]; rw [hty]; exact h2)
  case WaitKeyExchange.waitKeyExchange w acc chain pending t =>
    obtain ⟨⟨hc, hr, hs, ha, hcr, halg, m, hm, hml', habs⟩, hsp, hspans, hne⟩ := hrep
    have hml2 : m.length < bnd 3 := by split at hml' <;> simp only [bnd] at hml' ⊢ <;> omega
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitKeyExchange w) m chain ⟨habs, hspans, hne⟩ msg h4 hmsg (by
        simp only [bnd] at hml2; omega))
    rintro ⟨r, c'⟩ hx
    have hmx : msg.val.length ≤ 4 + 65535 := hmax
    simp only [DispOut] at hx
    split_ifs at hx with h22 h12
    · obtain ⟨hc', hh⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 22 := by rw [hty, h22]
      have hstep : ∀ fresh, clientStep12 cfg fresh (.waitKeyExchange acc chain pending t)
          (bs msg.val) = (Tls.Spec.Tls12.onCertificateStatus pending (bs msg.val)).bind
            fun _ => .ok (.waitKeyExchange acc chain false (t ++ bs msg.val), .nothing) := by
        intro fresh
        simp only [clientStep12, ht, Tls.Spec.Tls12.certificateStatusType, ite_true]
        rfl
      rw [hsp] at hh
      cases hon : Tls.Spec.Tls12.onCertificateStatus pending (bs msg.val) with
      | error a =>
        rw [hon] at hh
        cases r with
        | Ok _ => exact hh.elim
        | Err e => exact Or.inl ⟨hc', Or.inl ⟨noKey, a, by rw [hstep, hon]; rfl, hh⟩⟩
      | ok u =>
        rw [hon] at hh
        cases r with
        | Err _ => exact hh.elim
        | Ok st =>
        obtain ⟨w', rfl, hwb, hwalg, hwabs, hcert, hspans', hpend⟩ := hh
        have hp : pending = true := by
          cases pending
          · simp [Tls.Spec.Tls12.onCertificateStatus, Tls.Spec.ensure] at hon; cases hon
          · rfl
        subst hp
        refine ⟨noKey, .waitKeyExchange acc chain false (t ++ bs msg.val), .nothing,
          by rw [hstep, hon]; rfl, ⟨⟨by rw [hwb]; exact hc,
          by rw [hwb]; exact hr, by rw [hwb]; exact hs, by rw [hwb]; exact ha, by rw [hwb]; exact hcr,
          by rw [hwalg, hwb]; exact halg, m ++ msg.val, by rw [bs_append, hm], ?_,
          by rw [hwalg]; exact hwabs⟩, hpend, by rw [hcert, hspans']; exact hspans, hne⟩, hc'⟩
        simp only [ite_true, bnd] at hml'
        simp only [List.length_append, Bool.false_eq_true, ite_false, bnd]; omega
    · obtain ⟨hc', hh⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 12 := by rw [hty, h12]
      have hck : checkOf cfg.auth self.offer w.base chain msg =
          Tls.Spec.Tls12.checkServerKeyExchange cfg.auth cfg.groups cfg.schemes acc.cipherSuite
            chain cfg.clientRandom acc.serverRandom (bs msg.val) := by
        simp only [checkOf, hcfg.groups, hcfg.schemes, hc, hr, hcr, hcfg.random]
      have hstep : ∀ fresh, clientStep12 cfg fresh (.waitKeyExchange acc chain pending t)
          (bs msg.val) = (Tls.Spec.Tls12.checkServerKeyExchange cfg.auth cfg.groups cfg.schemes
            acc.cipherSuite chain cfg.clientRandom acc.serverRandom (bs msg.val)).bind
            fun gp => (Tls.Spec.Tls12.agree12 gp.1 (fresh gp.1) gp.2).bind fun pp =>
              .ok (.waitDoneOrRequest acc pp.1 pp.2 (t ++ bs msg.val), .nothing) := by
        intro fresh
        simp only [clientStep12, ht, Tls.Spec.Tls12.certificateStatusType,
          Tls.Spec.Tls12.serverKeyExchangeType, ite_true]
        rfl
      cases r with
      | Err e =>
        simp only [SkeOut] at hh
        rcases hh with ⟨a, ha', he⟩ | hl | ⟨g, point, hok, key, a, hag, he⟩
        · rw [hck] at ha'
          exact Or.inl ⟨hc', Or.inl ⟨noKey, a, by rw [hstep, ha']; rfl, he⟩⟩
        · exact Or.inl ⟨hc', Or.inr ⟨_, .providerFailure hl⟩⟩
        · rw [hck] at hok
          exact Or.inl ⟨hc', Or.inl ⟨fun _ => key, a, by rw [hstep, hok]; change Except.bind (Tls.Spec.Tls12.agree12 g _ point) _ = _; rw [hag]; rfl, he⟩⟩
      | Ok st =>
        obtain ⟨g, point, hok, w', key, rfl, hg, hag, hpub, hpm, hreq, hwb, hwalg, hwabs⟩ := hh
        rw [hck] at hok
        refine ⟨fun _ => key, .waitDoneOrRequest acc (bs (w'.public.val.take w'.public_len.val))
          (bs (w'.pre_master.bytes.val.take w'.pre_master.len.val)) (t ++ bs msg.val), .nothing,
          by rw [hstep, hok]; change Except.bind (Tls.Spec.Tls12.agree12 g _ point) _ = _; rw [hag]; rfl,
          ⟨⟨by rw [hwb]; exact hc, by rw [hwb]; exact hr, by rw [hwb]; exact hs, by rw [hwb]; exact ha,
            by rw [hwb]; exact hcr, by rw [hwalg, hwb]; exact halg, m ++ msg.val,
            by rw [bs_append, hm], ?_, by rw [hwalg]; exact hwabs⟩, hreq, rfl, rfl, hpub, hpm⟩, hc'⟩
        simp only [List.length_append, bnd] at hml2 ⊢; omega
    · exact unexpected_step hx (Or.inl rfl) (by
        simp only [expected, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        rw [hty]; omega)
  case WaitDoneOrRequest.waitDoneOrRequest w acc pub pre t =>
    have hd := hrep
    obtain ⟨⟨hc, hr, hs, ha, hcr, halg, m, hm, hml', habs⟩, hreq, hpub, hpre, hpl, hpml⟩ := hrep
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitDoneOrRequest w) m [] ⟨halg, habs, hpl, hpml⟩ msg h4 hmsg (by
        simp only [bnd] at hml'; omega))
    rintro ⟨r, c'⟩ hx
    have hmx : msg.val.length ≤ 4 + 65535 := hmax
    simp only [DispOut] at hx
    split_ifs at hx with h13 h14
    · obtain ⟨hc', hh⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 13 := by rw [hty, h13]
      have hstep : ∀ fresh, clientStep12 cfg fresh (.waitDoneOrRequest acc pub pre t)
          (bs msg.val) = (Tls.Spec.Tls12.onCertificateRequest12 (bs msg.val)).bind
            fun _ => .ok (.waitDone acc pub pre (t ++ bs msg.val), .nothing) := by
        intro fresh
        simp only [clientStep12, ht, Tls.Spec.HandshakeType.certificateRequest, ite_true]
        rfl
      cases r with
      | Err e =>
        obtain ⟨a, hon, he⟩ := hh
        exact Or.inl ⟨hc', Or.inl ⟨noKey, a, by rw [hstep, hon]; rfl, he⟩⟩
      | Ok st =>
        obtain ⟨hon, w', rfl, hw', hwalg, hwabs⟩ := hh
        refine ⟨noKey, .waitDone acc pub pre (t ++ bs msg.val), .nothing, by rw [hstep, hon]; rfl,
          ?_, hc'⟩
        have hb' : w'.base = { w.base with transcript := w'.base.transcript } :=
          congrArg (·.base) hw'
        have hq : w'.certificate_requested = true := by rw [hw']; rfl
        have hp1 : w'.public = w.public := by rw [hw']; rfl
        have hp2 : w'.public_len = w.public_len := by rw [hw']; rfl
        have hp3 : w'.pre_master = w.pre_master := by rw [hw']; rfl
        refine ⟨⟨by rw [hb']; exact hc, by rw [hb']; exact hr, by rw [hb']; exact hs,
          by rw [hb']; exact ha, by rw [hb']; exact hcr, by rw [hwalg, hb']; exact halg,
          m ++ msg.val, by rw [bs_append, hm], ?_, by rw [hwalg]; exact hwabs⟩, hq,
          by rw [hp1, hp2]; exact hpub, by rw [hp3]; exact hpre, by rw [hp2]; exact hpl,
          by rw [hp3]; exact hpml⟩
        simp only [List.length_append, bnd] at hml' ⊢; omega
    · refine flown_step (acc := acc) (pub := pub) (pre := pre) hcfg ?_ hm
        (by simp only [bnd] at hml' ⊢; omega) hmax (req := false) (fun fresh => ?_) hx
      · exact ⟨⟨hc, hr, hs, ha, hcr, halg, m, hm, by simp only [bnd] at hml' ⊢; omega, habs⟩,
          hreq, hpub, hpre, hpl, hpml⟩
      · have ht : (bs msg.val)[0]!.toNat = 14 := by rw [hty, h14]
        simp only [clientStep12, ht, Tls.Spec.HandshakeType.certificateRequest,
          Tls.Spec.Tls12.serverHelloDoneType, ite_true]
        rfl
    · exact unexpected_step hx (Or.inl rfl) (by
        simp only [expected, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        rw [hty]; omega)
  case WaitDone.waitDone w acc pub pre t =>
    obtain ⟨⟨hc, hr, hs, ha, hcr, halg, m, hm, hml', habs⟩, hreq, hpub, hpre, hpl, hpml⟩ := hrep
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitDone w) m [] ⟨halg, habs, hpl, hpml⟩ msg h4 hmsg (by
        simp only [bnd] at hml'; omega))
    rintro ⟨r, c'⟩ hx
    simp only [DispOut] at hx
    split_ifs at hx with h14
    · refine flown_step (acc := acc) (pub := pub) (pre := pre) hcfg ?_ hm hml' hmax (req := true)
        (fun fresh => ?_) hx
      · exact ⟨⟨hc, hr, hs, ha, hcr, halg, m, hm, hml', habs⟩, hreq, hpub, hpre, hpl, hpml⟩
      · have ht : (bs msg.val)[0]!.toNat = 14 := by rw [hty, h14]
        simp only [clientStep12, ht, Tls.Spec.Tls12.serverHelloDoneType, ite_true]
        rfl
    · exact unexpected_step hx (Or.inl rfl) (by
        simp only [expected, List.mem_singleton]; rw [hty]; exact h14)
  case WaitChangeCipherSpec.waitChangeCipherSpec w acc f t =>
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitChangeCipherSpec w) [] [] trivial msg h4 hmsg (by simp))
    rintro x hx
    simp only [DispOut] at hx
    exact unexpected_step hx (Or.inl rfl) (by simp [expected])
  case WaitFinished.waitFinished w acc f t =>
    obtain ⟨⟨hc, hr, hs, ha, hcr, halg, m, hm, hml', habs⟩, hmas, hml48⟩ := hrep
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.WaitFinished w) m [] ⟨halg, habs⟩ msg h4 hmsg (by
        simp only [bnd] at hml'; omega))
    rintro ⟨r, c'⟩ hx
    simp only [DispOut] at hx
    split_ifs at hx with h20
    · obtain ⟨hc', hh⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 20 := by rw [hty, h20]
      have hstep : ∀ fresh, clientStep12 cfg fresh (.waitFinished acc f t) (bs msg.val) =
          (Tls.Spec.Tls12.onServerFinished (Tls.Spec.Tls12.suiteHash acc.cipherSuite) f.master t
            (bs msg.val)).bind fun _ => .ok (.connected acc f, .nothing) := by
        intro fresh
        simp only [clientStep12, ht, Tls.Spec.HandshakeType.finished, ite_true]
        rfl
      rw [suite_hash, hc, hmas, hm] at hh
      cases hon : Tls.Spec.Tls12.onServerFinished (Tls.Spec.Tls12.suiteHash acc.cipherSuite) f.master
        t (bs msg.val) with
      | error a =>
        rw [hon] at hh
        cases r with
        | Ok _ => exact hh.elim
        | Err e => exact Or.inl ⟨hc', Or.inl ⟨noKey, a, by rw [hstep, hon]; rfl, hh⟩⟩
      | ok u =>
        rw [hon] at hh
        cases r with
        | Err _ => exact hh.elim
        | Ok st =>
        simp only [Agrees] at hh
        subst hh
        exact ⟨noKey, .connected acc f, .nothing, by rw [hstep, hon]; rfl, ⟨hc, ha⟩, hc'⟩
    · exact unexpected_step hx (Or.inl rfl) (by
        simp only [expected, List.mem_singleton]; rw [hty]; exact h20)
  case Connected.connected cc acc f =>
    apply WP.spec_mono (dispatch_spec12 (auth := cfg.auth) hdit hlaw glaw hauth plaw klaw self hout
      hwr hcfg.ok hcfg.nGroups (.Connected cc) [] [] trivial msg h4 hmsg (by simp))
    rintro ⟨r, c'⟩ hx
    simp only [DispOut] at hx
    split_ifs at hx with h0 hl
    · obtain ⟨rfl, hq⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 0 := by rw [hty, h0]
      refine ⟨noKey, .connected acc f, .noRenegotiation, ?_, hrep, hq⟩
      have hs4 : (bs msg.val).size = 4 := by rw [bs_size]; exact hl
      simp only [clientStep12, ht, Tls.Spec.Tls12.helloRequest, ite_true, Tls.Spec.ensure, hs4,
        decide_true]
      rfl
    · obtain ⟨hc', e, rfl, he⟩ := hx
      have ht : (bs msg.val)[0]!.toNat = 0 := by rw [hty, h0]
      refine Or.inl ⟨hc', Or.inl ⟨noKey, _, ?_, he⟩⟩
      have hs4 : (bs msg.val).size ≠ 4 := by rw [bs_size]; exact hl
      simp only [clientStep12, ht, Tls.Spec.Tls12.helloRequest, ite_true, Tls.Spec.ensure, hs4,
        decide_false]
      rfl
    · exact unexpected_step hx (Or.inr (by rw [hty]; exact h0)) (by
        simp only [expected, List.mem_singleton]; rw [hty]; exact h0)

end TlsClient.Step12P
