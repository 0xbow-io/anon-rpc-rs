import TlsClient.Proofs.Send12
import TlsClient.Proofs.Request12
import TlsClient.Proofs.Offer12

/-!
# The TLS 1.2 client's handshake messages (RFC 5246 sections 7.3 and 7.4)

`Connection12::dispatch` hands each whole handshake message to the step that section 7.3 puts in
the client's state, and refuses any other with `unexpected_message`. After ServerHelloDone it
queues the client's flight. Once connected, it answers a HelloRequest with RFC 5246 section
7.4.1.1's `no_renegotiation` warning, and refuses one with a body with `decode_error`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Dispatch12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP TlsClient.Send12P TlsClient.Hello12P TlsClient.Cert12P
  TlsClient.Ske12P TlsClient.Req12P TlsClient.Flight12P TlsClient.ScheduleP TlsClient.MachineP
  TlsClient.Offer12P TlsClient.SuiteP TlsClient.PrfP
open Tls.Spec.Tls12 (RecordAead)

variable {P V H K E D H' K' E' D' Pk : Type}

/-- The message's type octet. -/
def msgType (msg : Slice Std.U8) : Nat := (msg.val[0]!).val

/-- A message out of section 7.3's order: `unexpected_message`, and nothing else changes. -/
def Unexpected (self : tls12.connection.Connection12 P H K E D) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error ×
      tls12.connection.Connection12 P H K E D → Prop
  | (r, c') => c' = self ∧ ∃ e, r = .Err e ∧ errAlert e = some .unexpectedMessage

theorem before_size (H : Sha2.Spec.HashFunction) (t : ByteArray) (req : Bool)
    (point pre sr cr : ByteArray) (k : Nat) :
    (Tls.Spec.Tls12.clientFlight H t req point pre sr cr k).beforeCcs.size ≤ 13 + point.size := by
  simp only [Tls.Spec.Tls12.clientFlight, Tls.Spec.Tls12.clientKeyExchange,
    Tls.Spec.Tls12.emptyCertificate, Tls.Spec.Tls12.handshake, ByteArray.size_append,
    Tls.Spec.u8, Tls.Spec.u24, Tls.Spec.Tls12.uintBytes_size]
  split <;> simp [Tls.Spec.Tls12.uintBytes_size] <;> omega

/-- After ServerHelloDone: `server_hello_done`'s outcome and, on success, the flight queued. -/
def Flown (I : provider.RecordKey K) (F : error.Error → Prop)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (self : tls12.connection.Connection12 P H K E D) (s : tls12.handshake.WaitDone P H K E D)
    (m : List Std.U8) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error ×
      tls12.connection.Connection12 P H K E D → Prop
  | (r, c') => ∃ r0, DoneOut Abs s m msg r0 ∧ match r0 with
    | .Ok (next, fl) => ∃ u, SentFlight I F self fl (u, c') ∧ match u with
      | .Ok _ => r = .Ok next
      | .Err e => r = .Err e
    | .Err e => r = .Err e ∧ c' = self

/-- What `dispatch` leaves for the state `state` and the message `msg`: the step of section 7.3
for the message's type in that state, or `Unexpected`. `m` is the transcript the state's hash
holds and `chain` the server's certificates, where the state keeps them. -/
def DispOut (I : provider.RecordKey K) (F : error.Error → Prop)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (auth : Tls.Spec.Authentication Pk) (alpn : Slice (Slice Std.U8))
    (self : tls12.connection.Connection12 P H K E D) (state : tls12.handshake.State12 P H K E D)
    (m : List Std.U8) (chain : List ByteArray) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error ×
      tls12.connection.Connection12 P H K E D → Prop
  | x => match state with
    | .WaitServerHello ch =>
      if msgType msg = 2 then x.2 = self ∧ HelloOut Abs alpn self.offer (alloc.vec.Vec.deref ch) msg
        x.1 (Tls.Spec.Tls12.onServerHello (specOffer self.offer alpn) (bs msg.val))
      else Unexpected self x
    | .WaitCertificate b =>
      if msgType msg = 11 then x.2 = self ∧ CertOut Abs b m msg x.1 else Unexpected self x
    | .WaitKeyExchange s =>
      if msgType msg = 22 then x.2 = self ∧
        Agrees (fun st (_ : Unit) => ∃ w, st = .WaitKeyExchange w ∧
          w.base = { s.base with transcript := w.base.transcript } ∧
          w.base.transcript.alg = s.base.transcript.alg ∧
          Abs s.base.transcript.alg (m ++ msg.val) w.base.transcript.hash ∧
          w.certificate = s.certificate ∧ w.spans = s.spans ∧ w.status_pending = false) x.1
          (Tls.Spec.Tls12.onCertificateStatus s.status_pending (bs msg.val))
      else if msgType msg = 12 then x.2 = self ∧ SkeOut Abs auth F self.offer s.base m chain msg x.1
      else Unexpected self x
    | .WaitDoneOrRequest s =>
      if msgType msg = 13 then x.2 = self ∧ ReqOut Abs s m msg x.1
      else if msgType msg = 14 then Flown I F Abs self s m msg x
      else Unexpected self x
    | .WaitDone s =>
      if msgType msg = 14 then Flown I F Abs self s m msg x else Unexpected self x
    | .WaitChangeCipherSpec _ => Unexpected self x
    | .WaitFinished s =>
      if msgType msg = 20 then x.2 = self ∧
        Agrees (fun st (_ : Unit) => st = .Connected
          { suite := s.base.suite, group := s.group, alpn := s.base.alpn }) x.1
          (Tls.Spec.Tls12.onServerFinished (specHash (alg12 s.base.suite)) (bs s.master.bytes.val)
            (bs m) (bs msg.val))
      else Unexpected self x
    | .Connected _ =>
      if msgType msg = 0 then
        if msg.length = 4 then x.1 = .Ok state ∧ AlertQueued I self x.2 1#u8 100#u8
        else x.2 = self ∧ ∃ e, x.1 = .Err e ∧ errAlert e = some .decodeError
      else Unexpected self x

/-- What each state holds for its step's theorem: the transcript `m` behind its hash, the
server's chain behind its spans, and the bounds of its values. -/
def Inv12 (Abs : suite.HashAlg → List Std.U8 → H → Prop) (state : tls12.handshake.State12 P H K E D)
    (m : List Std.U8) (chain : List ByteArray) : Prop :=
  match state with
  | .WaitServerHello ch => ch.val.length < 2 ^ 62
  | .WaitCertificate b => Abs b.transcript.alg m b.transcript.hash
  | .WaitKeyExchange s => Abs s.base.transcript.alg m s.base.transcript.hash ∧
      SpansOk (alloc.vec.Vec.deref s.certificate) s.spans (chain.map (⟨·, []⟩)) ∧ chain ≠ []
  | .WaitDoneOrRequest s | .WaitDone s => s.base.transcript.alg = alg12 s.base.suite ∧
      Abs s.base.transcript.alg m s.base.transcript.hash ∧ s.public_len.val ≤ 97 ∧
      s.pre_master.len.val ≤ 80
  | .WaitChangeCipherSpec _ => True
  | .WaitFinished s => s.base.transcript.alg = alg12 s.base.suite ∧
      Abs s.base.transcript.alg m s.base.transcript.hash
  | .Connected _ => True

theorem first_byte (msg : Slice Std.U8) (h : 4 ≤ msg.length) :
    (do
      let o ← core.slice.Slice.first msg
      let o1 ← core.option.OptionShared0T.copied core.marker.CopyU8 o
      core.option.Option.unwrap_or_default core.default.DefaultU8 o1) = ok msg.val[0]! := by
  obtain ⟨x, xs, hx⟩ : ∃ x xs, msg.val = x :: xs := by
    match h' : msg.val with
    | [] => simp [Slice.length, h'] at h
    | x :: xs => exact ⟨x, xs, rfl⟩
  simp [core.slice.Slice.first, hx, core.option.OptionShared0T.copied,
    core.option.Option.unwrap_or_default]

theorem unexpected_out (self : tls12.connection.Connection12 P H K E D) :
    (do
      let e ← error.Error.unexpected
      ok (core.result.Result.Err (T := tls12.handshake.State12 P H K E D) e, self)) ⦃ x =>
      Unexpected self x ⦄ := by
  simp only [error.Error.unexpected, bind_ok, WP.spec_ok, Unexpected]
  exact ⟨trivial, _, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `dispatch`: section 7.3's order of the server's messages. -/
theorem dispatch_spec12 {inst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H' K' E' D'}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hdit : DitHolds) (hlaw : HashLaw inst.providerProviderInst env.p Abs)
    (glaw : GenLaw inst.providerProviderInst env.p)
    (hauth : AuthLaw12 inst.providerProviderInst vinst env auth rel) (plaw : PrfLaw inst env.p)
    (klaw : KeyLaw12 inst.providerProviderInst env.p)
    (self : tls12.connection.Connection12 P H K E D) (hout : self.out.val.length ≤ outCap)
    (hwr : WriteRep inst.providerProviderInst.RecordKeyInst self)
    (hoff : Offer12Ok self.offer) (hng : self.offer.n_groups.val ≤ 3)
    (state : tls12.handshake.State12 P H K E D) (m : List Std.U8) (chain : List ByteArray)
    (hinv : Inv12 Abs state m chain) (msg : Slice Std.U8) (h4 : 4 ≤ msg.length)
    (hmsg : msg.length + 40 < 2 ^ 24) (hm : m.length < 2 ^ 62) :
    tls12.connection.Connection12.dispatch inst vinst self env state msg ⦃ x =>
      DispOut inst.providerProviderInst.RecordKeyInst (Ske12P.Why12 inst.providerProviderInst vinst env)
        Abs auth env.config.alpn self state m chain
        msg x ⦄ := by
  have hml : msg.val.length = msg.length := rfl
  have hlen : m.length + msg.length + 256 < 2 ^ 64 := by omega
  unfold tls12.connection.Connection12.dispatch
  rw [hdit, bind_ok]
  simp only [massert, if_true, bind_ok]
  obtain ⟨x0, xs, hx⟩ : ∃ x xs, msg.val = x :: xs := by
    match h' : msg.val with
    | [] => simp [Slice.length, h'] at h4
    | x :: xs => exact ⟨x, xs, rfl⟩
  simp only [core.slice.Slice.first, hx, List.head?_cons, core.option.OptionShared0T.copied,
    core.option.Option.unwrap_or_default, bind_ok, Option.map_some]
  have h0 : msg.val[0]! = x0 := by rw [hx]; rfl
  have back : ∀ c : Std.U8, msgType msg = c.val → x0 = c := fun c he =>
    UScalar.val_eq_imp _ _ (by unfold msgType at he; rw [h0] at he; exact he)
  cases state with
  | WaitServerHello ch =>
    simp only [DispOut]
    split
    · have hc : msgType msg = 2 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (server_hello_offer hlaw hoff env.config.alpn (alloc.vec.Vec.deref ch) msg
        (by simp only [Slice.length, TlsClient.SessionP.deref_val]; simp only [Inv12] at hinv; omega))
      intro r hr
      rw [WP.spec_ok]
      exact ⟨rfl, hr⟩
    · rename_i hA
      have hn2 : msgType msg ≠ 2 := by intro he; first | exact hA (back 2#u8 he)
      simp only [hn2, ↓reduceIte]
      split <;> exact unexpected_out self
  | WaitCertificate b =>
    simp only [DispOut]
    split
    · have hc : msgType msg = 11 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (certificate_spec12 hlaw b m hinv msg hmsg (by omega))
      intro r hr
      rw [WP.spec_ok]
      exact ⟨rfl, hr⟩
    · rename_i hA
      have hn11 : msgType msg ≠ 11 := by intro he; first | exact hA (back 11#u8 he)
      simp only [hn11, ↓reduceIte]
      split <;> exact unexpected_out self
  | WaitKeyExchange s =>
    simp only [DispOut]
    obtain ⟨habs, hsp, hne⟩ := hinv
    split
    · have hc : msgType msg = 22 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (certificate_status_spec12 hlaw s m habs msg (by omega))
      intro r hr
      rw [WP.spec_ok]
      exact ⟨rfl, hr⟩
    · have hc : msgType msg = 12 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (server_key_exchange_spec12 hlaw glaw hauth s m habs chain hsp hne
        self.offer hng msg (by omega))
      intro r hr
      rw [WP.spec_ok]
      exact ⟨rfl, hr⟩
    · rename_i hA hB
      have hn22 : msgType msg ≠ 22 := by intro he; first | exact hA (back 22#u8 he) | exact hB (back 22#u8 he)
      have hn12 : msgType msg ≠ 12 := by intro he; first | exact hA (back 12#u8 he) | exact hB (back 12#u8 he)
      simp only [hn22, hn12, ↓reduceIte]
      split <;> exact unexpected_out self
  | WaitDoneOrRequest s =>
    simp only [DispOut]
    obtain ⟨halg, habs, hpub, hpm⟩ := hinv
    split
    · have hc : msgType msg = 13 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (certificate_request_spec12 hlaw s m habs msg (by omega))
      intro r hr
      rw [WP.spec_ok]
      exact ⟨rfl, hr⟩
    · rename_i hA
      split
      · have hc : msgType msg = 14 := by unfold msgType; rw [h0]; rfl
        simp only [hc, ↓reduceIte]
        apply WP.spec_bind (server_hello_done_spec hlaw plaw s m halg habs hpub hpm msg hlen)
        intro r0 hr0
        cases r0 with
        | Err e =>
          question
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            WP.spec_ok, Flown]
          exact ⟨.Err e, hr0, by first | rfl | trivial, by first | rfl | trivial⟩
        | Ok val =>
          obtain ⟨next, fl⟩ := val
          question
          have hb : fl.before_ccs.val.length ≤ 2 ^ 14 := by
            cases next <;> simp only [DoneOut] at hr0 <;> try exact hr0.elim
            obtain ⟨-, hbc, -⟩ := hr0
            have h1 := congrArg ByteArray.size hbc
            have h2 := before_size (specHash (alg12 s.base.suite)) (bs (m ++ msg.val))
              s.certificate_requested (bs (s.public.val.take s.public_len.val))
              (bs (s.pre_master.bytes.val.take s.pre_master.len.val)) (bs s.base.server_random.val)
              (bs s.base.client_random.val) (keyLength12 s.base.suite)
            simp only [flightOf] at h1
            rw [← h1] at h2
            simp only [bs_size, List.length_take] at h2
            omega
          apply WP.spec_bind (WP.spec_mono (send_flight_spec12 hdit klaw self fl hout hb)
            fun _ h => SentFlight.mono (G := Ske12P.Why12 inst.providerProviderInst vinst env) (fun _ h => Or.inl h) h)
          rintro ⟨u, c1⟩ hu
          cases u with
          | Ok u =>
            question
            exact ⟨.Ok (next, fl), hr0, .Ok u, hu, by first | rfl | trivial⟩
          | Err e =>
            question
            try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              WP.spec_ok]
            exact ⟨.Ok (next, fl), hr0, .Err e, hu, by first | rfl | trivial⟩
      · have hc : msgType msg = 20 := by unfold msgType; rw [h0]; rfl
        simp only [hc, ↓reduceIte]
        exact unexpected_out self
      · have hc : msgType msg = 0 := by unfold msgType; rw [h0]; rfl
        simp only [hc, ↓reduceIte]
        exact unexpected_out self
      · rename_i hB hC hD
        have hn13 : msgType msg ≠ 13 := by intro he; first | exact hA (back 13#u8 he) | exact hB (back 13#u8 he) | exact hC (back 13#u8 he) | exact hD (back 13#u8 he)
        have hn14 : msgType msg ≠ 14 := by intro he; first | exact hA (back 14#u8 he) | exact hB (back 14#u8 he) | exact hC (back 14#u8 he) | exact hD (back 14#u8 he)
        simp only [hn13, hn14, ↓reduceIte]
        exact unexpected_out self
  | WaitDone s =>
    simp only [DispOut]
    obtain ⟨halg, habs, hpub, hpm⟩ := hinv
    split
    · have hc : msgType msg = 14 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (server_hello_done_spec hlaw plaw s m halg habs hpub hpm msg hlen)
      intro r0 hr0
      cases r0 with
      | Err e =>
        question
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          WP.spec_ok, Flown]
        exact ⟨.Err e, hr0, by first | rfl | trivial, by first | rfl | trivial⟩
      | Ok val =>
        obtain ⟨next, fl⟩ := val
        question
        have hb : fl.before_ccs.val.length ≤ 2 ^ 14 := by
          cases next <;> simp only [DoneOut] at hr0 <;> try exact hr0.elim
          obtain ⟨-, hbc, -⟩ := hr0
          have h1 := congrArg ByteArray.size hbc
          have h2 := before_size (specHash (alg12 s.base.suite)) (bs (m ++ msg.val))
            s.certificate_requested (bs (s.public.val.take s.public_len.val))
            (bs (s.pre_master.bytes.val.take s.pre_master.len.val)) (bs s.base.server_random.val)
            (bs s.base.client_random.val) (keyLength12 s.base.suite)
          simp only [flightOf] at h1
          rw [← h1] at h2
          simp only [bs_size, List.length_take] at h2
          omega
        apply WP.spec_bind (WP.spec_mono (send_flight_spec12 hdit klaw self fl hout hb)
            fun _ h => SentFlight.mono (G := Ske12P.Why12 inst.providerProviderInst vinst env) (fun _ h => Or.inl h) h)
        rintro ⟨u, c1⟩ hu
        cases u with
        | Ok u =>
          try question
          exact ⟨.Ok (next, fl), hr0, .Ok u, hu, by first | rfl | trivial⟩
        | Err e =>
          question
          try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            WP.spec_ok]
          exact ⟨.Ok (next, fl), hr0, .Err e, hu, by first | rfl | trivial⟩
    · have hc : msgType msg = 20 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      exact unexpected_out self
    · have hc : msgType msg = 0 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      exact unexpected_out self
    · rename_i hA hB hC
      have hn14 : msgType msg ≠ 14 := by intro he; first | exact hA (back 14#u8 he) | exact hB (back 14#u8 he) | exact hC (back 14#u8 he)
      simp only [hn14, ↓reduceIte]
      exact unexpected_out self
  | WaitChangeCipherSpec _ =>
    simp only [DispOut]
    split <;> exact unexpected_out self
  | WaitFinished s =>
    simp only [DispOut]
    obtain ⟨halg, habs⟩ := hinv
    split
    · have hc : msgType msg = 14 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      exact unexpected_out self
    · have hc : msgType msg = 20 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      apply WP.spec_bind (finished_spec12 hlaw plaw s m halg habs msg (by omega))
      intro r hr
      rw [WP.spec_ok]
      exact ⟨rfl, hr⟩
    · have hc : msgType msg = 0 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      exact unexpected_out self
    · rename_i hA hB hC
      have hn20 : msgType msg ≠ 20 := by intro he; first | exact hA (back 20#u8 he) | exact hB (back 20#u8 he) | exact hC (back 20#u8 he)
      simp only [hn20, ↓reduceIte]
      exact unexpected_out self
  | Connected cc =>
    simp only [DispOut]
    split
    · have hc : msgType msg = 14 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      exact unexpected_out self
    · have hc : msgType msg = 20 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      exact unexpected_out self
    · have hc : msgType msg = 0 := by unfold msgType; rw [h0]; rfl
      simp only [hc, ↓reduceIte]
      have hH : tls12.messages.HANDSHAKE_HEADER_LEN = 4#usize := by
        simp [tls12.messages.HANDSHAKE_HEADER_LEN]
      by_cases hl : msg.length = 4
      · have hle : Slice.len msg = 4#usize := UScalar.val_eq_imp _ _ (by rw [Slice.len_val]; exact hl)
        simp only [hl, ↓reduceIte]
        simp only [hle, hH, bne_self_eq_false, Bool.false_eq_true, ite_false]
        apply WP.spec_bind (send_alert12_spec hdit self hout hwr _ _)
        rintro c1 ⟨code, hcode, hq⟩
        simp only [WP.spec_ok]
        have hc : code = 100#u8 := by
          simp only [error.AlertDescription.code, tls12.connection.NO_RENEGOTIATION,
            Result.ok.injEq] at hcode
          exact hcode.symm
        have hw : tls12.connection.WARNING = 1#u8 := by simp [tls12.connection.WARNING]
        rw [hc, hw] at hq
        exact ⟨by first | rfl | trivial, hq⟩
      · simp only [hl, ↓reduceIte]
        have hne : (Slice.len msg != tls12.messages.HANDSHAKE_HEADER_LEN) = true := by
          rw [hH, bne_iff_ne]
          intro he; apply hl; rw [← Slice.len_val, he]; rfl
        simp only [hne, ite_true, error.Error.decode, bind_ok, WP.spec_ok]
        exact ⟨by first | rfl | trivial, _, rfl, rfl⟩
    · rename_i hA hB hC
      have hn0 : msgType msg ≠ 0 := by intro he; first | exact hA (back 0#u8 he) | exact hB (back 0#u8 he) | exact hC (back 0#u8 he)
      simp only [hn0, ↓reduceIte]
      exact unexpected_out self
end TlsClient.Dispatch12P
