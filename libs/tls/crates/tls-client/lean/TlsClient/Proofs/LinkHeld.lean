import TlsClient.Proofs.LinkNew
import TlsClient.Proofs.DualHeld

/-!
# The link client, end to end

`HeldL` is every link client the caller can hold from `LinkClient::new`, after any calls. While
`error` reports none, the server's octets take the dual specification's client at the link hello
to a state that the client refines (`LinkViewAt`); once it reports an error, the client refused a
prefix as `LinkRefused` says. `link_connected` says what a connected link client authenticated.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- The link clients from `LinkClient::new`, with the octets `hello` that it queued first, the
server's octets `rcv` the caller has given to `input`, and the application data `dlv` the caller
has read. -/
inductive HeldL (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8) :
    link.LinkClient P V H K E D → ByteArray → ByteArray → ByteArray → Prop where
  | new {v o} (h : link.LinkClient.new pinst vinst p config server_name = ok (.Ok v))
      (ho : link.LinkClient.output pinst vinst v = ok o) :
      HeldL pinst vinst p config server_name v (bs o.val) ByteArray.empty ByteArray.empty
  | input {v hello rcv dlv data r w} (hv : HeldL pinst vinst p config server_name v hello rcv dlv)
      (h : link.LinkClient.input pinst vinst v data = ok (r, w)) :
      HeldL pinst vinst p config server_name w hello
        (rcv ++ bs (match r with | .Ok n => data.val.take n.val | .Err _ => data.val)) dlv
  | write {v hello rcv dlv data r w} (hv : HeldL pinst vinst p config server_name v hello rcv dlv)
      (h : link.LinkClient.write pinst vinst v data = ok (r, w))
      (hr : (∃ n, r = .Ok n) ∨ r = .Err .BufferFull ∧ link.LinkClient.error pinst vinst w = ok none) :
      HeldL pinst vinst p config server_name w hello rcv dlv
  | read {v hello rcv dlv out n w out'} (hv : HeldL pinst vinst p config server_name v hello rcv dlv)
      (h : link.LinkClient.read pinst vinst v out = ok (.Ok n, w, out')) :
      HeldL pinst vinst p config server_name w hello rcv (dlv ++ bs (out'.val.take n.val))
  | consume {v hello rcv dlv n w} (hv : HeldL pinst vinst p config server_name v hello rcv dlv)
      (h : link.LinkClient.consume_output pinst vinst v n = ok w) :
      HeldL pinst vinst p config server_name w hello rcv dlv

section
variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}

theorem link_error_eq (x : link.LinkClient P V H K E D) :
    link.LinkClient.error pinst vinst x =
      versions.dual.failure pinst.providerProviderInst (toPhase x.link) := failure_eq pinst x.link

/-- `LinkClient::input` on a state that has failed returns its error and changes nothing. -/
theorem link_input_failed (hguard : VersionsP.DitReturns) {x : link.LinkClient P V H K E D}
    (hlen : x.name_len.val ≤ 253) {e : error.Error} (hf : FailsWith (toPhase x.link) e)
    (data : Slice Std.U8) :
    link.LinkClient.input pinst vinst x data = ok (.Err e, x) := by
  obtain ⟨g, hg⟩ := hguard
  rcases x with ⟨prov, conf, nm, len, l⟩
  dsimp only at hlen hf
  unfold link.LinkClient.input
  rw [hg, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨o, ho, t, rfl, -, -⟩ := ChecksP.ok_of_spec
    (PrfP.get_range_to_spec (Array.to_slice nm) len (by simp [Slice.length]; omega))
  rw [ho]
  simp only [bind_ok, Msgs12P.unwrap_some]
  cases l with
  | Hello _ => exact hf.elim
  | Closed _ => exact hf.elim
  | Failed e' o =>
    change e' = e at hf
    subst hf
    rfl
  | Tls13 c =>
    change c.phase = _ at hf
    dsimp only
    unfold connection.Connection.input connection.Connection.live
    rw [hf]
    simp only [bind_ok, branch_err, residual_err]
    rfl
  | Tls12 c =>
    change c.phase = _ at hf
    dsimp only
    unfold tls12.connection.Connection12.input tls12.connection.Connection12.live
    rw [hf]
    simp only [bind_ok, branch_err, residual_err]
    rfl

/-- What `link_held` keeps between calls: the link hello `hD` that the first octets carry, the 1.2
configuration of the offer `decide` makes for TLS 1.2, and `ClientInv` after the octets `seen` of
`rcv`, which are all of `rcv` until the client fails. -/
def HeldInvL (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (auth : Tls.Spec.Authentication Pk) (rel : x509_verify.signature.PublicKey → Pk → Prop)
    (v : link.LinkClient P V H K E D) (hello rcv dlv : ByteArray) : Prop :=
  ∃ hV hD cfg12 m seen, Tls.Spec.encodeClientHello hD.hello = .ok m ∧
    hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
    (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧ a.val.map (fun s => bs s.val) = cfg.alpn) ∧
    ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD v seen dlv ∧
    (∃ rest, rcv = bs seen ++ rest) ∧ ((∀ e, ¬ FailsWith (toPhase v.link) e) → rcv = bs seen)

theorem link_held_inv {p : P} {config : link.LinkConfig V} {server_name : Slice Std.U8}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : link.LinkClient P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldL pinst vinst p config server_name v hello rcv dlv) :
    HeldInvL pinst vinst Abs cfg auth rel v hello rcv dlv := by
  induction hv with
  | @new v o h ho =>
    have hs := spec_at h (link_new_spec (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel)
      hguard p config server_name law law12 glaw hdit)
    obtain ⟨-, hcf, -, hV, hD, cfg12, hl, hlk, henc, hout, ⟨o0, hn0, hc12⟩, hx⟩ := hs
    unfold link.LinkClient.output at ho
    rw [hlk] at ho
    have ho' : alloc.vec.Vec.deref hl.out = o := Result.ok_injective ho
    obtain ⟨_, _, _, _, hla, _⟩ := id hx
    refine ⟨hV, hD, cfg12, _, [], henc, ?_, ⟨_, _, _, hc12, rfl, hla.alpn.symm⟩, hx,
      ⟨ByteArray.empty, by simp⟩, fun _ => by simp⟩
    rw [← ho', deref_val, hout]
  | @input v hello rcv dlv data r w _ h ih =>
    obtain ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, ⟨rest, hrest⟩, hnf⟩ := ih
    by_cases hf : ∃ e, FailsWith (toPhase v.link) e
    · obtain ⟨e, hf⟩ := hf
      have hin := link_input_failed (pinst := pinst) (vinst := vinst) hguard hx.2.1 hf data
      rw [hin] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, ⟨rest ++ bs data.val, ?_⟩,
        fun h0 => absurd hf (h0 e)⟩
      simp only
      rw [hrest, ByteArray.append_assoc]
    · have hnf' : ∀ e, ¬ FailsWith (toPhase v.link) e := fun e he => hf ⟨e, he⟩
      have hrcv := hnf hnf'
      have hy := spec_at h (link_input_spec hguard hx data)
      cases r with
      | Ok n =>
        obtain ⟨hnf2, -, -, hx'⟩ := hy
        refine ⟨hV, hD, cfg12, m, seen ++ data.val.take n.val, henc, hhello, hcfg, hx',
          ⟨ByteArray.empty, ?_⟩, fun _ => ?_⟩
        · simp only
          rw [hrcv, bs_append]; simp
        · simp only
          rw [hrcv, bs_append]
      | Err e =>
        obtain ⟨hfw, k, hk, hx'⟩ := hy
        refine ⟨hV, hD, cfg12, m, seen ++ data.val.take k, henc, hhello, hcfg, hx',
          ⟨bs (data.val.drop k), ?_⟩, fun h0 => absurd hfw (h0 e)⟩
        simp only
        simp only [hrcv, ← bs_append, List.append_assoc, List.take_append_drop]
  | @write v hello rcv dlv data r w _ h hr ih =>
    obtain ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    by_cases hf : ∃ e, FailsWith (toPhase v.link) e
    · obtain ⟨e, hf⟩ := hf
      rw [link_write_failed hguard hf data] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, hrest, hnf⟩
    · have hr' : (∃ n, r = .Ok n) ∨ (r = .Err .BufferFull ∧ ∀ e, ¬ FailsWith (toPhase w.link) e) := by
        rcases hr with hn | ⟨hb, he⟩
        · exact Or.inl hn
        · rw [link_error_eq] at he
          exact Or.inr ⟨hb, failure_none he⟩
      exact ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, link_write_inv hguard hx h hr', hrest,
        fun _ => hnf fun e he => hf ⟨e, he⟩⟩
  | @read v hello rcv dlv out n w out' _ h ih =>
    obtain ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    exact ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, link_read_inv hguard hx h, hrest,
      fun h0 => hnf fun e he => h0 e (link_read_keeps_failed hguard h he)⟩
  | @consume v hello rcv dlv n w _ h ih =>
    obtain ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    exact ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, link_consume_inv hx h, hrest,
      fun h0 => hnf fun e he => h0 e (link_consume_keeps_failed h he)⟩

/-- **`LinkClient::new`, end to end.** Every link client the caller can hold from
`LinkClient::new`, after any calls: the client queued first the record of the link ClientHello
`hD` (RFC 8446 section 4.1.2 with RFC 5246 section 7.4.1.2's offer, in the link client's extension
order). While `error` reports none, the server's octets so far, `rcv`, take the dual
specification's client at `hD` to a state `st` that the client refines (`LinkViewAt`: the first
hello's, the TLS 1.3 client's of RFC 8446, or the TLS 1.2 client's of RFC 5246), with the
application data the caller read. Once `error` reports `e`, the client refused a prefix of `rcv`
as `LinkRefused` says: the dual specification refuses it, or a named alternative holds. -/
theorem link_held {p : P} {config : link.LinkConfig V} {server_name : Slice Std.U8}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : link.LinkClient P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldL pinst vinst p config server_name v hello rcv dlv) :
    ∃ hV hD cfg12 m seen, HelloSimX L13 hV hD ∧
      Tls.Spec.encodeClientHello hD.hello = .ok m ∧ hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
      (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧ a.val.map (fun s => bs s.val) = cfg.alpn) ∧
      (∃ rest, rcv = bs seen ++ rest) ∧
      (link.LinkClient.error pinst vinst v = ok none → rcv = bs seen ∧
        ∃ st, LinkViewAt pinst Abs cfg cfg12 hV hD v seen dlv st) ∧
      (∀ e, link.LinkClient.error pinst vinst v = ok (some e) →
        LinkRefused pinst.providerProviderInst.RecordKeyInst pinst.providerProviderInst vinst v cfg
          hV hD cfg12 seen e) := by
  obtain ⟨hV, hD, cfg12, m, seen, henc, hhello, hcfg, hx, hrest, hnf⟩ :=
    link_held_inv hguard law law12 glaw hdit hv
  refine ⟨hV, hD, cfg12, m, seen, hx.1, henc, hhello, hcfg, hrest, fun he => ?_, fun e he => ?_⟩
  · rw [link_error_eq] at he
    have h0 := failure_none he
    exact ⟨hnf h0, link_inv_accepted hx h0⟩
  · rw [link_error_eq] at he
    exact link_inv_refused hx (failure_some he)

/-- A state that `LinkViewAt` gives is authenticated once it is connected: a TLS 1.3 session by
RFC 8446 section 4.4 at the link hello (`Authentic`), or at the 1.3 view of the first hello when
a rule of `Alt13` chose; a TLS 1.2 session by RFC 5246 sections 7.4.2, 7.4.3 and 7.4.9
(`Authentic12`). -/
theorem link_view_authentic {x : link.LinkClient P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {hV hD : Tls.Spec.Hello}
    {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : LinkViewAt pinst Abs cfg cfg12 hV hD x seen dlv st) :
    (∀ c e, st = .inl c → c.session = .connected e →
      Authentic cfg hD e ∨ (Alt13 cfg hV seen ∧ Authentic cfg hV e)) ∧
    (∀ c acc f, st = .inr c → c.session = .connected acc f →
      Tls.Spec.Tls12.Authentic12 cfg12 acc f) := by
  cases st with
  | inl c =>
    refine ⟨fun c' e hc hs => ?_, fun _ _ _ hc => (by cases hc)⟩
    cases hc
    rcases hv with ⟨hl, a, seq, -, -, -, -, hr, -⟩ |
      ⟨conn, sn, h2, _, c13, pre, post, b, -, -, -, -, -, ⟨-, hr⟩ | ⟨halt, -, -, -, hr⟩⟩
    · exact Or.inl (run_authentic hr.2 hs)
    · exact Or.inl (run_authentic hr.2 hs)
    · exact Or.inr ⟨halt, run_authentic hr hs⟩
  | inr c =>
    refine ⟨fun _ _ hc => (by cases hc), fun c' acc f hc hs => ?_⟩
    cases hc
    obtain ⟨conn, sn, o0, l0, b, -, -, -, -, hr⟩ := hv
    exact Auth12P.run_authentic12 hr.2 hs

/-- `is_connected` of the link client: a TLS 1.3 connection whose handshake has finished, or a
TLS 1.2 connection in `Connected`. -/
theorem link_connected_phase {x : link.LinkClient P V H K E D}
    (h : link.LinkClient.is_connected pinst vinst x = ok true) :
    (∃ c cs, x.link = .Tls13 c ∧ c.phase = .Live cs ∧ isConnected cs = true) ∨
      ∃ c cc, x.link = .Tls12 c ∧ c.phase = .Live (.Connected cc) := by
  unfold link.LinkClient.is_connected link.LinkClient.status at h
  cases hph : x.link with
  | Tls13 c =>
    rw [hph] at h
    dsimp only at h
    unfold connection.Connection.status at h
    cases hc : c.phase with
    | Live cs =>
      rw [hc] at h
      refine Or.inl ⟨c, cs, rfl, hc, ?_⟩
      cases cs <;> first | rfl | (simp [client.Status.Insts.CoreCmpPartialEqStatus.eq,
        client.Status.read_discriminant] at h)
    | _ =>
      rw [hc] at h
      simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant] at h
  | Tls12 c =>
    rw [hph] at h
    dsimp only at h
    unfold tls12.connection.Connection12.status at h
    cases hc : c.phase with
    | Live cs =>
      rw [hc] at h
      cases cs
      case Connected cc => exact Or.inr ⟨c, cc, rfl, hc⟩
      all_goals (simp [client.Status.Insts.CoreCmpPartialEqStatus.eq,
        client.Status.read_discriminant] at h)
    | _ =>
      rw [hc] at h
      simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant] at h
  | _ =>
    rw [hph] at h
    simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant] at h

/-- **The link client, connected.** A link client from `LinkClient::new`, after any calls, that
reports it is connected has not failed, and the server's octets take the dual specification's
client at the link hello to a connected state that the client refines: a TLS 1.3 session that
RFC 8446 section 4.4 authenticated at the link hello (or, under a rule of `Alt13`, at the 1.3 view
of the first hello), or a TLS 1.2 session that RFC 5246 authenticated (`Authentic12`). -/
theorem link_connected {p : P} {config : link.LinkConfig V} {server_name : Slice Std.U8}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : link.LinkClient P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldL pinst vinst p config server_name v hello rcv dlv)
    (hc : link.LinkClient.is_connected pinst vinst v = ok true) :
    ∃ hV hD cfg12 m seen st, HelloSimX L13 hV hD ∧
      Tls.Spec.encodeClientHello hD.hello = .ok m ∧ hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
      (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧ a.val.map (fun s => bs s.val) = cfg.alpn) ∧
      rcv = bs seen ∧ LinkViewAt pinst Abs cfg cfg12 hV hD v seen dlv st ∧
      ((∃ c e, st = .inl c ∧ c.session = .connected e ∧
          (Authentic cfg hD e ∨ (Alt13 cfg hV seen ∧ Authentic cfg hV e))) ∨
        ∃ c acc f, st = .inr c ∧ c.session = .connected acc f ∧
          Tls.Spec.Tls12.Authentic12 cfg12 acc f) := by
  obtain ⟨hV, hD, cfg12, m, seen, hsim, henc, hhello, hcfg, -, hok, -⟩ :=
    link_held hguard law law12 glaw hdit hv
  have hph := link_connected_phase hc
  have hnone : link.LinkClient.error pinst vinst v = ok none := by
    rw [link_error_eq]
    rcases hph with ⟨c, cs, h1, h2, -⟩ | ⟨c, cc, h1, h2⟩
    · rw [h1]
      unfold versions.dual.failure connection.Connection.error
      dsimp only [toPhase]; rw [h2]
    · rw [h1]
      unfold versions.dual.failure tls12.connection.Connection12.error
      dsimp only [toPhase]; rw [h2]
  obtain ⟨hrcv, st, hst⟩ := hok hnone
  obtain ⟨ha13, ha12⟩ := link_view_authentic hst
  refine ⟨hV, hD, cfg12, m, seen, st, hsim, henc, hhello, hcfg, hrcv, hst, ?_⟩
  rcases hph with ⟨c, cs, h1, h2, h3⟩ | ⟨c, cc, h1, h2⟩
  · cases st with
    | inr c' =>
      obtain ⟨conn, -, -, -, -, h4, -⟩ := hst
      rw [h1] at h4; cases h4
    | inl c' =>
      rcases hst with ⟨hl, -, -, h4, -⟩ |
        ⟨conn, sn, h2', _, c13, pre, post, b, h4, -, -, hd, -, hsim'⟩
      · rw [h1] at h4; cases h4
      rw [h1] at h4
      injection h4 with h4
      subst h4
      obtain ⟨st0, ws, hl0, -, hh⟩ := hd.between.live
      rw [h2] at hl0
      injection hl0 with hl0
      subst hl0
      have hhs := handshaking_spec hh
      rw [h3] at hhs
      obtain ⟨e, he⟩ : ∃ e, c13.session = .connected e := by
        cases hs : c13.session <;> rw [hs] at hhs <;>
          first | exact ⟨_, rfl⟩ | (simp [Tls.Spec.Session.handshaking] at hhs)
      have hce : c'.session = .connected e := by
        rcases hsim' with ⟨hs', -⟩ | ⟨-, -, -, rfl, -⟩
        · have := hs'.session
          rw [he] at this
          cases hs2 : c'.session <;> rw [hs2] at this <;> first | exact this.elim | (rw [this])
        · exact he
      exact Or.inl ⟨c', e, rfl, hce, ha13 c' e rfl hce⟩
  · cases st with
    | inl c' =>
      rcases hst with ⟨hl, -, -, h4, -⟩ | ⟨conn, -, -, -, -, -, -, -, h4, -⟩
      · rw [h1] at h4; cases h4
      · rw [h1] at h4; cases h4
    | inr c' =>
      obtain ⟨conn, sn, o0, l0, b, h4, -, hd, -⟩ := hst
      rw [h1] at h4
      injection h4 with h4
      subst h4
      obtain ⟨st0, hl0, hrep⟩ := hd.between.live
      rw [h2] at hl0
      injection hl0 with hl0
      subst hl0
      obtain ⟨acc, f, hs⟩ : ∃ acc f, c'.session = .connected acc f := by
        cases h : c'.session <;> rw [h] at hrep <;> first | exact ⟨_, _, rfl⟩ | exact hrep.elim
      exact Or.inr ⟨c', acc, f, rfl, hs, ha12 c' acc f rfl hs⟩

end

end TlsClient.LinkP
