import TlsClient.Proofs.DualPublic
import TlsClient.Proofs.Authentic12

/-!
# `Client::with_tls12` end to end

`HeldD` is every public client the caller can hold from `Client::with_tls12`, after any calls of
`input`, `write`, `read`, `consume_output` and `release_buffers`. `dual_held` says what each one
is: the client that sent the dual ClientHello `hD`, which, while it has not failed, is the dual
specification's client after the server's octets (`ViewAt`), and once it has failed refused them
as `Refused` says.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.InboxP
open TlsClient.Msgs12P TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- The public clients from `Client::with_tls12`, with the octets `hello` that it queued first,
the server's octets `rcv` the caller has given to `input`, and the application data `dlv` the
caller has read. -/
inductive HeldD (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (p : P) (config : client.Config V) (server : client.ServerName) :
    versions.Client P V H K E D → ByteArray → ByteArray → ByteArray → Prop where
  | new {cached v o} (h : versions.Client.with_tls12 pinst vinst p config server cached = ok (.Ok v))
      (ho : versions.Client.output pinst.providerProviderInst vinst v = ok o) :
      HeldD pinst vinst p config server v (bs o.val) ByteArray.empty ByteArray.empty
  | input {v hello rcv dlv data r w} (hv : HeldD pinst vinst p config server v hello rcv dlv)
      (h : versions.Client.input pinst vinst v data = ok (r, w)) :
      HeldD pinst vinst p config server w hello
        (rcv ++ bs (match r with | .Ok n => data.val.take n.val | .Err _ => data.val)) dlv
  | write {v hello rcv dlv data r w} (hv : HeldD pinst vinst p config server v hello rcv dlv)
      (h : versions.Client.write pinst.providerProviderInst vinst v data = ok (r, w))
      (hr : (∃ n, r = .Ok n) ∨
        r = .Err .BufferFull ∧ versions.Client.error pinst.providerProviderInst vinst w = ok none) :
      HeldD pinst vinst p config server w hello rcv dlv
  | read {v hello rcv dlv out n w out'} (hv : HeldD pinst vinst p config server v hello rcv dlv)
      (h : versions.Client.read pinst.providerProviderInst vinst v out = ok (.Ok n, w, out')) :
      HeldD pinst vinst p config server w hello rcv (dlv ++ bs (out'.val.take n.val))
  | consume {v hello rcv dlv n w} (hv : HeldD pinst vinst p config server v hello rcv dlv)
      (h : versions.Client.consume_output pinst.providerProviderInst vinst v n = ok w) :
      HeldD pinst vinst p config server w hello rcv dlv
  | release {v hello rcv dlv w} (hv : HeldD pinst vinst p config server v hello rcv dlv)
      (h : versions.Client.release_buffers pinst.providerProviderInst vinst v = ok w) :
      HeldD pinst vinst p config server w hello rcv dlv

section
variable {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}

theorem error_dual (d : versions.dual.Dual P V H K E D) :
    versions.Client.error inst vinst ⟨.Dual d⟩ = versions.dual.failure inst d.core.phase := rfl

theorem output_dual (d : versions.dual.Dual P V H K E D) :
    versions.Client.output inst vinst ⟨.Dual d⟩ = versions.dual.Core.output inst vinst d.core := rfl

theorem write_dual (hdit : VersionsP.DitReturns) (d : versions.dual.Dual P V H K E D)
    (data : Slice Std.U8) :
    versions.Client.write inst vinst ⟨.Dual d⟩ data =
      (do
        let (r, c) ← versions.dual.Core.write inst vinst d.core data
        ok (r, ⟨.Dual ⟨c⟩⟩)) := by
  past_guard hdit versions.Client.write

theorem read_dual (hdit : VersionsP.DitReturns) (d : versions.dual.Dual P V H K E D)
    (out : Slice Std.U8) :
    versions.Client.read inst vinst ⟨.Dual d⟩ out =
      (do
        let (r, c, out1) ← versions.dual.Core.read inst vinst d.core out
        ok (r, ⟨.Dual ⟨c⟩⟩, out1)) := by
  past_guard hdit versions.Client.read

theorem consume_dual (d : versions.dual.Dual P V H K E D) (n : Std.Usize) :
    versions.Client.consume_output inst vinst ⟨.Dual d⟩ n =
      (do
        let c ← versions.dual.Core.consume_output inst vinst d.core n
        ok ⟨.Dual ⟨c⟩⟩) := rfl

theorem release_dual (hdit : VersionsP.DitReturns) (d : versions.dual.Dual P V H K E D) :
    versions.Client.release_buffers inst vinst ⟨.Dual d⟩ =
      (do
        let c ← versions.dual.Core.release_buffers inst vinst d.core
        ok ⟨.Dual ⟨c⟩⟩) := by
  past_guard hdit versions.Client.release_buffers

/-- `error` names the error of a phase that has failed. -/
theorem failure_of {ph : versions.dual.Phase P H K E D} {e : error.Error} (h : FailsWith ph e) :
    versions.dual.failure inst ph = ok (some e) := by
  cases ph with
  | Tls13 c =>
    change c.phase = _ at h
    unfold versions.dual.failure connection.Connection.error
    dsimp only
    rw [h]
  | Tls12 c =>
    change c.phase = _ at h
    unfold versions.dual.failure tls12.connection.Connection12.error
    dsimp only
    rw [h]
  | Failed e' o =>
    change e' = e at h
    subst h
    rfl
  | Hello _ => exact h.elim
  | Closed _ => exact h.elim

theorem failure_none {ph : versions.dual.Phase P H K E D}
    (h : versions.dual.failure inst ph = ok none) : ∀ e, ¬ FailsWith ph e := by
  intro e he
  rw [failure_of he] at h
  exact absurd (Result.ok_injective h) (by simp)

theorem failure_some {ph : versions.dual.Phase P H K E D} {e : error.Error}
    (h : versions.dual.failure inst ph = ok (some e)) : FailsWith ph e := by
  rcases failure_spec inst ph with h0 | ⟨e', h1, h2⟩
  · rw [h0] at h; exact absurd (Result.ok_injective h) (by simp)
  · rw [h1] at h
    obtain rfl : e' = e := Option.some_injective _ (Result.ok_injective h)
    exact h2

end

section
variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}

/-- What `dual_held` keeps between calls: the dual hello `hD` that the first octets carry, the
1.2 configuration of the client's own 1.2 offer, and `CoreInv` after the octets `seen` of `rcv`,
which are all of `rcv` until the client fails. -/
def HeldInv (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (auth : Tls.Spec.Authentication Pk) (rel : x509_verify.signature.PublicKey → Pk → Prop)
    (v : versions.Client P V H K E D) (hello rcv dlv : ByteArray) : Prop :=
  ∃ d hV hD cfg12 m seen, v = ⟨.Dual d⟩ ∧ Tls.Spec.encodeClientHello hD.hello = .ok m ∧
    hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
    (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧ a.val.map (fun s => bs s.val) = cfg.alpn) ∧
    CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD d.core seen dlv ∧
    (∃ rest, rcv = bs seen ++ rest) ∧ ((∀ e, ¬ FailsWith d.core.phase e) → rcv = bs seen)

theorem held_inv {p : P} {config : client.Config V} {server : client.ServerName}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : versions.Client P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldD pinst vinst p config server v hello rcv dlv) :
    HeldInv pinst vinst Abs cfg auth rel v hello rcv dlv := by
  induction hv with
  | @new cached v o h ho =>
    have hs := spec_at h (with_tls12_spec (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel)
      hguard p config server cached law law12 glaw hdit)
    obtain ⟨d, rfl, hV, hD, cfg12, hl, hph, henc, hout, hx⟩ := hs
    rw [output_dual] at ho
    unfold versions.dual.Core.output at ho
    rw [hph] at ho
    have ho' : alloc.vec.Vec.deref hl.out = o := Result.ok_injective ho
    obtain ⟨-, sn, -, hl, -, hpi⟩ := id hx
    rw [hph] at hpi
    refine ⟨d, hV, hD, cfg12, _, [], rfl, henc, ?_, ⟨_, _, _, hpi.2.2.1, rfl, hl.alpn.symm⟩, hx,
      ⟨ByteArray.empty, by simp⟩, fun _ => by simp⟩
    rw [← ho', deref_val, hout]
  | @input v hello rcv dlv data r w _ h ih =>
    obtain ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, ⟨rest, hrest⟩, hnf⟩ := ih
    by_cases hf : ∃ e, FailsWith d.core.phase e
    · obtain ⟨e, hf⟩ := hf
      obtain ⟨-, sn, hsn, -, hl12, -⟩ := id hx
      have hin : versions.Client.input pinst vinst ⟨.Dual d⟩ data = ok (.Err e, ⟨.Dual d⟩) := by
        obtain ⟨g, hg⟩ := hguard
        unfold versions.Client.input
        rw [hg, bind_ok]
        dsimp only
        unfold versions.dual.Dual.input
        rw [step_failed hl12.dit hsn hf, bind_ok]
        simp
      rw [hin] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, ⟨rest ++ bs data.val, ?_⟩,
        fun h0 => absurd hf (h0 e)⟩
      simp only
      rw [hrest, ByteArray.append_assoc]
    · have hnf' : ∀ e, ¬ FailsWith d.core.phase e := fun e he => hf ⟨e, he⟩
      have hrcv := hnf hnf'
      obtain ⟨d', rfl, hy⟩ := spec_at h (input_dual_spec hguard hx data)
      cases r with
      | Ok n =>
        obtain ⟨hnf2, -, -, hx'⟩ := hy
        refine ⟨d', hV, hD, cfg12, m, seen ++ data.val.take n.val, rfl, henc, hhello, hcfg, hx',
          ⟨ByteArray.empty, ?_⟩, fun _ => ?_⟩
        · simp only
          rw [hrcv, bs_append]; simp
        · simp only
          rw [hrcv, bs_append]
      | Err e =>
        obtain ⟨hfw, k, hk, hx'⟩ := hy
        refine ⟨d', hV, hD, cfg12, m, seen ++ data.val.take k, rfl, henc, hhello, hcfg, hx',
          ⟨bs (data.val.drop k), ?_⟩, fun h0 => absurd hfw (h0 e)⟩
        simp only
        simp only [hrcv, ← bs_append, List.append_assoc, List.take_append_drop]
  | @write v hello rcv dlv data r w _ h hr ih =>
    obtain ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    rw [write_dual hguard] at h
    obtain ⟨⟨r1, c⟩, hw, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    by_cases hf : ∃ e, FailsWith d.core.phase e
    · obtain ⟨e, hf⟩ := hf
      rw [write_failed_core hf] at hw
      have := Result.ok_injective hw
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩
    · have hr' : (∃ n, r1 = .Ok n) ∨ (r1 = .Err .BufferFull ∧ ∀ e, ¬ FailsWith c.phase e) := by
        rcases hr with hn | ⟨hb, he⟩
        · exact Or.inl hn
        · rw [error_dual] at he
          exact Or.inr ⟨hb, failure_none he⟩
      exact ⟨⟨c⟩, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, core_write_inv hx hw hr', hrest,
        fun _ => hnf fun e he => hf ⟨e, he⟩⟩
  | @read v hello rcv dlv out n w out' _ h ih =>
    obtain ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    rw [read_dual hguard] at h
    obtain ⟨⟨r1, c, o1⟩, hr, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨⟨c⟩, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, core_read_inv hx hr, hrest,
      fun h0 => hnf fun e he => h0 e (read_keeps_failed hr he)⟩
  | @consume v hello rcv dlv n w _ h ih =>
    obtain ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    rw [consume_dual] at h
    obtain ⟨c, hc, hk⟩ := bind_ok_run h
    obtain rfl := Result.ok_injective hk
    exact ⟨⟨c⟩, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, core_consume_inv hx hc, hrest,
      fun h0 => hnf fun e he => h0 e (consume_keeps_failed hc he)⟩
  | @release v hello rcv dlv w _ h ih =>
    obtain ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩ := ih
    rw [release_dual hguard, core_release_eq, bind_ok] at h
    obtain rfl := Result.ok_injective h
    exact ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩

/-- **`Client::with_tls12`, end to end.** Every public client the caller can hold from
`Client::with_tls12`, after any calls: the client queued first the record of a dual ClientHello
`hD` (RFC 8446 section 4.1.2, with RFC 5246 section 7.4.1.2's offer). While `error` reports none,
the server's octets so far, `rcv`, take the dual specification's client to a state `st` that the
client refines (`ViewAt`: the first hello's, the TLS 1.3 client's of RFC 8446, or the TLS 1.2
client's of RFC 5246), with the application data the caller read. Once `error` reports `e`, the
client refused a prefix of `rcv` as `Refused` says: the dual specification refuses it, or a named
alternative holds. -/
theorem dual_held {p : P} {config : client.Config V} {server : client.ServerName}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : versions.Client P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldD pinst vinst p config server v hello rcv dlv) :
    ∃ d hV hD cfg12 m seen, v = ⟨.Dual d⟩ ∧ HelloSim hV hD ∧
      Tls.Spec.encodeClientHello hD.hello = .ok m ∧ hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
      (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧ a.val.map (fun s => bs s.val) = cfg.alpn) ∧
      (∃ rest, rcv = bs seen ++ rest) ∧
      (versions.Client.error pinst.providerProviderInst vinst v = ok none → rcv = bs seen ∧
        ∃ st, ViewAt pinst Abs cfg cfg12 hV hD d.core seen dlv st) ∧
      (∀ e, versions.Client.error pinst.providerProviderInst vinst v = ok (some e) →
        Refused pinst.providerProviderInst.RecordKeyInst pinst.providerProviderInst vinst d.core cfg
          hV hD cfg12 seen e) := by
  obtain ⟨d, hV, hD, cfg12, m, seen, rfl, henc, hhello, hcfg, hx, hrest, hnf⟩ :=
    held_inv hguard law law12 glaw hdit hv
  refine ⟨d, hV, hD, cfg12, m, seen, rfl, hx.1, henc, hhello, hcfg, hrest, fun he => ?_, fun e he => ?_⟩
  · rw [error_dual] at he
    have h0 := failure_none he
    exact ⟨hnf h0, inv_accepted hx h0⟩
  · rw [error_dual] at he
    exact inv_refused hx (failure_some he)

/-- A state that `ViewAt` gives is authenticated once it is connected: a TLS 1.3 session by
RFC 8446 section 4.4 at the dual hello (`Authentic`), or at the 1.3 view of the first hello when a
rule of `Alt13` chose; a TLS 1.2 session by RFC 5246 sections 7.4.2, 7.4.3 and 7.4.9
(`Authentic12`). -/
theorem view_authentic {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {hV hD : Tls.Spec.Hello}
    {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : ViewAt pinst Abs cfg cfg12 hV hD x seen dlv st) :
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

/-- `is_connected` of the dual client: a TLS 1.3 phase whose handshake has finished, or a TLS 1.2
phase in `Connected`. -/
theorem connected_phase {inst : provider.Provider P H K E D} {d : versions.dual.Dual P V H K E D}
    (h : versions.Client.is_connected inst vinst ⟨.Dual d⟩ = ok true) :
    (∃ c cs, d.core.phase = .Tls13 c ∧ c.phase = .Live cs ∧ isConnected cs = true) ∨
      ∃ c cc, d.core.phase = .Tls12 c ∧ c.phase = .Live (.Connected cc) := by
  have h' : (do
      let s ← versions.dual.Core.status inst vinst d.core
      client.Status.Insts.CoreCmpPartialEqStatus.eq s client.Status.Connected) = ok true := h
  unfold versions.dual.Core.status at h'
  cases hph : d.core.phase with
  | Tls13 c =>
    rw [hph] at h'
    dsimp only at h'
    unfold connection.Connection.status at h'
    cases hc : c.phase with
    | Live cs =>
      rw [hc] at h'
      refine Or.inl ⟨c, cs, rfl, hc, ?_⟩
      cases cs <;> first | rfl | (simp [client.Status.Insts.CoreCmpPartialEqStatus.eq,
        client.Status.read_discriminant] at h')
    | _ =>
      rw [hc] at h'
      simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant] at h'
  | Tls12 c =>
    rw [hph] at h'
    dsimp only at h'
    unfold tls12.connection.Connection12.status at h'
    cases hc : c.phase with
    | Live cs =>
      rw [hc] at h'
      cases cs
      case Connected cc => exact Or.inr ⟨c, cc, rfl, hc⟩
      all_goals (simp [client.Status.Insts.CoreCmpPartialEqStatus.eq,
        client.Status.read_discriminant] at h')
    | _ =>
      rw [hc] at h'
      simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant] at h'
  | _ =>
    rw [hph] at h'
    simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant] at h'

/-- **The dual client, connected.** A client from `Client::with_tls12`, after any calls, that
reports it is connected has not failed, and the server's octets take the dual specification's
client to a connected state that the client refines: a TLS 1.3 session that RFC 8446 section 4.4
authenticated at the dual hello (or, under a rule of `Alt13`, at the 1.3 view of the first hello),
or a TLS 1.2 session that RFC 5246 authenticated (`Authentic12`). -/
theorem dual_connected {p : P} {config : client.Config V} {server : client.ServerName}
    (hguard : VersionsP.DitReturns)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    {v : versions.Client P V H K E D} {hello rcv dlv : ByteArray}
    (hv : HeldD pinst vinst p config server v hello rcv dlv)
    (hc : versions.Client.is_connected pinst.providerProviderInst vinst v = ok true) :
    ∃ d hV hD cfg12 m seen st, v = ⟨.Dual d⟩ ∧ HelloSim hV hD ∧
      Tls.Spec.encodeClientHello hD.hello = .ok m ∧ hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
      (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧ a.val.map (fun s => bs s.val) = cfg.alpn) ∧
      rcv = bs seen ∧ ViewAt pinst Abs cfg cfg12 hV hD d.core seen dlv st ∧
      ((∃ c e, st = .inl c ∧ c.session = .connected e ∧
          (Authentic cfg hD e ∨ (Alt13 cfg hV seen ∧ Authentic cfg hV e))) ∨
        ∃ c acc f, st = .inr c ∧ c.session = .connected acc f ∧
          Tls.Spec.Tls12.Authentic12 cfg12 acc f) := by
  obtain ⟨d, hV, hD, cfg12, m, seen, rfl, hsim, henc, hhello, hcfg, -, hok, -⟩ :=
    dual_held hguard law law12 glaw hdit hv
  have hph := connected_phase hc
  have hnone : versions.Client.error pinst.providerProviderInst vinst ⟨.Dual d⟩ = ok none := by
    rw [error_dual]
    rcases hph with ⟨c, cs, h1, h2, -⟩ | ⟨c, cc, h1, h2⟩
    · unfold versions.dual.failure connection.Connection.error
      rw [h1]; dsimp only; rw [h2]
    · unfold versions.dual.failure tls12.connection.Connection12.error
      rw [h1]; dsimp only; rw [h2]
  obtain ⟨hrcv, st, hst⟩ := hok hnone
  obtain ⟨ha13, ha12⟩ := view_authentic hst
  refine ⟨d, hV, hD, cfg12, m, seen, st, rfl, hsim, henc, hhello, hcfg, hrcv, hst, ?_⟩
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

end TlsClient.DualP
