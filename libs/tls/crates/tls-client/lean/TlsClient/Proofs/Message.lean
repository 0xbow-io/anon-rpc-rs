import TlsClient.Proofs.Post

/-!
# The driver's handshake messages (RFC 9846 sections 4, 4.7 and 5.1)

`Connection::message` takes one handshake message in any state, as `Tls.Spec.Takes` does, and
`Connection::messages` the whole messages at the front of the handshake octets, as
`Tls.Spec.Reads` does.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type}

/-- `StateRep` for a connection that may have protected records since its last change of keys:
`ws` is the sequence number of the next. During the handshake the client has sent none. -/
def HoldsG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V) (rs ws : Nat)
    (io : connection.Io P H K E D) (st : handshake.State P H K E D) (s : Tls.Spec.Session) : Prop :=
  match s with
  | .connected e => ∃ c, st = .Connected c ∧ EstRep env c e ∧
      Live inst e.suite io e.serverApp e.clientApp rs ws
  | s => ws = 0 ∧ StateRepG dual inst Abs env rs io st s

/-- `HoldsG` of the TLS 1.3 client. -/
abbrev Holds (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V) (rs ws : Nat)
    (io : connection.Io P H K E D) (st : handshake.State P H K E D) (s : Tls.Spec.Session) : Prop :=
  HoldsG false inst Abs env rs ws io st s

section
variable {dual : Bool} {inst : provider.Provider P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {env : handshake.Env P V} {rs ws : Nat} {io : connection.Io P H K E D}
  {st : handshake.State P H K E D} {s : Tls.Spec.Session}

theorem holds_of_state (h : StateRepG dual inst Abs env rs io st s) :
    HoldsG dual inst Abs env rs 0 io st s := by
  cases s with
  | connected e =>
    cases st <;> simp only [StateRepG] at h
    exact ⟨_, rfl, h⟩
  | _ => exact ⟨rfl, h⟩

theorem holds_cap (h : HoldsG dual inst Abs env rs ws io st s) : io.out.val.length ≤ outCap := by
  cases s <;> simp only [HoldsG] at h
  case connected => obtain ⟨_, -, -, h⟩ := h; exact h.cap
  all_goals
    obtain ⟨-, h⟩ := h
    cases st <;> simp only [StateRepG] at h
  · exact h.2.1
  all_goals exact h.2.cap

theorem holds_write (h : HoldsG dual inst Abs env rs ws io st s) : WriteRep inst s ws io := by
  cases s <;> simp only [HoldsG] at h
  case connected => obtain ⟨_, -, -, h⟩ := h; exact h.write
  all_goals
    obtain ⟨rfl, h⟩ := h
    cases st <;> simp only [StateRepG] at h
  · exact h.2.2.2
  all_goals exact h.2.write

theorem write_keyed (h : WriteRep inst s ws io) : Keyed inst io := by
  unfold WriteRep at h
  intro w hw
  cases hc : s.clientSecret with
  | none => rw [hc] at h; rw [show io.write = none from h] at hw; cases hw
  | some sc =>
    rw [hc] at h
    obtain ⟨w', hw', k, -, hiv, hp⟩ := h
    exact keyed_some hw' hiv hp w hw

theorem holds_keyed (h : HoldsG dual inst Abs env rs ws io st s) : Keyed inst io :=
  write_keyed (holds_write h)

/-- Section 5.3's restart of the sequence number, read from the message: the types that change
the keys lead to `WAIT_EE`, where the ServerHello's keys start, or to `CONNECTED`. -/
theorem seq_after {cfg : Tls.Spec.ClientConfig Pk}
    {fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey} {s' : Tls.Spec.Session} {msg : ByteArray}
    {sent : List ByteArray} (hs : Tls.Spec.clientStep cfg fresh s msg = .ok (s', sent))
    (h : StateRepG dual inst Abs env (seqAfter s' rs) io st s') :
    StateRepG dual inst Abs env (if Tls.Spec.endsRecord msg then 0 else rs) io st s' := by
  have h1 := step_state cfg fresh msg s s' sent hs
  have h2 := admitted h1
  have h3 := refuse_alert (s := s.state) (m := recvOf msg) (a := .unexpectedMessage)
  clear h3
  cases s with
  | waitSh hl =>
    obtain ⟨ht, -⟩ := h2
    have he : Tls.Spec.endsRecord msg = true := by unfold Tls.Spec.endsRecord; rw [ht]; rfl
    rw [he]
    cases hr : Tls.Spec.isHelloRetryRequest msg with
    | true =>
      rw [recv_hrr _ hr] at h1
      cases s' <;> cases hq : hl.retry <;>
        simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, hq] at h1
      cases st <;> simp only [StateRepG] at h ⊢
      exact h
    | false =>
      rw [recv_hello _ hr ht] at h1
      cases s' <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next] at h1
      exact h
  | waitEe n =>
    have he : Tls.Spec.endsRecord msg = false := by unfold Tls.Spec.endsRecord; rw [h2]; rfl
    rw [he]; rw [recv_type _ (by omega), h2] at h1
    cases s' <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h1
    exact h
  | waitCertCr n =>
    rcases h2 with h2 | h2
    all_goals
      have he : Tls.Spec.endsRecord msg = false := by unfold Tls.Spec.endsRecord; rw [h2]; rfl
      rw [he]; rw [recv_type _ (by omega), h2] at h1
      cases s' <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h1
      exact h
  | waitCert n =>
    have he : Tls.Spec.endsRecord msg = false := by unfold Tls.Spec.endsRecord; rw [h2]; rfl
    rw [he]; rw [recv_type _ (by omega), h2] at h1
    cases s' <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h1
    exact h
  | waitCv n c =>
    have he : Tls.Spec.endsRecord msg = false := by unfold Tls.Spec.endsRecord; rw [h2]; rfl
    rw [he]; rw [recv_type _ (by omega), h2] at h1
    cases s' <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h1
    exact h
  | waitFinished n =>
    have he : Tls.Spec.endsRecord msg = true := by unfold Tls.Spec.endsRecord; rw [h2]; rfl
    rw [he]; rw [recv_type _ (by omega), h2] at h1
    cases s' <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h1
    exact h
  | connected e => cases hs

end

theorem splits_spec (t : Std.U8) (last : Bool) (msg : List Std.U8) (h : 0 < msg.length)
    (ht : t = msg[0]) : connection.splits_key_change t last ⦃ b =>
      b = (!last && Tls.Spec.endsRecord (bs msg)) ⦄ := by
  have h0 : (bs msg)[0]!.toNat = t.val := by
    rw [bs_get0 _ h, w8_toNat, getElem!_pos msg 0 h, ← ht]
  have e2 : (t = messages.handshake_type.SERVER_HELLO) ↔ t.val = 2 :=
    ⟨fun h => by rw [h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩
  have e20 : (t = messages.handshake_type.FINISHED) ↔ t.val = 20 :=
    ⟨fun h => by rw [h]; simp [messages.handshake_type.FINISHED],
      fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp [messages.handshake_type.FINISHED])⟩
  have e24 : (t = messages.handshake_type.KEY_UPDATE) ↔ t.val = 24 :=
    ⟨fun h => by rw [h]; simp [messages.handshake_type.KEY_UPDATE],
      fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp [messages.handshake_type.KEY_UPDATE])⟩
  unfold connection.splits_key_change Tls.Spec.endsRecord
  simp only [h0, hs_types, spec_types, e2, e20, e24]
  cases last <;> simp <;> split <;> simp_all
  split <;> simp_all

/-- The specification refuses `msg` in `s` with `a`, and for the dual client (`dual`) also a
HelloRetryRequest with `unexpected_message` (`HrrAt`). -/
@[reducible] def RefusesMessageD : Bool → Tls.Spec.ClientConfig Pk → Tls.Spec.Session →
    ByteArray → Tls.Spec.AlertDescription → Prop
  | false, cfg, s, msg, a => Tls.Spec.RefusesMessage cfg s msg a
  | true, cfg, s, msg, a => Tls.Spec.RefusesMessage cfg s msg a ∨ HrrAt s msg ∧ a = .unexpectedMessage

theorem RefusesMessageD.of {dual : Bool} {cfg : Tls.Spec.ClientConfig Pk} {s : Tls.Spec.Session}
    {msg : ByteArray} {a : Tls.Spec.AlertDescription} (h : Tls.Spec.RefusesMessage cfg s msg a) :
    RefusesMessageD dual cfg s msg a := by
  cases dual
  · exact h
  · exact Or.inl h

/-- What `message` gives. The connection changes only in its state, keys and output. A refusal of
the specification leaves the keys and the output as they were. -/
def MessageOkG (dual : Bool) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (rs : Nat)
    (self : connection.Connection P H K E D) (s : Tls.Spec.Session) (msg : ByteArray) (last : Bool)
    (x : core.result.Result Unit error.Error × connection.Connection P H K E D) : Prop :=
  x.2 = { self with phase := x.2.phase, io := x.2.io } ∧ x.2.io.out.val.length ≤ outCap ∧
  match x.1 with
  | .Ok _ => (Tls.Spec.endsRecord msg = true → last = true) ∧
      (∃ o, bs x.2.io.out.val = bs self.io.out.val ++ o) ∧
      ∃ st' s' ws', x.2.phase = .Live st' ∧ Tls.Spec.Takes cfg s msg s' ∧ ws' ≤ keyUpdateAfter ∧
        HoldsG dual inst Abs env (if Tls.Spec.endsRecord msg then 0 else rs) ws' x.2.io st' s'
  | .Err e => ((∃ a, errAlert e = some a ∧ (RefusesMessageD dual cfg s msg a ∨
        last = false ∧ Tls.Spec.endsRecord msg = true ∧ a = .unexpectedMessage)) ∧
      x.2.io = self.io) ∨
    MsgWhy inst vinst env x.2.io.out.val.length s msg e ∧ Keyed inst x.2.io

/-- `MessageOkG` of the TLS 1.3 client. -/
abbrev MessageOk (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (rs : Nat)
    (self : connection.Connection P H K E D) (s : Tls.Spec.Session) (msg : ByteArray) (last : Bool)
    (x : core.result.Result Unit error.Error × connection.Connection P H K E D) : Prop :=
  MessageOkG false inst vinst Abs env cfg rs self s msg last x

theorem message_spec {dual : Bool} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) (self : connection.Connection P H K E D)
    {st : handshake.State P H K E D} (hph : self.phase = .Live st) {s : Tls.Spec.Session}
    {rs ws : Nat} (hs : HoldsG dual inst Abs env rs ws self.io st s) (hws : ws ≤ keyUpdateAfter)
    (msg : Slice Std.U8) (hw : Whole msg.val) (last : Bool) :
    connection.Connection.message inst vinst self env msg last ⦃ x =>
      MessageOkG dual inst vinst Abs env cfg rs self s (bs msg.val) last x ⦄ := by
  have h4 := hw.header
  have hcap := holds_cap hs
  unfold connection.Connection.message
  step as ⟨t, ht⟩
  step with splits_spec t last msg.val (by omega) ht as ⟨b, hb⟩
  by_cases hsp : b = true
  · rw [ite_of_pos hsp, WP.spec_ok]
    rw [hb] at hsp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsp
    exact ⟨rfl, hcap, Or.inl ⟨⟨_, rfl, Or.inr ⟨hsp.1, hsp.2, rfl⟩⟩, rfl⟩⟩
  rw [ite_of_neg hsp]
  have hlast : Tls.Spec.endsRecord (bs msg.val) = true → last = true := by
    intro h; rw [hb, h] at hsp; cases last <;> simp_all
  rw [hph]
  simp only [core.mem.replace]
  by_cases hc : ∃ c, st = .Connected c
  · obtain ⟨c, rfl⟩ := hc
    cases s with
    | connected e =>
      obtain ⟨c', hc', he, hl⟩ := hs
      cases hc'
      dsimp only
      step with post_handshake_spec law.hmac law.key cfg
        { self with phase := connection.Phase.Closed } c he hl hws msg hw
        as ⟨r, self1, p1, p2, o, po, p4⟩
      cases r with
      | Err err =>
        question
        refine ⟨by rw [p1], p2, ?_⟩
        rcases p4 with ⟨⟨a, h1, h2⟩, h3⟩ | h
        · exact Or.inl ⟨⟨a, h2, Or.inl (RefusesMessageD.of h1)⟩, h3⟩
        · exact Or.inr h
      | Ok c' =>
        obtain ⟨e', ws', q1, q2, q3, q4⟩ := p4
        question
        refine ⟨by rw [p1], p2, hlast, ⟨o, po⟩, _, .connected e', ws', rfl, q1, q3, c', rfl, q2, q4⟩
    | _ => exact hs.2.elim
  · have hsr : ws = 0 ∧ StateRepG dual inst Abs env rs self.io st s := by
      cases s with
      | connected e => obtain ⟨c, h, -⟩ := hs; exact (hc ⟨c, h⟩).elim
      | _ => exact hs
    obtain ⟨rfl, hsr⟩ := hsr
    have hnc : ∀ e, s ≠ .connected e := by
      rintro e rfl
      cases st <;> simp only [StateRepG] at hsr
      exact hc ⟨_, rfl⟩
    have key : (do
        let (r, i1) ← handshake.State.handle inst vinst st env self.io msg
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (),
            ({ self with phase := (connection.Phase.Live val), io := i1 } :
              connection.Connection P H K E D))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame error.Error) residual
          ok (r1, { self with phase := connection.Phase.Closed, io := i1 })) ⦃ x =>
        MessageOkG dual inst vinst Abs env cfg rs self s (bs msg.val) last x ⦄ := by
      step with handle_spec law hcap hsr msg hw as ⟨r, io1, hx⟩
      obtain ⟨p1, p2⟩ := hx
      cases r with
      | Err err =>
        question
        refine ⟨rfl, p1, ?_⟩
        rcases p2 with ⟨h1, h2⟩ | h
        · rcases RefusedD.elim h1 with h1 | ⟨rfl, hh, rfl⟩
          · obtain ⟨a, -, ha⟩ := h1 fun _ => ⟨ByteArray.empty, ByteArray.empty⟩
            refine Or.inl ⟨⟨a, ha, Or.inl (RefusesMessageD.of ?_)⟩, h2⟩
            cases s with
            | connected e => exact (hnc e rfl).elim
            | _ =>
              intro fresh
              obtain ⟨a', h1, ha'⟩ := h1 fresh
              rw [ha] at ha'; cases ha'; exact h1
          · exact Or.inl ⟨⟨.unexpectedMessage, rfl, Or.inl (Or.inr ⟨hh, rfl⟩)⟩, h2⟩
        · exact Or.inr h
      | Ok st' =>
        obtain ⟨fresh, s', sent, o, h1, h2, h3, -⟩ := p2
        question
        exact ⟨rfl, p1, hlast, ⟨o, h3⟩, st', s', 0, rfl, .handshake fresh h1, Nat.zero_le _,
          holds_of_state (seq_after h1 h2)⟩
    cases st with
    | Connected c => exact (hc ⟨c, rfl⟩).elim
    | _ => exact key

/-! ## The messages of a record -/

/-- An error of the client's alone: `LocalErr`, or a bound that the specification doesn't have,
which the client answers with `unexpected_message`. -/
def Own (e : error.Error) : Prop := LocalErr e ∨ ∃ b, e = .Bound .UnexpectedMessage b

/-- The connection in the middle of a record's messages is the specification's: `out` is the
output before the record. -/
def AmidG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection)
    (out : ByteArray) (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) : Prop :=
  Tls.Spec.Reads cfg c0 c ∧ (∃ o, bs x.io.out.val = out ++ o) ∧
    ∃ st ws, x.phase = .Live st ∧ ws ≤ keyUpdateAfter ∧
      HoldsG dual inst Abs env c.seq ws x.io st c.session

/-- `AmidG` of the TLS 1.3 client. -/
abbrev Amid (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection)
    (out : ByteArray) (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) : Prop :=
  AmidG false inst Abs env cfg c0 out x c

/-- The specification refuses the next message after the ones it took, and the connection still
writes under the keys of the session that refuses. -/
def RefusedAfterG (dual : Bool) (inst : provider.Provider P H K E D)
    (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection)
    (out : ByteArray) (x : connection.Connection P H K E D) (e : error.Error) : Prop :=
  ∃ c msg rest a ws o, Tls.Spec.Reads cfg c0 c ∧ c.pending = msg ++ rest ∧
    Tls.Spec.IsMessage msg ∧ errAlert e = some a ∧
    (RefusesMessageD dual cfg c.session msg a ∨
      rest ≠ ByteArray.empty ∧ Tls.Spec.endsRecord msg = true ∧ a = .unexpectedMessage) ∧
    ws ≤ keyUpdateAfter ∧ WriteRep inst c.session ws x.io ∧ bs x.io.out.val = out ++ o

/-- `RefusedAfterG` of the TLS 1.3 client. -/
abbrev RefusedAfter (inst : provider.Provider P H K E D)
    (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection)
    (out : ByteArray) (x : connection.Connection P H K E D) (e : error.Error) : Prop :=
  RefusedAfterG false inst cfg c0 out x e

/-- `Reads` that takes `n` messages. -/
inductive ReadsN (cfg : Tls.Spec.ClientConfig Pk) :
    Tls.Spec.Connection → Nat → Tls.Spec.Connection → Prop where
  | refl (c : Tls.Spec.Connection) : ReadsN cfg c 0 c
  | message {c c' : Tls.Spec.Connection} {n : Nat} {s' : Tls.Spec.Session} {msg rest : ByteArray}
      (hc : ReadsN cfg c n c') (hp : c'.pending = msg ++ rest) (hm : Tls.Spec.IsMessage msg)
      (hs : Tls.Spec.Takes cfg c'.session msg s')
      (hr : Tls.Spec.endsRecord msg = true → rest = ByteArray.empty) :
      ReadsN cfg c (n + 1)
        { c' with session := s', seq := if Tls.Spec.endsRecord msg then 0 else c'.seq, pending := rest }

theorem ReadsN.reads {cfg : Tls.Spec.ClientConfig Pk} {c c' : Tls.Spec.Connection} {n : Nat}
    (h : ReadsN cfg c n c') : Tls.Spec.Reads cfg c c' := by
  induction h with
  | refl => exact .refl _
  | message _ hp hm hs hr ih => exact .message ih hp hm hs hr

/-- Why `messages` refuses on its own, `w` octets being in the output buffer: a message that the
client refuses for a reason of its own (`MsgWhy`), a 65th whole message in the octets of one
call, as the client takes at most 64, or a length beyond the 65535 octets it takes in a message. -/
def MsgsWhy (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection) (w : Nat)
    (e : error.Error) : Prop :=
  (∃ c msg rest, Tls.Spec.Reads cfg c0 c ∧ c.pending = msg ++ rest ∧ Tls.Spec.IsMessage msg ∧
    MsgWhy inst vinst env w c.session msg e) ∨
  (∃ c msg rest, ReadsN cfg c0 64 c ∧ c.pending = msg ++ rest ∧ Tls.Spec.IsMessage msg ∧
    e = .Bound .UnexpectedMessage .PostHandshakeMessages) ∨
  (∃ c, Tls.Spec.Reads cfg c0 c ∧ LongHeader c.pending ∧
    e = .Bound .UnexpectedMessage .HandshakeMessage)

theorem MsgsWhy.mono {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk} {c0 : Tls.Spec.Connection} {w w' : Nat}
    {e : error.Error} (h : MsgsWhy inst vinst env cfg c0 w e) (hw : w ≤ w') :
    MsgsWhy inst vinst env cfg c0 w' e := by
  rcases h with ⟨c, msg, rest, h1, h2, h3, h4⟩ | h | h
  · exact Or.inl ⟨c, msg, rest, h1, h2, h3, h4.mono hw⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- What `messages` gives on the handshake octets `hs`. -/
def MessagesOkG (dual : Bool) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection)
    (self : connection.Connection P H K E D) (hs : List Std.U8)
    (x : core.result.Result Std.Usize error.Error × connection.Connection P H K E D) : Prop :=
  x.2 = { self with phase := x.2.phase, io := x.2.io } ∧ x.2.io.out.val.length ≤ outCap ∧
  match x.1 with
  | .Ok n => n.val ≤ hs.length ∧ hs.length - n.val < 4 + 65535 ∧ ∃ c,
      c.pending = bs (hs.drop n.val) ∧ Tls.Spec.IsPartial c.pending ∧
      AmidG dual inst Abs env cfg c0 (bs self.io.out.val) x.2 c
  | .Err e => RefusedAfterG dual inst cfg c0 (bs self.io.out.val) x.2 e ∨
      MsgsWhy inst vinst env cfg c0 x.2.io.out.val.length e ∧ Keyed inst x.2.io

/-- `MessagesOkG` of the TLS 1.3 client. -/
abbrev MessagesOk (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (c0 : Tls.Spec.Connection)
    (self : connection.Connection P H K E D) (hs : List Std.U8)
    (x : core.result.Result Std.Usize error.Error × connection.Connection P H K E D) : Prop :=
  MessagesOkG false inst vinst Abs env cfg c0 self hs x

theorem counted_spec {dual : Bool} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) (self : connection.Connection P H K E D)
    {st : handshake.State P H K E D} (hph : self.phase = .Live st) {s : Tls.Spec.Session}
    {rs ws : Nat} (hs : HoldsG dual inst Abs env rs ws self.io st s) (hws : ws ≤ keyUpdateAfter)
    (n : Std.Usize) (msg : Slice Std.U8) (hw : Whole msg.val) (last : Bool) :
    connection.Connection.counted inst
      (handshake.Env.Insts.Tls_clientConnectionOnMessageConnection inst vinst) self env n msg last
      ⦃ x => (n.val ≤ 64 ∧ MessageOkG dual inst vinst Abs env cfg rs self s (bs msg.val) last x) ∨
        64 < n.val ∧ x = (.Err (.Bound .UnexpectedMessage .PostHandshakeMessages), self) ⦄ := by
  have hm : connection.MAX_POST_HANDSHAKE_PER_RECORD.val = 64 := by
    simp [connection.MAX_POST_HANDSHAKE_PER_RECORD]
  unfold connection.Connection.counted
  split
  · rename_i hgt
    have hgt : connection.MAX_POST_HANDSHAKE_PER_RECORD.val < n.val := hgt
    rw [WP.spec_ok]; exact Or.inr ⟨by omega, rfl⟩
  · rename_i hle
    have hle : ¬ connection.MAX_POST_HANDSHAKE_PER_RECORD.val < n.val := hle
    apply WP.spec_mono (message_spec law self hph hs hws msg hw last)
    intro x hx; exact Or.inl ⟨by omega, hx⟩

theorem bs_ne_empty {l : List Std.U8} (h : 0 < l.length) : bs l ≠ ByteArray.empty := by
  intro he
  have := congrArg ByteArray.size he
  rw [bs_size] at this
  exact absurd this (by simp; intro h'; simp [h'] at h)

theorem bs_nil : bs [] = ByteArray.empty := rfl

theorem messages_spec {dual : Bool} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) (self : connection.Connection P H K E D)
    {st : handshake.State P H K E D} (hph : self.phase = .Live st) (c0 : Tls.Spec.Connection)
    {ws : Nat} (h0 : HoldsG dual inst Abs env c0.seq ws self.io st c0.session)
    (hws : ws ≤ keyUpdateAfter) (hs : Slice Std.U8) (hp : c0.pending = bs hs.val) :
    connection.Connection.messages inst
      (handshake.Env.Insts.Tls_clientConnectionOnMessageConnection inst vinst) self env hs ⦃ x =>
      MessagesOkG dual inst vinst Abs env cfg c0 self hs.val x ⦄ := by
  unfold connection.Connection.messages connection.Connection.messages_loop
  have hlv : (Slice.len hs).val = hs.val.length := by rw [Slice.len_val]
  have hmax : hs.val.length ≤ Usize.max := hs.property
  apply WP.spec_bind (Pₘ := fun x : connection.Connection P H K E D × Std.Usize ×
      Option error.Error =>
    x.1 = { self with phase := x.1.phase, io := x.1.io } ∧ x.1.io.out.val.length ≤ outCap ∧
    match x.2.2 with
    | none => x.2.1.val ≤ hs.val.length ∧ hs.val.length - x.2.1.val < 4 + 65535 ∧ ∃ c,
      c.pending = bs (hs.val.drop x.2.1.val) ∧ Tls.Spec.IsPartial c.pending ∧
      AmidG dual inst Abs env cfg c0 (bs self.io.out.val) x.1 c
    | some e => RefusedAfterG dual inst cfg c0 (bs self.io.out.val) x.1 e ∨
        MsgsWhy inst vinst env cfg c0 x.1.io.out.val.length e ∧ Keyed inst x.1.io)
  · apply loop.spec_decr_nat
      (fun x : connection.Connection P H K E D × Std.Usize × Std.Usize × Bool ×
          Option error.Error =>
        if x.2.2.2.2.isNone && x.2.2.2.1 then hs.val.length - x.2.1.val + 1 else 0)
      (fun x => x.1 = { self with phase := x.1.phase, io := x.1.io } ∧
        x.1.io.out.val.length ≤ outCap ∧ match x.2.2.2.2 with
        | none => x.2.1.val ≤ hs.val.length ∧ x.2.2.1.val ≤ x.2.1.val ∧ x.2.2.1.val ≤ 64 ∧ ∃ c,
          ReadsN cfg c0 x.2.2.1.val c ∧ c.pending = bs (hs.val.drop x.2.1.val) ∧
          (x.2.2.2.1 = false → Tls.Spec.IsPartial c.pending ∧
            hs.val.length - x.2.1.val < 4 + 65535) ∧
          AmidG dual inst Abs env cfg c0 (bs self.io.out.val) x.1 c
        | some e => RefusedAfterG dual inst cfg c0 (bs self.io.out.val) x.1 e ∨
            MsgsWhy inst vinst env cfg c0 x.1.io.out.val.length e ∧ Keyed inst x.1.io)
    · rintro ⟨self1, at_, count, more, failed⟩ ⟨hself, hcap, hinv⟩
      dsimp only at hself hcap hinv ⊢
      unfold connection.Connection.messages_loop.body
      cases failed with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
          WP.spec_ok]
        exact ⟨hself, hcap, hinv⟩
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      obtain ⟨hat, hcount, h64, c, hN, hpend, hmore, hreads, ⟨o, hout⟩, st1, ws1, hph1, hws1, hh⟩ := hinv
      cases more with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        obtain ⟨m1, m2⟩ := hmore rfl
        exact ⟨hself, hcap, hat, m2, c, hpend, m1, hreads, ⟨o, hout⟩, st1, ws1, hph1, hws1, hh⟩
      | true =>
      simp only [ite_true]
      step as ⟨s, hsl, _⟩
      have hsl : s.val = hs.val.drop at_.val := by rw [hsl]
      step with message_len_spec s as ⟨r, hr⟩
      rw [hsl, List.length_drop] at hr
      cases r with
      | Err e =>
        obtain ⟨rfl, hl⟩ := hr
        simp only [WP.spec_ok]
        exact ⟨hself, hcap, Or.inr ⟨Or.inr (Or.inr ⟨c, hreads, by rw [hpend]; exact hl, rfl⟩),
          holds_keyed hh⟩, by simp⟩
      | Ok r =>
      cases r with
      | none =>
        obtain ⟨p1, p2⟩ := hr
        simp only [WP.spec_ok]
        refine ⟨hself, hcap, ⟨hat, hcount, h64, c, hN, hpend,
          fun _ => ⟨by rw [hpend]; exact p1, by omega⟩, hreads, ⟨o, hout⟩, st1, ws1, hph1, hws1, hh⟩,
          by simp⟩
      | some n =>
      obtain ⟨n1, n2, -, n3⟩ := hr
      dsimp only
      step as ⟨count1, hc1⟩
      step as ⟨i, hi⟩
      step as ⟨s1, hs1, _⟩
      have hs1 : s1.val = (hs.val.drop at_.val).take n.val := by
        rw [hs1, hi]; simp [List.slice]
      have hlast : decide (i = Slice.len hs) = decide (at_.val + n.val = hs.val.length) := by
        rw [decide_eq_decide, ← hi, ← hlv]
        exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩
      rw [hlast]
      have hpn : c.pending = bs s1.val ++ bs (hs.val.drop i.val) := by
        rw [hpend, hs1, ← bs_append, hi, ← List.drop_drop, List.take_append_drop]
      have hrest : (hs.val.drop i.val).length = hs.val.length - (at_.val + n.val) := by
        rw [List.length_drop, hi]
      rw [← hs1] at n3
      step with counted_spec law self1 hph1 hh hws1 count1 s1 n3
        (decide (at_.val + n.val = hs.val.length)) as ⟨r1, self2, hx⟩
      rcases hx with ⟨hle, q1, q2, q3⟩ | ⟨hgt, hx⟩
      swap
      · obtain ⟨rfl, rfl⟩ := hx
        simp only [WP.spec_ok]
        have h64 : count.val = 64 := by omega
        refine ⟨hself, hcap, Or.inr ⟨Or.inr (Or.inl ⟨c, bs s1.val, bs (hs.val.drop i.val),
          by rw [← h64]; exact hN, hpn, is_message n3, rfl⟩), holds_keyed hh⟩, by simp⟩
      have hself2 : self2 = { self with phase := self2.phase, io := self2.io } := by
        have q1 : self2 = { self1 with phase := self2.phase, io := self2.io } := q1
        rw [q1, hself]
      cases r1 with
      | Err e =>
        simp only [WP.spec_ok]
        refine ⟨hself2, q2, ?_, by simp⟩
        rcases q3 with ⟨⟨a, ha, hra⟩, hio⟩ | h
        · refine Or.inl ⟨c, bs s1.val, bs (hs.val.drop i.val), a, ws1, o, hreads, hpn,
            is_message n3, ha, ?_, hws1, ?_, ?_⟩
          · rcases hra with h | ⟨h1, h2, h3⟩
            · exact Or.inl h
            · refine Or.inr ⟨bs_ne_empty ?_, h2, h3⟩
              have : ¬ at_.val + n.val = hs.val.length := by simpa using h1
              omega
          · rw [show self2.io = self1.io from hio]; exact holds_write hh
          · rw [show self2.io = self1.io from hio]; exact hout
        · exact Or.inr ⟨Or.inl ⟨c, bs s1.val, bs (hs.val.drop i.val), hreads, hpn, is_message n3,
            h.1⟩, h.2⟩
      | Ok u =>
        simp only [WP.spec_ok]
        obtain ⟨e1, ⟨o', ho'⟩, st', s', ws', t1, t2, t3, t4⟩ := q3
        refine ⟨hself2, q2, ⟨by omega, by omega, by omega,
          { c with
            session := s', seq := if Tls.Spec.endsRecord (bs s1.val) then 0 else c.seq,
            pending := bs (hs.val.drop i.val) }, ?_, rfl, by simp, ?_, ⟨o ++ o', ?_⟩,
            st', ws', t1, t3, t4⟩, ?_⟩
        · rw [hc1]
          refine .message hN hpn (is_message n3) t2 fun h => ?_
          have : at_.val + n.val = hs.val.length := by simpa using e1 h
          rw [List.drop_eq_nil_of_le (by omega), bs_nil]
        · refine .message hreads hpn (is_message n3) t2 fun h => ?_
          have : at_.val + n.val = hs.val.length := by simpa using e1 h
          rw [List.drop_eq_nil_of_le (by omega), bs_nil]
        · rw [ho', hout, ByteArray.append_assoc]
        · simp; omega
    · exact ⟨rfl, holds_cap h0, by simp, by simp, by simp, c0, .refl _, by simpa using hp, by simp, .refl _,
        ⟨ByteArray.empty, by simp⟩, st, ws, hph, hws, h0⟩
  · rintro ⟨self1, n, failed⟩ ⟨h1, h2, h3⟩
    cases failed with
    | none => simp only [uncurry_apply_pair, WP.spec_ok]; exact ⟨h1, h2, h3⟩
    | some e => simp only [uncurry_apply_pair, WP.spec_ok]; exact ⟨h1, h2, h3⟩

end TlsClient.SessionP
