import TlsClient.Proofs.Message

/-!
# The driver's records (RFC 9846 sections 5 and 6)

`Connection::record` takes one whole record, as `Tls.Spec.Receives` does, and refuses one as
`Tls.Spec.Refuses` does.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type} {dual : Bool}

/-! ## Opening a record -/

section
variable {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {env : handshake.Env P V} {rs ws : Nat} {io : connection.Io P H K E D}
  {st : handshake.State P H K E D} {s : Tls.Spec.Session}

/-- The connection reads under the keys of the server in session `s`. -/
theorem holds_read (h : HoldsG dual inst Abs env rs ws io st s) : match s.serverSecret with
    | none => io.read = none
    | some (suite, secret) => ∃ p, io.read = some p ∧ DirRep inst suite secret rs p := by
  cases s <;> simp only [HoldsG] at h
  case connected => obtain ⟨_, -, -, h⟩ := h; exact h.read
  all_goals
    obtain ⟨-, h⟩ := h
    cases st <;> simp only [StateRepG] at h
  · exact h.2.2.1
  all_goals exact h.2.read

theorem holds_next (h : HoldsG dual inst Abs env rs ws io st s) (hn : s.serverSecret = none) :
    HoldsG dual inst Abs env (rs + 1) ws io st s := by
  cases s <;> simp only [Tls.Spec.Session.serverSecret, reduceCtorEq] at hn
  obtain ⟨h1, h⟩ := h
  cases st <;> simp only [StateRepG] at h
  exact ⟨h1, h⟩

theorem holds_opened (h : HoldsG dual inst Abs env rs ws io st s) {suite : Tls.Spec.CipherSuite}
    {secret : ByteArray} (hn : s.serverSecret = some (suite, secret)) {p : record.Protection K}
    (hp : DirRep inst suite secret (rs + 1) p) :
    HoldsG dual inst Abs env (rs + 1) ws { io with read := some p } st s := by
  cases s <;> simp only [Tls.Spec.Session.serverSecret, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at hn <;> obtain ⟨rfl, rfl⟩ := hn <;> simp only [HoldsG] at h
  case connected =>
    obtain ⟨c, h1, h2, h3⟩ := h
    exact ⟨c, h1, h2, h3.cap, ⟨p, rfl, hp⟩, h3.write⟩
  all_goals
    obtain ⟨h0, h⟩ := h
    cases st <;> simp only [StateRepG] at h
    exact ⟨h0, h.1, h.2.cap, ⟨p, rfl, hp⟩, h.2.write⟩

end

theorem holds_phase {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V} {rs ws : Nat}
    {io : connection.Io P H K E D} {st : handshake.State P H K E D} {s : Tls.Spec.Session}
    (h : HoldsG dual inst Abs env rs ws io st s) :
    handshake.State.phase inst st ⦃ p => absPhase p = s.state ⦄ := by
  cases s with
  | connected e => obtain ⟨c, rfl, -⟩ := h; simp [handshake.State.phase, absPhase, Tls.Spec.Session.state]
  | _ => exact phase_spec h.2

theorem plaintext_size {r : Tls.Spec.Record} {t : Tls.Spec.ContentType}
    (h : Tls.Spec.checkPlaintextRecord r = .ok t) : r.fragment.size ≤ 2 ^ 14 := by
  by_contra hn
  have : r.fragment.size > Tls.Spec.maxPlaintextLength := by
    unfold Tls.Spec.maxPlaintextLength; omega
  unfold Tls.Spec.checkPlaintextRecord at h
  rw [if_pos this] at h
  cases h

theorem open_record_spec {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    (x : connection.Connection P H K E D) {st : handshake.State P H K E D}
    (c : Tls.Spec.Connection) {ws : Nat} (h0 : HoldsG dual inst Abs env c.seq ws x.io st c.session)
    (h : record.Header) (h5 : 5 ≤ x.rx.val.length) (hl : x.rx.val.length = recordLen x.rx.val)
    (ht : h.content_type = x.rx.val[0]!)
    (hlen : h.len.val = x.rx.val[3]!.val * 256 + x.rx.val[4]!.val) :
    connection.Connection.open inst x h ⦃ y =>
      y.2 = { x with io := y.2.io, rx := y.2.rx } ∧ y.2.io.out = x.io.out ∧
      y.2.io.write = x.io.write ∧ y.2.rx.val.length = x.rx.val.length ∧ match y.1 with
      | .Ok tl => ∃ data, c.openRecord (recordOf x.rx.val) = .ok (specCT tl.1, data) ∧
          bs ((y.2.rx.val.drop 5).take tl.2.val) = data ∧ 5 + tl.2.val ≤ y.2.rx.val.length ∧
          tl.2.val ≤ 2 ^ 14 ∧ HoldsG dual inst Abs env (c.seq + 1) ws y.2.io st c.session
      | .Err e => ∃ a, c.openRecord (recordOf x.rx.val) = .error a ∧ errAlert e = some a ⦄ := by
  have hrd := holds_read h0
  have hfs : (recordOf x.rx.val).fragment.size = x.rx.val.length - 5 := by simp [recordOf]
  have hrl : x.rx.val[3]!.val * 256 + x.rx.val[4]!.val = x.rx.val.length - 5 := by
    unfold recordLen at hl; omega
  unfold connection.Connection.open Tls.Spec.Connection.openRecord
  cases hsec : c.session.serverSecret with
  | none =>
    rw [hsec] at hrd
    have hrd : x.io.read = none := hrd
    rw [hrd]
    dsimp only
    step with check_plaintext_record_spec h (recordOf x.rx.val) (by rw [ht]; rfl)
      (by rw [hfs, hlen, hrl]) as ⟨r, hr⟩
    cases hc : Tls.Spec.checkPlaintextRecord (recordOf x.rx.val) with
    | error a =>
      rw [hc] at hr
      cases r with
      | Ok t => exact hr.elim
      | Err e =>
        simp only [WP.spec_ok]
        exact ⟨trivial, trivial, trivial, trivial, a, rfl, hr⟩
    | ok t =>
      rw [hc] at hr
      cases r with
      | Err e => exact hr.elim
      | Ok t' =>
        have hr : specCT t' = t := hr
        have hlv : (core.convert.num.FromUsizeU16.from h.len).val = h.len.val := by simp
        simp only [lift, bind_ok, WP.spec_ok]
        have hsz := plaintext_size hc
        refine ⟨trivial, trivial, trivial, trivial, _, by rw [hr]; rfl, ?_, by rw [hlv]; omega,
          by rw [hlv]; omega, holds_next h0 hsec⟩
        rw [hlv, List.take_of_length_le (by rw [List.length_drop]; omega)]
        rfl
  | some sc =>
    obtain ⟨suite, secret⟩ := sc
    rw [hsec] at hrd
    obtain ⟨p, hp, k, hk, hiv, hpr⟩ := hrd
    rw [hp]
    have hcomp : ((do
        let k ← Tls.Spec.computed (Tls.Spec.trafficKeys suite secret)
        Tls.Spec.deprotectRecord suite k.key k.iv c.seq (recordOf x.rx.val)) :
          Except Tls.Spec.AlertDescription (Tls.Spec.ContentType × ByteArray)) =
        Tls.Spec.deprotectRecord suite k.key k.iv c.seq (recordOf x.rx.val) := by rw [hk]; rfl
    dsimp only
    rw [hcomp]
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
    have hsv : x.rx.slice.val = x.rx.val := rfl
    step with open_spec hpr hiv x.rx.slice h5
      (by rw [hsv, hrl]; rfl) as ⟨r, p', s1, seq', hp', hs', q2, q3⟩
    rw [hsv] at q3
    have hlr : s1.val.length = x.rx.val.length := q2
    cases hd : Tls.Spec.deprotectRecord suite k.key k.iv c.seq (recordOf x.rx.val) with
    | error a =>
      rw [hd] at q3
      cases r with
      | Ok t => exact q3.elim
      | Err e => exact ⟨hlr, a, rfl, q3⟩
    | ok tc =>
      obtain ⟨t', data⟩ := tc
      rw [hd] at q3
      cases r with
      | Err e => exact q3.elim
      | Ok tl =>
        obtain ⟨t1, t2, t3, t4⟩ := q3
        rw [hs' _ rfl] at hp'
        have t1 : specCT tl.1 = t' := t1
        have t3 : tl.2.val + 22 ≤ x.rx.val.length := t3
        refine ⟨hlr, data, by rw [t1], t2, ?_, t4, holds_opened h0 hsec ⟨k, hk, hiv, hp'⟩⟩
        show 5 + tl.2.val ≤ s1.val.length
        omega

/-! ## The state between records -/

/-- The connection at a record boundary is the specification's client `c`. -/
structure BetweenG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) : Prop where
  live : ∃ st ws, x.phase = .Live st ∧ ws ≤ keyUpdateAfter ∧
    HoldsG dual inst Abs env c.seq ws x.io st c.session
  pending : c.pending = bs x.hs.val
  part : Tls.Spec.IsPartial c.pending
  short : x.hs.val.length < 4 + 65535
  closed : x.peer_closed = c.closed
  ccs : x.ccs_received.val ≤ 2
  empties : x.empty_records.val ≤ 32

/-- `BetweenG` of the TLS 1.3 client. -/
abbrev Between (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) : Prop :=
  BetweenG false inst Abs env x c

/-- What a record leaves in the receive buffer: nothing, or application data that waits to be
read. -/
def Waiting (x : connection.Connection P H K E D) (data : ByteArray) : Prop :=
  (data = ByteArray.empty ∧ x.rx.val = [] ∧ x.plain_at = x.plain_end) ∨
    (x.plain_at.val < x.plain_end.val ∧ x.plain_end.val ≤ x.rx.val.length ∧
      data = bs ((x.rx.val.take x.plain_end.val).drop x.plain_at.val))

/-- The record's messages lead to a client in `WAIT_SH` that has had no HelloRetryRequest, and the
next is one (`HrrAt`), in the session `s` they lead to. -/
def RefusesHrr (cfg : Tls.Spec.ClientConfig Pk) (c : Tls.Spec.Connection) (r : Tls.Spec.Record)
    (s : Tls.Spec.Session) : Prop :=
  ∃ x msg rest c', r.type ≠ Tls.Spec.ContentType.changeCipherSpec.code ∧
    c.openRecord r = .ok (.handshake, x) ∧
    Tls.Spec.Reads cfg { c with seq := c.seq + 1, pending := c.pending ++ x } c' ∧
    c'.pending = msg ++ rest ∧ Tls.Spec.IsMessage msg ∧ HrrAt c'.session msg ∧ s = c'.session

/-- The specification refuses the record with `a`, and for the dual client (`dual`) also a
HelloRetryRequest with `unexpected_message` (`RefusesHrr`). -/
@[reducible] def RefusesD : Bool → Tls.Spec.ClientConfig Pk → Tls.Spec.Connection →
    Tls.Spec.Record → Tls.Spec.Session → Tls.Spec.AlertDescription → Prop
  | false, cfg, c, r, s, a => Tls.Spec.Refuses cfg c r s a
  | true, cfg, c, r, s, a => Tls.Spec.Refuses cfg c r s a ∨
      RefusesHrr cfg c r s ∧ a = .unexpectedMessage

theorem RefusesD.of {cfg : Tls.Spec.ClientConfig Pk} {c : Tls.Spec.Connection}
    {r : Tls.Spec.Record} {s : Tls.Spec.Session} {a : Tls.Spec.AlertDescription}
    (h : Tls.Spec.Refuses cfg c r s a) : RefusesD dual cfg c r s a := by
  cases dual
  · exact h
  · exact Or.inl h

/-- A refused message of a record is a refusal of the record. -/
theorem RefusesD.message {cfg : Tls.Spec.ClientConfig Pk} {c : Tls.Spec.Connection}
    {r : Tls.Spec.Record} {x msg rest : ByteArray} {c' : Tls.Spec.Connection}
    {a : Tls.Spec.AlertDescription}
    (ht : r.type ≠ Tls.Spec.ContentType.changeCipherSpec.code)
    (ho : c.openRecord r = .ok (.handshake, x))
    (h : Tls.Spec.Reads cfg { c with seq := c.seq + 1, pending := c.pending ++ x } c')
    (hp : c'.pending = msg ++ rest) (hm : Tls.Spec.IsMessage msg)
    (hr : RefusesMessageD dual cfg c'.session msg a) : RefusesD dual cfg c r c'.session a := by
  cases dual
  · exact .message ht ho h hp hm hr
  · rcases hr with hr | ⟨hh, rfl⟩
    · exact Or.inl (.message ht ho h hp hm hr)
    · exact Or.inr ⟨⟨x, msg, rest, c', ht, ho, h, hp, hm, hh, rfl⟩, rfl⟩

/-- The specification refuses the record, and the connection still writes under the keys of the
session that refuses. -/
def RefusedRecordG (dual : Bool) (inst : provider.Provider P H K E D)
    (cfg : Tls.Spec.ClientConfig Pk) (c : Tls.Spec.Connection)
    (r : Tls.Spec.Record) (out : ByteArray) (y : connection.Connection P H K E D)
    (e : error.Error) : Prop :=
  ∃ a s ws o, errAlert e = some a ∧ RefusesD dual cfg c r s a ∧ ws ≤ keyUpdateAfter ∧
    WriteRep inst s ws y.io ∧ bs y.io.out.val = out ++ o

/-- `RefusedRecordG` of the TLS 1.3 client. -/
abbrev RefusedRecord (inst : provider.Provider P H K E D)
    (cfg : Tls.Spec.ClientConfig Pk) (c : Tls.Spec.Connection)
    (r : Tls.Spec.Record) (out : ByteArray) (y : connection.Connection P H K E D)
    (e : error.Error) : Prop :=
  RefusedRecordG false inst cfg c r out y e

/-- The server's alert ends the connection. -/
def EndedRecord (c : Tls.Spec.Connection) (r : Tls.Spec.Record) (e : error.Error) : Prop :=
  ∃ d code, e = .Peer d ∧ error.AlertDescription.code d = ok code ∧ Tls.Spec.Ended c r code.val

/-- The client's count of change_cipher_spec records after `r`, `k` before it. -/
def ccsAfter (r : Tls.Spec.Record) (k : Nat) : Nat := if r.type = 20 then k + 1 else k

/-- The client's count of records in a row whose content is empty after `r` from `c`, `m` before
it. A change_cipher_spec record leaves it as it was. -/
def emptiesAfter13 (c : Tls.Spec.Connection) (r : Tls.Spec.Record) (m : Nat) : Nat :=
  if r.type = 20 then m else
    match c.openRecord r with
    | .ok (_, x) => if x.size = 0 then m + 1 else 0
    | .error _ => m

/-- Why the client refuses the record `r` of `c` on its own, `k` being the change_cipher_spec
records it has taken, `m` the records in a row before `r` whose content was empty, and `w` the
octets in its output buffer: a third change_cipher_spec that the specification accepts, a 33rd
empty record in a row, or a message of the record that `messages` refuses on its own. -/
inductive RecWhy (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (c : Tls.Spec.Connection)
    (r : Tls.Spec.Record) (k m w : Nat) : error.Error → Prop where
  | ccs (ht : r.type = 20)
      (ha : Tls.Spec.acceptChangeCipherSpec c.session.handshaking r = .ok true) (hk : k = 2) :
      RecWhy inst vinst env cfg c r k m w (.Bound .UnexpectedMessage .ChangeCipherSpec)
  | empty {t : Tls.Spec.ContentType} (ht : r.type ≠ 20)
      (ho : c.openRecord r = .ok (t, ByteArray.empty)) (hm : m = 32) :
      RecWhy inst vinst env cfg c r k m w (.Bound .UnexpectedMessage .EmptyRecords)
  | messages {x : ByteArray} {e : error.Error} (ht : r.type ≠ 20)
      (ho : c.openRecord r = .ok (.handshake, x))
      (hw : MsgsWhy inst vinst env cfg { c with seq := c.seq + 1, pending := c.pending ++ x } w e) :
      RecWhy inst vinst env cfg c r k m w e

theorem RecWhy.mono {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk} {c : Tls.Spec.Connection}
    {r : Tls.Spec.Record} {k m w w' : Nat} {e : error.Error}
    (h : RecWhy inst vinst env cfg c r k m w e) (hw : w ≤ w') : RecWhy inst vinst env cfg c r k m w' e := by
  cases h with
  | ccs ht ha hk => exact .ccs ht ha hk
  | empty ht ho hm => exact .empty ht ho hm
  | messages ht ho h => exact .messages ht ho (h.mono hw)

theorem MsgsWhy.own {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk} {c0 : Tls.Spec.Connection} {w : Nat}
    {e : error.Error} (h : MsgsWhy inst vinst env cfg c0 w e) : Own e := by
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact Or.inl h.local
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem RecWhy.own {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk} {c : Tls.Spec.Connection}
    {r : Tls.Spec.Record} {k m w : Nat} {e : error.Error}
    (h : RecWhy inst vinst env cfg c r k m w e) : Own e := by
  cases h with
  | ccs => exact Or.inr ⟨_, rfl⟩
  | empty => exact Or.inr ⟨_, rfl⟩
  | messages _ _ h => exact h.own

/-- What `record` gives on the record `r`, `k` and `m` being the client's counts before it of
change_cipher_spec records and of empty records in a row. -/
def RecordOkG (dual : Bool) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (c : Tls.Spec.Connection)
    (r : Tls.Spec.Record) (k m : Nat) (out : ByteArray)
    (y : core.result.Result Unit error.Error × connection.Connection P H K E D) : Prop :=
  y.2.io.out.val.length ≤ outCap ∧ match y.1 with
  | .Ok _ => ∃ c' data, Tls.Spec.Receives cfg c r c' ∧ BetweenG dual inst Abs env y.2 c' ∧
      Waiting y.2 data ∧ c'.received = c.received ++ data ∧ (∃ o, bs y.2.io.out.val = out ++ o) ∧
      y.2.ccs_received.val = ccsAfter r k ∧ y.2.empty_records.val = emptiesAfter13 c r m
  | .Err e => Keyed inst y.2.io ∧
      (RefusedRecordG dual inst cfg c r out y.2 e ∨ EndedRecord c r e ∨
        RecWhy inst vinst env cfg c r k m y.2.io.out.val.length e)

/-- `RecordOkG` of the TLS 1.3 client. -/
abbrev RecordOk (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (c : Tls.Spec.Connection)
    (r : Tls.Spec.Record) (k m : Nat) (out : ByteArray)
    (y : core.result.Result Unit error.Error × connection.Connection P H K E D) : Prop :=
  RecordOkG false inst vinst Abs env cfg c r k m out y

/-! ## change_cipher_spec -/

theorem spec_content_types : Tls.Spec.ContentType.changeCipherSpec.code = 20 ∧
    Tls.Spec.ContentType.alert.code = 21 ∧ Tls.Spec.ContentType.handshake.code = 22 ∧
    Tls.Spec.ContentType.applicationData.code = 23 := ⟨rfl, rfl, rfl, rfl⟩

/-- Whether the Rust's state is the connected one. -/
def isConnected : handshake.State P H K E D → Bool
  | .Connected _ => true
  | _ => false

theorem handshaking_spec {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V} {rs ws : Nat}
    {io : connection.Io P H K E D} {st : handshake.State P H K E D} {s : Tls.Spec.Session}
    (h : HoldsG dual inst Abs env rs ws io st s) :
    s.handshaking = !isConnected st := by
  cases s with
  | connected e => obtain ⟨c, rfl, -⟩ := h; rfl
  | _ =>
    obtain ⟨-, h⟩ := h
    cases st <;> simp only [StateRepG] at h <;> rfl

theorem vec_empty (v : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.is_empty v ⦃ b => b = true ↔ v.val = [] ⦄ := by
  simp [alloc.vec.Vec.is_empty]

theorem change_cipher_spec_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    (cfg : Tls.Spec.ClientConfig Pk)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection)
    (hb : BetweenG dual inst Abs env x c) (h : record.Header) (h5 : 5 ≤ x.rx.val.length)
    (hl : x.rx.val.length = recordLen x.rx.val) (hpl : x.plain_at = x.plain_end)
    (ht : (recordOf x.rx.val).type = 20)
    (hlen : h.len.val = x.rx.val[3]!.val * 256 + x.rx.val[4]!.val) :
    connection.Connection.change_cipher_spec inst x h ⦃ y =>
      RecordOkG dual inst vinst Abs env cfg c (recordOf x.rx.val) x.ccs_received.val x.empty_records.val (bs x.io.out.val) y ⦄ := by
  obtain ⟨⟨st, ws, hph, hws, h0⟩, b1, b2, b3, b4, b5, b6⟩ := hb
  have hcap := holds_cap h0
  have hkey := holds_keyed h0
  have hh := handshaking_spec h0
  have hrl : h.len.val = x.rx.val.length - 5 := by unfold recordLen at hl; omega
  have hout : ∃ o, bs x.io.out.val = bs x.io.out.val ++ o := ⟨ByteArray.empty, by simp⟩
  have hfrag : (recordOf x.rx.val).fragment = bs (x.rx.val.drop 5) := rfl
  have refuseBy : ∀ y : connection.Connection P H K E D, y.io = x.io →
      Tls.Spec.Refuses cfg c (recordOf x.rx.val) c.session .unexpectedMessage →
      RecordOkG dual inst vinst Abs env cfg c (recordOf x.rx.val) x.ccs_received.val x.empty_records.val (bs x.io.out.val)
        (.Err (.Local .UnexpectedMessage .ChangeCipherSpec), y) := by
    intro y hy hr
    exact ⟨by rw [show y.io = x.io from hy]; exact hcap,
      hkey.of_write (by rw [show y.io = x.io from hy]), Or.inl ⟨.unexpectedMessage, c.session, ws,
      ByteArray.empty, rfl, RefusesD.of hr, hws, by rw [hy]; exact holds_write h0, by rw [hy]; simp⟩⟩
  have refuse : ∀ y : connection.Connection P H K E D, y.io = x.io →
      ¬ (c.session.handshaking = true ∧
        Tls.Spec.bytesEq (recordOf x.rx.val).fragment (Tls.Spec.u8 1) = true) →
      RecordOkG dual inst vinst Abs env cfg c (recordOf x.rx.val) x.ccs_received.val x.empty_records.val (bs x.io.out.val)
        (.Err (.Local .UnexpectedMessage .ChangeCipherSpec), y) := by
    intro y hy hn
    refine refuseBy y hy (.changeCipherSpec ht ?_)
    unfold Tls.Spec.acceptChangeCipherSpec
    rw [if_neg (fun hc => hn ⟨hc.2.1, hc.2.2⟩)]; rfl
  unfold connection.Connection.change_cipher_spec
  step with vec_empty x.hs as ⟨b, hb⟩
  by_cases hbt : b = true
  swap
  · rw [ite_of_neg hbt, WP.spec_ok]
    refine refuseBy _ rfl (.interleavedChange ht ?_)
    rw [b1]
    exact bs_ne_empty (List.length_pos_iff.mpr (fun hn => hbt (hb.mpr hn)))
  rw [ite_of_pos hbt]
  have hpe : c.pending = ByteArray.empty := by rw [b1, hb.mp hbt]; rfl
  apply WP.spec_bind (Pₘ := fun p => p = (x.phase, c.session.handshaking))
  · rw [hph, hh]; cases st <;> simp [isConnected]
  rintro _ rfl
  simp only [uncurry_apply_pair]
  by_cases hs : c.session.handshaking = true
  swap
  · rw [ite_of_neg hs, WP.spec_ok]
    exact refuse _ rfl (fun hc => hs hc.1)
  rw [ite_of_pos hs]
  by_cases h1 : h.len = 1#u16
  swap
  · rw [ite_of_pos (by simpa using h1), WP.spec_ok]
    refine refuse _ rfl (fun hc => h1 (UScalar.val_eq_imp _ _ ?_))
    have := congrArg (fun b => b.toList.length) (beq_iff_eq.mp hc.2)
    rw [hfrag] at this
    simp [bs, Tls.Spec.u8, Tls.Spec.uintBytes] at this
    rw [hrl]; simp; omega
  rw [ite_of_neg (by simp [h1])]
  have hlen6 : x.rx.val.length = 6 := by rw [h1] at hrl; simp at hrl; omega
  obtain ⟨o, ho⟩ : ∃ o, x.rx.val.drop 5 = [o] :=
    List.length_eq_one_iff.mp (by rw [List.length_drop, hlen6])
  step as ⟨i, hi⟩
  · show record.HEADER_LEN.val < x.rx.val.length
    rw [header_len]; omega
  have hi : i = o := by
    have h1 : x.rx.val[5]'(by omega) = o := by
      have := List.getElem_drop (xs := x.rx.val) (i := 5) (j := 0) (h := by rw [ho]; simp)
      simp only [ho, List.getElem_cons_zero] at this
      exact this.symm
    rw [← h1, hi]
    simp only [header_len]
  by_cases hi1 : i = 1#u8
  swap
  · rw [ite_of_pos (by simpa using hi1), WP.spec_ok]
    refine refuse _ rfl (fun hc => hi1 ?_)
    have h2 := hc.2
    rw [hfrag, ho] at h2
    have h3 : bs [o] = Tls.Spec.u8 1 := ByteArray.ext (beq_iff_eq.mp h2)
    have h4 := bs_get [o] 0 (by simp)
    rw [h3] at h4
    rw [hi]; apply UScalar.val_eq_imp
    have h5 : (Tls.Spec.u8 1)[0]!.toNat = 1 := by decide +kernel
    rw [h5] at h4
    simpa using h4.symm
  rw [ite_of_neg (by simp [hi1])]
  have hacc : Tls.Spec.acceptChangeCipherSpec c.session.handshaking (recordOf x.rx.val) =
      .ok true := by
    unfold Tls.Spec.acceptChangeCipherSpec
    rw [if_pos ⟨ht, hs, by rw [hfrag, ho, ← hi, hi1]; decide +kernel⟩]; rfl
  step as ⟨i1, hi1'⟩
  have hm : connection.MAX_CHANGE_CIPHER_SPEC.val = 2 := by
    simp [connection.MAX_CHANGE_CIPHER_SPEC]
  split
  · rename_i hgt
    have hgt : connection.MAX_CHANGE_CIPHER_SPEC.val < i1.val := hgt
    rw [WP.spec_ok]
    exact ⟨hcap, hkey, Or.inr (Or.inr (.ccs ht hacc (by omega)))⟩
  · rename_i hle
    have hle : ¬ connection.MAX_CHANGE_CIPHER_SPEC.val < i1.val := hle
    simp only [alloc.vec.Vec.clear, bind_ok, WP.spec_ok]
    refine ⟨hcap, c, ByteArray.empty, .changeCipherSpec ht hacc hpe,
      ⟨⟨st, ws, hph, hws, h0⟩, b1, b2, b3, b4, by dsimp only; omega, b6⟩,
      Or.inl ⟨rfl, rfl, hpl⟩, by simp, hout, ?_, ?_⟩
    · dsimp only; unfold ccsAfter; rw [if_pos ht]; omega
    · dsimp only; unfold emptiesAfter13; rw [if_pos ht]

/-! ## The content of a record -/

theorem count_empty_spec (inst : provider.Provider P H K E D)
    (x : connection.Connection P H K E D) (n : Std.Usize) (he : x.empty_records.val ≤ 32) :
    connection.Connection.count_empty inst x n ⦃ y => match y.1 with
      | .Ok _ => y.2 = { x with empty_records := y.2.empty_records } ∧ y.2.empty_records.val ≤ 32 ∧
          y.2.empty_records.val = (if n.val = 0 then x.empty_records.val + 1 else 0)
      | .Err e => e = .Bound .UnexpectedMessage .EmptyRecords ∧ n.val = 0 ∧
          x.empty_records.val = 32 ∧ y.2.io = x.io ⦄ := by
  unfold connection.Connection.count_empty
  have hm : connection.MAX_EMPTY_RECORDS.val = 32 := by simp [connection.MAX_EMPTY_RECORDS]
  split
  · rename_i hpos
    have hpos : (0#usize : Std.Usize).val < n.val := hpos
    rw [WP.spec_ok]; exact ⟨rfl, by simp, by simp at hpos ⊢; omega⟩
  · rename_i hz
    have hz : ¬ (0#usize : Std.Usize).val < n.val := hz
    have hz : n.val = 0 := by simp at hz; omega
    step as ⟨i, hi⟩
    split
    · rename_i hgt
      have hgt : connection.MAX_EMPTY_RECORDS.val < i.val := hgt
      rw [WP.spec_ok]; exact ⟨rfl, hz, by omega, rfl⟩
    · rename_i hle
      have hle : ¬ connection.MAX_EMPTY_RECORDS.val < i.val := hle
      rw [WP.spec_ok]; exact ⟨rfl, by dsimp only; omega, by simp only [if_pos hz]; omega⟩

theorem is_connected_spec (inst : provider.Provider P H K E D)
    (x : connection.Connection P H K E D) {st : handshake.State P H K E D}
    (h : x.phase = .Live st) :
    connection.Connection.is_connected inst x ⦃ b => b = isConnected st ⦄ := by
  unfold connection.Connection.is_connected connection.Connection.status
  rw [h]
  cases st <;> simp [isConnected, client.Status.Insts.CoreCmpPartialEqStatus.eq,
    client.Status.read_discriminant]

/-- The alerts of a code: `close_notify` is 0 and `user_canceled` is 90 (section 6). -/
theorem from_code_spec (i : Std.U8) : error.AlertDescription.from_code i ⦃ d =>
    error.AlertDescription.code d = ok i ∧
    error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription.eq d .CloseNotify =
      ok (decide (i.val = 0)) ∧
    error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription.eq d .UserCanceled =
      ok (decide (i.val = 90)) ⦄ := by
  unfold error.AlertDescription.from_code
  split <;> rw [WP.spec_ok] <;>
    simp [error.AlertDescription.code,
      error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription.eq,
      error.AlertDescription.read_discriminant]
  any_goals decide
  constructor <;> intro h
  · have : i = 0#u8 := UScalar.val_eq_imp _ _ (by simpa using h)
    subst this; exact (by assumption : (0#u8 : Std.U8) = 0#u8 → False) rfl
  · have : i = 90#u8 := UScalar.val_eq_imp _ _ (by simpa using h)
    subst this; exact (by assumption : (90#u8 : Std.U8) = 90#u8 → False) rfl

/-- What the functions for each type of record need: the client past the record's opening. -/
structure OpenedG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (r : Tls.Spec.Record)
    (t : Tls.Spec.ContentType) (n : Nat) : Prop where
  next : BetweenG dual inst Abs env x { c with seq := c.seq + 1 }
  type : r.type ≠ 20
  content : c.openRecord r = .ok (t, bs ((x.rx.val.drop 5).take n))
  fits : 5 + n ≤ x.rx.val.length
  size : n ≤ 2 ^ 14
  idle : x.plain_at = x.plain_end

/-- `OpenedG` of the TLS 1.3 client. -/
abbrev Opened (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (r : Tls.Spec.Record)
    (t : Tls.Spec.ContentType) (n : Nat) : Prop :=
  OpenedG false inst Abs env x c r t n

theorem BetweenG.cap {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {x : connection.Connection P H K E D} {c : Tls.Spec.Connection}
    (h : BetweenG dual inst Abs env x c) : x.io.out.val.length ≤ outCap := by
  obtain ⟨_, _, _, _, h⟩ := h.live; exact holds_cap h

theorem Between.cap {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {x : connection.Connection P H K E D} {c : Tls.Spec.Connection}
    (h : Between inst Abs env x c) : x.io.out.val.length ≤ outCap :=
  BetweenG.cap h

/-- A refusal of the record past its opening, in the session before it. -/
theorem OpenedG.refuse {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {k m : Nat} {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    {x : connection.Connection P H K E D} {c : Tls.Spec.Connection} {r : Tls.Spec.Record}
    {t : Tls.Spec.ContentType} {n : Nat} (h : OpenedG dual inst Abs env x c r t n) {e : error.Error}
    {a : Tls.Spec.AlertDescription} (ha : errAlert e = some a)
    (hr : Tls.Spec.Refuses cfg c r c.session a) :
    RecordOkG dual inst vinst Abs env cfg c r k m (bs x.io.out.val) (.Err e, x) := by
  obtain ⟨st, ws, -, hws, h0⟩ := h.next.live
  exact ⟨h.next.cap, holds_keyed h0, Or.inl ⟨a, c.session, ws, ByteArray.empty, ha, RefusesD.of hr, hws, holds_write h0,
    by simp⟩⟩

theorem Opened.refuse {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {k m : Nat} {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    {x : connection.Connection P H K E D} {c : Tls.Spec.Connection} {r : Tls.Spec.Record}
    {t : Tls.Spec.ContentType} {n : Nat} (h : Opened inst Abs env x c r t n) {e : error.Error}
    {a : Tls.Spec.AlertDescription} (ha : errAlert e = some a)
    (hr : Tls.Spec.Refuses cfg c r c.session a) :
    RecordOk inst vinst Abs env cfg c r k m (bs x.io.out.val) (.Err e, x) :=
  OpenedG.refuse h ha hr

theorem alert_record_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {k m : Nat} {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    (cfg : Tls.Spec.ClientConfig Pk)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (r : Tls.Spec.Record)
    (n : Std.Usize) (h : OpenedG dual inst Abs env x c r .alert n.val)
    (hk : x.ccs_received.val = ccsAfter r k) (hm : x.empty_records.val = emptiesAfter13 c r m) :
    connection.Connection.alert_record inst x n ⦃ y =>
      RecordOkG dual inst vinst Abs env cfg c r k m (bs x.io.out.val) y ⦄ := by
  have hpend : c.pending = bs x.hs.val := h.next.pending
  have hsize : (bs ((x.rx.val.drop 5).take n.val)).size = n.val := by
    have := h.fits; simp; omega
  unfold connection.Connection.alert_record
  step with vec_empty x.hs as ⟨b, hb⟩
  by_cases hbt : b = true
  swap
  · rw [ite_of_neg hbt, WP.spec_ok]
    refine h.refuse rfl (.interleaved h.type h.content (.inl rfl) ?_)
    rw [hpend]
    exact bs_ne_empty (List.length_pos_iff.mpr (fun hn => hbt (hb.mpr hn)))
  rw [ite_of_pos hbt]
  have hpe : c.pending = ByteArray.empty := by rw [hpend, hb.mp hbt]; rfl
  by_cases h2 : n = 2#usize
  swap
  · rw [ite_of_pos (by simpa using h2)]
    simp only [error.Error.decode, bind_ok, WP.spec_ok]
    refine h.refuse rfl (.alert h.type h.content ?_)
    rw [hsize]
    exact fun hn => h2 (UScalar.val_eq_imp _ _ (by simpa using hn))
  rw [ite_of_neg (by simp [h2])]
  have hn2 : n.val = 2 := by rw [h2]; simp
  have hfits := h.fits
  step as ⟨i, hi⟩
  · rw [header_len]; scalar_tac
  rw [header_len] at hi
  have hi' : i.val = 6 := by rw [hi]
  have hb6 : i.val < x.rx.val.length := by omega
  step as ⟨i1, hi1⟩
  have hcode : (bs ((x.rx.val.drop 5).take n.val))[1]!.toNat = i1.val := by
    rw [bs_get _ _ (by first | (simp; done) | (simp; omega)), hi1, getElem!_pos _ _ (by simp; omega)]
    simp only [hi']
    simp [w8_toNat]
  step with from_code_spec i1 as ⟨d, hd1, hd2, hd3⟩
  simp only [alloc.vec.Vec.clear, bind_ok, hd2, hd3]
  obtain ⟨st, ws, hph, hws, h0⟩ := h.next.live
  have hhs := handshaking_spec h0
  have hsz2 : (bs ((x.rx.val.drop 5).take n.val)).size = 2 := by rw [hsize, hn2]
  have hcan : Tls.Spec.AlertDescription.userCanceled.code = 90 := rfl
  have hclo : Tls.Spec.AlertDescription.closeNotify.code = 0 := rfl
  have hout : ∃ o, bs x.io.out.val = bs x.io.out.val ++ o := ⟨ByteArray.empty, by simp⟩
  have canceled : i1.val = 90 → RecordOkG dual inst vinst Abs env cfg c r k m (bs x.io.out.val)
      (.Ok (), { x with rx := alloc.vec.Vec.new Std.U8 }) := fun h90 =>
    ⟨h.next.cap, _, ByteArray.empty,
      .userCanceled h.type h.content hpe hsz2 (by rw [hcode, hcan, h90]),
      { h.next with }, Or.inl ⟨rfl, rfl, h.idle⟩, by simp, hout, hk, hm⟩
  have ended : i1.val ≠ 90 → (i1.val = 0 → isConnected st = false) →
      RecordOkG dual inst vinst Abs env cfg c r k m (bs x.io.out.val) (.Err (.Peer d),
        { x with phase := .Failed (.Peer d), rx := alloc.vec.Vec.new Std.U8 }) := by
    intro h90 hcl
    refine ⟨h.next.cap, holds_keyed h0, Or.inr (Or.inl ⟨d, i1, rfl, hd1, ?_⟩)⟩
    rw [← hcode]
    refine .alert h.type h.content hpe hsz2 (by rw [hcode, hcan]; exact h90) ?_
    rw [hcode, hclo]
    intro h0'
    have hhs : c.session.handshaking = !isConnected st := hhs
    rw [hhs, hcl h0']; rfl
  by_cases hz : i1.val = 0
  · rw [decide_eq_true hz]
    simp only [ite_true]
    step with is_connected_spec inst { x with rx := alloc.vec.Vec.new Std.U8 } hph as ⟨b2, hb2⟩
    cases hc : isConnected st with
    | true =>
      rw [hb2, hc]
      simp only [ite_true, WP.spec_ok]
      refine ⟨h.next.cap, _, ByteArray.empty,
        .closeNotify h.type h.content hpe hsz2 (by rw [hcode, hclo, hz]) ?_,
        { h.next with closed := rfl }, Or.inl ⟨rfl, rfl, h.idle⟩, by simp, hout, hk, hm⟩
      have hhs : c.session.handshaking = !isConnected st := hhs
      rw [hhs, hc]; rfl
    | false =>
      rw [hb2, hc]
      simp only [Bool.false_eq_true, ite_false]
      rw [decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ended (by omega) (fun _ => hc)
  · rw [decide_eq_false hz]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h90 : i1.val = 90
    · rw [decide_eq_true h90]
      simp only [ite_true, WP.spec_ok]
      exact canceled h90
    · rw [decide_eq_false h90]
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ended h90 (fun h => absurd h hz)

theorem deref_val (v : alloc.vec.Vec Std.U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- Messages change neither the received data nor the server's close. -/
theorem reads_keeps {A : Type} {cfg : Tls.Spec.ClientConfig A} {c c' : Tls.Spec.Connection}
    (h : Tls.Spec.Reads cfg c c') : c'.closed = c.closed ∧ c'.received = c.received := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | message _ _ _ _ _ ih => exact ih

theorem handshake_record_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {k m : Nat}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (r : Tls.Spec.Record)
    (n : Std.Usize) (h : OpenedG dual inst Abs env x c r .handshake n.val)
    (hk : x.ccs_received.val = ccsAfter r k) (hm : x.empty_records.val = emptiesAfter13 c r m) :
    connection.Connection.handshake_record inst vinst x env n ⦃ y =>
      RecordOkG dual inst vinst Abs env cfg c r k m (bs x.io.out.val) y ⦄ := by
  obtain ⟨⟨⟨st, ws, hph, hws, h0⟩, b1, b2, b3, b4, b5, b6⟩, ht, ho, hf, hs, hi⟩ := h
  unfold connection.Connection.handshake_record
  have hlv : (alloc.vec.Vec.len x.hs).val = x.hs.val.length := by simp
  have e14 : (2 : Nat) ^ 14 = 16384 := by norm_num
  have hmm := max_message
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with max_plaintext_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [ite_of_neg (show ¬ i1 > i4 from by
    show ¬ i4.val < i1.val
    omega)]
  have hum : 81923 ≤ Usize.max := by scalar_tac
  step as ⟨i5, hi5⟩
  · rw [header_len]; omega
  rw [header_len] at hi5
  have hl5 : record.HEADER_LEN.val ≤ i5.val := by rw [header_len]; omega
  have hr5 : i5.val ≤ x.rx.val.length := by omega
  step as ⟨s, hsl, _⟩
  have hsl : s.val = (x.rx.val.drop 5).take n.val := by
    rw [hsl]; simp [List.slice, hi5, header_len]
  have hsn : s.val.length = n.val := by rw [hsl]; simp; omega
  step with extend_max x.hs s (by omega) as ⟨v, hv⟩
  simp only [alloc.vec.Vec.clear, bind_ok]
  set c0 : Tls.Spec.Connection := { c with
    seq := c.seq + 1
    pending := c.pending ++ bs ((x.rx.val.drop 5).take n.val) } with hc0
  have hvd : (alloc.vec.Vec.deref v).val = v.val := deref_val v
  step with messages_spec law { x with rx := alloc.vec.Vec.new Std.U8, hs := alloc.vec.Vec.new Std.U8 }
    hph c0 h0 hws (alloc.vec.Vec.deref v)
    (by rw [hvd, hv, hsl, bs_append, hc0]; dsimp only; rw [show c.pending = bs x.hs.val from b1])
    as ⟨res, x1, hx1⟩
  obtain ⟨p1, p2, p3⟩ := hx1
  have p1 : x1 = { x with
    rx := alloc.vec.Vec.new Std.U8, hs := alloc.vec.Vec.new Std.U8, phase := x1.phase,
    io := x1.io } := p1
  have e1 : x1.ccs_received = x.ccs_received := by rw [p1]
  have e2 : x1.empty_records = x.empty_records := by rw [p1]
  have e3 : x1.peer_closed = x.peer_closed := by rw [p1]
  have e4 : x1.rx = alloc.vec.Vec.new Std.U8 := by rw [p1]
  have e5 : x1.plain_at = x1.plain_end := by rw [p1]; exact hi
  cases res with
  | Err e =>
    simp only [WP.spec_ok]
    have p3 : RefusedAfterG dual inst cfg c0 (bs x.io.out.val) x1 e ∨
        MsgsWhy inst vinst env cfg c0 x1.io.out.val.length e ∧ Keyed inst x1.io := p3
    rcases p3 with ⟨c1, msg, rest, a, ws1, o, g1, g2, g3, g4, g5, g6, g7, g8⟩ | ⟨g1, g2⟩
    · refine ⟨p2, write_keyed g7, Or.inl ⟨a, c1.session, ws1, o, g4, ?_, g6, g7, g8⟩⟩
      rcases g5 with g5 | ⟨g5, g9, rfl⟩
      · exact RefusesD.message ht ho g1 g2 g3 g5
      · exact RefusesD.of (.boundary ht ho g1 g2 g3 g9 g5)
    · exact ⟨p2, g2, Or.inr (Or.inr (.messages ht ho g1))⟩
  | Ok done =>
    obtain ⟨g1, g2, c1, g3, g4, g5, ⟨o, g6⟩, st1, ws1, g7, g8, g9⟩ := p3
    rw [hvd] at g1 g2 g3
    dsimp only
    unfold connection.drop_front
    rw [ite_of_pos g1]
    simp only [bind_ok, WP.spec_ok]
    obtain ⟨k1, k2⟩ := reads_keeps g5
    refine ⟨p2, c1, ByteArray.empty, .handshake ht ho g5 g4,
      ⟨⟨st1, ws1, g7, g8, g9⟩, ?_, g4, ?_, ?_, ?_, ?_⟩, Or.inl ⟨rfl, ?_, e5⟩, ?_, ⟨o, g6⟩, ?_, ?_⟩
    · rw [g3]; simp
    · simpa using g2
    · dsimp only; rw [e3, k1]; exact b4
    · dsimp only; rw [e1]; exact b5
    · dsimp only; rw [e2]; exact b6
    · dsimp only; rw [e4]; rfl
    · rw [k2]; simp [hc0]
    · dsimp only; rw [e1]; exact hk
    · dsimp only; rw [e2]; exact hm

theorem application_record_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {k m : Nat} {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    (cfg : Tls.Spec.ClientConfig Pk)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (r : Tls.Spec.Record)
    (n : Std.Usize) (h : OpenedG dual inst Abs env x c r .applicationData n.val)
    (hk : x.ccs_received.val = ccsAfter r k) (hm : x.empty_records.val = emptiesAfter13 c r m) :
    connection.Connection.application_record inst x n ⦃ y =>
      RecordOkG dual inst vinst Abs env cfg c r k m (bs x.io.out.val) y ⦄ := by
  obtain ⟨st, ws, hph, hws, h0⟩ := h.next.live
  have hpend : c.pending = bs x.hs.val := h.next.pending
  have hh : c.session.handshaking = !isConnected st := handshaking_spec h0
  have hfits := h.fits
  unfold connection.Connection.application_record connection.Connection.machine_phase
  rw [hph]
  simp only [Std.bind_assoc]
  apply WP.spec_bind (Pₘ := fun p => absPhase p = c.session.state) (holds_phase h0)
  intro p hp
  simp only [bind_ok]
  step with next_spec p machine.Received.ApplicationData as ⟨r1, hr1⟩
  rw [hp] at hr1
  have hadm : core.result.Result.is_ok r1 = ok (isConnected st) := by
    have hs : isConnected st = !c.session.handshaking := by rw [hh]; simp
    rw [hs]
    cases hses : c.session <;> rw [hses] at hr1 <;> cases r1 <;>
      simp_all [Tls.Spec.Session.state, Tls.Spec.Session.handshaking, core.result.Result.is_ok,
        specRecv, absRecv, Tls.Spec.next]
  rw [hadm]
  simp only [bind_ok]
  cases hcs : isConnected st with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact h.refuse rfl (.applicationData h.type h.content (by rw [hh, hcs]; rfl))
  | true =>
  have hnh : c.session.handshaking = false := by rw [hh, hcs]; rfl
  simp only [ite_true]
  step with vec_empty x.hs as ⟨b, hb⟩
  by_cases hbt : b = true
  swap
  · rw [ite_of_neg hbt, WP.spec_ok]
    refine h.refuse rfl (.interleaved h.type h.content (.inr rfl) ?_)
    rw [hpend]
    exact bs_ne_empty (List.length_pos_iff.mpr (fun hn => hbt (hb.mpr hn)))
  rw [ite_of_pos hbt]
  have hpe : c.pending = ByteArray.empty := by rw [hpend, hb.mp hbt]; rfl
  have hout : ∃ o, bs x.io.out.val = bs x.io.out.val ++ o := ⟨ByteArray.empty, by simp⟩
  have hrec := Tls.Spec.Receives.applicationData (cfg := cfg) h.type h.content hpe hnh
  by_cases hz : n = 0#usize
  · rw [ite_of_pos hz]
    have hz' : n.val = 0 := by rw [hz]; simp
    simp only [alloc.vec.Vec.clear, bind_ok, WP.spec_ok]
    rw [hz', List.take_zero, bs_nil] at hrec
    exact ⟨h.next.cap, _, ByteArray.empty, hrec, { h.next with live := ⟨st, ws, rfl, hws, h0⟩ }, Or.inl ⟨rfl, rfl, h.idle⟩, rfl, hout, hk, hm⟩
  · rw [ite_of_neg hz]
    have hz' : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (UScalar.val_eq_imp _ _ (by simpa using h)) hz
      · exact h
    have hum : 81923 ≤ Usize.max := by scalar_tac
    have := h.size
    step as ⟨i, hi⟩
    · rw [header_len]; omega
    rw [header_len] at hi
    refine ⟨h.next.cap, _, _, hrec, { h.next with live := ⟨st, ws, rfl, hws, h0⟩ }, Or.inr ⟨?_, ?_, ?_⟩, rfl, hout, hk, hm⟩
    · dsimp only; rw [header_len]; omega
    · dsimp only; omega
    · dsimp only; rw [header_len, hi, List.drop_take]; simp

/-! ## A record -/

/-- `Connection::record`: the record in `rx` is the next one of the specification's client `c`. -/
theorem record_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection)
    (hb : BetweenG dual inst Abs env x c) (h5 : 5 ≤ x.rx.val.length)
    (hl : x.rx.val.length = recordLen x.rx.val) (hpl : x.plain_at = x.plain_end) :
    connection.Connection.record inst vinst x env ⦃ y =>
      RecordOkG dual inst vinst Abs env cfg c (recordOf x.rx.val) x.ccs_received.val x.empty_records.val (bs x.io.out.val) y ⦄ := by
  have hb' := hb
  obtain ⟨⟨st, ws, hph, hws, h0⟩, b1, b2, b3, b4, b5, b6⟩ := hb'
  unfold connection.Connection.record
  dsimp only
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := deref_val _
  step with header_read_spec (alloc.vec.Vec.deref x.rx) (by rw [Slice.length, hd]; exact h5) as ⟨h, t1, t2, t3⟩
  rw [hd] at t1 t3
  step with RecordP.code_spec .ChangeCipherSpec as ⟨i, hi⟩
  have hi : i.val = 20 := hi
  have htype : (recordOf x.rx.val).type = h.content_type.val := by rw [t1]; rfl
  by_cases h20 : h.content_type = i
  · rw [ite_of_pos h20]
    exact change_cipher_spec_spec cfg x c hb h h5 hl hpl (by rw [htype, h20, hi]) t3
  rw [ite_of_neg h20]
  have hty : (recordOf x.rx.val).type ≠ 20 := by
    rw [htype]; exact fun hn => h20 (UScalar.val_eq_imp _ _ (by rw [hn, hi]))
  step with open_record_spec x c h0 h h5 hl t1 t3 as ⟨res, x1, o1, o2, o3, o4, o5⟩
  have hout : bs x1.io.out.val = bs x.io.out.val := by rw [show x1.io.out = x.io.out from o2]
  have hk1 : Keyed inst x1.io := (holds_keyed h0).of_write o3
  have hc1 : x1.io.out.val.length ≤ outCap := by
    rw [show x1.io.out = x.io.out from o2]; exact holds_cap h0
  cases res with
  | Err e =>
    obtain ⟨a, g1, g2⟩ := o5
    question
    refine ⟨hc1, hk1, Or.inl ⟨a, c.session, ws, ByteArray.empty, g2, RefusesD.of (.record hty g1), hws, ?_,
      by rw [hout]; simp⟩⟩
    have hw := holds_write h0
    unfold WriteRep at hw ⊢
    rw [show x1.io.write = x.io.write from o3]; exact hw
  | Ok tl =>
  obtain ⟨t, n⟩ := tl
  obtain ⟨data, g1, g2, g3, g4, g5⟩ := o5
  have o1 : x1 = { x with io := x1.io, rx := x1.rx } := o1
  have hemp : x1.empty_records.val ≤ 32 := by rw [o1]; exact b6
  question
  step with count_empty_spec inst x1 n hemp as ⟨r1, x2, hr1⟩
  have hdsz : data.size = n.val := by
    have g3' : 5 + n.val ≤ x1.rx.val.length := g3
    have g2' : bs ((x1.rx.val.drop 5).take n.val) = data := g2
    rw [← g2', bs_size, List.length_take, List.length_drop]; omega
  cases r1 with
  | Err e =>
    obtain ⟨rfl, hz, h32, k2⟩ := hr1
    question
    have hd0 : data = ByteArray.empty := by
      have g2' : bs ((x1.rx.val.drop 5).take n.val) = data := g2
      rw [← g2', hz, List.take_zero]; rfl
    have h32' : x.empty_records.val = 32 := by rw [← h32, o1]
    exact ⟨by rw [k2]; exact hc1, by rw [k2]; exact hk1,
      Or.inr (Or.inr (.empty hty (by rw [g1, hd0]) h32'))⟩
  | Ok u =>
  obtain ⟨k1, k2, k3⟩ := hr1
  have hcnt : x2.ccs_received.val = ccsAfter (recordOf x.rx.val) x.ccs_received.val := by
    unfold ccsAfter; rw [if_neg hty, k1, o1]
  have hemp : x2.empty_records.val = emptiesAfter13 c (recordOf x.rx.val) x.empty_records.val := by
    unfold emptiesAfter13; rw [if_neg hty, g1]; dsimp only
    rw [k3, hdsz, show x1.empty_records = x.empty_records by rw [o1]]
  have k1 : x2 = { x with
    io := x1.io, rx := x1.rx, empty_records := x2.empty_records } := by rw [k1, o1]
  have e1 : x2.io = x1.io := by rw [k1]
  have e2 : x2.rx = x1.rx := by rw [k1]
  have hop : OpenedG dual inst Abs env x2 c (recordOf x.rx.val) (specCT t) n.val := by
    refine ⟨⟨⟨st, ws, by rw [k1]; exact hph, hws, by rw [e1]; exact g5⟩, ?_, b2, ?_, ?_, ?_, k2⟩,
      hty, by rw [g1, e2, ← g2], by rw [e2]; exact g3, g4, by rw [k1]; exact hpl⟩
    all_goals rw [k1]; assumption
  have hgoal : bs x2.io.out.val = bs x.io.out.val := by rw [e1, hout]
  question
  rw [← hgoal]
  cases t with
  | ChangeCipherSpec =>
    simp only [WP.spec_ok]
    exact hop.refuse rfl (.protectedChange hty g1)
  | Alert => exact alert_record_spec cfg x2 c _ n hop hcnt hemp
  | Handshake => exact handshake_record_spec law x2 c _ n hop hcnt hemp
  | ApplicationData => exact application_record_spec cfg x2 c _ n hop hcnt hemp

end TlsClient.SessionP
