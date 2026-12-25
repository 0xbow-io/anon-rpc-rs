import Tls.Spec.Client12
import Tls.Spec.Connection

/-!
# The TLS 1.2 client's records (RFC 5246 sections 6 and 7)

What the client does with each record the server sends: section 6.2.1's fragments of the
handshake, alert and ChangeCipherSpec protocols, and application data once the handshake is
done. Section 6.2.1: "multiple client messages of the same ContentType MAY be coalesced into a
single TLSPlaintext record, or a single message MAY be fragmented across several records", and
"Data of different TLS record layer content types MAY be interleaved", so the client keeps the
start of a handshake message, and of an alert, across records of other types.
-/

namespace Tls.Spec.Tls12

/-- The client at a record boundary. -/
structure Conn12 where
  session : Session12
  /-- The sequence number of the server's next record under its read keys (section 6.1: "set to
  zero whenever a connection state is made the active state"). -/
  seq : Nat
  /-- The start of a handshake message whose end has not arrived. -/
  pending : ByteArray
  /-- The start of an alert whose second octet has not arrived. -/
  alerts : ByteArray
  /-- The application data that the server has sent. -/
  received : ByteArray
  /-- The server has sent `close_notify`: "Any data received after a closure alert is ignored"
  (section 7.2.1). -/
  closed : Bool
  /-- What the client has sent in answer, in order. -/
  sent : List Sent12

/-- The connection after the ClientHello. -/
def Conn12.start : Conn12 :=
  { session := .waitServerHello, seq := 0, pending := ByteArray.empty, alerts := ByteArray.empty,
    received := ByteArray.empty, closed := false, sent := [] }

/-- The read state of section 6.1: none before the server's ChangeCipherSpec, then the server's
keys and the next sequence number. -/
def Conn12.keys (c : Conn12) : Option (RecordAead × ByteArray × ByteArray × Nat) :=
  c.session.readKeys.map fun (a, k, iv) => (a, k, iv, c.seq)

/-- The next sequence number after a record: protected records count (section 6.1). -/
def Conn12.nextSeq (c : Conn12) : Nat :=
  if c.session.readKeys.isSome then c.seq + 1 else c.seq

/-- The client takes whole messages from the front of its handshake octets (section 7.4's
`msg_type`, `uint24 length` and that many octets), one key `fresh` per message for whichever
group it would draw for. -/
inductive Reads12 {K : Type} (cfg : Config12 K) : Conn12 → Conn12 → Prop where
  | refl (c : Conn12) : Reads12 cfg c c
  | message {c c' : Conn12} {s' : Session12} {out : Sent12} {msg rest : ByteArray}
      (hc : Reads12 cfg c c') (hp : c'.pending = msg ++ rest) (hm : IsMessage msg)
      (fresh : NamedGroup → ClientKey) (hs : clientStep12 cfg fresh c'.session msg = .ok (s', out)) :
      Reads12 cfg c { c' with session := s', pending := rest, sent := c'.sent ++ [out] }

/-! ## Alerts (section 7.2) -/

/-- The whole alerts at the front of `b`, `struct { AlertLevel level; AlertDescription
description; }`, and the octet left after them. -/
def alertsOf (b : ByteArray) : List (Nat × Nat) × ByteArray :=
  ((List.range (b.size / 2)).map fun i => (b[2 * i]!.toNat, b[2 * i + 1]!.toNat),
    b.extract (b.size / 2 * 2) b.size)

/-- What the client does with the alerts it has received, in order. Section 7.2.1: on
`close_notify` "the other party MUST respond with a close_notify alert of its own and close down
the connection immediately", and a client still negotiating has no connection to keep; section
7.2: "If an alert with a level of warning is sent and received, generally the connection can
continue normally"; any other alert ends the connection (section 7.2.2: "Upon transmission or
receipt of a fatal alert message, both parties immediately close the connection"). A level other
than warning(1) is taken as fatal. -/
inductive AlertOutcome where
  | continues
  | closed
  | ended (code : Nat)

def alertOutcome (negotiating : Bool) : List (Nat × Nat) → AlertOutcome
  | [] => .continues
  | (level, d) :: rest =>
    if d = AlertDescription.closeNotify.code then
      if negotiating then .ended d else .closed
    else if level = 1 then alertOutcome negotiating rest
    else .ended d

/-! ## Records -/

/-- Section 6.2.1: "Implementations MUST NOT send zero-length fragments of Handshake, Alert, or
ChangeCipherSpec content types. Zero-length fragments of Application data MAY be sent". -/
def emptyAllowed : ContentType → Bool
  | .applicationData => true
  | _ => false

/-- The client accepts the record `r`. -/
inductive Receives12 {K : Type} (cfg : Config12 K) (c : Conn12) (r : Record) : Conn12 → Prop where
  /-- Section 7.1: the server's ChangeCipherSpec makes its pending read state current. -/
  | changeCipherSpec {x : ByteArray} {acc : Accepted} {f : Flight} {t : ByteArray}
      (ho : openRecord12 c.keys r = .ok (.changeCipherSpec, x))
      (h : onChangeCipherSpec c.session.waitingCcs (!c.pending.isEmpty) x = .ok ())
      (hs : c.session = .waitChangeCipherSpec acc f t) :
      Receives12 cfg c r { c with session := .waitFinished acc f t, seq := 0 }
  /-- Section 6.2.1: the next octets of the handshake stream, and the messages they complete. -/
  | handshake {x : ByteArray} {c' : Conn12}
      (ho : openRecord12 c.keys r = .ok (.handshake, x)) (hx : x.size ≠ 0)
      (h : Reads12 cfg { c with seq := c.nextSeq, pending := c.pending ++ x } c')
      (hp : IsPartial c'.pending) : Receives12 cfg c r c'
  /-- Section 7.2: the next octets of the alert stream, none of whose alerts ends the
  connection. -/
  | alert {x : ByteArray} (ho : openRecord12 c.keys r = .ok (.alert, x)) (hx : x.size ≠ 0)
      (h : alertOutcome c.session.negotiating (alertsOf (c.alerts ++ x)).1 = .continues) :
      Receives12 cfg c r { c with seq := c.nextSeq, alerts := (alertsOf (c.alerts ++ x)).2 }
  /-- Section 7.2.1: the server's `close_notify` once connected. -/
  | closeNotify {x : ByteArray} (ho : openRecord12 c.keys r = .ok (.alert, x)) (hx : x.size ≠ 0)
      (h : alertOutcome c.session.negotiating (alertsOf (c.alerts ++ x)).1 = .closed) :
      Receives12 cfg c r { c with seq := c.nextSeq, alerts := ByteArray.empty, closed := true }
  /-- Section 7.4.9: application data once the server's Finished is checked. -/
  | applicationData {x : ByteArray} (ho : openRecord12 c.keys r = .ok (.applicationData, x))
      (hs : c.session.negotiating = false) :
      Receives12 cfg c r { c with seq := c.nextSeq, received := c.received ++ x }

/-- The alert for a record that the client refuses, and the session that refuses it. -/
inductive Refuses12 {K : Type} (cfg : Config12 K) (c : Conn12) (r : Record) :
    Session12 → AlertDescription → Prop where
  /-- A record that doesn't open (sections 6.2.1 and 6.2.3.3). -/
  | record {a : AlertDescription} (ho : openRecord12 c.keys r = .error a) :
      Refuses12 cfg c r c.session a
  /-- A zero-length fragment of a type that may not have one. -/
  | empty {t : ContentType} {x : ByteArray} (ho : openRecord12 c.keys r = .ok (t, x))
      (hx : x.size = 0) (ht : emptyAllowed t = false) :
      Refuses12 cfg c r c.session .unexpectedMessage
  /-- A ChangeCipherSpec that section 7.1 doesn't put here. -/
  | changeCipherSpec {x : ByteArray} {a : AlertDescription}
      (ho : openRecord12 c.keys r = .ok (.changeCipherSpec, x)) (hx : x.size ≠ 0)
      (h : onChangeCipherSpec c.session.waitingCcs (!c.pending.isEmpty) x = .error a) :
      Refuses12 cfg c r c.session a
  /-- A message that the client refuses, after the ones before it. -/
  | message {x msg rest : ByteArray} {c' : Conn12} {a : AlertDescription}
      (ho : openRecord12 c.keys r = .ok (.handshake, x)) (hx : x.size ≠ 0)
      (h : Reads12 cfg { c with seq := c.nextSeq, pending := c.pending ++ x } c')
      (hp : c'.pending = msg ++ rest) (hm : IsMessage msg) (fresh : NamedGroup → ClientKey)
      (hr : clientStep12 cfg fresh c'.session msg = .error a) : Refuses12 cfg c r c'.session a
  /-- Application data before the handshake is done. -/
  | applicationData {x : ByteArray} (ho : openRecord12 c.keys r = .ok (.applicationData, x))
      (hs : c.session.negotiating = true) : Refuses12 cfg c r c.session .unexpectedMessage

/-- The server ends the connection with an alert of code `d`. -/
inductive Ended12 (c : Conn12) (r : Record) : Nat → Prop where
  | alert {x : ByteArray} {d : Nat} (ho : openRecord12 c.keys r = .ok (.alert, x)) (hx : x.size ≠ 0)
      (h : alertOutcome c.session.negotiating (alertsOf (c.alerts ++ x)).1 = .ended d) :
      Ended12 c r d

/-- Section 6.2.3's `TLSCiphertext` length "MUST NOT exceed 2^14 + 2048": a header with a longer
length is `record_overflow` (section 7.2.2), whatever follows it. -/
def HeaderOverflows12 (length : Nat) : Prop := maxCiphertextLength12 < length

end Tls.Spec.Tls12
