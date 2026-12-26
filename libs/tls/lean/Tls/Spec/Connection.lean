import Tls.Spec.Client

/-!
# The client's connection (RFC 9846 sections 4.7, 5 and 6)

`Client` takes the client through handshake messages. This module takes it through the records that
carry them: which keys open a record, how handshake messages are cut from record contents, what a
connected client does with a NewSessionTicket and a KeyUpdate, and which records a state refuses.

`Receives` relates the client before and after one record, and `Refuses` gives the alert for a
record that the client doesn't accept. `Run` is every client that a server's octets can lead to.
-/

namespace Tls.Spec

/-! ## Handshake messages after the handshake (section 4.7) -/

/-- The most KeyUpdates the client sends: "sending implementations MUST NOT allow the epoch -- and
hence the number of key updates -- to exceed 2^48-1" (section 4.7.3). -/
def maxKeyUpdates : Nat := 2 ^ 48 - 1

/-- A message for a connected client, and whether the client answers with a KeyUpdate of its own.
The client resumes no session, and section 4.7.1 has "Clients which receive a NewSessionTicket
message but do not support resumption MUST silently ignore this message", so a NewSessionTicket is
accepted unread and changes nothing. A KeyUpdate (section 4.7.3) moves the server's secret to its
next generation (section 7.2), and the client answers one with "update_requested" while it has a
KeyUpdate left: a sender at the limit "SHOULD instead ignore the "update_requested" flag". The
client sent no "post_handshake_auth", so a CertificateRequest is `unexpected_message` (section
4.7.2), as is any other type. -/
def postHandshake (e : Established) (msg : ByteArray) :
    Except AlertDescription (Established × Bool) := do
  let t := msg[0]!.toNat
  if t = HandshakeType.newSessionTicket then pure (e, false)
  else if t = HandshakeType.keyUpdate then
    let r ← decoded (decodeMessage HandshakeType.keyUpdate decodeKeyUpdateBody msg)
    let server ← computed (nextApplicationTrafficSecret e.suite.hash e.serverApp)
    pure ({ e with serverApp := server },
      decide (r = .updateRequested ∧ e.keyUpdatesSent < maxKeyUpdates))
  else throw .unexpectedMessage

/-- The client after it has sent a KeyUpdate of its own: its secret's next generation (section
7.2). None once it has sent `maxKeyUpdates`. -/
def updateClient (e : Established) : Option Established :=
  if e.keyUpdatesSent < maxKeyUpdates then do
    let client ← nextApplicationTrafficSecret e.suite.hash e.clientApp
    pure { e with clientApp := client, keyUpdatesSent := e.keyUpdatesSent + 1 }
  else none

/-- The client's own KeyUpdate (section 4.7.3), with "request_update" set to
"update_not_requested". -/
def keyUpdateMessage : ByteArray := ⟨#[24, 0, 0, 1, 0]⟩

/-- The client takes one whole handshake message. A requested KeyUpdate also updates the client's
own secret: "If the request_update field is set to "update_requested", then the receiver MUST send
a KeyUpdate of its own" (section 4.7.3). -/
inductive Takes {K : Type} (cfg : ClientConfig K) : Session → ByteArray → Session → Prop where
  | handshake {s s' : Session} {msg : ByteArray} {sent : List ByteArray}
      (fresh : NamedGroup → ClientKey) (h : clientStep cfg fresh s msg = .ok (s', sent)) :
      Takes cfg s msg s'
  | post {e e' : Established} {msg : ByteArray} (h : postHandshake e msg = .ok (e', false)) :
      Takes cfg (.connected e) msg (.connected e')
  | update {e e' e'' : Established} {msg : ByteArray} (h : postHandshake e msg = .ok (e', true))
      (hu : updateClient e' = some e'') : Takes cfg (.connected e) msg (.connected e'')

/-- The alert for a handshake message that the client refuses, whatever key it would generate. -/
def RefusesMessage {K : Type} (cfg : ClientConfig K) (s : Session) (msg : ByteArray)
    (a : AlertDescription) : Prop :=
  match s with
  | .connected e => postHandshake e msg = .error a
  | s => ∀ fresh, clientStep cfg fresh s msg = .error a

/-! ## Handshake messages from record contents (section 5.1) -/

/-- Whether `msg` is one whole handshake message: section 4's `msg_type`, `uint24 length` and that
many octets. -/
def IsMessage (msg : ByteArray) : Prop :=
  4 ≤ msg.size ∧
    msg[1]!.toNat * 65536 + msg[2]!.toNat * 256 + msg[3]!.toNat = msg.size - 4

/-- Whether no whole handshake message starts `b`. -/
def IsPartial (b : ByteArray) : Prop :=
  b.size < 4 ∨ b.size < 4 + (b[1]!.toNat * 65536 + b[2]!.toNat * 256 + b[3]!.toNat)

/-- The messages that end a flight or a key's use: after a ServerHello and the server's Finished
come records under other keys, after a KeyUpdate the next generation's, and after a
HelloRetryRequest, a ServerHello by type, the server waits for the second ClientHello. -/
def endsRecord (msg : ByteArray) : Bool :=
  let t := msg[0]!.toNat
  t = HandshakeType.serverHello || t = HandshakeType.finished || t = HandshakeType.keyUpdate

/-- The client at a record boundary. -/
structure Connection where
  session : Session
  /-- The sequence number of the server's next protected record (section 5.3). -/
  seq : Nat
  /-- The start of a handshake message whose end has not arrived. -/
  pending : ByteArray
  /-- The application data that the server has sent. -/
  received : ByteArray
  /-- The server has sent `close_notify`, so nothing follows its data (section 6.1). -/
  closed : Bool

/-- The client takes whole messages from the front of its handshake octets. Section 5.1:
"Implementations MUST verify that all messages immediately preceding a key change align with a
record boundary", so such a message leaves no octets. Section 5.3: a sequence number "is set to
zero at the beginning of a connection and whenever the key is changed". -/
inductive Reads {K : Type} (cfg : ClientConfig K) : Connection → Connection → Prop where
  | refl (c : Connection) : Reads cfg c c
  | message {c c' : Connection} {s' : Session} {msg rest : ByteArray}
      (hc : Reads cfg c c') (hp : c'.pending = msg ++ rest) (hm : IsMessage msg)
      (hs : Takes cfg c'.session msg s') (hr : endsRecord msg = true → rest = ByteArray.empty) :
      Reads cfg c
        { c' with session := s', seq := if endsRecord msg then 0 else c'.seq, pending := rest }

/-! ## Records -/

/-- Whether the server's Finished is still to come. -/
def Session.handshaking : Session → Bool
  | .connected _ => false
  | _ => true

/-- The suite and secret that the server's records are under: none before the ServerHello, then
`server_handshake_traffic_secret`, then the server's application secret (sections 5.2 and 7.1). -/
def Session.serverSecret : Session → Option (CipherSuite × ByteArray)
  | .waitSh _ => none
  | .waitEe n | .waitCertCr n | .waitCert n | .waitCv n _ | .waitFinished n =>
    some (n.suite, n.serverHs)
  | .connected e => some (e.suite, e.serverApp)

/-- The suite and secret that the client's records are under. -/
def Session.clientSecret : Session → Option (CipherSuite × ByteArray)
  | .waitSh _ => none
  | .waitEe n | .waitCertCr n | .waitCert n | .waitCv n _ | .waitFinished n =>
    some (n.suite, n.clientHs)
  | .connected e => some (e.suite, e.clientApp)

/-- The type and content of a record: the fragment itself before the ServerHello (section 5.1),
and after it the deprotected content (section 5.2) under section 7.3's traffic keys. -/
def Connection.openRecord (c : Connection) (r : Record) :
    Except AlertDescription (ContentType × ByteArray) :=
  match c.session.serverSecret with
  | none => (checkPlaintextRecord r).map (·, r.fragment)
  | some (suite, secret) => do
    let k ← computed (trafficKeys suite secret)
    deprotectRecord suite k.key k.iv c.seq r

/-- The client accepts one record. -/
inductive Receives {K : Type} (cfg : ClientConfig K) (c : Connection) (r : Record) :
    Connection → Prop where
  /-- Section 5: a `change_cipher_spec` before the server's Finished is dropped, when no handshake
  message is partly received (section 5.1). -/
  | changeCipherSpec (ht : r.type = ContentType.changeCipherSpec.code)
      (h : acceptChangeCipherSpec c.session.handshaking r = .ok true)
      (hp : c.pending = ByteArray.empty) : Receives cfg c r c
  /-- Section 5.1: a record carries the next octets of the handshake stream. The client takes the
  messages that they complete. -/
  | handshake {x : ByteArray} {c' : Connection}
      (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.handshake, x))
      (h : Reads cfg { c with seq := c.seq + 1, pending := c.pending ++ x } c')
      (hp : IsPartial c'.pending) : Receives cfg c r c'
  /-- Section 6.1: `user_canceled` is followed by a `close_notify`, so the client waits for it. -/
  | userCanceled {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.alert, x)) (hp : c.pending = ByteArray.empty)
      (hx : x.size = 2) (hd : x[1]!.toNat = AlertDescription.userCanceled.code) :
      Receives cfg c r { c with seq := c.seq + 1 }
  /-- Section 6.1: `close_notify` ends the data of the server of a connected client. -/
  | closeNotify {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.alert, x)) (hp : c.pending = ByteArray.empty)
      (hx : x.size = 2) (hd : x[1]!.toNat = AlertDescription.closeNotify.code)
      (hs : c.session.handshaking = false) :
      Receives cfg c r { c with seq := c.seq + 1, closed := true }
  /-- Section 5.2: application data for a connected client. -/
  | applicationData {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.applicationData, x)) (hp : c.pending = ByteArray.empty)
      (hs : c.session.handshaking = false) :
      Receives cfg c r { c with seq := c.seq + 1, received := c.received ++ x }

/-- The alert for a record that the client refuses, and the session that refuses it: the one
before the record, or the one that the record's earlier messages led to. -/
inductive Refuses {K : Type} (cfg : ClientConfig K) (c : Connection) (r : Record) :
    Session → AlertDescription → Prop where
  /-- Section 5: any other `change_cipher_spec`. -/
  | changeCipherSpec {a : AlertDescription} (ht : r.type = ContentType.changeCipherSpec.code)
      (h : acceptChangeCipherSpec c.session.handshaking r = .error a) : Refuses cfg c r c.session a
  /-- Section 5.1: "Handshake messages MUST NOT be interleaved with other record types", so a
  `change_cipher_spec` between the fragments of a handshake message is `unexpected_message`. -/
  | interleavedChange (ht : r.type = ContentType.changeCipherSpec.code)
      (hp : c.pending ≠ ByteArray.empty) : Refuses cfg c r c.session .unexpectedMessage
  /-- Sections 5.1, 5.2 and 5.4: a record that doesn't open. -/
  | record {a : AlertDescription} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .error a) : Refuses cfg c r c.session a
  /-- Section 5: "a protected change_cipher_spec record". -/
  | protectedChange {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.changeCipherSpec, x)) :
      Refuses cfg c r c.session .unexpectedMessage
  /-- A message that the client refuses, after the ones before it in the record. -/
  | message {x msg rest : ByteArray} {c' : Connection} {a : AlertDescription}
      (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.handshake, x))
      (h : Reads cfg { c with seq := c.seq + 1, pending := c.pending ++ x } c')
      (hp : c'.pending = msg ++ rest) (hm : IsMessage msg)
      (hr : RefusesMessage cfg c'.session msg a) : Refuses cfg c r c'.session a
  /-- Section 5.1: "if not, then they MUST terminate the connection with an "unexpected_message"
  alert", for a message before a key change that its record doesn't end with. -/
  | boundary {x msg rest : ByteArray} {c' : Connection}
      (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.handshake, x))
      (h : Reads cfg { c with seq := c.seq + 1, pending := c.pending ++ x } c')
      (hp : c'.pending = msg ++ rest) (hm : IsMessage msg) (he : endsRecord msg = true)
      (hr : rest ≠ ByteArray.empty) : Refuses cfg c r c'.session .unexpectedMessage
  /-- Section 5.1: "Handshake messages MUST NOT be interleaved with other record types." -/
  | interleaved {t : ContentType} {x : ByteArray}
      (ht : r.type ≠ ContentType.changeCipherSpec.code) (ho : c.openRecord r = .ok (t, x))
      (hx : t = .alert ∨ t = .applicationData) (hp : c.pending ≠ ByteArray.empty) :
      Refuses cfg c r c.session .unexpectedMessage
  /-- Section 6: an alert is two octets, and section 5.1 allows one to a record. -/
  | alert {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.alert, x)) (hx : x.size ≠ 2) :
      Refuses cfg c r c.session .decodeError
  /-- Section 5: application data before the handshake ends. -/
  | applicationData {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.applicationData, x)) (hs : c.session.handshaking = true) :
      Refuses cfg c r c.session .unexpectedMessage

/-- The record that carries the client's alert `a` in session `s`: in the clear before the
ServerHello, and then under the client's keys with sequence number `seq` (sections 5.1 and 5.2). -/
def alertRecord (s : Session) (seq : Nat) (a : AlertDescription) : Option ByteArray :=
  match s.clientSecret with
  | none => some (encodeRecord ContentType.alert.code legacyRecordVersion (encodeAlert a))
  | some (suite, secret) => do
    let k ← trafficKeys suite secret
    protectRecord suite k.key k.iv seq .alert (encodeAlert a) 0

/-- Sections 6.1 and 6.2: the server ends the connection with an alert of code `d`, and the client
sends none back. That is every alert but the two that `Receives` takes. -/
inductive Ended (c : Connection) (r : Record) : Nat → Prop where
  | alert {x : ByteArray} (ht : r.type ≠ ContentType.changeCipherSpec.code)
      (ho : c.openRecord r = .ok (.alert, x)) (hp : c.pending = ByteArray.empty)
      (hx : x.size = 2) (hu : x[1]!.toNat ≠ AlertDescription.userCanceled.code)
      (hc : x[1]!.toNat = AlertDescription.closeNotify.code → c.session.handshaking = true) :
      Ended c r x[1]!.toNat

/-! ## The connection -/

/-- The clients that the server's octets lead to, from one that has sent its ClientHello. The
octets are whole records (section 5.1) up to the server's `close_notify`: "Any data received after
a closure alert has been received MUST be ignored" (section 6.1). Between records a connected client may update its own keys (section
4.7.3). -/
inductive Run {K : Type} (cfg : ClientConfig K) (h : Hello) : ByteArray → Connection → Prop where
  | start : Run cfg h ByteArray.empty
      { session := .waitSh h, seq := 0, pending := ByteArray.empty,
        received := ByteArray.empty, closed := false }
  | record {b : ByteArray} {c c' : Connection} {r : Record} (hc : Run cfg h b c)
      (ho : c.closed = false) (hr : Receives cfg c r c') : Run cfg h (b ++ encodeRecord r.type r.version r.fragment) c'
  | update {b : ByteArray} {c : Connection} {e e' : Established} (hc : Run cfg h b c)
      (hs : c.session = .connected e) (hu : updateClient e = some e') :
      Run cfg h b { c with session := .connected e' }
  | ignored {b : ByteArray} {c : Connection} (hc : Run cfg h b c) (ho : c.closed = true)
      (x : ByteArray) : Run cfg h (b ++ x) c

/-- The server's octets end in a record that the client refuses with the alert `a` from session
`s`. Section 5.2: a length over 2^14 + 256 is `record_overflow`, as soon as its header is there. -/
inductive Rejects {K : Type} (cfg : ClientConfig K) (h : Hello) :
    ByteArray → Session → AlertDescription → Prop where
  | record {b : ByteArray} {c : Connection} {r : Record} {s : Session} {a : AlertDescription}
      (hc : Run cfg h b c) (ho : c.closed = false) (hr : Refuses cfg c r s a) :
      Rejects cfg h (b ++ encodeRecord r.type r.version r.fragment) s a
  | overflow {b : ByteArray} {c : Connection} {type version length : Nat} (hc : Run cfg h b c)
      (ho : c.closed = false) (hl : 2 ^ 14 + 256 < length) :
      Rejects cfg h (b ++ (u8 type ++ u16 version ++ u16 length)) c.session .recordOverflow

/-- The server's octets end in an alert of code `d` that ends the connection. -/
inductive Ends {K : Type} (cfg : ClientConfig K) (h : Hello) : ByteArray → Nat → Prop where
  | record {b : ByteArray} {c : Connection} {r : Record} {d : Nat} (hc : Run cfg h b c)
      (ho : c.closed = false) (hr : Ended c r d) :
      Ends cfg h (b ++ encodeRecord r.type r.version r.fragment) d

end Tls.Spec
