import Tls.Spec.Flight12
import Tls.Spec.KeyExchange12
import Tls.Spec.Record12

/-!
# The TLS 1.2 client's handshake (RFC 5246 sections 7.3 and 7.4, RFC 8422, RFC 7627, RFC 6066)

The client's states between its ClientHello and the server's Finished, for the ECDHE suites with
an AEAD (RFC 5289, RFC 7905), and the one handshake message each takes. Section 7.3's flight from
the server is ServerHello, Certificate, an optional CertificateStatus (RFC 6066 section 8),
ServerKeyExchange (RFC 8422 section 5.4), an optional CertificateRequest and ServerHelloDone;
after the client's flight come the server's ChangeCipherSpec and Finished. Each state keeps the
transcript, section 7.4.9's `handshake_messages`.
-/

namespace Tls.Spec.Tls12

open Sha2.Spec

/-! ## The cipher suites -/

/-- RFC 5289 and RFC 7905's suites: SHA-384 for the two AES-256-GCM ones, SHA-256 for the rest
(RFC 5246 section 5: the PRF's hash is the suite's). -/
def suiteHash (suite : Nat) : HashFunction :=
  if suite = 0xC02C ∨ suite = 0xC030 then .sha384 else .sha256

/-- The record protection of a suite. -/
def suiteAead (suite : Nat) : RecordAead :=
  if suite = 0xC02C ∨ suite = 0xC030 then .aes256Gcm
  else if suite = 0xC02B ∨ suite = 0xC02F then .aes128Gcm
  else .chaCha20Poly1305

/-- RFC 5246 section 6.3's key block: two write keys, two fixed IVs and, for AES-GCM, the eight
octets the client draws its explicit nonces from. -/
def suiteKeys (suite : Nat) : Nat × Nat × Nat :=
  let a := suiteAead suite
  (a.aead.kLen, a.fixedIvLength, a.recordIvLength)

/-- The key block's length. -/
def keyBlockLength (suite : Nat) : Nat :=
  let (k, i, n) := suiteKeys suite
  2 * k + 2 * i + n

/-- The record keys a flight's key block gives. -/
def flightKeys (suite : Nat) (f : Flight) : Keys12 :=
  let (k, i, n) := suiteKeys suite
  splitKeyBlock f.keyBlock k i n

/-! ## The handshake -/

/-- What the client fixed before its ClientHello went out. -/
structure Config12 (K : Type) where
  offer : Offer
  /-- The ClientHello, with its four-octet header: the transcript's first message. -/
  clientHello : ByteArray
  clientRandom : ByteArray
  /-- The groups of its "supported_groups" and the schemes of its "signature_algorithms". -/
  groups : List Nat
  schemes : List Nat
  auth : Authentication K

/-- The client's state. `t` is the transcript: every handshake message so far, with its header
and without HelloRequests. -/
inductive Session12 where
  | waitServerHello
  | waitCertificate (acc : Accepted) (t : ByteArray)
  /-- `pending`: a CertificateStatus may still come (RFC 6066 section 8). -/
  | waitKeyExchange (acc : Accepted) (chain : List ByteArray) (pending : Bool) (t : ByteArray)
  /-- The client's public value and the premaster secret; a CertificateRequest may still come. -/
  | waitDoneOrRequest (acc : Accepted) (pub pre : ByteArray) (t : ByteArray)
  /-- As `waitDoneOrRequest`, a CertificateRequest received. -/
  | waitDone (acc : Accepted) (pub pre : ByteArray) (t : ByteArray)
  /-- The client's flight is sent; `t` runs through its Finished. -/
  | waitChangeCipherSpec (acc : Accepted) (f : Flight) (t : ByteArray)
  | waitFinished (acc : Accepted) (f : Flight) (t : ByteArray)
  | connected (acc : Accepted) (f : Flight)

/-- Whether the handshake is still running: everything before the server's Finished. -/
def Session12.negotiating : Session12 → Bool
  | .connected _ _ => false
  | _ => true

/-- Where section 7.1's ChangeCipherSpec from the server is due. -/
def Session12.waitingCcs : Session12 → Bool
  | .waitChangeCipherSpec _ _ _ => true
  | _ => false

/-- The server's read keys once its ChangeCipherSpec is in: the AEAD, `server_write_key` and
`server_write_IV` of the flight's key block (section 6.3). -/
def Session12.readKeys : Session12 → Option (RecordAead × ByteArray × ByteArray)
  | .waitFinished acc f _ | .connected acc f =>
    let k := flightKeys acc.cipherSuite f
    some (suiteAead acc.cipherSuite, k.serverKey, k.serverIv)
  | _ => none

/-- What the client sends on taking a message: its flight after ServerHelloDone, or RFC 5246
section 7.4.1.1's `no_renegotiation` warning to a HelloRequest. -/
inductive Sent12 where
  | nothing
  | flight (f : Flight)
  | noRenegotiation

/-- Section 7.4's `HandshakeType` values that TLS 1.3 does not have: hello_request(0),
server_key_exchange(12), server_hello_done(14), and RFC 6066 section 8's certificate_status(22). -/
def helloRequest : Nat := 0
def serverKeyExchangeType : Nat := 12
def serverHelloDoneType : Nat := 14
def certificateStatusType : Nat := 22

/-- Section 7.4.5's ServerHelloDone, `struct { } ServerHelloDone;`: anything in its body is a
`decode_error` (section 7.2.2). -/
def onServerHelloDone (msg : ByteArray) : Except AlertDescription Unit :=
  ensure (msg.size = 4) .decodeError

/-- The client's flight after the ServerHelloDone `msg` (section 7.3), its transcript `t` ending
in the message before it. -/
def flightAfter {K : Type} (cfg : Config12 K) (acc : Accepted) (requested : Bool)
    (pub pre t msg : ByteArray) : Flight :=
  clientFlight (suiteHash acc.cipherSuite) (t ++ msg) requested pub pre acc.serverRandom
    cfg.clientRandom (keyBlockLength acc.cipherSuite)

/-- The client takes the whole handshake message `msg`, `fresh` being the ephemeral key it would
draw for a group. Section 7.4.1.1: a HelloRequest "will be ignored by the client if the client is
currently negotiating a session" and "MUST NOT be included in the message hashes"; once
connected, the client "may, if it wishes, respond with a no_renegotiation alert", which this one
does. Any message out of section 7.3's order is `unexpected_message` (section 7.2.2: "An
inappropriate message was received"). -/
def clientStep12 {K : Type} (cfg : Config12 K) (fresh : NamedGroup → ClientKey) (s : Session12)
    (msg : ByteArray) : Except AlertDescription (Session12 × Sent12) :=
  let ty := msg[0]!.toNat
  match s with
  | .waitServerHello =>
    if ty = HandshakeType.serverHello then do
      let acc ← onServerHello cfg.offer msg
      pure (.waitCertificate acc (cfg.clientHello ++ msg), .nothing)
    else if ty = helloRequest then pure (s, .nothing)
    else throw .unexpectedMessage
  | .waitCertificate acc t =>
    if ty = HandshakeType.certificate then do
      let chain ← onCertificate12 msg
      pure (.waitKeyExchange acc chain acc.statusAcked (t ++ msg), .nothing)
    else if ty = helloRequest then pure (s, .nothing)
    else throw .unexpectedMessage
  | .waitKeyExchange acc chain pending t =>
    if ty = certificateStatusType then do
      onCertificateStatus pending msg
      pure (.waitKeyExchange acc chain false (t ++ msg), .nothing)
    else if ty = serverKeyExchangeType then do
      let (g, point) ← checkServerKeyExchange cfg.auth cfg.groups cfg.schemes acc.cipherSuite
        chain cfg.clientRandom acc.serverRandom msg
      let (pub, pre) ← agree12 g (fresh g) point
      pure (.waitDoneOrRequest acc pub pre (t ++ msg), .nothing)
    else if ty = helloRequest then pure (s, .nothing)
    else throw .unexpectedMessage
  | .waitDoneOrRequest acc pub pre t =>
    if ty = HandshakeType.certificateRequest then do
      onCertificateRequest12 msg
      pure (.waitDone acc pub pre (t ++ msg), .nothing)
    else if ty = serverHelloDoneType then do
      onServerHelloDone msg
      let f := flightAfter cfg acc false pub pre t msg
      pure (.waitChangeCipherSpec acc f (t ++ msg ++ f.beforeCcs ++ f.finished), .flight f)
    else if ty = helloRequest then pure (s, .nothing)
    else throw .unexpectedMessage
  | .waitDone acc pub pre t =>
    if ty = serverHelloDoneType then do
      onServerHelloDone msg
      let f := flightAfter cfg acc true pub pre t msg
      pure (.waitChangeCipherSpec acc f (t ++ msg ++ f.beforeCcs ++ f.finished), .flight f)
    else if ty = helloRequest then pure (s, .nothing)
    else throw .unexpectedMessage
  | .waitChangeCipherSpec _ _ _ =>
    if ty = helloRequest then pure (s, .nothing) else throw .unexpectedMessage
  | .waitFinished acc f t =>
    if ty = HandshakeType.finished then do
      onServerFinished (suiteHash acc.cipherSuite) f.master t msg
      pure (.connected acc f, .nothing)
    else if ty = helloRequest then pure (s, .nothing)
    else throw .unexpectedMessage
  | .connected _ _ =>
    if ty = helloRequest then do
      ensure (msg.size = 4) .decodeError
      pure (s, .noRenegotiation)
    else throw .unexpectedMessage

end Tls.Spec.Tls12
