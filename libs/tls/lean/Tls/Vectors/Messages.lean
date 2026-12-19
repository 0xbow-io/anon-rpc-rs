import Tls.Vectors.Common

/-!
# Message round trips and the client's view of a handshake

Helpers the trace suites share: decoding a handshake message by its type and encoding it again,
the transcript a trace's handshake records carry, and the client's state-machine events.
-/

namespace Tls.Vectors

open Tls.Spec

/-- A handshake message decoded by its type and encoded again; `hashLength` sizes Finished. -/
def roundTrip (hashLength : Nat) (msg : ByteArray) : Except String ByteArray := do
  if msg.size < 4 then throw "message shorter than its header"
  let t := msg[0]!.toNat
  let dec {α : Type} (d : Decoder α) : Except String α :=
    match decodeMessage t d msg with
    | .ok a => pure a
    | .error e => throw s!"type {t} does not decode: {repr e}"
  let enc (r : Except EncodeError ByteArray) : Except String ByteArray :=
    match r with
    | .ok b => pure b
    | .error e => throw s!"type {t} does not encode: {repr e}"
  if t = HandshakeType.clientHello then enc (encodeClientHello (← dec decodeClientHelloBody))
  else if t = HandshakeType.serverHello then enc (encodeServerHello (← dec decodeServerHelloBody))
  else if t = HandshakeType.encryptedExtensions then
    enc (encodeEncryptedExtensions (← dec decodeEncryptedExtensionsBody))
  else if t = HandshakeType.certificateRequest then
    enc (encodeCertificateRequest (← dec decodeCertificateRequestBody))
  else if t = HandshakeType.certificate then enc (encodeCertificate (← dec decodeCertificateBody))
  else if t = HandshakeType.certificateVerify then
    enc (encodeCertificateVerify (← dec decodeCertificateVerifyBody))
  else if t = HandshakeType.finished then enc (encodeFinished (← dec (decodeFinishedBody hashLength)))
  else if t = HandshakeType.newSessionTicket then
    enc (encodeNewSessionTicket (← dec decodeNewSessionTicketBody))
  else if t = HandshakeType.endOfEarlyData then
    let _ ← dec (pure ())
    enc encodeEndOfEarlyData
  else if t = HandshakeType.keyUpdate then enc (encodeKeyUpdate (← dec decodeKeyUpdateBody))
  else throw s!"no codec for handshake type {t}"

/-- Whether a handshake message is post-handshake (section 4.7), outside the transcript of
section 4.1. -/
def isPostHandshake (msg : ByteArray) : Bool :=
  msg.size > 0 &&
    (msg[0]!.toNat = HandshakeType.newSessionTicket || msg[0]!.toNat = HandshakeType.keyUpdate)

/-- The handshake messages of a connection, in order, with the side that sent each. -/
structure Flow where
  messages : List (Bool × ByteArray)

/-- The transcript of section 4.1: the handshake messages without the post-handshake ones. -/
def Flow.transcript (f : Flow) : List ByteArray :=
  (f.messages.filter (fun (_, m) => !isPostHandshake m)).map (·.2)

/-- The messages of type `t`. -/
def ofType (t : Nat) (ms : List ByteArray) : List ByteArray :=
  ms.filter (fun m => m.size > 0 && m[0]!.toNat = t)

/-- The index of the first message satisfying `p`. -/
def indexWhere (p : ByteArray → Bool) (ms : List ByteArray) : Option Nat :=
  ms.findIdx? p

/-- Where a transcript's messages are: its ServerHello and the two Finished messages. -/
structure Marks where
  serverHello : Nat
  serverFinished : Nat
  clientFinished : Option Nat

/-- Section 4.1's order: the first server_hello that is not a HelloRetryRequest, then the
first Finished (the server's) and the second (the client's). -/
def marks (T : List ByteArray) : Option Marks := do
  let sh ← indexWhere (fun m => m.size > 0 && m[0]!.toNat = HandshakeType.serverHello &&
    !isHelloRetryRequest m) T
  let finIdx := (List.range T.length).filter fun i =>
    let m := T[i]!
    m.size > 0 && m[0]!.toNat = HandshakeType.finished
  let sf ← finIdx.head?
  pure { serverHello := sh, serverFinished := sf, clientFinished := finIdx[1]? }

/-- The client's appendix A.1 events: sending each ClientHello, receiving each server message, and
receiving the application data records the server sent after its flight. -/
def clientEvents (f : Flow) (serverAppData : Nat) : List ClientEvent :=
  let hs := f.messages.filterMap fun (server, m) =>
    if server then (classify m).map ClientEvent.recv
    else if m.size > 0 && m[0]!.toNat = HandshakeType.clientHello then some .sendClientHello
    else none
  hs ++ List.replicate serverAppData (.recv .applicationData)

end Tls.Vectors
