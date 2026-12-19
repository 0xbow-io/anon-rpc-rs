import Tls.Spec.Extensions
import Tls.Spec.Transcript

/-!
# Handshake messages (RFC 9846 section 4 and appendix B.3)

The `Handshake` framing and the messages a TLS 1.3 client builds or reads: ClientHello,
ServerHello and HelloRetryRequest, EncryptedExtensions, CertificateRequest, Certificate,
CertificateVerify, Finished, NewSessionTicket, EndOfEarlyData and KeyUpdate. Encoders and decoders
are total and return typed errors; each decoder consumes exactly the message body. Certificate
contents (X.509 `cert_data`) stay opaque bytes here.
-/

namespace Tls.Spec

-- Appendix B.3's `HandshakeType` codes.
namespace HandshakeType
def clientHello : Nat := 1
def serverHello : Nat := 2
def newSessionTicket : Nat := 4
def endOfEarlyData : Nat := 5
def encryptedExtensions : Nat := 8
def certificate : Nat := 11
def certificateRequest : Nat := 13
def certificateVerify : Nat := 15
def finished : Nat := 20
def keyUpdate : Nat := 24
def messageHash : Nat := 254
end HandshakeType

/-- Appendix B.3's `Handshake`: `HandshakeType msg_type; uint24 length;` and the body. -/
structure Handshake where
  msgType : Nat
  body : ByteArray

/-- The `Handshake` encoding: type, `uint24` length, body. -/
def encodeHandshake (msgType : Nat) (body : ByteArray) : Except EncodeError ByteArray := do
  pure ((← Encoder.uint 1 msgType) ++ (← Encoder.uint 3 body.size) ++ body)

/-- One `Handshake` from the front of the input. -/
def decodeHandshake : Decoder Handshake := do
  let msgType ← Decoder.u8
  let len ← Decoder.u24
  let body ← Decoder.take len
  pure { msgType, body }

/-- The complete handshake messages in a byte string (section 5.1: "Handshake messages MAY be
coalesced into a single TLSPlaintext record"), each with its header, as the transcript takes
them (section 4.1). -/
def splitHandshakes (b : ByteArray) : Except DecodeError (List ByteArray) :=
  Decoder.run (Decoder.many (do
    let h ← decodeHandshake
    pure (u8 h.msgType ++ u24 h.body.size ++ h.body))) b

/-- Section 4.2.2's `ClientHello`. `legacy_version` is the constant 0x0303 ("ProtocolVersion
legacy_version = 0x0303; /* TLS v1.2 */"). -/
structure ClientHello where
  random : ByteArray
  legacySessionId : ByteArray
  cipherSuites : List Nat
  legacyCompressionMethods : ByteArray
  extensions : List ExtensionValue

/-- Section 4.2.3's `ServerHello`, also the HelloRetryRequest's structure (section 4.2.4). The
client reads `legacy_version` but "MUST ignore" it once "supported_versions" is present (section
4.3.1), so it is kept as received. -/
structure ServerHello where
  legacyVersion : Nat
  random : ByteArray
  legacySessionIdEcho : ByteArray
  cipherSuite : Nat
  legacyCompressionMethod : Nat
  extensions : List ExtensionValue

/-- Appendix B.3.3's `CertificateEntry` with `certificate_type` X509: `opaque cert_data<1..2^24-1>;
Extension extensions<0..2^16-1>;`. -/
structure CertificateEntry where
  certData : ByteArray
  extensions : List ExtensionValue

/-- Section 4.5.1's `Certificate`. -/
structure Certificate where
  context : ByteArray
  entries : List CertificateEntry

/-- Section 4.5.2's `CertificateVerify`. -/
structure CertificateVerify where
  algorithm : Nat
  signature : ByteArray

/-- Section 4.4.2's `CertificateRequest`. -/
structure CertificateRequest where
  context : ByteArray
  extensions : List ExtensionValue

/-- Section 4.7.1's `NewSessionTicket`. -/
structure NewSessionTicket where
  ticketLifetime : Nat
  ticketAgeAdd : Nat
  ticketNonce : ByteArray
  ticket : ByteArray
  extensions : List ExtensionValue

/-- Section 4.7.3's `KeyUpdateRequest`: `update_not_requested(0), update_requested(1), (255)`. -/
inductive KeyUpdateRequest where
  | updateNotRequested
  | updateRequested
  deriving DecidableEq, Repr

def KeyUpdateRequest.code : KeyUpdateRequest → Nat
  | .updateNotRequested => 0
  | .updateRequested => 1

section Encode

open Encoder

/-- Section 4.2.2's `ClientHello` body: `legacy_version` 0x0303, `random`,
`legacy_session_id<0..32>`, `cipher_suites<2..2^16-2>`, `legacy_compression_methods<1..2^8-1>`,
`extensions<8..2^16-1>`. -/
def encodeClientHelloBody (ch : ClientHello) : Except EncodeError ByteArray := do
  if ch.random.size ≠ 32 then throw .belowFloor
  pure ((← uint 2 0x0303) ++ ch.random ++ (← vector 0 32 ch.legacySessionId) ++
    (← u16Vector 2 (2 ^ 16 - 2) ch.cipherSuites) ++ (← vector 1 255 ch.legacyCompressionMethods) ++
    (← encodeExtensions 8 (2 ^ 16 - 1) ch.extensions))

/-- The ClientHello handshake message. -/
def encodeClientHello (ch : ClientHello) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.clientHello (← encodeClientHelloBody ch)

/-- Section 4.2.3's `ServerHello` body: `legacy_version`, `random`,
`legacy_session_id_echo<0..32>`, `cipher_suite`, `legacy_compression_method`,
`extensions<6..2^16-1>`. -/
def encodeServerHelloBody (sh : ServerHello) : Except EncodeError ByteArray := do
  if sh.random.size ≠ 32 then throw .belowFloor
  pure ((← uint 2 sh.legacyVersion) ++ sh.random ++ (← vector 0 32 sh.legacySessionIdEcho) ++
    (← uint 2 sh.cipherSuite) ++ (← uint 1 sh.legacyCompressionMethod) ++
    (← encodeExtensions 6 (2 ^ 16 - 1) sh.extensions))

/-- The ServerHello (or HelloRetryRequest) handshake message. -/
def encodeServerHello (sh : ServerHello) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.serverHello (← encodeServerHelloBody sh)

/-- Section 4.4.1's `EncryptedExtensions`: `Extension extensions<0..2^16-1>;`. -/
def encodeEncryptedExtensions (vs : List ExtensionValue) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.encryptedExtensions (← encodeExtensions 0 (2 ^ 16 - 1) vs)

/-- Section 4.4.2's `CertificateRequest`: `opaque certificate_request_context<0..2^8-1>;
Extension extensions<0..2^16-1>;`. RFC 8446 had a lower bound of 2, which RFC 9846 section 1.2
corrects: a server can send no extensions. -/
def encodeCertificateRequest (cr : CertificateRequest) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.certificateRequest
    ((← vector 0 255 cr.context) ++ (← encodeExtensions 0 (2 ^ 16 - 1) cr.extensions))

def encodeCertificateEntry (e : CertificateEntry) : Except EncodeError ByteArray := do
  pure ((← vector 1 (2 ^ 24 - 1) e.certData) ++ (← encodeExtensions 0 (2 ^ 16 - 1) e.extensions))

/-- Section 4.5.1's `Certificate`: `opaque certificate_request_context<0..2^8-1>;
CertificateEntry certificate_list<0..2^24-1>;`. -/
def encodeCertificate (c : Certificate) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.certificate
    ((← vector 0 255 c.context) ++
      (← vectorOf 0 (2 ^ 24 - 1) (← c.entries.mapM encodeCertificateEntry)))

/-- Section 4.5.2's `CertificateVerify`: `SignatureScheme algorithm; opaque
signature<0..2^16-1>;`. -/
def encodeCertificateVerify (cv : CertificateVerify) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.certificateVerify
    ((← uint 2 cv.algorithm) ++ (← vector 0 (2 ^ 16 - 1) cv.signature))

/-- Section 4.5.3's `Finished`: `opaque verify_data[Hash.length];`. -/
def encodeFinished (verifyData : ByteArray) : Except EncodeError ByteArray :=
  encodeHandshake HandshakeType.finished verifyData

/-- Section 4.7.1's `NewSessionTicket`: `uint32 ticket_lifetime; uint32 ticket_age_add; opaque
ticket_nonce<0..255>; opaque ticket<1..2^16-1>; Extension extensions<0..2^16-1>;`. RFC 8446 had an
upper bound of 2^16-2 on the extensions, which RFC 9846 section 1.2 corrects. -/
def encodeNewSessionTicket (t : NewSessionTicket) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.newSessionTicket
    ((← uint 4 t.ticketLifetime) ++ (← uint 4 t.ticketAgeAdd) ++ (← vector 0 255 t.ticketNonce) ++
      (← vector 1 (2 ^ 16 - 1) t.ticket) ++ (← encodeExtensions 0 (2 ^ 16 - 1) t.extensions))

/-- Section 4.6's `struct {} EndOfEarlyData;`. -/
def encodeEndOfEarlyData : Except EncodeError ByteArray :=
  encodeHandshake HandshakeType.endOfEarlyData ByteArray.empty

/-- Section 4.7.3's `KeyUpdate`: `KeyUpdateRequest request_update;`. -/
def encodeKeyUpdate (r : KeyUpdateRequest) : Except EncodeError ByteArray := do
  encodeHandshake HandshakeType.keyUpdate (← uint 1 r.code)

end Encode

section Decode

open Decoder

/-- Section 4.2.2's `ClientHello` body. "legacy_version = 0x0303" is a constant (section 3.7), so
another value is `illegal`. -/
def decodeClientHelloBody : Decoder ClientHello := do
  let v ← Decoder.u16
  require (v = 0x0303) .illegal
  let random ← take 32
  let legacySessionId ← vector 0 32
  let cipherSuites ← u16Vector 2 (2 ^ 16 - 2)
  let legacyCompressionMethods ← vector 1 255
  let extensions ← decodeExtensions .clientHello 8 (2 ^ 16 - 1)
  pure { random, legacySessionId, cipherSuites, legacyCompressionMethods, extensions }

/-- Section 4.2.3's `ServerHello` body, read as a HelloRetryRequest when the Random is section
4.2.3's special value ("implementations MUST first examine the Random value"). -/
def decodeServerHelloBody : Decoder ServerHello := do
  let legacyVersion ← Decoder.u16
  let random ← take 32
  let legacySessionIdEcho ← vector 0 32
  let cipherSuite ← Decoder.u16
  let legacyCompressionMethod ← Decoder.u8
  let kind : MessageKind :=
    if bytesEq random helloRetryRequestRandom then .helloRetryRequest else .serverHello
  let extensions ← decodeExtensions kind 6 (2 ^ 16 - 1)
  pure { legacyVersion, random, legacySessionIdEcho, cipherSuite, legacyCompressionMethod,
         extensions }

def decodeEncryptedExtensionsBody : Decoder (List ExtensionValue) :=
  decodeExtensions .encryptedExtensions 0 (2 ^ 16 - 1)

def decodeCertificateRequestBody : Decoder CertificateRequest := do
  let context ← vector 0 255
  let extensions ← decodeExtensions .certificateRequest 0 (2 ^ 16 - 1)
  pure { context, extensions }

def decodeCertificateEntry : Decoder CertificateEntry := do
  let certData ← vector 1 (2 ^ 24 - 1)
  let extensions ← decodeExtensions .certificate 0 (2 ^ 16 - 1)
  pure { certData, extensions }

def decodeCertificateBody : Decoder Certificate := do
  let context ← vector 0 255
  let entries ← vectorOf 0 (2 ^ 24 - 1) decodeCertificateEntry
  pure { context, entries }

def decodeCertificateVerifyBody : Decoder CertificateVerify := do
  let algorithm ← Decoder.u16
  let signature ← vector 0 (2 ^ 16 - 1)
  pure { algorithm, signature }

/-- Section 4.5.3's `Finished` body: exactly `Hash.length` bytes. -/
def decodeFinishedBody (hashLength : Nat) : Decoder ByteArray := take hashLength

def decodeNewSessionTicketBody : Decoder NewSessionTicket := do
  let ticketLifetime ← Decoder.u32
  let ticketAgeAdd ← Decoder.u32
  let ticketNonce ← vector 0 255
  let ticket ← vector 1 (2 ^ 16 - 1)
  let extensions ← decodeExtensions .newSessionTicket 0 (2 ^ 16 - 1)
  pure { ticketLifetime, ticketAgeAdd, ticketNonce, ticket, extensions }

/-- Section 4.7.3's `KeyUpdate` body; a request value other than 0 or 1 is an invalid enum
(`illegal`; section 4.7.3: "If an implementation receives any other value, it MUST terminate the
connection with an "illegal_parameter" alert"). -/
def decodeKeyUpdateBody : Decoder KeyUpdateRequest := do
  let r ← Decoder.u8
  if r = 0 then pure .updateNotRequested
  else if r = 1 then pure .updateRequested
  else throw .illegal

end Decode

/-- A handshake message decoded whole: its header and type checked, its body decoded by `d`.
`illegal` when the type is not `msgType`. -/
def decodeMessage {α : Type} (msgType : Nat) (d : Decoder α) (msg : ByteArray) :
    Except DecodeError α :=
  Decoder.run (do
    let h ← decodeHandshake
    Decoder.require (h.msgType = msgType) .illegal
    Decoder.within h.body d) msg

/-- Section 4.3.11.2's `Truncate(ClientHello)`: the ClientHello message without its binders list,
"the length fields ... set as if binders of the correct lengths were present". The binders vector
is the last field of the last extension, so it is the message's suffix of `2 + Σ (1 + |binder|)`
bytes. `none` when the last extension is not `pre_shared_key`. -/
def truncateClientHello (msg : ByteArray) (ch : ClientHello) : Option ByteArray :=
  match ch.extensions.getLast? with
  | some (.preSharedKeyClient _ binders) =>
    let n := 2 + (binders.map (fun b => 1 + b.size)).foldl (· + ·) 0
    some (msg.extract 0 (msg.size - n))
  | _ => none

end Tls.Spec
