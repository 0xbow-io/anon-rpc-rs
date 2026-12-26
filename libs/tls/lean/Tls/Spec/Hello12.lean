import Tls.Spec.ClientChecks

/-!
# The TLS 1.2 ServerHello (RFC 5246 sections 7.4.1.3 and 7.4.1.4)

A dual client that offered TLS 1.3 and TLS 1.2 reads a TLS 1.2 ServerHello with the checks of
RFC 5246, RFC 9846 section 4.1.3's downgrade protection, RFC 7627's extended master secret, RFC
5746's renegotiation indication, RFC 8422's point formats, RFC 6066's server_name and
status_request and RFC 7301's ALPN. Malformed fields are `decode_error` and semantic refusals the
alert the RFC names, so the reader here fails with an alert, not a `DecodeError`.
-/

namespace Tls.Spec.Tls12

/-- A decoder whose failures are alerts. -/
abbrev Reader := StateT Cursor (Except AlertDescription)

namespace Reader

/-- A decoder of the presentation language, its errors sent as their alerts. -/
def lift {α : Type} (d : Decoder α) : Reader α := fun c =>
  match StateT.run d c with
  | .ok r => .ok r
  | .error e => .error e.alert

/-- Fails with `a`. -/
def fail {α : Type} (a : AlertDescription) : Reader α := fun _ => .error a

/-- Runs `d` on the whole of `b`: `decode_error` if bytes remain. -/
def run {α : Type} (d : Reader α) (b : ByteArray) : Except AlertDescription α := do
  let (a, c) ← StateT.run d ({ buf := b, pos := 0 } : Cursor)
  if c.pos = b.size then pure a else throw .decodeError

/-- Decodes `b`, the contents of an enclosing field, with `d`, which must consume all of it. -/
def within {α : Type} (b : ByteArray) (d : Reader α) : Reader α := fun c =>
  match run d b with
  | .ok a => .ok (a, c)
  | .error e => .error e

end Reader

open Reader

/-- RFC 5246 section 7.4.1.4's extension types this client's ServerHello reader knows. -/
def extServerName : Nat := 0
def extStatusRequest : Nat := 5
def extEcPointFormats : Nat := 11
def extAlpn : Nat := 16
def extExtendedMasterSecret : Nat := 23
def extRenegotiationInfo : Nat := 0xff01

/-- The ServerHello extensions the client can have asked for, as received. -/
structure ServerHelloExtensions where
  extendedMasterSecret : Bool
  statusRequest : Bool
  serverName : Bool
  alpn : Option ByteArray
  renegotiationInfo : Option ByteArray
  ecPointFormats : Option ByteArray

/-- No extension. -/
def ServerHelloExtensions.none : ServerHelloExtensions :=
  ⟨false, false, false, .none, .none, .none⟩

/-- RFC 5246 section 7.4.1.3's ServerHello, its session ID dropped (the client never resumes). -/
structure ServerHello where
  serverVersion : Nat
  random : ByteArray
  cipherSuite : Nat
  compressionMethod : Nat
  extensions : ServerHelloExtensions

/-- One extension. RFC 7627 section 5.1 ("The "extension_data" field of this extension is
empty"), RFC 6066 section 8 (a server "MUST include an extension of type "status_request" with
empty "extension_data"") and section 3 ("the "extension_data" field of this extension SHALL be
empty") fix three bodies, a non-empty one is `decode_error`; the others are checked once all are
read. RFC 5246 section 7.4.1.4: "If a client receives an extension type in ServerHello that it did
not request in the associated ClientHello, it MUST abort the handshake with an
unsupported_extension fatal alert"; a type this client never requests is one. -/
def recordExtension (e : ServerHelloExtensions) (t : Nat) (data : ByteArray) :
    Except AlertDescription ServerHelloExtensions :=
  if t = extExtendedMasterSecret then
    if data.size = 0 then pure { e with extendedMasterSecret := true } else throw .decodeError
  else if t = extStatusRequest then
    if data.size = 0 then pure { e with statusRequest := true } else throw .decodeError
  else if t = extServerName then
    if data.size = 0 then pure { e with serverName := true } else throw .decodeError
  else if t = extAlpn then pure { e with alpn := some data }
  else if t = extRenegotiationInfo then pure { e with renegotiationInfo := some data }
  else if t = extEcPointFormats then pure { e with ecPointFormats := some data }
  else throw .unsupportedExtension

/-- Section 7.4.1.4's `Extension` list, each `extension_type` then `opaque
extension_data<0..2^16-1>`, until the block ends. "There MUST NOT be more than one extension of
the same type": a repeat is `illegal_parameter`. `fuel` bounds the passes; every pass reads at
least four bytes. -/
def extensionsAux : Nat → ServerHelloExtensions → List Nat → Reader ServerHelloExtensions
  | 0, e, _ => do
    if (← lift Decoder.remaining) = 0 then pure e else fail .decodeError
  | fuel + 1, e, seen => do
    if (← lift Decoder.remaining) = 0 then pure e
    else
      let t ← lift Decoder.u16
      let data ← lift (Decoder.vector 0 (2 ^ 16 - 1))
      if seen.contains t then fail .illegalParameter
      else match recordExtension e t data with
        | .ok e' => extensionsAux fuel e' (seen ++ [t])
        | .error a => fail a

/-- Section 7.4.1.3's ServerHello body: `server_version`, `random`, `session_id<0..32>`,
`cipher_suite`, `compression_method`, then "the client MUST check for extensions presence after
the compression_method field": the extension block only if bytes remain. -/
def decodeServerHelloBody : Reader ServerHello := do
  let serverVersion ← lift Decoder.u16
  let random ← lift (Decoder.take 32)
  let _ ← lift (Decoder.vector 0 32)
  let cipherSuite ← lift Decoder.u16
  let compressionMethod ← lift Decoder.u8
  let extensions ← if (← lift Decoder.remaining) = 0 then pure ServerHelloExtensions.none
    else do
      let b ← lift (Decoder.vector 0 (2 ^ 16 - 1))
      within b (extensionsAux b.size ServerHelloExtensions.none [])
  pure { serverVersion, random, cipherSuite, compressionMethod, extensions }

/-- What the dual client's ClientHello offered for TLS 1.2, as the checks need it. -/
structure Offer where
  cipherSuites : List Nat
  serverName : Bool
  statusRequest : Bool
  alpn : List ByteArray

/-- Section 7.4.1.3's version: `0x0303`, TLS 1.2, the only version below TLS 1.3 the client
accepts; another is `protocol_version` (Appendix E.1). -/
def tls12 : Nat := 0x0303

/-- RFC 7301 section 3.1: the server's `ProtocolNameList protocol_name_list<2..2^16-1>` "MUST
contain exactly one "ProtocolName"" (`opaque ProtocolName<1..2^8-1>`), which section 3.2 has the
server select from those the client advertised. To a client that offered none, the extension is one
it did not request (`unsupported_extension`). The RFC names no alert for a name the client did not
offer, or for more than one: this client sends `illegal_parameter`. The result is the name. -/
def chosenProtocol (offered : List ByteArray) (data : ByteArray) :
    Except AlertDescription ByteArray := do
  ensure (!offered.isEmpty) .unsupportedExtension
  let list ← run (lift (Decoder.vector 2 (2 ^ 16 - 1))) data
  let (name, c) ← StateT.run (lift (Decoder.vector 1 255)) ({ buf := list, pos := 0 } : Cursor)
  ensure (c.pos = list.size) .illegalParameter
  ensure (offered.contains name) .illegalParameter
  pure name

/-- The extension checks, in the client's order. An unrequested server_name (RFC 6066 section 3)
or status_request (section 8) is `unsupported_extension`. RFC 7627 section 5.3: a client that
requires the extended master secret "MUST abort the handshake" when the server omits it
(`handshake_failure`). RFC 5746 section 3.4: "the client MUST then verify that the length of the
"renegotiated_connection" field is zero, and if it is not, MUST abort the handshake (by sending a
fatal handshake_failure alert)", the field being one zero length byte. RFC 8422 section 5.2: the
server's `ECPointFormat ec_point_format_list<1..2^8-1>` must contain `uncompressed` (0), the only
format the client accepts, else `illegal_parameter`. -/
def checkExtensions (o : Offer) (e : ServerHelloExtensions) :
    Except AlertDescription (Option ByteArray) := do
  ensure (!((e.serverName && !o.serverName) || (e.statusRequest && !o.statusRequest)))
    .unsupportedExtension
  ensure e.extendedMasterSecret .handshakeFailure
  match e.renegotiationInfo with
  | some info => ensure (bytesEq info ⟨#[0]⟩) .handshakeFailure
  | none => pure ()
  match e.ecPointFormats with
  | some formats =>
    let list ← run (lift (Decoder.vector 1 255)) formats
    ensure (list.data.contains 0) .illegalParameter
  | none => pure ()
  match e.alpn with
  | some data => pure (some (← chosenProtocol o.alpn data))
  | none => pure none

/-- The client's checks of a TLS 1.2 ServerHello: the version; RFC 9846 section 4.1.3, "TLS 1.3
clients receiving a ServerHello indicating TLS 1.2 or below MUST check that the last 8 bytes are
not equal to either of these values ... If a match is found, the client MUST abort the handshake
with an "illegal_parameter" alert"; a cipher suite the client did not offer and a compression
method other than `null` (RFC 5246 section 7.4.1.3: "selected by the server from the list in
ClientHello.compression_methods", which held only `null`) are `illegal_parameter`; then the
extensions. -/
def checkServerHello (o : Offer) (sh : ServerHello) :
    Except AlertDescription (Option ByteArray) := do
  ensure (sh.serverVersion = tls12) .protocolVersion
  ensure (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) .illegalParameter
  ensure (o.cipherSuites.contains sh.cipherSuite) .illegalParameter
  ensure (sh.compressionMethod = 0) .illegalParameter
  checkExtensions o sh.extensions

/-- What the client keeps from an accepted ServerHello. -/
structure Accepted where
  cipherSuite : Nat
  serverRandom : ByteArray
  statusAcked : Bool
  alpn : Option ByteArray

/-- The ServerHello handshake message `msg`, its four-byte header already framed: decoded,
checked, and kept. -/
def onServerHello (o : Offer) (msg : ByteArray) : Except AlertDescription Accepted := do
  ensure (4 ≤ msg.size) .unexpectedMessage
  let sh ← run decodeServerHelloBody (msg.extract 4 msg.size)
  let alpn ← checkServerHello o sh
  pure { cipherSuite := sh.cipherSuite, serverRandom := sh.random,
         statusAcked := sh.extensions.statusRequest, alpn }

end Tls.Spec.Tls12
