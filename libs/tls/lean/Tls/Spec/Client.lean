import Tls.Spec.StateMachine
import Tls.Spec.ClientChecks
import Tls.Spec.KeyShare
import Tls.Spec.CertificateVerify
import Tls.Spec.Record

/-!
# The client's handshake (RFC 9846 section 2, appendix A.1)

`clientStep` takes a client that has sent its ClientHello through one received handshake message:
appendix A.1's transition, the message's decoding and checks, the key schedule, and what the
client sends and installs. It composes the sections the other modules transcribe, and each refusal
is the alert of the section that refuses.

The client is this library's: it offers no PSK, no early data, no `post_handshake_auth` and no
client certificate. Certificate path validation (RFC 5280, RFC 9525) and the signature algorithms
are other specifications, so they are parameters (`Authentication`). Randomness is a parameter
too: `fresh` is the private key the client would generate for a group.
-/

namespace Tls.Spec

/-- The kinds of end-entity public key that section 4.3.3's signature schemes name. `rsa` is an
`rsaEncryption` key; `other` is any key no offered scheme signs with. -/
inductive KeyKind where
  | p256 | p384 | ed25519 | rsa | mldsa44 | mldsa65 | mldsa87 | other
  deriving DecidableEq, Repr

/-- The schemes a CertificateVerify may use under each kind of key. Section 4.3.3: ECDSA's curve
is the scheme's, `ed25519` takes an Ed25519 key, and the `rsa_pss_rsae` schemes take an
`rsaEncryption` key. Section 4.5.2: "RSA signatures MUST use an RSASSA-PSS algorithm", so no
`rsa_pkcs1` scheme is here. draft-ietf-tls-mldsa-06 section 3 gives each ML-DSA set its scheme. -/
def KeyKind.schemes : KeyKind → List Nat
  | .p256 => [0x0403]
  | .p384 => [0x0503]
  | .ed25519 => [0x0807]
  | .rsa => [0x0804, 0x0805, 0x0806]
  | .mldsa44 => [0x0904]
  | .mldsa65 => [0x0905]
  | .mldsa87 => [0x0906]
  | .other => []

/-- The specifications TLS leaves to others, with the caller's name, time and trust anchors
applied: `authenticate` validates a certificate chain, end entity first, and returns the end
entity's key or the alert of section 4.5.1.3 and section 6.2; `verify key scheme content
signature` is the scheme's signature verification. -/
structure Authentication (K : Type) where
  authenticate : List ByteArray → Except AlertDescription K
  kind : K → KeyKind
  verify : K → Nat → ByteArray → ByteArray → Bool

/-- What the client was configured with, past its ClientHello. -/
structure ClientConfig (K : Type) where
  auth : Authentication K
  /-- The application protocols offered (RFC 7301), empty for none. -/
  alpn : List ByteArray
  /-- The "signature_algorithms" offered. -/
  signatureAlgorithms : List Nat

/-- A client in `WAIT_SH`. -/
structure Hello where
  /-- The last ClientHello sent. -/
  hello : ClientHello
  /-- Every handshake message so far: the first ClientHello, and after a HelloRetryRequest that
  message and the second ClientHello. -/
  messages : List ByteArray
  /-- The private key of each key share sent. -/
  keys : List (NamedGroup × ClientKey)
  /-- The HelloRetryRequest answered, if any. -/
  retry : Option RetryRequest
  /-- Where the second ClientHello puts a cookie among the extensions, `none` for last. Section
  4.1.2 adds "a "cookie" extension if one was provided" and section 4.2 fixes no order. -/
  cookieAt : Option Nat := none

/-- A client between its ServerHello and the server's Finished. -/
structure Negotiated where
  suite : CipherSuite
  group : NamedGroup
  messages : List ByteArray
  offer : Offer
  handshakeSecret : ByteArray
  /-- `client_handshake_traffic_secret` and `server_handshake_traffic_secret`. -/
  clientHs : ByteArray
  serverHs : ByteArray
  alpn : Option ByteArray
  /-- The server sent a CertificateRequest. -/
  certificateRequested : Bool

/-- A connected client's secrets (section 7.1). -/
structure Established where
  suite : CipherSuite
  group : NamedGroup
  /-- `client_application_traffic_secret_0` and `server_application_traffic_secret_0`. -/
  clientApp : ByteArray
  serverApp : ByteArray
  /-- `exporter_master_secret`. -/
  exporter : ByteArray
  alpn : Option ByteArray
  /-- The KeyUpdates the client has sent (section 4.7.3). -/
  keyUpdatesSent : Nat := 0

/-- The client by appendix A.1's states, from `WAIT_SH` on. -/
inductive Session where
  | waitSh (h : Hello)
  | waitEe (n : Negotiated)
  | waitCertCr (n : Negotiated)
  | waitCert (n : Negotiated)
  /-- `WAIT_CV`, with the server's certificates in its order. -/
  | waitCv (n : Negotiated) (chain : List ByteArray)
  | waitFinished (n : Negotiated)
  | connected (e : Established)

/-- The appendix A.1 state of a session. -/
def Session.state : Session → ClientState
  | .waitSh h => .waitSh h.retry.isSome
  | .waitEe _ => .waitEe false
  | .waitCertCr _ => .waitCertCr
  | .waitCert _ => .waitCert
  | .waitCv _ _ => .waitCv
  | .waitFinished _ => .waitFinished
  | .connected _ => .connected

/-- Section 4.2.2: the ClientHello that answers a HelloRetryRequest is the first one, "replacing
the list of shares" with one for the selected group ("If a "key_share" extension was supplied in
the HelloRetryRequest") and "Including a "cookie" extension if one was provided", at `at_` among
the extensions, or last for `none`. -/
def retryHello (first : ClientHello) (r : RetryRequest) (share : Option KeyShareEntry)
    (at_ : Option Nat := none) : ClientHello :=
  let shared := match share with
    | none => first.extensions
    | some e => first.extensions.map fun
      | .keyShareClient _ => .keyShareClient [e]
      | v => v
  { first with extensions := match r.cookie, at_ with
    | none, _ => shared
    | some c, none => shared ++ [.cookie c]
    | some c, some k => shared.take k ++ .cookie c :: shared.drop k }

/-- An alert for a decoding failure. -/
def decoded {α : Type} (x : Except DecodeError α) : Except AlertDescription α :=
  match x with
  | .ok a => .ok a
  | .error e => .error e.alert

/-- A value the client computes, absent only if it cannot: `internal_error`. -/
def computed {α : Type} : Option α → Except AlertDescription α
  | some a => .ok a
  | none => .error .internalError

/-- A HelloRetryRequest in `WAIT_SH` (sections 4.2.4 and 4.2.2). -/
def onHelloRetryRequest (fresh : NamedGroup → ClientKey) (h : Hello) (msg : ByteArray)
    (hrr : ServerHello) : Except AlertDescription Hello := do
  let r ← checkHelloRetryRequest (Offer.ofClientHello h.hello) hrr
  ensure (CipherSuite.ofCode? r.cipherSuite).isSome .illegalParameter
  let (share, keys) ← match r.selectedGroup with
    | none => pure (none, h.keys)
    | some c => match NamedGroup.ofCode? c with
      | none => throw .illegalParameter
      | some g => do
        let pub ← computed (clientShare g (fresh g))
        pure (some (KeyShareEntry.mk c pub), [(g, fresh g)])
  let second := retryHello h.hello r share h.cookieAt
  let ch2 ← computed (encodeClientHello second).toOption
  pure { hello := second, messages := h.messages ++ [msg, ch2], keys, retry := some r }

/-- A ServerHello in `WAIT_SH` (sections 4.2.3, 4.3.8 and 7.1): the negotiated suite and group,
and the handshake secrets over `ClientHello...ServerHello`. -/
def onServerHello (h : Hello) (msg : ByteArray) (sh : ServerHello) :
    Except AlertDescription Negotiated := do
  let offer := Offer.ofClientHello h.hello
  let sel ← checkServerHello offer h.retry sh
  match CipherSuite.ofCode? sel.cipherSuite, sel.keyShare with
  | none, _ => throw .illegalParameter
  | some _, none => throw .missingExtension
  | some suite, some e =>
    match h.keys.find? (·.1.code = e.group) with
    | none => throw .illegalParameter
    | some (group, key) => do
      let shared ← clientSharedSecret group key e.keyExchange
      let messages := h.messages ++ [msg]
      let H := suite.hash
      let hs ← computed (handshakeSecret H (earlySecret H none) (some shared))
      let clientHs ← computed (clientHandshakeTrafficSecret H hs messages)
      let serverHs ← computed (serverHandshakeTrafficSecret H hs messages)
      pure { suite, group, messages, offer, handshakeSecret := hs, clientHs, serverHs,
             alpn := none, certificateRequested := false }

/-- EncryptedExtensions in `WAIT_EE` (section 4.4.1). RFC 7301 section 3.2: the server selects one
protocol of the client's list. -/
def onEncryptedExtensions (alpn : List ByteArray) (n : Negotiated) (msg : ByteArray)
    (ee : List ExtensionValue) : Except AlertDescription Negotiated := do
  checkEncryptedExtensions n.offer none ee
  let chosen := match findExtension ExtensionType.alpn ee with
    | some (.alpn ps) => ps.head?
    | _ => none
  match chosen with
  | none => pure { n with messages := n.messages ++ [msg] }
  | some p => do
    ensure (alpn.contains p) .illegalParameter
    pure { n with messages := n.messages ++ [msg], alpn := some p }

/-- A CertificateRequest in `WAIT_CERT_CR` (section 4.4.2): the context "SHALL be zero length
unless used for the post-handshake authentication exchanges", and "The "signature_algorithms"
extension MUST be specified". -/
def onCertificateRequest (n : Negotiated) (msg : ByteArray) (cr : CertificateRequest) :
    Except AlertDescription Negotiated := do
  ensure (cr.context.size = 0) .illegalParameter
  ensure (findExtension ExtensionType.signatureAlgorithms cr.extensions).isSome .missingExtension
  pure { n with messages := n.messages ++ [msg], certificateRequested := true }

/-- The server's Certificate (section 4.5.1): an empty context ("in the case of server
authentication, this field SHALL be zero length"), at least one certificate (section 4.5.1.3: "If
the server supplies an empty Certificate message, the client MUST abort the handshake with a
"decode_error" alert"), and entry extensions only of the types the ClientHello offered, because
they "MUST correspond to ones from the ClientHello message". The client reads none of them. -/
def onCertificate (n : Negotiated) (msg : ByteArray) (c : Certificate) :
    Except AlertDescription (Negotiated × List ByteArray) := do
  ensure (c.context.size = 0) .illegalParameter
  ensure (!c.entries.isEmpty) .decodeError
  ensure (c.entries.all fun e => e.extensions.all fun x => n.offer.extensionTypes.contains x.type)
    .unsupportedExtension
  pure ({ n with messages := n.messages ++ [msg] }, c.entries.map (·.certData))

/-- The server's CertificateVerify (section 4.5.2): a validated chain, a scheme the client offered
that the end entity's key signs with, and a signature over the transcript through Certificate
(`decrypt_error`). -/
def onCertificateVerify {K : Type} (cfg : ClientConfig K) (n : Negotiated)
    (chain : List ByteArray) (msg : ByteArray) (cv : CertificateVerify) :
    Except AlertDescription Negotiated := do
  let key ← cfg.auth.authenticate chain
  ensure (cfg.signatureAlgorithms.contains cv.algorithm) .illegalParameter
  ensure ((cfg.auth.kind key).schemes.contains cv.algorithm) .illegalParameter
  let content := certificateVerifyContent true (transcriptHash n.suite.hash n.messages)
  ensure (cfg.auth.verify key cv.algorithm content cv.signature) .decryptError
  pure { n with messages := n.messages ++ [msg] }

/-- Sections 4.4.2 and 4.5.1: the answer of a client without a certificate to a
CertificateRequest, a Certificate with an empty context and an empty list. -/
def emptyCertificate : ByteArray := ⟨#[11, 0, 0, 4, 0, 0, 0, 0]⟩

/-- The server's Finished (section 4.5.3) and the client's flight: the session and the handshake
messages the client sends under its handshake key. The application secrets cover
`ClientHello...server Finished` (section 7.1), and the client's Finished also its Certificate. -/
def onFinished (n : Negotiated) (msg : ByteArray) (received : ByteArray) :
    Except AlertDescription (Established × List ByteArray) := do
  let H := n.suite.hash
  checkFinished H n.serverHs (transcriptHash H n.messages) received
  let messages := n.messages ++ [msg]
  let ms ← computed (masterSecret H n.handshakeSecret)
  let clientApp ← computed (clientApplicationTrafficSecret0 H ms messages)
  let serverApp ← computed (serverApplicationTrafficSecret0 H ms messages)
  let exporter ← computed (exporterMasterSecret H ms messages)
  let certificate := if n.certificateRequested then [emptyCertificate] else []
  let verify ← computed (verifyData H n.clientHs (messages ++ certificate))
  let finished := u8 HandshakeType.finished ++ u24 verify.size ++ verify
  pure ({ suite := n.suite, group := n.group, clientApp, serverApp, exporter, alpn := n.alpn },
    certificate ++ [finished])

/-- One received handshake message, before the client is connected: appendix A.1's transition
first, so a message out of order is `unexpected_message` whatever it holds, then the message. -/
def clientStep {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey) (s : Session)
    (msg : ByteArray) : Except AlertDescription (Session × List ByteArray) := do
  let t := msg[0]!.toNat
  match s with
  | .waitSh h =>
    if t ≠ HandshakeType.serverHello then throw .unexpectedMessage
    if isHelloRetryRequest msg && h.retry.isSome then throw .unexpectedMessage
    let sh ← decoded (decodeMessage HandshakeType.serverHello decodeServerHelloBody msg)
    if isHelloRetryRequest msg then
      let h' ← onHelloRetryRequest fresh h msg sh
      pure (.waitSh h', h'.messages.getLast?.toList)
    else pure (.waitEe (← onServerHello h msg sh), [])
  | .waitEe n =>
    if t ≠ HandshakeType.encryptedExtensions then throw .unexpectedMessage
    let ee ← decoded
      (decodeMessage HandshakeType.encryptedExtensions decodeEncryptedExtensionsBody msg)
    pure (.waitCertCr (← onEncryptedExtensions cfg.alpn n msg ee), [])
  | .waitCertCr n =>
    if t = HandshakeType.certificateRequest then
      let cr ← decoded
        (decodeMessage HandshakeType.certificateRequest decodeCertificateRequestBody msg)
      pure (.waitCert (← onCertificateRequest n msg cr), [])
    else if t = HandshakeType.certificate then
      let c ← decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg)
      let (n', chain) ← onCertificate n msg c
      pure (.waitCv n' chain, [])
    else throw .unexpectedMessage
  | .waitCert n =>
    if t ≠ HandshakeType.certificate then throw .unexpectedMessage
    let c ← decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg)
    let (n', chain) ← onCertificate n msg c
    pure (.waitCv n' chain, [])
  | .waitCv n chain =>
    if t ≠ HandshakeType.certificateVerify then throw .unexpectedMessage
    let cv ← decoded
      (decodeMessage HandshakeType.certificateVerify decodeCertificateVerifyBody msg)
    pure (.waitFinished (← onCertificateVerify cfg n chain msg cv), [])
  | .waitFinished n =>
    if t ≠ HandshakeType.finished then throw .unexpectedMessage
    let f ← decoded
      (decodeMessage HandshakeType.finished (decodeFinishedBody n.suite.hash.L) msg)
    let (e, sent) ← onFinished n msg f
    pure (.connected e, sent)
  | .connected _ => throw .unexpectedMessage

end Tls.Spec
