import Tls.Vectors.Session

/-!
# Refusal vectors

Each line is one input and its expected verdict, `expect=`: `ok`, `refused` (record protection's
`none`), a state name for a transition, or the alert the specification must raise, by its
appendix B.2 name. An `ok` line can also give the value the input must produce. Each line is one
check, so the line counts in `vectors/refusals/` are the check counts.
-/

namespace Tls.Vectors

open Tls.Spec

/-- Appendix B.2's names. -/
def alertNames : List (String × AlertDescription) :=
  [("close_notify", .closeNotify), ("unexpected_message", .unexpectedMessage),
    ("bad_record_mac", .badRecordMac), ("record_overflow", .recordOverflow),
    ("handshake_failure", .handshakeFailure), ("bad_certificate", .badCertificate),
    ("unsupported_certificate", .unsupportedCertificate),
    ("certificate_revoked", .certificateRevoked), ("certificate_expired", .certificateExpired),
    ("certificate_unknown", .certificateUnknown), ("illegal_parameter", .illegalParameter),
    ("unknown_ca", .unknownCa), ("access_denied", .accessDenied), ("decode_error", .decodeError),
    ("decrypt_error", .decryptError), ("protocol_version", .protocolVersion),
    ("insufficient_security", .insufficientSecurity), ("internal_error", .internalError),
    ("inappropriate_fallback", .inappropriateFallback), ("user_canceled", .userCanceled),
    ("missing_extension", .missingExtension), ("unsupported_extension", .unsupportedExtension),
    ("unrecognized_name", .unrecognizedName),
    ("bad_certificate_status_response", .badCertificateStatusResponse),
    ("unknown_psk_identity", .unknownPskIdentity), ("certificate_required", .certificateRequired),
    ("general_error", .generalError), ("no_application_protocol", .noApplicationProtocol)]

def alertName (a : AlertDescription) : String :=
  ((alertNames.find? (·.2 = a)).map (·.1)).getD "unnamed"

/-- The verdict of an `Except`: `ok` when `good` holds of the value, else what differs. -/
def verdict {α : Type} (r : Except AlertDescription α) (good : α → Bool) : String :=
  match r with
  | .ok a => if good a then "ok" else "ok, with a different value"
  | .error e => alertName e

/-- A `DecodeError` as section 6's alert. -/
def decoded {α : Type} (r : Except DecodeError α) : Except AlertDescription α :=
  r.mapError (·.alert)

/-- The line's one check: the verdict against `expect`. -/
def expectCheck (s : Line) (got : String) : Eval Unit := do
  let expect ← liftE (s.fields.str "expect")
  check s!"line-{s.number}.{s.action}" (got = expect) s!"expected {expect}, got {got}"

/-- Whether an optional expected value matches. -/
def matches? (expected : Option ByteArray) (got : ByteArray) : Bool :=
  match expected with
  | some e => bytesEq e got
  | none => true

/-- A message decoded by its type and encoded again; `hashLength` sizes Finished. -/
def decodeAndEncode (hashLength t : Nat) (msg : ByteArray) :
    Except AlertDescription (Option ByteArray) := do
  let enc {α : Type} (d : Decoder α) (e : α → Except EncodeError ByteArray) :
      Except AlertDescription (Option ByteArray) := do
    pure (e (← decoded (decodeMessage t d msg))).toOption
  if t = HandshakeType.clientHello then enc decodeClientHelloBody encodeClientHello
  else if t = HandshakeType.serverHello then enc decodeServerHelloBody encodeServerHello
  else if t = HandshakeType.encryptedExtensions then
    enc decodeEncryptedExtensionsBody encodeEncryptedExtensions
  else if t = HandshakeType.certificateRequest then
    enc decodeCertificateRequestBody encodeCertificateRequest
  else if t = HandshakeType.certificate then enc decodeCertificateBody encodeCertificate
  else if t = HandshakeType.certificateVerify then
    enc decodeCertificateVerifyBody encodeCertificateVerify
  else if t = HandshakeType.finished then enc (decodeFinishedBody hashLength) encodeFinished
  else if t = HandshakeType.newSessionTicket then
    enc decodeNewSessionTicketBody encodeNewSessionTicket
  else if t = HandshakeType.keyUpdate then enc decodeKeyUpdateBody encodeKeyUpdate
  else throw .unexpectedMessage

def clientHelloOf (s : Line) : Eval (Except AlertDescription ClientHello) := do
  pure (decoded (decodeMessage HandshakeType.clientHello decodeClientHelloBody
    (← liftE (s.fields.hex "client_hello"))))

def serverHelloOf (s : Line) (k : String) : Eval (Except AlertDescription ServerHello) := do
  pure (decoded (decodeMessage HandshakeType.serverHello decodeServerHelloBody
    (← liftE (s.fields.hex k))))

def suiteOf (s : Line) : Eval CipherSuite := do
  need "the cipher suite" (CipherSuite.ofCode? (← liftE (s.fields.nat "suite")))

/-- Appendix A.1's states as the vectors name them. -/
def stateNames : List (String × ClientState) :=
  [("start", .start false), ("start-retried", .start true), ("wait-sh", .waitSh false),
    ("wait-sh-retried", .waitSh true), ("wait-ee", .waitEe false), ("wait-ee-psk", .waitEe true),
    ("wait-cert-cr", .waitCertCr), ("wait-cert", .waitCert), ("wait-cv", .waitCv),
    ("wait-finished", .waitFinished), ("connected", .connected)]

def eventNames : List (String × ClientEvent) :=
  [("send-client-hello", .sendClientHello), ("hello-retry-request", .recv .helloRetryRequest),
    ("server-hello", .recv (.serverHello false)), ("server-hello-psk", .recv (.serverHello true)),
    ("encrypted-extensions", .recv .encryptedExtensions),
    ("certificate-request", .recv .certificateRequest), ("certificate", .recv .certificate),
    ("certificate-verify", .recv .certificateVerify), ("finished", .recv .finished),
    ("new-session-ticket", .recv .newSessionTicket), ("key-update", .recv .keyUpdate),
    ("end-of-early-data", .recv (.otherHandshake HandshakeType.endOfEarlyData)),
    ("application-data", .recv .applicationData)]

/-- The name of a state; `ClientState` has no `DecidableEq`, so states compare by their
constructor and parameter. -/
def stateName : ClientState → String
  | .start false => "start" | .start true => "start-retried"
  | .waitSh false => "wait-sh" | .waitSh true => "wait-sh-retried"
  | .waitEe false => "wait-ee" | .waitEe true => "wait-ee-psk"
  | .waitCertCr => "wait-cert-cr" | .waitCert => "wait-cert" | .waitCv => "wait-cv"
  | .waitFinished => "wait-finished" | .connected => "connected"

/-- A connected client from a line's suite, application traffic secrets and count of the
KeyUpdates it has sent. -/
def establishedOf (s : Line) : Eval Established := do
  let suite ← suiteOf s
  let clientApp ← liftE (s.fields.hex "client_app")
  let serverApp ← hexOrEmpty s "server_app"
  let keyUpdatesSent ← liftE (s.fields.nat "sent")
  pure {
    suite := suite
    group := .x25519
    clientApp := clientApp
    serverApp := serverApp
    exporter := ByteArray.empty
    alpn := none
    keyUpdatesSent := keyUpdatesSent }

def evalRefusal (s : Line) : Eval Unit := do
  let a := s.action
  if a = "decode" then
    let msg ← liftE (s.fields.hex "msg")
    let r := decodeAndEncode 32 (← liftE (s.fields.nat "type")) msg
    expectCheck s (verdict r fun e => matches? (some msg) (e.getD ByteArray.empty))
  else if a = "server-hello" then
    let chE ← clientHelloOf s
    let shE ← serverHelloOf s "server_hello"
    let r : Except AlertDescription Unit := do
      let ch ← chE
      let sh ← shE
      let _ ← checkServerHello (Offer.ofClientHello ch) none sh
    expectCheck s (verdict r fun _ => true)
  else if a = "hello-retry-request" then
    let chE ← clientHelloOf s
    let hrrE ← serverHelloOf s "hrr"
    let r : Except AlertDescription Unit := do
      let ch ← chE
      let hrr ← hrrE
      let _ ← checkHelloRetryRequest (Offer.ofClientHello ch) hrr
    expectCheck s (verdict r fun _ => true)
  else if a = "encrypted-extensions" then
    let ee ← liftE (s.fields.hex "ee")
    let selected := match s.fields.lookup "selected_psk" with
      | some v => v.toNat?
      | none => none
    let chE ← clientHelloOf s
    let r : Except AlertDescription Unit := do
      let ch ← chE
      let es ← decoded (decodeMessage HandshakeType.encryptedExtensions
        decodeEncryptedExtensionsBody ee)
      checkEncryptedExtensions (Offer.ofClientHello ch) selected es
    expectCheck s (verdict r fun _ => true)
  else if a = "inner" then
    let content ← liftE (s.fields.hex? "content")
    let type := (s.fields.lookup "type").bind String.toNat?
    let r := parseInnerPlaintext (← liftE (s.fields.hex "plaintext"))
    expectCheck s (verdict r fun (t, c) => matches? content c && type.all (· = t.code))
  else if a = "plaintext" then
    let record ← liftE (s.fields.hex "record")
    let r := do
      let rec_ ← decoded (Decoder.run decodeRecord record)
      checkPlaintextRecord rec_
    expectCheck s (verdict r fun _ => true)
  else if a = "deprotect" then
    let suite ← suiteOf s
    let content ← liftE (s.fields.hex? "content")
    let type := (s.fields.lookup "type").bind String.toNat?
    let key ← liftE (s.fields.hex "key")
    let iv ← liftE (s.fields.hex "iv")
    let seq ← liftE (s.fields.nat "seq")
    let record ← liftE (s.fields.hex "record")
    let r := do
      let rec_ ← decoded (Decoder.run decodeRecord record)
      deprotectRecord suite key iv seq rec_
    expectCheck s (verdict r fun (t, c) => matches? content c && type.all (· = t.code))
  else if a = "protect" then
    let suite ← suiteOf s
    let key ← liftE (s.fields.hex "key")
    let iv ← liftE (s.fields.hex "iv")
    let seq ← liftE (s.fields.nat "seq")
    let t ← need "the content type" (ContentType.ofCode? (← liftE (s.fields.nat "type")))
    let content ← liftE (s.fields.hex "content")
    let padding ← liftE (s.fields.nat "padding")
    let got := match protectRecord suite key iv seq t content padding with
      | none => "refused"
      | some record =>
        let back := do
          let rec_ ← decoded (Decoder.run decodeRecord record)
          deprotectRecord suite key iv seq rec_
        let size := content.size + 1 + padding + suite.tagLength + 5
        verdict back fun (t', c) => t' = t && bytesEq c content && record.size = size
    expectCheck s got
  else if a = "ecdhe" then
    let g ← groupNamed (← liftE (s.fields.str "group"))
    let shared ← liftE (s.fields.hex? "shared")
    let r := ecdheShared g.parts.ecdhe (← liftE (s.fields.hex "private"))
      (← liftE (s.fields.hex "peer"))
    expectCheck s (verdict r (matches? shared))
  else if a = "client-kex" then
    let g ← groupNamed (← liftE (s.fields.str "group"))
    let ecdh ← liftE (s.fields.hex "private")
    let key : ClientKey := { ecdh, mlkemSeed := ← hexOrEmpty s "seed" }
    let r := clientSharedSecret g key (← liftE (s.fields.hex "server_share"))
    expectCheck s (verdict r fun _ => true)
  else if a = "server-kex" then
    let g ← groupNamed (← liftE (s.fields.str "group"))
    let ecdh ← liftE (s.fields.hex "private")
    let key : ServerKey := { ecdh, mlkemRandomness := ← hexOrEmpty s "randomness" }
    let share ← liftE (s.fields.hex? "server_share")
    let r := serverKeyExchange g key (← liftE (s.fields.hex "client_share"))
    expectCheck s (verdict r fun (sh, _) => matches? share sh)
  else if a = "exporter" then
    let suite ← suiteOf s
    let output ← liftE (s.fields.hex? "output")
    let r := exporter suite.hash (← liftE (s.fields.hex "secret")) (← liftE (s.fields.hex "label"))
      (← liftE (s.fields.hex "context")) (← liftE (s.fields.nat "length"))
    expectCheck s (match r with
      | none => "refused"
      | some o => if matches? output o then "ok" else "ok, with a different value")
  else if a = "transition" then
    let pha := (← liftE (s.fields.nat "pha")) = 1
    let st ← need "the state" ((stateNames.find? (·.1 = (s.fields.lookup "state").getD "")).map (·.2))
    let ev ← need "the event" ((eventNames.find? (·.1 = (s.fields.lookup "event").getD "")).map (·.2))
    let got := match next pha st ev with
      | .ok st' => stateName st'
      | .error e => alertName e
    expectCheck s got
  else if a = "post-handshake" then
    let e ← establishedOf s
    let next ← liftE (s.fields.hex? "server_app_next")
    let answer := (s.fields.lookup "answer").bind String.toNat?
    let r := postHandshake e (← liftE (s.fields.hex "msg"))
    expectCheck s (verdict r fun (e', sends) =>
      matches? next e'.serverApp && answer.all (· = if sends then 1 else 0))
  else if a = "update-client" then
    let e ← establishedOf s
    let next ← liftE (s.fields.hex? "client_app_next")
    expectCheck s (match updateClient e with
      | none => "refused"
      | some e' =>
        if matches? next e'.clientApp && e'.keyUpdatesSent = e.keyUpdatesSent + 1 then "ok"
        else "ok, with a different value")
  else throw s!"line {s.number}: unknown action '{a}'"

/-- Evaluates a refusal file. -/
def evalRefusals (lines : List Line) : Eval Unit := do
  for s in lines do evalRefusal s

end Tls.Vectors
