import Tls.Spec.Messages

/-!
# The client handshake state machine (RFC 9846 appendix A.1)

Appendix A.1's client states and the transitions between them, as a relation (`Step`) and as a
function (`next`) that maps every transition the relation does not allow to its alert, with a
proof that the two agree. Appendix A.1 states which messages are legal in which state; it drives
no I/O. A message the state does not expect is `unexpected_message` (section 6.2: "An
inappropriate message (e.g., the wrong handshake message, premature Application Data, etc.) was
received").

States carry what appendix A.1's diagram branches on: whether a HelloRetryRequest was already
received (section 4.2.4: "If a client receives a second HelloRetryRequest in the same connection
... it MUST abort the handshake with an "unexpected_message" alert") and whether the server
accepted a PSK ("Using PSK" skips the certificate states). `pha` is whether the client sent
"post_handshake_auth" (section 4.7.2: "A client that receives a CertificateRequest message without
having sent the "post_handshake_auth" extension MUST send an "unexpected_message" fatal alert").
-/

namespace Tls.Spec

/-- Appendix A.1's client states. -/
inductive ClientState where
  /-- `START`; `retried` once a HelloRetryRequest has been received. -/
  | start (retried : Bool)
  /-- `WAIT_SH`. -/
  | waitSh (retried : Bool)
  /-- `WAIT_EE`; `psk` when the ServerHello selected a PSK. -/
  | waitEe (psk : Bool)
  /-- `WAIT_CERT_CR`. -/
  | waitCertCr
  /-- `WAIT_CERT`. -/
  | waitCert
  /-- `WAIT_CV`. -/
  | waitCv
  /-- `WAIT_FINISHED`. -/
  | waitFinished
  /-- `CONNECTED`. -/
  | connected
  deriving DecidableEq, Repr

/-- What the client receives, by appendix A.1's names: the handshake messages by type (a
server_hello whose Random is section 4.2.3's value is a HelloRetryRequest), any other handshake
type, and an application_data record. -/
inductive Received where
  | helloRetryRequest
  | serverHello (pskSelected : Bool)
  | encryptedExtensions
  | certificateRequest
  | certificate
  | certificateVerify
  | finished
  | newSessionTicket
  | keyUpdate
  | otherHandshake (msgType : Nat)
  | applicationData
  deriving DecidableEq, Repr

/-- The client's events: sending its ClientHello ("Send ClientHello"), or receiving. -/
inductive ClientEvent where
  | sendClientHello
  | recv (m : Received)
  deriving DecidableEq, Repr

/-- Appendix A.1's legal client transitions; `pha` as in the module note. -/
inductive Step (pha : Bool) : ClientState → ClientEvent → ClientState → Prop where
  | sendHello (r : Bool) : Step pha (.start r) .sendClientHello (.waitSh r)
  | recvRetry : Step pha (.waitSh false) (.recv .helloRetryRequest) (.start true)
  | recvServerHello (r psk : Bool) : Step pha (.waitSh r) (.recv (.serverHello psk)) (.waitEe psk)
  | recvEePsk : Step pha (.waitEe true) (.recv .encryptedExtensions) .waitFinished
  | recvEeCert : Step pha (.waitEe false) (.recv .encryptedExtensions) .waitCertCr
  | recvCertificate : Step pha .waitCertCr (.recv .certificate) .waitCv
  | recvCertificateRequest : Step pha .waitCertCr (.recv .certificateRequest) .waitCert
  | recvCertificateAfterRequest : Step pha .waitCert (.recv .certificate) .waitCv
  | recvCertificateVerify : Step pha .waitCv (.recv .certificateVerify) .waitFinished
  | recvFinished : Step pha .waitFinished (.recv .finished) .connected
  | recvTicket : Step pha .connected (.recv .newSessionTicket) .connected
  | recvKeyUpdate : Step pha .connected (.recv .keyUpdate) .connected
  | recvPostHandshakeRequest : pha = true →
      Step pha .connected (.recv .certificateRequest) .connected
  | recvApplicationData : Step pha .connected (.recv .applicationData) .connected

/-- Appendix A.1 as a function: the next state, or the alert for an illegal event. -/
def next (pha : Bool) : ClientState → ClientEvent → Except AlertDescription ClientState
  | .start r, .sendClientHello => .ok (.waitSh r)
  | .waitSh false, .recv .helloRetryRequest => .ok (.start true)
  | .waitSh _, .recv (.serverHello psk) => .ok (.waitEe psk)
  | .waitEe true, .recv .encryptedExtensions => .ok .waitFinished
  | .waitEe false, .recv .encryptedExtensions => .ok .waitCertCr
  | .waitCertCr, .recv .certificate => .ok .waitCv
  | .waitCertCr, .recv .certificateRequest => .ok .waitCert
  | .waitCert, .recv .certificate => .ok .waitCv
  | .waitCv, .recv .certificateVerify => .ok .waitFinished
  | .waitFinished, .recv .finished => .ok .connected
  | .connected, .recv .newSessionTicket => .ok .connected
  | .connected, .recv .keyUpdate => .ok .connected
  | .connected, .recv .certificateRequest => if pha then .ok .connected else .error .unexpectedMessage
  | .connected, .recv .applicationData => .ok .connected
  | _, _ => .error .unexpectedMessage

/-- `next` allows exactly the transitions of `Step`. -/
theorem next_iff_step (pha : Bool) (s : ClientState) (e : ClientEvent) (s' : ClientState) :
    next pha s e = .ok s' ↔ Step pha s e s' := by
  constructor
  · intro h
    cases s <;> cases e <;> (try cases ‹Received›) <;> (try cases ‹Bool›) <;>
      (try cases pha) <;> simp [next] at h <;> (try subst h) <;> constructor <;> rfl
  · intro h
    cases h <;> simp [next, *]

/-- Every illegal event is `unexpected_message`: appendix A.1 names no other alert for a message
out of order. -/
theorem next_error (pha : Bool) (s : ClientState) (e : ClientEvent) (a : AlertDescription) :
    next pha s e = .error a → a = .unexpectedMessage := by
  intro h
  cases s <;> cases e <;> (try cases ‹Received›) <;> (try cases ‹Bool›) <;>
    (try cases pha) <;> simp [next] at h <;> exact h.symm

/-- The `Received` of a handshake message: its type, and for a server_hello whether it is a
HelloRetryRequest (section 4.2.3) and whether it selects a PSK (a "pre_shared_key" extension,
section 4.3.11). `none` when a server_hello does not decode. -/
def classify (msg : ByteArray) : Option Received :=
  if msg.size < 4 then none
  else
    let t := msg[0]!.toNat
    if t = HandshakeType.serverHello then
      if isHelloRetryRequest msg then some .helloRetryRequest
      else match decodeMessage HandshakeType.serverHello decodeServerHelloBody msg with
        | .ok sh => some (.serverHello (sh.extensions.any (·.type = ExtensionType.preSharedKey)))
        | .error _ => none
    else if t = HandshakeType.encryptedExtensions then some .encryptedExtensions
    else if t = HandshakeType.certificateRequest then some .certificateRequest
    else if t = HandshakeType.certificate then some .certificate
    else if t = HandshakeType.certificateVerify then some .certificateVerify
    else if t = HandshakeType.finished then some .finished
    else if t = HandshakeType.newSessionTicket then some .newSessionTicket
    else if t = HandshakeType.keyUpdate then some .keyUpdate
    else some (.otherHandshake t)

/-- Runs `next` over a sequence of events from `START`. -/
def runEvents (pha : Bool) (events : List ClientEvent) : Except AlertDescription ClientState :=
  events.foldlM (next pha) (.start false)

end Tls.Spec
