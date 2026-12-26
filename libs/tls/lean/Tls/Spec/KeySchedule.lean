import Sha2.Spec.Hkdf
import Tls.Spec.Codec
import Tls.Spec.Transcript

/-!
# The key schedule (RFC 9846 sections 7.1 to 7.3 and 7.5, 4.5.3, 4.3.11.2, 4.7.1)

`HKDF-Extract` and `HKDF-Expand` are RFC 5869's, from the first-party HKDF specification
(`Sha2.Spec.Hkdf`). Every derivation is `Option`-valued: `none` is an HkdfLabel with no encoding
(a label or context outside its vector bounds) or an HKDF-Expand output longer than
`255·Hash.length`; neither happens for the labels and lengths of this specification.

RFC 9846 (July 2026) obsoletes RFC 8446 and renames `master` secrets `main`, `exporter_master_secret`
`exporter_secret` and `resumption_master_secret` `resumption_secret`; its section 7 computes the
same values with the same labels ("The key derivation labels use the string "master" even though
the values are referred to as "main" secrets"). The names here are RFC 9846's.
-/

namespace Tls.Spec

open Sha2.Spec

/-- Section 7.1's `HkdfLabel`:
```
struct {
    uint16 length = Length;
    opaque label<7..255> = "tls13 " + Label;
    opaque context<0..255> = Context;
} HkdfLabel;
```
-/
def hkdfLabel (length : Nat) (label context : ByteArray) : Except EncodeError ByteArray := do
  let len ← Encoder.uint 2 length
  let l ← Encoder.vector 7 255 (ascii "tls13 " ++ label)
  let c ← Encoder.vector 0 255 context
  pure (len ++ l ++ c)

/-- Section 7.1's `HKDF-Expand-Label(Secret, Label, Context, Length) =
HKDF-Expand(Secret, HkdfLabel, Length)`. -/
def expandLabel (H : HashFunction) (secret : ByteArray) (label : String) (context : ByteArray)
    (length : Nat) : Option ByteArray :=
  match hkdfLabel length (ascii label) context with
  | .ok info => Hkdf.expand H secret info length
  | .error _ => none

/-- Section 7.1's `HKDF-Extract(Salt, IKM)` (RFC 5869 section 2.2). TLS always supplies the
salt: "the Salt being the current secret state". -/
def extract (H : HashFunction) (salt ikm : ByteArray) : ByteArray :=
  Hkdf.extract H (some salt) ikm

/-- Section 7.1's `Derive-Secret(Secret, Label, Messages) = HKDF-Expand-Label(Secret, Label,
Transcript-Hash(Messages), Hash.length)`, with the transcript hash already computed. -/
def deriveSecretFromHash (H : HashFunction) (secret : ByteArray) (label : String)
    (transcriptHashValue : ByteArray) : Option ByteArray :=
  expandLabel H secret label transcriptHashValue H.L

/-- Section 7.1's `Derive-Secret(Secret, Label, Messages)`. -/
def deriveSecret (H : HashFunction) (secret : ByteArray) (label : String)
    (messages : List ByteArray) : Option ByteArray :=
  deriveSecretFromHash H secret label (transcriptHash H messages)

/-- Section 7.1: "If a given secret is not available, then the 0-value consisting of a string of
Hash.length bytes set to zeros is used." -/
def orZero (H : HashFunction) : Option ByteArray → ByteArray
  | some s => s
  | none => zeros H.L

/-- Section 7.1's binder labels: "ext binder" for external PSKs, "res binder" for resumption
PSKs. -/
inductive PskKind where
  | external
  | resumption
  deriving DecidableEq, Repr

/-- The binder label of a PSK kind (section 7.1). -/
def PskKind.binderLabel : PskKind → String
  | .external => "ext binder"
  | .resumption => "res binder"

/-- Section 7.1: `Early Secret = HKDF-Extract(0, PSK)`; "if PSK is not in use, Early Secret will
still be HKDF-Extract(0, 0)". -/
def earlySecret (H : HashFunction) (psk : Option ByteArray) : ByteArray :=
  extract H (zeros H.L) (orZero H psk)

/-- Section 7.1: `binder_key = Derive-Secret(Early Secret, "ext binder" | "res binder", "")`. -/
def binderKey (H : HashFunction) (early : ByteArray) (kind : PskKind) : Option ByteArray :=
  deriveSecret H early kind.binderLabel []

/-- Section 7.1: `client_early_traffic_secret = Derive-Secret(Early Secret, "c e traffic",
ClientHello)`. -/
def clientEarlyTrafficSecret (H : HashFunction) (early : ByteArray)
    (clientHello : List ByteArray) : Option ByteArray :=
  deriveSecret H early "c e traffic" clientHello

/-- Section 7.1: `early_exporter_master_secret = Derive-Secret(Early Secret, "e exp master",
ClientHello)`. -/
def earlyExporterMasterSecret (H : HashFunction) (early : ByteArray)
    (clientHello : List ByteArray) : Option ByteArray :=
  deriveSecret H early "e exp master" clientHello

/-- Section 7.1: `Derive-Secret(., "derived", "")`, the salt of the next HKDF-Extract. -/
def derivedSecret (H : HashFunction) (secret : ByteArray) : Option ByteArray :=
  deriveSecret H secret "derived" []

/-- Section 7.1: `Handshake Secret = HKDF-Extract(Derive-Secret(Early Secret, "derived", ""),
(EC)DHE)`, with the 0-value when no (EC)DHE secret is available (`psk_ke`). -/
def handshakeSecret (H : HashFunction) (early : ByteArray) (ecdhe : Option ByteArray) :
    Option ByteArray := do
  let salt ← derivedSecret H early
  pure (extract H salt (orZero H ecdhe))

/-- Section 7.1: `client_handshake_traffic_secret = Derive-Secret(Handshake Secret,
"c hs traffic", ClientHello...ServerHello)`. -/
def clientHandshakeTrafficSecret (H : HashFunction) (hs : ByteArray)
    (toServerHello : List ByteArray) : Option ByteArray :=
  deriveSecret H hs "c hs traffic" toServerHello

/-- Section 7.1: `server_handshake_traffic_secret = Derive-Secret(Handshake Secret,
"s hs traffic", ClientHello...ServerHello)`. -/
def serverHandshakeTrafficSecret (H : HashFunction) (hs : ByteArray)
    (toServerHello : List ByteArray) : Option ByteArray :=
  deriveSecret H hs "s hs traffic" toServerHello

/-- Section 7.1: `Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret, "derived", ""), 0)`.
-/
def masterSecret (H : HashFunction) (hs : ByteArray) : Option ByteArray := do
  let salt ← derivedSecret H hs
  pure (extract H salt (zeros H.L))

/-- Section 7.1: `client_application_traffic_secret_0 = Derive-Secret(Master Secret,
"c ap traffic", ClientHello...server Finished)`. -/
def clientApplicationTrafficSecret0 (H : HashFunction) (ms : ByteArray)
    (toServerFinished : List ByteArray) : Option ByteArray :=
  deriveSecret H ms "c ap traffic" toServerFinished

/-- Section 7.1: `server_application_traffic_secret_0 = Derive-Secret(Master Secret,
"s ap traffic", ClientHello...server Finished)`. -/
def serverApplicationTrafficSecret0 (H : HashFunction) (ms : ByteArray)
    (toServerFinished : List ByteArray) : Option ByteArray :=
  deriveSecret H ms "s ap traffic" toServerFinished

/-- Section 7.1: `exporter_master_secret = Derive-Secret(Master Secret, "exp master",
ClientHello...server Finished)`. -/
def exporterMasterSecret (H : HashFunction) (ms : ByteArray)
    (toServerFinished : List ByteArray) : Option ByteArray :=
  deriveSecret H ms "exp master" toServerFinished

/-- Section 7.1: `resumption_master_secret = Derive-Secret(Master Secret, "res master",
ClientHello...client Finished)`. -/
def resumptionMasterSecret (H : HashFunction) (ms : ByteArray)
    (toClientFinished : List ByteArray) : Option ByteArray :=
  deriveSecret H ms "res master" toClientFinished

/-- The inputs of one connection's key schedule (section 7.1): the PSK and its kind, the (EC)DHE
shared secret, and the four transcripts Derive-Secret is called with. -/
structure ScheduleInput where
  hash : HashFunction
  psk : Option ByteArray
  pskKind : PskKind
  ecdhe : Option ByteArray
  /-- `ClientHello` (with the first ClientHello and HelloRetryRequest before it, if any). -/
  clientHello : List ByteArray
  /-- `ClientHello...ServerHello`. -/
  toServerHello : List ByteArray
  /-- `ClientHello...server Finished`. -/
  toServerFinished : List ByteArray
  /-- `ClientHello...client Finished`. -/
  toClientFinished : List ByteArray

/-- Every secret of section 7.1's diagram. -/
structure Schedule where
  early : ByteArray
  binderKey : ByteArray
  clientEarlyTraffic : ByteArray
  earlyExporterMaster : ByteArray
  derivedFromEarly : ByteArray
  handshake : ByteArray
  clientHandshakeTraffic : ByteArray
  serverHandshakeTraffic : ByteArray
  derivedFromHandshake : ByteArray
  master : ByteArray
  clientApplicationTraffic0 : ByteArray
  serverApplicationTraffic0 : ByteArray
  exporterMaster : ByteArray
  resumptionMaster : ByteArray

/-- Section 7.1's full key schedule, from PSK (or 0) through the early, handshake and master
secrets to the traffic, exporter and resumption secrets. -/
def schedule (i : ScheduleInput) : Option Schedule := do
  let H := i.hash
  let early := earlySecret H i.psk
  let bk ← binderKey H early i.pskKind
  let cet ← clientEarlyTrafficSecret H early i.clientHello
  let eem ← earlyExporterMasterSecret H early i.clientHello
  let d1 ← derivedSecret H early
  let hs ← handshakeSecret H early i.ecdhe
  let chts ← clientHandshakeTrafficSecret H hs i.toServerHello
  let shts ← serverHandshakeTrafficSecret H hs i.toServerHello
  let d2 ← derivedSecret H hs
  let ms ← masterSecret H hs
  let cats ← clientApplicationTrafficSecret0 H ms i.toServerFinished
  let sats ← serverApplicationTrafficSecret0 H ms i.toServerFinished
  let ems ← exporterMasterSecret H ms i.toServerFinished
  let rms ← resumptionMasterSecret H ms i.toClientFinished
  pure { early, binderKey := bk, clientEarlyTraffic := cet, earlyExporterMaster := eem,
         derivedFromEarly := d1, handshake := hs, clientHandshakeTraffic := chts,
         serverHandshakeTraffic := shts, derivedFromHandshake := d2, master := ms,
         clientApplicationTraffic0 := cats, serverApplicationTraffic0 := sats,
         exporterMaster := ems, resumptionMaster := rms }

/-- Section 7.2: `application_traffic_secret_N+1 = HKDF-Expand-Label(application_traffic_secret_N,
"traffic upd", "", Hash.length)`. -/
def nextApplicationTrafficSecret (H : HashFunction) (secret : ByteArray) : Option ByteArray :=
  expandLabel H secret "traffic upd" ByteArray.empty H.L

/-- `application_traffic_secret_n` from `application_traffic_secret_0` by `n` updates (section
7.2). -/
def applicationTrafficSecretN (H : HashFunction) (secret0 : ByteArray) : Nat → Option ByteArray
  | 0 => some secret0
  | n + 1 => do nextApplicationTrafficSecret H (← applicationTrafficSecretN H secret0 n)

/-- A traffic key and IV (section 7.3). -/
structure TrafficKeys where
  key : ByteArray
  iv : ByteArray

/-- Section 7.3: `[sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)` and
`[sender]_write_iv = HKDF-Expand-Label(Secret, "iv", "", iv_length)`. -/
def trafficKeys (suite : CipherSuite) (secret : ByteArray) : Option TrafficKeys := do
  let key ← expandLabel suite.hash secret "key" ByteArray.empty suite.keyLength
  let iv ← expandLabel suite.hash secret "iv" ByteArray.empty suite.ivLength
  pure { key, iv }

/-- Section 4.5.3: `finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)`. -/
def finishedKey (H : HashFunction) (baseKey : ByteArray) : Option ByteArray :=
  expandLabel H baseKey "finished" ByteArray.empty H.L

/-- Section 4.5.3: `verify_data = HMAC(finished_key, Transcript-Hash(Handshake Context,
Certificate*, CertificateVerify*))`, with the transcript hash already computed. -/
def verifyDataFromHash (H : HashFunction) (baseKey transcriptHashValue : ByteArray) :
    Option ByteArray := do
  pure (hmac H (← finishedKey H baseKey) transcriptHashValue)

/-- Section 4.5.3's `verify_data` over the messages of its transcript. -/
def verifyData (H : HashFunction) (baseKey : ByteArray) (messages : List ByteArray) :
    Option ByteArray :=
  verifyDataFromHash H baseKey (transcriptHash H messages)

/-- Section 4.3.11.2: "The PskBinderEntry is computed in the same way as the Finished message
(Section 4.5.3) but with the BaseKey being the binder_key", over `Transcript-Hash(Truncate(
ClientHello1))` or `Transcript-Hash(ClientHello1, HelloRetryRequest, Truncate(ClientHello2))`;
`messages` ends with the truncated ClientHello. -/
def pskBinder (H : HashFunction) (binderKeyValue : ByteArray) (messages : List ByteArray) :
    Option ByteArray :=
  verifyData H binderKeyValue messages

/-- Section 4.7.1: the PSK of a ticket, `HKDF-Expand-Label(resumption_master_secret,
"resumption", ticket_nonce, Hash.length)`. -/
def resumptionPsk (H : HashFunction) (resumptionMaster ticketNonce : ByteArray) :
    Option ByteArray :=
  expandLabel H resumptionMaster "resumption" ticketNonce H.L

/-- Section 7.5: `TLS-Exporter(label, context_value, key_length) = HKDF-Expand-Label(
Derive-Secret(Secret, label, ""), "exporter", Hash(context_value), key_length)`, where Secret is
the early_exporter_master_secret or the exporter_master_secret. "If no context is provided, the
context_value is zero length", so an absent context is the empty string. The exporter label is
taken as bytes, since RFC 5705's labels are the application's. -/
def exporter (H : HashFunction) (secret label contextValue : ByteArray) (keyLength : Nat) :
    Option ByteArray := do
  let info ← (hkdfLabel H.L label (H.hash ByteArray.empty)).toOption
  let s ← Hkdf.expand H secret info H.L
  expandLabel H s "exporter" (H.hash contextValue) keyLength

end Tls.Spec
