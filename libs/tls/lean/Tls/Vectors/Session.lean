import Tls.Vectors.TraceSteps
import Ecc.Spec.Ed25519
import Ecc.Spec.Der
import Ecc.Spec.P256
import Rsa.Spec.Tls

/-!
# Checks of a whole connection, and the steps of generated traces

Every trace gets the connection checks: both Finished messages, the selected PSK binder, every
CertificateVerify signature, and the PSK each NewSessionTicket yields. The generated traces add the
steps rustls reports: the secrets of its key log (`secret`), its exporter outputs (`exporter`),
and the traffic keys it holds at the end (`traffic`).
-/

namespace Tls.Vectors

open Tls.Spec
open Sha2.Spec

/-- Both Finished messages' verify_data (section 4.5.3), from the base keys and transcripts of
the specification's run. -/
def checkFinishedMessages (r : Run) : Eval Unit := do
  let one (name : String) (base : ByteArray) (idx : Nat) : Eval Unit := do
    let msg ← need s!"the {name} Finished" r.T[idx]?
    checkOpt s!"finished.{name}" (msg.extract 4 msg.size) (verifyData r.H base (r.T.take idx))
  one "server" r.sched.serverHandshakeTraffic r.pos.serverFinished
  match r.pos.clientFinished with
  | some i => one "client" r.sched.clientHandshakeTraffic i
  | none => check "finished.client" false "the trace has no client Finished"

/-- The binder of the PSK the server selects (section 4.3.11.2): HMAC under the binder key's
finished key of the transcript up to Truncate(ClientHello). -/
def checkSelectedBinder (r : Run) : Eval Unit := do
  let some (.preSharedKeyServer i) := findExtension ExtensionType.preSharedKey r.serverHello.extensions
    | pure ()
  let some (.preSharedKeyClient _ binders) := findExtension ExtensionType.preSharedKey
      r.clientHello.extensions
    | check "binder.selected" false "the ClientHello offers no PSK"
  let binder ← need "the selected binder" binders[i]?
  let chIdx := r.pos.serverHello - 1
  let prefix_ ← need "Truncate(ClientHello)" (truncateClientHello r.T[chIdx]! r.clientHello)
  checkOpt "binder.selected" binder (pskBinder r.H r.sched.binderKey (r.T.take chIdx ++ [prefix_]))

/-- The subjectPublicKeyInfo of an X.509 certificate (RFC 5280 section 4.1): the contents of its
`algorithm` and the subjectPublicKey BIT STRING without its unused-bits octet. The TBSCertificate
fields before it are `version` (optional, `[0]`), `serialNumber`, `signature`, `issuer`,
`validity` and `subject`. The certificate is opaque to the specification; the runner reads the
key by this walk. -/
def spkiOf (cert : ByteArray) : Option (List UInt8 × List UInt8) := do
  let (c, _) ← Ecc.Spec.Der.decodeTlv? 0x30 cert.toList
  let (tbs, _) ← Ecc.Spec.Der.decodeTlv? 0x30 c
  let tbs := match Ecc.Spec.Der.decodeTlv? 0xa0 tbs with
    | some (_, rest) => rest
    | none => tbs
  let (_, tbs) ← Ecc.Spec.Der.decodeTlv? 0x02 tbs
  let (_, tbs) ← Ecc.Spec.Der.decodeTlv? 0x30 tbs
  let (_, tbs) ← Ecc.Spec.Der.decodeTlv? 0x30 tbs
  let (_, tbs) ← Ecc.Spec.Der.decodeTlv? 0x30 tbs
  let (_, tbs) ← Ecc.Spec.Der.decodeTlv? 0x30 tbs
  let (spki, _) ← Ecc.Spec.Der.decodeTlv? 0x30 tbs
  let (alg, rest) ← Ecc.Spec.Der.decodeTlv? 0x30 spki
  let (key, _) ← Ecc.Spec.Der.decodeTlv? 0x03 rest
  match key with
  | 0 :: k => some (alg, k)
  | _ => none

/-- `id-Ed25519` (RFC 8410 section 3), with parameters absent. -/
def ed25519Algorithm : List UInt8 := [0x06, 0x03, 0x2b, 0x65, 0x70]

/-- `id-ecPublicKey` with the named curve `secp256r1` (RFC 5480 section 2.1.1). -/
def p256Algorithm : List UInt8 :=
  [0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
    0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]

/-- `rsaEncryption` with NULL parameters (RFC 4055 section 1.2). -/
def rsaEncryptionAlgorithm : List UInt8 :=
  [0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00]

/-- `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }` (RFC 8017 appendix
A.1.1), exactly. -/
def rsaPublicKeyOf (key : List UInt8) : Option Rsa.Spec.PublicKey := do
  let (seq, after) ← Ecc.Spec.Der.decodeTlv? 0x30 key
  guard after.isEmpty
  let (n, rest) ← Ecc.Spec.Der.decodeTlv? 0x02 seq
  let (e, rest) ← Ecc.Spec.Der.decodeTlv? 0x02 rest
  guard rest.isEmpty
  Rsa.Spec.Asn1.RSAPublicKey.toPublicKey
    ⟨← Ecc.Spec.Der.decodeNonNegativeInteger? n, ← Ecc.Spec.Der.decodeNonNegativeInteger? e⟩

/-- Whether `sig` under `scheme` verifies `content` with the key a certificate carries
(RFC 9846 section 4.3.3): `ed25519` (RFC 8032 section 5.1.7), `ecdsa_secp256r1_sha256` (FIPS
186-5 section 6.4.2 over a DER `ECDSA-Sig-Value`), or `rsa_pss_rsae_sha256` (RFC 8017 section
8.1.2, with `rsaEncryption` keys only). Another scheme, or a key of another type, fails. -/
def signatureVerifies (scheme : Nat) (alg key : List UInt8) (content sig : ByteArray) : Bool :=
  let sha (f : HashFunction) (b : List UInt8) := (f.hash (ofList b)).toList
  if scheme = 0x0807 then
    alg == ed25519Algorithm
      && Ecc.Spec.Ed25519.verify (sha .sha512) key content.toList sig.toList
  else if scheme = 0x0403 then
    match Ecc.Spec.Der.decodeSignature? sig.toList with
    | some s => alg == p256Algorithm
      && Ecc.Spec.Ecdsa.verifyEncoded Ecc.Spec.P256.curve (sha .sha256) key content.toList s
    | none => false
  else if scheme = Rsa.Spec.Tls.rsa_pss_rsae_sha256.codePoint.toNat then
    match rsaPublicKeyOf key with
    | some k => alg == rsaEncryptionAlgorithm
      && Rsa.Spec.Tls.rsa_pss_rsae_sha256.keyAllowed .rsaEncryption
      && (Rsa.Spec.Tls.rsa_pss_rsae_sha256.verify k content sig matches .ok ())
    | none => false
  else false

/-- Every CertificateVerify (section 4.5.2): its signature over the section's content, with the
transcript hash up to the message before it, verifies under the end-entity key of the Certificate
just before it. A CertificateVerify before the server Finished is the server's, after it the
client's. -/
def checkCertificateVerify (r : Run) : Eval Unit := do
  for idx in [0:r.T.length] do
    let m := r.T[idx]!
    if m.size = 0 || m[0]!.toNat ≠ HandshakeType.certificateVerify then continue
    let server := idx < r.pos.serverFinished
    let name := s!"certificate-verify.{if server then "server" else "client"}"
    let cv ← needE "CertificateVerify" (decodeMessage HandshakeType.certificateVerify
      decodeCertificateVerifyBody m)
    let certMsg ← need "the Certificate" r.T[idx - 1]?
    let cert ← needE "Certificate" (decodeMessage HandshakeType.certificate decodeCertificateBody
      certMsg)
    let ee ← need "the end-entity certificate" cert.entries.head?
    let (alg, key) ← need "the certificate's subjectPublicKeyInfo" (spkiOf ee.certData)
    let content := certificateVerifyContent server (transcriptHash r.H (r.T.take idx))
    check name (signatureVerifies cv.algorithm alg key content cv.signature)
      s!"scheme {cv.algorithm} does not verify under key {toHex (ofList key)}"

/-- The ticket and PSK of each NewSessionTicket the server sends (section 4.7.1), from the
specification's resumption master secret. -/
def tickets (r : Run) : Eval (List (ByteArray × ByteArray)) := do
  let mut out := []
  for (server, m) in r.flow.messages do
    if !server || m.size = 0 || m[0]!.toNat ≠ HandshakeType.newSessionTicket then continue
    let nst ← needE "NewSessionTicket" (decodeMessage HandshakeType.newSessionTicket
      decodeNewSessionTicketBody m)
    let psk ← need "the ticket's PSK" (resumptionPsk r.H r.sched.resumptionMaster nst.ticketNonce)
    out := out ++ [(nst.ticket, psk)]
  pure out

/-- The schedule's secret for an NSS key log label. -/
def secretOfLabel (r : Run) (label : String) : Option ByteArray :=
  let s := r.sched
  if label = "CLIENT_EARLY_TRAFFIC_SECRET" then some s.clientEarlyTraffic
  else if label = "EARLY_EXPORTER_SECRET" then some s.earlyExporterMaster
  else if label = "CLIENT_HANDSHAKE_TRAFFIC_SECRET" then some s.clientHandshakeTraffic
  else if label = "SERVER_HANDSHAKE_TRAFFIC_SECRET" then some s.serverHandshakeTraffic
  else if label = "CLIENT_TRAFFIC_SECRET_0" then some s.clientApplicationTraffic0
  else if label = "SERVER_TRAFFIC_SECRET_0" then some s.serverApplicationTraffic0
  else if label = "EXPORTER_SECRET" then some s.exporterMaster
  else none

/-- `secret`: a secret both endpoints logged equals the schedule's (section 7.1). -/
def checkSecret (r : Run) (s : Line) : Eval Unit := do
  let label ← liftE (s.fields.str "label")
  let value ← liftE (s.fields.hex "value")
  let expected ← need s!"the schedule's {label}" (secretOfLabel r label)
  checkBytes s!"secret.{label}" expected value

/-- `exporter`: TLS-Exporter(label, context_value, key_length) (section 7.5) under the exporter
master secret. A step without a context is the empty one: "If no context is provided, the
context_value is zero length." -/
def checkExporter (r : Run) (s : Line) : Eval Unit := do
  let label ← liftE (s.fields.hex "label")
  let context ← hexOrEmpty s "context"
  let length ← liftE (s.fields.nat "length")
  let output ← liftE (s.fields.hex "output")
  checkOpt s!"exporter.{toHex label}" output (exporter r.H r.sched.exporterMaster label context length)

/-- `traffic`: the key and IV an endpoint holds for a direction at the end of the connection are
section 7.3's from the writer's application traffic secret of the generation its KeyUpdates have
reached (section 7.2). -/
def checkTraffic (r : Run) (s : Line) : Eval Unit := do
  let side ← liftE (s.fields.str "side")
  let dir ← liftE (s.fields.str "direction")
  let writerIsClient := (side = "client") = (dir = "write")
  let gen := (r.flow.messages.filter fun (server, m) =>
    server = !writerIsClient && m.size > 0 && m[0]!.toNat = HandshakeType.keyUpdate).length
  let base := if writerIsClient then r.sched.clientApplicationTraffic0
    else r.sched.serverApplicationTraffic0
  let secret ← need "the traffic secret" (applicationTrafficSecretN r.H base gen)
  let keys ← need "the traffic keys" (trafficKeys r.suite secret)
  checkBytes s!"traffic.{side}-{dir}.key" keys.key (← liftE (s.fields.hex "key"))
  checkBytes s!"traffic.{side}-{dir}.iv" keys.iv (← liftE (s.fields.hex "iv"))

/-- `rejection`: FIPS 203 ML-KEM.Decaps on the client's key of a ciphertext that does not
re-encrypt returns J(z || c) (section 6.3's implicit rejection), the one output that depends on z,
the second half of the client's seed. -/
def checkRejection (r : Run) (s : Line) : Eval Unit := do
  let g ← groupNamed (← liftE (s.fields.str "group"))
  let P ← need s!"{g.traceName}'s ML-KEM parameters" g.parts.mlkem
  let key ← clientKeyOf r.steps g
  let ct ← liftE (s.fields.hex "ciphertext")
  let shared ← liftE (s.fields.hex "shared")
  let got := do
    let (_, dk) ← mlkemKeyGen P key.mlkemSeed
    XwingMlkem.Spec.MlKem.Decaps P dk.toList ct.toList
  checkOpt s!"rejection.{g.traceName}" shared (got.map ofList)

end Tls.Vectors
