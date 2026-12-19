import Tls.Vectors.Messages

/-!
# Handshake traces

A trace file is one connection, written as the steps RFC 8448 prints: key pairs, constructed
messages, sent records, and each HKDF-Extract, Derive-Secret, traffic-key, Finished, PSK-binder
and resumption computation with its inputs and output. The suite checks every step twice:

- **as printed**: the step's output from its printed inputs (`HkdfLabel` bytes, HKDF-Expand,
  HKDF-Extract, HMAC), so a transcription error in one primitive shows at that step;
- **end to end**: the step's inputs and output against the specification's own run of the whole
  connection, from the handshake messages the trace's records carry, the private keys of its key
  pairs and, for a resumption, the PSK an earlier trace's ticket yields. The schedule's (EC)DHE
  input is the specification's own shared secret from the client's private key and the server's
  key share.

Every protected record's header and length are checked; the AEAD output itself waits for the AEAD
specification (`Tls.Spec.Aead` is a parameter of record protection).
-/

namespace Tls.Vectors

open Tls.Spec
open Sha2.Spec

/-- What the specification computes for one connection. -/
structure Run where
  suite : CipherSuite
  H : HashFunction
  flow : Flow
  T : List ByteArray
  pos : Marks
  clientHello : ClientHello
  serverHello : ServerHello
  psk : Option ByteArray
  ecdhe : Option ByteArray
  sched : Schedule
  /-- The trace's steps. -/
  steps : List Line

/-- The handshake messages a trace's handshake records carry, with their sender. -/
def flowOf (steps : List Line) : Eval Flow := do
  let mut ms := #[]
  for s in steps do
    if s.action = "record" ∧ s.fields.lookup "content" = some "handshake" then
      let payload ← liftE (s.fields.hex "payload")
      let parts ← needE "handshake record payload" (splitHandshakes payload)
      let server := s.fields.lookup "side" == some "server"
      for p in parts do ms := ms.push (server, p)
  pure { messages := ms.toList }

/-- The name a trace gives a group: RFC 9846 section 4.3.7's and RFC 10024 section 3's. -/
def _root_.Tls.Spec.NamedGroup.traceName : NamedGroup → String
  | .secp256r1 => "secp256r1"
  | .secp384r1 => "secp384r1"
  | .x25519 => "x25519"
  | .x25519MLKEM768 => "X25519MLKEM768"
  | .secp256r1MLKEM768 => "SecP256r1MLKEM768"
  | .secp384r1MLKEM1024 => "SecP384r1MLKEM1024"

/-- The group a trace names. -/
def groupNamed (name : String) : Eval NamedGroup :=
  need s!"the group '{name}'" (NamedGroup.all.find? (·.traceName = name))

/-- The `keypair` step of `side` for group `g`. -/
def keypairOf (steps : List Line) (side : String) (g : NamedGroup) : Eval Line :=
  need s!"a {side} key pair for group {g.traceName}" (steps.find? fun s =>
    s.action = "keypair" ∧ s.fields.lookup "side" = some side ∧
      s.fields.lookup "group" = some g.traceName)

/-- A field's bytes, or empty when the step has no such field. -/
def hexOrEmpty (s : Line) (k : String) : Eval ByteArray := do
  pure ((← liftE (s.fields.hex? k)).getD ByteArray.empty)

/-- The client's private key share input for a group: its `keypair` step's private value and,
for a hybrid, its ML-KEM seed. -/
def clientKeyOf (steps : List Line) (g : NamedGroup) : Eval ClientKey := do
  let s ← keypairOf steps "client" g
  pure { ecdh := ← liftE (s.fields.hex "private"), mlkemSeed := ← hexOrEmpty s "seed" }

/-- The specification's run of the connection a trace records. `psks` are the tickets earlier
traces' NewSessionTicket messages carry, with the PSK each yields (section 4.7.1); a resumption
uses the one whose ticket is the identity the server selects (section 4.3.11). -/
def runOf (steps : List Line) (psks : List (ByteArray × ByteArray)) : Eval Run := do
  let flow ← flowOf steps
  let T := flow.transcript
  let mk ← need "the transcript's ServerHello and Finished" (marks T)
  let sh ← needE "ServerHello" (decodeMessage HandshakeType.serverHello decodeServerHelloBody
    T[mk.serverHello]!)
  let chMsg ← need "the ClientHello" (T[mk.serverHello - 1]?)
  let ch ← needE "ClientHello" (decodeMessage HandshakeType.clientHello decodeClientHelloBody chMsg)
  let suite ← need "the cipher suite" (CipherSuite.ofCode? sh.cipherSuite)
  let H := suite.hash
  let ecdhe ← match findExtension ExtensionType.keyShare sh.extensions with
    | some (.keyShareServer e) => do
      let g ← need "the named group" (NamedGroup.ofCode? e.group)
      let key ← clientKeyOf steps g
      pure (some (← needE "the shared secret" (clientSharedSecret g key e.keyExchange)))
    | _ => pure none
  let psk ← match findExtension ExtensionType.preSharedKey sh.extensions with
    | some (.preSharedKeyServer i) =>
      match findExtension ExtensionType.preSharedKey ch.extensions with
      | some (.preSharedKeyClient ids _) =>
        let id ← need "the selected identity" ids[i]?
        let (_, psk) ← need "a ticket with the selected identity"
          (psks.find? (fun (t, _) => bytesEq t id.identity))
        pure (some psk)
      | _ => throw "the server selects a PSK the ClientHello does not offer"
    | _ => pure none
  let sched ← need "the key schedule" (schedule {
    hash := H, psk, pskKind := .resumption, ecdhe
    clientHello := T.take mk.serverHello
    toServerHello := T.take (mk.serverHello + 1)
    toServerFinished := T.take (mk.serverFinished + 1)
    toClientFinished := T.take ((mk.clientFinished.getD mk.serverFinished) + 1) })
  let run : Run := {
    suite, H, flow, T, pos := mk, clientHello := ch, serverHello := sh, psk, ecdhe, sched, steps }
  pure run

/-- `"tls13_c_hs_traffic"` as the Label `"c hs traffic"`. -/
def labelOf (field : String) : String :=
  ((field.drop 6).replace "_" " ")

/-- The specification's base secret, transcript and output for a Derive-Secret label. `prk`
decides which "derived" step it is. -/
def deriveExpected (r : Run) (label : String) (prk : ByteArray) :
    Option (ByteArray × List ByteArray × ByteArray) :=
  let s := r.sched
  let toCh := r.T.take r.pos.serverHello
  let toSh := r.T.take (r.pos.serverHello + 1)
  let toSf := r.T.take (r.pos.serverFinished + 1)
  let toCf := r.T.take ((r.pos.clientFinished.getD r.pos.serverFinished) + 1)
  if label = "derived" then
    if bytesEq prk s.early then some (s.early, [], s.derivedFromEarly)
    else some (s.handshake, [], s.derivedFromHandshake)
  else if label = "c e traffic" then some (s.early, toCh, s.clientEarlyTraffic)
  else if label = "e exp master" then some (s.early, toCh, s.earlyExporterMaster)
  else if label = "c hs traffic" then some (s.handshake, toSh, s.clientHandshakeTraffic)
  else if label = "s hs traffic" then some (s.handshake, toSh, s.serverHandshakeTraffic)
  else if label = "c ap traffic" then some (s.master, toSf, s.clientApplicationTraffic0)
  else if label = "s ap traffic" then some (s.master, toSf, s.serverApplicationTraffic0)
  else if label = "exp master" then some (s.master, toSf, s.exporterMaster)
  else if label = "res master" then some (s.master, toCf, s.resumptionMaster)
  else none

/-- `extract`: HKDF-Extract as printed, and the early, handshake or master secret end to end. -/
def checkExtract (r : Run) (s : Line) : Eval Unit := do
  let H := r.H
  let saltField ← liftE (s.fields.str "salt")
  let salt ← if saltField = "0" then pure (zeros H.L) else liftE (s.fields.hex "salt")
  let ikm ← liftE (s.fields.hex "ikm")
  let secret ← liftE (s.fields.hex "secret")
  checkBytes "extract" secret (extract H salt ikm)
  let label ← liftE (s.fields.str "label")
  let (eSalt, eIkm, eSecret) ←
    if label = "early" then pure (zeros H.L, orZero H r.psk, r.sched.early)
    else if label = "handshake" then pure (r.sched.derivedFromEarly, orZero H r.ecdhe,
      r.sched.handshake)
    else if label = "master" then pure (r.sched.derivedFromHandshake, zeros H.L, r.sched.master)
    else throw s!"unknown extract label {label}"
  checkBytes s!"schedule.{label}.salt" eSalt salt
  checkBytes s!"schedule.{label}.ikm" eIkm ikm
  checkBytes s!"schedule.{label}.secret" eSecret secret

/-- `derive`: HkdfLabel and HKDF-Expand as printed; the base secret, transcript hash and output
end to end. -/
def checkDerive (r : Run) (s : Line) : Eval Unit := do
  let H := r.H
  let prk ← liftE (s.fields.hex "prk")
  let hash ← liftE (s.fields.hex "hash")
  let info ← liftE (s.fields.hex "info")
  let expanded ← liftE (s.fields.hex "expanded")
  let label := labelOf (← liftE (s.fields.str "label"))
  checkOpt "hkdf-label" info (hkdfLabel H.L (ascii label) hash).toOption
  checkOpt "expand-label" expanded (Sha2.Spec.Hkdf.expand H prk info H.L)
  let (base, msgs, out) ← need s!"the schedule's '{label}'" (deriveExpected r label prk)
  checkBytes s!"schedule.'{label}'.secret" base prk
  checkBytes s!"schedule.'{label}'.transcript-hash" (transcriptHash H msgs) hash
  checkBytes s!"schedule.'{label}'" out expanded
  checkOpt s!"derive-secret.'{label}'" expanded (deriveSecret H base label msgs)

/-- The traffic secret a `keys` step names: the sender's handshake, application or early
secret. -/
def trafficSecretOf (r : Run) (s : Line) : Eval ByteArray := do
  let side ← liftE (s.fields.str "side")
  let dir ← liftE (s.fields.str "direction")
  let purpose ← liftE (s.fields.str "purpose")
  let senderIsClient := (side = "client") = (dir = "write")
  if purpose = "handshake" then
    pure (if senderIsClient then r.sched.clientHandshakeTraffic else r.sched.serverHandshakeTraffic)
  else if purpose = "application" then
    pure (if senderIsClient then r.sched.clientApplicationTraffic0
      else r.sched.serverApplicationTraffic0)
  else if purpose = "early" then pure r.sched.clientEarlyTraffic
  else throw s!"unknown key purpose {purpose}"

/-- `keys`: the key and IV labels and expansions as printed (section 7.3), and the secret, key
and IV end to end. -/
def checkKeys (r : Run) (s : Line) : Eval Unit := do
  let H := r.H
  let prk ← liftE (s.fields.hex "prk")
  let keyInfo ← liftE (s.fields.hex "key_info")
  let key ← liftE (s.fields.hex "key")
  let ivInfo ← liftE (s.fields.hex "iv_info")
  let iv ← liftE (s.fields.hex "iv")
  checkOpt "hkdf-label.key" keyInfo (hkdfLabel r.suite.keyLength (ascii "key") ByteArray.empty).toOption
  checkOpt "expand.key" key (Sha2.Spec.Hkdf.expand H prk keyInfo r.suite.keyLength)
  checkOpt "hkdf-label.iv" ivInfo (hkdfLabel r.suite.ivLength (ascii "iv") ByteArray.empty).toOption
  checkOpt "expand.iv" iv (Sha2.Spec.Hkdf.expand H prk ivInfo r.suite.ivLength)
  let secret ← trafficSecretOf r s
  checkBytes "traffic-keys.secret" secret prk
  let tk ← need "the traffic keys" (trafficKeys r.suite secret)
  checkBytes "traffic-keys.key" tk.key key
  checkBytes "traffic-keys.iv" tk.iv iv

/-- `finished`: the finished key's label and expansion as printed (section 4.5.3), and the base
key, verify_data and Finished message end to end. -/
def checkFinishedStep (r : Run) (s : Line) : Eval Unit := do
  let H := r.H
  let prk ← liftE (s.fields.hex "prk")
  let hash ← liftE (s.fields.hex "hash")
  let info ← liftE (s.fields.hex "info")
  let expanded ← liftE (s.fields.hex "expanded")
  let finished ← liftE (s.fields.hex "finished")
  checkOpt "hkdf-label.finished" info (hkdfLabel H.L (ascii "finished") hash).toOption
  checkOpt "expand.finished" expanded (Sha2.Spec.Hkdf.expand H prk info H.L)
  let server := s.fields.lookup "side" == some "server"
  let base := if server then r.sched.serverHandshakeTraffic else r.sched.clientHandshakeTraffic
  let idx ← if server then pure r.pos.serverFinished
    else need "the client Finished" r.pos.clientFinished
  checkBytes "finished.base-key" base prk
  checkOpt "finished.finished-key" expanded (finishedKey H base)
  checkOpt "finished.verify-data" finished (verifyData H base (r.T.take idx))
  checkBytes "finished.message" (r.T[idx]!.extract 4 r.T[idx]!.size) finished
  let res := checkFinished H base (transcriptHash H (r.T.take idx)) finished
  check "finished.client-check" (match res with | .ok () => true | .error _ => false) s!"{repr res}"

end Tls.Vectors
