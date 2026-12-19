import Tls.Vectors.Trace

/-!
# Trace steps: PSK binder, resumption, key pairs, messages, records, and the whole connection
-/

namespace Tls.Vectors

open Tls.Spec
open Sha2.Spec

/-- `binder`: Truncate(ClientHello) (section 4.3.11.2), the binder hash, the binder key (section
7.1, "res binder"), the finished key and HMAC as printed, and the binder in the ClientHello. -/
def checkBinder (r : Run) (s : Line) : Eval Unit := do
  let H := r.H
  let prefix_ ← liftE (s.fields.hex "prefix")
  let binderHash ← liftE (s.fields.hex "binder_hash")
  let prk ← liftE (s.fields.hex "prk")
  let hash ← liftE (s.fields.hex "hash")
  let info ← liftE (s.fields.hex "info")
  let expanded ← liftE (s.fields.hex "expanded")
  let finished ← liftE (s.fields.hex "finished")
  let chIdx := r.pos.serverHello - 1
  checkOpt "binder.truncate" prefix_ (truncateClientHello r.T[chIdx]! r.clientHello)
  let msgs := r.T.take chIdx ++ [prefix_]
  checkBytes "binder.transcript-hash" (transcriptHash H msgs) binderHash
  checkOpt "binder.binder-key" prk (binderKey H r.sched.early .resumption)
  checkOpt "hkdf-label.finished" info (hkdfLabel H.L (ascii "finished") hash).toOption
  checkOpt "expand.finished" expanded (Sha2.Spec.Hkdf.expand H prk info H.L)
  checkBytes "binder.hmac" (hmac H expanded binderHash) finished
  checkOpt "binder.psk-binder" finished (pskBinder H r.sched.binderKey msgs)
  match findExtension ExtensionType.preSharedKey r.clientHello.extensions with
  | some (.preSharedKeyClient _ (b :: _)) => checkBytes "binder.client-hello" finished b
  | _ => check "binder.client-hello" false "the ClientHello offers no binder"

/-- `resumption`: the PSK of a ticket (section 4.7.1) as printed, and from the resumption master
secret and the NewSessionTicket's nonce end to end. -/
def checkResumption (r : Run) (s : Line) : Eval Unit := do
  let H := r.H
  let prk ← liftE (s.fields.hex "prk")
  let hash ← liftE (s.fields.hex "hash")
  let info ← liftE (s.fields.hex "info")
  let expanded ← liftE (s.fields.hex "expanded")
  checkOpt "hkdf-label.resumption" info (hkdfLabel H.L (ascii "resumption") hash).toOption
  checkOpt "expand.resumption" expanded (Sha2.Spec.Hkdf.expand H prk info H.L)
  checkBytes "resumption.secret" r.sched.resumptionMaster prk
  let tickets := ofType HandshakeType.newSessionTicket (r.flow.messages.map (·.2))
  let t ← need "a NewSessionTicket" tickets.head?
  let nst ← needE "NewSessionTicket" (decodeMessage HandshakeType.newSessionTicket
    decodeNewSessionTicketBody t)
  checkBytes "resumption.ticket-nonce" nst.ticketNonce hash
  let psk ← need "the resumption PSK" (resumptionPsk H r.sched.resumptionMaster nst.ticketNonce)
  checkBytes "resumption.psk" psk expanded

/-- `keypair`: the client's key share from its private key and, for a hybrid, its ML-KEM seed
(RFC 9846 section 4.3.8.2, RFC 10024 section 4.1), in the ClientHello's key_share; or the
server's key share and shared secret from its private key, its ML-KEM randomness and the client's
share (section 7.4, RFC 10024 sections 4.2 and 4.3), in the ServerHello, with the shared secret
equal to the client's. -/
def checkKeypair (r : Run) (s : Line) : Eval Unit := do
  let g ← groupNamed (← liftE (s.fields.str "group"))
  let priv ← liftE (s.fields.hex "private")
  let pub ← liftE (s.fields.hex "public")
  let name := s!"keypair.{g.traceName}"
  if s.fields.lookup "side" = some "server" then
    let key : ServerKey := { ecdh := priv, mlkemRandomness := ← hexOrEmpty s "randomness" }
    let offered := match findExtension ExtensionType.keyShare r.clientHello.extensions with
      | some (.keyShareClient es) => es.find? (·.group = g.code)
      | _ => none
    let entry ← need s!"the ClientHello's {g.traceName} share" offered
    match serverKeyExchange g key entry.keyExchange with
    | .ok (share, ss) =>
      checkBytes s!"{name}.server-share" pub share
      checkOpt s!"{name}.shared-secret" ss r.ecdhe
    | .error e => check s!"{name}.server-share" false s!"{repr e}"
    let answered := match findExtension ExtensionType.keyShare r.serverHello.extensions with
      | some (.keyShareServer e) => e.group = g.code && bytesEq e.keyExchange pub
      | _ => false
    check s!"{name}.server-hello" answered s!"the ServerHello does not carry {toHex pub}"
  else
    checkOpt s!"{name}.client-share" pub
      (clientShare g { ecdh := priv, mlkemSeed := ← hexOrEmpty s "seed" })
    let shares : List KeyShareEntry := r.T.filterMap fun m =>
      match decodeMessage HandshakeType.clientHello decodeClientHelloBody m with
      | .ok ch => match findExtension ExtensionType.keyShare ch.extensions with
        | some (.keyShareClient es) => es.find? (·.group = g.code)
        | _ => none
      | .error _ => none
    check s!"{name}.client-hello" (shares.any (fun e => bytesEq e.keyExchange pub))
      s!"no ClientHello key share of group {g.code} carries {toHex pub}"

/-- `construct`: the message decodes and encodes back to the same bytes (section 4), and it is a
message the trace's records carry, or, for a ClientHello with PSK binders, the Truncate(ClientHello)
of one (section 4.3.11.2: RFC 8448 prints the partial ClientHello the binder covers). -/
def checkConstruct (r : Run) (s : Line) : Eval Unit := do
  let msg ← liftE (s.fields.hex "msg")
  let all := r.flow.messages.map (·.2)
  if all.any (bytesEq msg) then
    match roundTrip r.H.L msg with
    | .ok b => checkBytes "codec.round-trip" msg b
    | .error e => check "codec.round-trip" false e
    check "construct.in-records" true
  else
    let full := all.find? fun m =>
      m.size > msg.size && bytesEq (m.extract 0 msg.size) msg
    match full with
    | some m =>
      let ch ← needE "ClientHello" (decodeMessage HandshakeType.clientHello decodeClientHelloBody m)
      checkOpt "construct.truncated-client-hello" msg (truncateClientHello m ch)
      match roundTrip r.H.L m with
      | .ok b => checkBytes "codec.round-trip" m b
      | .error e => check "codec.round-trip" false e
    | none => check "construct.in-records" false s!"{toHex msg} is in no record"

/-- `record`: a plaintext record's framing (section 5.1), or a protected record's header, which
is its additional data (section 5.2), and its length (content, type byte and tag; the traces pad
no record). `checkProtection` checks the protected bytes. A change_cipher_spec record is section 5's compatibility record. An alert's payload
is section 6's close_notify. -/
def checkRecord (r : Run) (s : Line) : Eval Unit := do
  let payload ← liftE (s.fields.hex "payload")
  let content ← liftE (s.fields.str "content")
  let some record ← liftE (s.fields.hex? "record") | pure ()
  let rec_ ← needE "record" (Decoder.run decodeRecord record)
  if rec_.type = ContentType.applicationData.code then
    checkBytes "record.additional-data" (Aead.Spec.Tls13.additionalData rec_.fragment.size) (record.extract 0 5)
    checkEq "record.length" (payload.size + 1 + r.suite.tagLength) rec_.fragment.size
    check "record.ciphertext-limit" (rec_.fragment.size ≤ Aead.Spec.Tls13.maxCiphertextLength)
  else if content = "change_cipher_spec" then
    checkBytes "record.change-cipher-spec" (encodeRecord 20 legacyRecordVersion (u8 1)) record
    checkBytes "record.change-cipher-spec.payload" rec_.fragment payload
    check "record.change-cipher-spec.dropped"
      (match acceptChangeCipherSpec true rec_ with | .ok true => true | _ => false)
  else
    checkBytes "record.plaintext" (encodeRecord 22 rec_.version payload) record
    check "record.plaintext.type"
      (match checkPlaintextRecord rec_ with | .ok .handshake => true | _ => false)
    check "record.plaintext.version" (rec_.version = 0x0301 || rec_.version = 0x0303)
  if content = "alert" then
    checkBytes "alert.close-notify" (encodeAlert .closeNotify) payload

/-- The client's checks of the server's first flight (sections 4.2.3, 4.2.4, 4.3, 4.4.1) and the
appendix A.1 state machine over the connection. -/
def checkClientView (r : Run) (steps : List Line) : Eval Unit := do
  let chs := ofType HandshakeType.clientHello r.T
  let hrr := r.T.find? isHelloRetryRequest
  let ok {ε α : Type} (e : Except ε α) : Bool := match e with | .ok _ => true | .error _ => false
  let retry ← match hrr, chs.head? with
    | some m, some ch1m => do
      let ch1 ← needE "ClientHello1" (decodeMessage HandshakeType.clientHello
        decodeClientHelloBody ch1m)
      let h ← needE "HelloRetryRequest" (decodeMessage HandshakeType.serverHello
        decodeServerHelloBody m)
      let res := checkHelloRetryRequest (Offer.ofClientHello ch1) h
      check "client.hello-retry-request" (ok res) s!"{repr (res.map (fun _ => ()))}"
      pure res.toOption
    | _, _ => pure none
  let offer := Offer.ofClientHello r.clientHello
  let sel := checkServerHello offer retry r.serverHello
  check "client.server-hello" (ok sel) s!"{repr (sel.map (fun _ => ()))}"
  let ee ← needE "EncryptedExtensions" (decodeMessage HandshakeType.encryptedExtensions
    decodeEncryptedExtensionsBody r.T[r.pos.serverHello + 1]!)
  let eeRes := checkEncryptedExtensions offer (sel.toOption.bind (·.selectedPsk)) ee
  check "client.encrypted-extensions" (ok eeRes) s!"{repr eeRes}"
  let serverAppData := (steps.filter fun s => s.action = "record" ∧
    s.fields.lookup "side" = some "server" ∧
    s.fields.lookup "content" = some "application_data").length
  let pha := r.clientHello.extensions.any (·.type = ExtensionType.postHandshakeAuth)
  let res := runEvents pha (clientEvents r.flow serverAppData)
  check "client.state-machine" (match res with | .ok .connected => true | _ => false)
    s!"{repr res}"

/-- A sender's traffic secret (section 7.1): early data's, the handshake's, or the `n`th
application traffic secret (section 7.2). -/
inductive Phase where
  | early
  | handshake
  | application (n : Nat)

/-- The secret of `client`'s phase `p`. -/
def Phase.secret (r : Run) (client : Bool) : Phase → Option ByteArray
  | .early => some r.sched.clientEarlyTraffic
  | .handshake =>
    some (if client then r.sched.clientHandshakeTraffic else r.sched.serverHandshakeTraffic)
  | .application n => applicationTrafficSecretN r.H
    (if client then r.sched.clientApplicationTraffic0 else r.sched.serverApplicationTraffic0) n

/-- The sender's phase after it sends handshake message `m` under phase `p`: its Finished starts
the application traffic secret (sections 4.5.3 and 7.3), EndOfEarlyData the handshake traffic
secret (section 4.6), and a KeyUpdate the next generation (section 4.7.3: "after sending a
KeyUpdate message, the sender SHALL send all its traffic using the next generation of keys"). -/
def Phase.after (p : Phase) (m : ByteArray) : Phase :=
  if m.size = 0 then p
  else if m[0]!.toNat = HandshakeType.finished then .application 0
  else if m[0]!.toNat = HandshakeType.endOfEarlyData then .handshake
  else if m[0]!.toNat = HandshakeType.keyUpdate then
    match p with
    | .application n => .application (n + 1)
    | q => q
  else p

/-- The content type a `record` step names. -/
def contentTypeOf (s : String) : Option ContentType :=
  if s = "handshake" then some .handshake
  else if s = "alert" then some .alert
  else if s = "application_data" then some .applicationData
  else if s = "change_cipher_spec" then some .changeCipherSpec
  else none

/-- Every protected record, in order, under its sender's traffic keys and sequence number
(sections 5.2, 5.3 and 7.3): it deprotects to the step's content type and payload, and protecting
that payload without padding gives the record's bytes. The client starts under the early traffic
secret when its first ClientHello offers early data (section 4.3.10), else under the handshake
traffic secret; the server starts under the handshake traffic secret. A new secret restarts the
sequence number at zero (section 5.3). -/
def checkProtection (r : Run) (steps : List Line) : Eval Unit := do
  let ch1 ← need "the first ClientHello" (ofType HandshakeType.clientHello r.T).head?
  let ch1 ← needE "ClientHello" (decodeMessage HandshakeType.clientHello decodeClientHelloBody ch1)
  let early := ch1.extensions.any (·.type = ExtensionType.earlyData)
  let mut client : Phase × Nat := (if early then .early else .handshake, 0)
  let mut server : Phase × Nat := (.handshake, 0)
  for s in steps do
    if s.action ≠ "record" then continue
    let some record ← liftE (s.fields.hex? "record") | continue
    let rec_ ← needE "record" (Decoder.run decodeRecord record)
    if rec_.type ≠ ContentType.applicationData.code then continue
    let isClient := s.fields.lookup "side" = some "client"
    let (phase, seq) := if isClient then client else server
    let payload ← liftE (s.fields.hex "payload")
    let t ← need "the record's content type" (contentTypeOf (← liftE (s.fields.str "content")))
    let secret ← need "the traffic secret" (phase.secret r isClient)
    let keys ← need "the traffic keys" (trafficKeys r.suite secret)
    let name := s!"record.line-{s.number}"
    match deprotectRecord r.suite keys.key keys.iv seq rec_ with
    | .ok (t', content) =>
      check s!"{name}.deprotect.type" (t' = t) s!"{repr t'}"
      checkBytes s!"{name}.deprotect" payload content
    | .error e => check s!"{name}.deprotect" false s!"{repr e}"
    checkOpt s!"{name}.protect" record (protectRecord r.suite keys.key keys.iv seq t payload 0)
    let msgs := if t = .handshake then (splitHandshakes payload).toOption.getD [] else []
    let next := msgs.foldl Phase.after phase
    let state := (next, if msgs.any (fun m => m.size > 0 && (m[0]!.toNat = HandshakeType.finished ||
        m[0]!.toNat = HandshakeType.endOfEarlyData || m[0]!.toNat = HandshakeType.keyUpdate))
      then 0 else seq + 1)
    if isClient then client := state else server := state

end Tls.Vectors
