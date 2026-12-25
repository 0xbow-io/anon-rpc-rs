import Tls.Spec.Tls12
import Tls.Spec.Hello12
import Tls.Spec.Messages

/-!
# The TLS 1.2 server's Certificate and CertificateStatus, the client's flight and the server's Finished (RFC 5246, RFC 6066, RFC 7627, RFC 8422)

After ServerHelloDone the client sends, in order, an empty Certificate if the server asked for
one, its ClientKeyExchange, ChangeCipherSpec and its Finished; it then reads the server's
ChangeCipherSpec and Finished. The transcript here is RFC 5246 section 7.4.9's
`handshake_messages`, "All of the data from all messages in this handshake (not including any
HelloRequest messages)", each message with its four-octet header.
-/

namespace Tls.Spec.Tls12

open Sha2.Spec

/-- A handshake message of type `t` (RFC 5246 section 7.4: one type octet, a 24-bit length, then
the body). -/
def handshake (t : Nat) (body : ByteArray) : ByteArray :=
  u8 t ++ u24 body.size ++ body

/-- RFC 5246 section 7.4.6: "If no suitable certificate is available, the client MUST send a
certificate message containing no certificates." "That is, the certificate_list structure has a
length of zero." -/
def emptyCertificate : ByteArray :=
  handshake 11 (u24 0)

/-- RFC 8422 section 5.7's `ClientECDiffieHellmanPublic`, `struct { ECPoint ecdh_Yc; }`, with
section 5.4's `struct { opaque point <1..2^8-1>; } ECPoint`: handshake type 16
(`client_key_exchange`) around one length octet and the client's point. -/
def clientKeyExchange (point : ByteArray) : ByteArray :=
  handshake 16 (u8 point.size ++ point)

/-- RFC 5246 section 7.4.9's `struct { opaque verify_data[verify_data_length]; } Finished`,
handshake type 20. -/
def finishedMessage (verifyData : ByteArray) : ByteArray :=
  handshake 20 verifyData

/-- What the client derives and sends once ServerHelloDone arrives. -/
structure Flight where
  /-- The handshake messages before ChangeCipherSpec: the empty Certificate when requested, then
  ClientKeyExchange. -/
  beforeCcs : ByteArray
  /-- RFC 7627 section 4's session hash, `Hash(handshake_messages)` through ClientKeyExchange. -/
  sessionHash : ByteArray
  /-- The extended master secret. -/
  master : ByteArray
  /-- RFC 5246 section 6.3's key block, `keyLength` octets of it. -/
  keyBlock : ByteArray
  /-- The client's Finished message. -/
  finished : ByteArray

/-- The record keys RFC 5246 section 6.3 cuts from the key block, in order: `client_write_key`,
`server_write_key`, `client_write_IV`, `server_write_IV` (the MAC keys are empty for the AEAD
suites of RFC 5288 and RFC 7905), then the octets the client draws its explicit nonces from. -/
structure Keys12 where
  clientKey : ByteArray
  serverKey : ByteArray
  clientIv : ByteArray
  serverIv : ByteArray
  nonceBase : ByteArray

/-- The key block cut for keys of `keyLength` octets, fixed IVs of `ivLength` and an explicit
nonce base of `nonceLength`. -/
def splitKeyBlock (kb : ByteArray) (keyLength ivLength nonceLength : Nat) : Keys12 :=
  { clientKey := kb.extract 0 keyLength
    serverKey := kb.extract keyLength (2 * keyLength)
    clientIv := kb.extract (2 * keyLength) (2 * keyLength + ivLength)
    serverIv := kb.extract (2 * keyLength + ivLength) (2 * keyLength + 2 * ivLength)
    nonceBase := kb.extract (2 * keyLength + 2 * ivLength)
      (2 * keyLength + 2 * ivLength + nonceLength) }

/-- The client's flight after ServerHelloDone. `transcript` is every handshake message through
ServerHelloDone; `requested` says whether a CertificateRequest came; `point` is the client's
ECDHE public value and `preMaster` the shared secret. RFC 7627 section 4 derives the master secret
from the session hash; RFC 5246 section 6.3 expands it with `server_random + client_random`; the
Finished carries `PRF(master_secret, "client finished", Hash(handshake_messages))`, the messages
being those through ClientKeyExchange. -/
def clientFlight (H : HashFunction) (transcript : ByteArray) (requested : Bool)
    (point preMaster serverRandom clientRandom : ByteArray) (keyLength : Nat) : Flight :=
  let beforeCcs := (if requested then emptyCertificate else ByteArray.empty) ++
    clientKeyExchange point
  let sessionHash := H.hash (transcript ++ beforeCcs)
  let master := extendedMasterSecret H preMaster sessionHash
  { beforeCcs, sessionHash, master,
    keyBlock := keyBlock H master serverRandom clientRandom keyLength,
    finished := finishedMessage (verifyData H master "client finished" sessionHash) }

/-- The server's Finished is right when its `verify_data` is
`PRF(master_secret, "server finished", Hash(handshake_messages))`, the messages being those
"up to, but not including, this message": through the client's Finished. -/
def serverFinishedOk (H : HashFunction) (master transcript received : ByteArray) : Bool :=
  bytesEq received (verifyData H master "server finished" (H.hash transcript))

/-- The server's Finished handshake message `msg`, its four-byte header already framed: exactly
`verify_data_length` octets of `verify_data`, which must match `serverFinishedOk`. RFC 5246
section 7.2.2's `decrypt_error`: "A handshake cryptographic operation failed, including being
unable to correctly verify a signature or validate a Finished message." -/
def onServerFinished (H : HashFunction) (master transcript msg : ByteArray) :
    Except AlertDescription Unit := do
  ensure (4 ≤ msg.size) .unexpectedMessage
  let vd ← match Decoder.run (decodeFinishedBody verifyDataLength) (msg.extract 4 msg.size) with
    | .ok v => pure v
    | .error e => throw e.alert
  ensure (serverFinishedOk H master transcript vd) .decryptError

/-! ## The server's Certificate -/

/-- RFC 5246 section 7.4.2's Certificate body:

```
opaque ASN.1Cert<1..2^24-1>;

struct {
    ASN.1Cert certificate_list<0..2^24-1>;
} Certificate;
```
-/
def decodeCertificate12 : Decoder (List ByteArray) :=
  Decoder.vectorOf 0 (2 ^ 24 - 1) (Decoder.vector 1 (2 ^ 24 - 1))

/-- The server's Certificate message `msg`: its `certificate_list`, "a sequence (chain) of
certificates" (RFC 5246 section 7.4.2), end entity first. The ECDHE_ECDSA and ECDHE_RSA key
exchanges authenticate the server, so an empty list is refused. -/
def onCertificate12 (msg : ByteArray) : Except AlertDescription (List ByteArray) := do
  ensure (4 ≤ msg.size) .unexpectedMessage
  let chain ← match Decoder.run decodeCertificate12 (msg.extract 4 msg.size) with
    | .ok c => pure c
    | .error e => throw e.alert
  ensure (!chain.isEmpty) .decodeError
  pure chain

/-- One entry of the certificate list in TLS 1.3's form (RFC 9846 section 4.5.1): the
certificate, with an empty extension block. -/
def entry13 (c : ByteArray) : ByteArray := u24 c.size ++ c ++ u16 0

/-- The certificate list in TLS 1.3's form, with an empty request context and no extensions on any
entry: the form the client's certificate reader takes. -/
def form13 (chain : List ByteArray) : ByteArray :=
  u8 0 ++ u24 (concatAll (chain.map entry13)).size ++ concatAll (chain.map entry13)

/-! ## The server's CertificateStatus -/

/-- RFC 6066 section 8's CertificateStatus body: `status_type`, then for `ocsp(1)` the
`OCSPResponse`, `opaque OCSPResponse<1..2^24-1>`. `false` for any other `status_type`, which the
structure has no arm for. -/
def decodeCertificateStatus : Decoder Bool := do
  let t ← Decoder.u8
  if t = 1 then
    let _ ← Decoder.vector 1 (2 ^ 24 - 1)
    pure true
  else pure false

/-- The body's verdict: an OCSP response, or `decode_error`. -/
def certificateStatusBody (b : ByteArray) : Except AlertDescription Unit :=
  match Decoder.run decodeCertificateStatus b with
  | .ok true => pure ()
  | .ok false => throw .decodeError
  | .error e => throw e.alert

/-- The server's CertificateStatus message `msg`, which RFC 6066 section 8 has the server send
"immediately after the "Certificate" message" when it answers the client's status_request:
`pending` is whether it may come now. -/
def onCertificateStatus (pending : Bool) (msg : ByteArray) : Except AlertDescription Unit := do
  ensure pending .unexpectedMessage
  ensure (4 ≤ msg.size) .unexpectedMessage
  certificateStatusBody (msg.extract 4 msg.size)

end Tls.Spec.Tls12
