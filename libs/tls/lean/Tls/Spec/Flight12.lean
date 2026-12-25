import Tls.Spec.Tls12
import Tls.Spec.Hello12
import Tls.Spec.Messages

/-!
# The TLS 1.2 client's flight and the server's Finished (RFC 5246, RFC 7627, RFC 8422)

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

end Tls.Spec.Tls12
