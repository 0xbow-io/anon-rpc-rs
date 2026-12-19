import Tls.Spec.Suite

/-!
# The transcript hash (RFC 9846 section 4.1)

`Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)` over handshake messages with their
type and length header, except that when the second message is a HelloRetryRequest the first
ClientHello is replaced by the synthetic `message_hash` message (section 4.1). A server_hello
message is a HelloRetryRequest when its Random is section 4.2.3's special value.
-/

namespace Tls.Spec

open Sha2.Spec

/-- Section 4.2.3: the HelloRetryRequest's Random, "the SHA-256 of "HelloRetryRequest"". -/
def helloRetryRequestRandom : ByteArray :=
  ⟨#[0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8, 0x91,
    0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E, 0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C]⟩

/-- Appendix B.3's `message_hash(254)`. -/
def messageHashType : Nat := 254

/-- Appendix B.3's `server_hello(2)`. -/
def serverHelloType : Nat := 2

/-- Section 4.2.3: "Upon receiving a message with type server_hello, implementations MUST first
examine the Random value and, if it matches this value, process it as described in
Section 4.2.4": a handshake message (type, `uint24` length, body) of type server_hello whose
Random, after the two-byte `legacy_version`, is `helloRetryRequestRandom`. -/
def isHelloRetryRequest (msg : ByteArray) : Bool :=
  msg.size ≥ 38 && msg[0]! == UInt8.ofNat serverHelloType &&
    bytesEq (msg.extract 6 38) helloRetryRequestRandom

/-- Section 4.1's synthetic message: `message_hash || 00 00 Hash.length || Hash(ClientHello1)`,
a handshake message of type `message_hash` whose `uint24` length is `Hash.length`. -/
def messageHash (H : HashFunction) (clientHello1 : ByteArray) : ByteArray :=
  u8 messageHashType ++ u24 H.L ++ H.hash clientHello1

/-- The messages section 4.1 hashes: `ClientHello1` replaced by `messageHash` when the next
message is a HelloRetryRequest, the list unchanged otherwise. -/
def transcriptMessages (H : HashFunction) : List ByteArray → List ByteArray
  | ch1 :: hrr :: rest =>
    if isHelloRetryRequest hrr then messageHash H ch1 :: hrr :: rest else ch1 :: hrr :: rest
  | ms => ms

/-- Section 4.1's `Transcript-Hash(M1, ..., Mn)`. -/
def transcriptHash (H : HashFunction) (messages : List ByteArray) : ByteArray :=
  H.hash (concatAll (transcriptMessages H messages))

end Tls.Spec
