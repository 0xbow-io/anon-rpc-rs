import Tls.Spec.Hello12
import Tls.Spec.Client

/-!
# The TLS 1.2 ServerKeyExchange and the ECDHE agreement (RFC 5246 section 7.4.3, RFC 8422)

For an ECDHE suite the server follows its Certificate (and CertificateStatus) with RFC 8422
section 5.4's ServerKeyExchange: its `ServerECDHParams`, a named curve and the server's point,
signed under the certified key over "ClientHello.random + ServerHello.random +
ServerKeyExchange.params". The client checks the group, authenticates the chain, checks the
signature's algorithm and the signature, then agrees on the premaster secret (RFC 8422 section
5.10) with its own ephemeral key.
-/

namespace Tls.Spec.Tls12

open Reader

/-- RFC 8422 section 5.4's `ECCurveType`: `named_curve` (3), "The value named_curve indicates
that a named curve is used", the only type the section keeps. -/
def namedCurve : Nat := 3

/-- A ServerKeyExchange for ECDHE as received: `params` is the octets of its `ServerECDHParams`,
which the signature covers. -/
structure ServerKeyExchange where
  params : ByteArray
  group : Nat
  point : ByteArray
  scheme : Nat
  signature : ByteArray

/-- RFC 8422 section 5.4's body: `ServerECDHParams` (`ECParameters`, a `named_curve` and its
`NamedCurve`, then the `ECPoint`, `opaque point <1..2^8-1>`), then RFC 5246 section 4.7's
digitally-signed element, `SignatureAndHashAlgorithm algorithm` and
`opaque signature<0..2^16-1>`. Another curve type is a parameter out of range
(`illegal_parameter`). -/
def decodeServerKeyExchangeBody : Reader ServerKeyExchange := do
  let curveType ← lift Decoder.u8
  if curveType ≠ namedCurve then fail .illegalParameter
  let group ← lift Decoder.u16
  let point ← lift (Decoder.vector 1 255)
  let c ← get
  let scheme ← lift Decoder.u16
  let signature ← lift (Decoder.vector 0 (2 ^ 16 - 1))
  pure { params := c.buf.extract 0 c.pos, group, point, scheme, signature }

/-- Who signs a suite's ServerKeyExchange: `ECDHE_ECDSA` or `ECDHE_RSA` (RFC 8422 section 2). -/
inductive Signer where
  | ecdsa | rsa
  deriving DecidableEq, Repr

/-- The signer of each suite the client offers: the three `ECDHE_ECDSA` suites,
`0xC02B`, `0xC02C` and `0xCCA9`, sign with ECDSA (or EdDSA, RFC 8422 section 2); the others
with RSA. -/
def suiteSigner (suite : Nat) : Signer :=
  if suite = 0xC02B ∨ suite = 0xC02C ∨ suite = 0xCCA9 then .ecdsa else .rsa

/-- The signer of a `SignatureScheme` code: the ECDSA and Ed25519 schemes for `ECDHE_ECDSA`, the
`rsa_pkcs1` and `rsa_pss_rsae` schemes for `ECDHE_RSA`, none for any other. -/
def schemeSigner : Nat → Option Signer
  | 0x0403 | 0x0503 | 0x0807 => some .ecdsa
  | 0x0401 | 0x0501 | 0x0601 | 0x0804 | 0x0805 | 0x0806 => some .rsa
  | _ => none

/-- The schemes a TLS 1.2 ServerKeyExchange may use under each kind of key: RFC 5246 section
7.4.3, "the hash and signature algorithms MUST be compatible with the key in the server's
end-entity certificate". Unlike section 4.3.3 of RFC 9846, the ECDSA schemes name a hash and not a
curve, so either applies to either curve; the RSA schemes take an `rsaEncryption` key. -/
def _root_.Tls.Spec.KeyKind.schemes12 : KeyKind → List Nat
  | .p256 | .p384 => [0x0403, 0x0503]
  | .ed25519 => [0x0807]
  | .rsa => [0x0401, 0x0501, 0x0601, 0x0804, 0x0805, 0x0806]
  | _ => []

/-- The ServerKeyExchange message `msg`, its four-byte header framed, for the suite `suite`, the
groups `groups` and schemes `schemes` the ClientHello offered, the server's `chain`, and the two
randoms. RFC 8422 section 5.4: the server "MUST respect the client's choice of elliptic curves",
so a group the client did not offer is `illegal_parameter`, as is a hybrid group, which TLS 1.2
does not define. The chain is then authenticated. RFC 5246 section 7.4.3: "the signature
algorithm and hash algorithm MUST be a pair listed in that extension", here also of the suite's
signer and compatible with the key (`illegal_parameter`); a signature that does not verify over
`client_random`, `server_random` and the params is `decrypt_error`, "being unable to correctly
verify a signature" (RFC 5246 section 7.2.2). The result is the group and the server's point. -/
def checkServerKeyExchange {K : Type} (auth : Authentication K) (groups schemes : List Nat)
    (suite : Nat) (chain : List ByteArray) (clientRandom serverRandom msg : ByteArray) :
    Except AlertDescription (NamedGroup × ByteArray) := do
  ensure (4 ≤ msg.size) .unexpectedMessage
  let ske ← run decodeServerKeyExchangeBody (msg.extract 4 msg.size)
  let some g := NamedGroup.ofCode? ske.group | throw .illegalParameter
  ensure (groups.contains ske.group && g.parts.mlkem.isNone) .illegalParameter
  let k ← auth.authenticate chain
  ensure (schemes.contains ske.scheme && schemeSigner ske.scheme == some (suiteSigner suite))
    .illegalParameter
  ensure ((auth.kind k).schemes12.contains ske.scheme) .illegalParameter
  ensure (auth.verify k ske.scheme (clientRandom ++ serverRandom ++ ske.params) ske.signature)
    .decryptError
  pure (g, ske.point)

/-- RFC 8422 section 5.10's agreement with the server's `point` under the client's ephemeral
`key` for the group `g`: the client's public value, which its ClientKeyExchange carries, and the
premaster secret, "the x-coordinate of the ECDH shared secret elliptic curve point", or X25519's
output, which section 5.11 has the client refuse when it is all zeroes. -/
def agree12 (g : NamedGroup) (key : ClientKey) (point : ByteArray) :
    Except AlertDescription (ByteArray × ByteArray) := do
  let some pub := clientShare g key | throw .internalError
  let pre ← clientSharedSecret g key point
  pure (pub, pre)

/-! ## The server's CertificateRequest (RFC 5246 section 7.4.4) -/

/-- Section 7.4.4's `opaque DistinguishedName<1..2^16-1>`. -/
def decodeDistinguishedName : Decoder ByteArray := Decoder.vector 1 (2 ^ 16 - 1)

/-- Section 7.4.4's body:
`ClientCertificateType certificate_types<1..2^8-1>` (each a `uint8`, any value),
`SignatureAndHashAlgorithm supported_signature_algorithms<2..2^16-2>` (each two octets), and
`DistinguishedName certificate_authorities<0..2^16-1>`. Any field out of its syntax is a
`decode_error` (section 7.2.2). -/
def decodeCertificateRequest12 : Decoder Unit := do
  let _ ← Decoder.vector 1 (2 ^ 8 - 1)
  let _ ← Decoder.u16Vector 2 (2 ^ 16 - 2)
  let _ ← Decoder.vectorOf 0 (2 ^ 16 - 1) decodeDistinguishedName
  pure ()

/-- The CertificateRequest `msg`, its four-byte header framed: nothing in it changes the client's
state but that the server asked for a certificate, to which the client answers with an empty
Certificate (section 7.4.6). -/
def onCertificateRequest12 (msg : ByteArray) : Except AlertDescription Unit := do
  ensure (4 ≤ msg.size) .unexpectedMessage
  match Decoder.run decodeCertificateRequest12 (msg.extract 4 msg.size) with
  | .ok () => pure ()
  | .error e => throw e.alert

/-- Section 7.4.4's three fields, the last read as the octets of its vector. -/
def certificateRequestFields : Decoder ByteArray := do
  let _ ← Decoder.vector 1 (2 ^ 8 - 1)
  let _ ← Decoder.u16Vector 2 (2 ^ 16 - 2)
  Decoder.vector 0 (2 ^ 16 - 1)

/-- A CertificateRequest body whose one defect is inside `certificate_authorities`: its three
fields frame the body, but the octets of the third are not a list of `DistinguishedName`. -/
def CaListMalformed (b : ByteArray) : Prop :=
  ∃ cas de, Decoder.run certificateRequestFields b = .ok cas ∧
    Decoder.run (Decoder.many decodeDistinguishedName) cas = .error de

/-- One `DistinguishedName` of length zero, below its floor. -/
example : CaListMalformed ⟨#[1, 1, 0, 2, 4, 3, 0, 2, 0, 0]⟩ := ⟨_, _, rfl, rfl⟩

/-- A `DistinguishedName` whose length is cut short. -/
example : CaListMalformed ⟨#[1, 1, 0, 2, 4, 3, 0, 1, 0]⟩ := ⟨_, _, rfl, rfl⟩

/-- A well-formed body: one certificate type, one algorithm, one name of one octet. -/
example : Decoder.run decodeCertificateRequest12 ⟨#[1, 1, 0, 2, 4, 3, 0, 3, 0, 1, 0x30]⟩ =
    .ok () := rfl

end Tls.Spec.Tls12
