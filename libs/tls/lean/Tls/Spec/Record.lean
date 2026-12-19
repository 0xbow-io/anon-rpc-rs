import Tls.Spec.Codec
import Tls.Spec.Suite

/-!
# The record layer (RFC 9846 sections 5.1 to 5.4)

`TLSPlaintext` framing (5.1), `TLSInnerPlaintext` with its content type and zero padding (5.2,
5.4), the additional data (5.2), the per-record nonce (5.3), and the length limits with their
alerts. The inner plaintext, the additional data, the per-record nonce and record protection are
`aead_lean`'s `Aead.Spec.Tls13`; this module adds the content types, the receiver's checks and the
alert each failure raises.
-/

namespace Tls.Spec

/-- Section 5.1's `ContentType`. -/
inductive ContentType where
  | invalid
  | changeCipherSpec
  | alert
  | handshake
  | applicationData
  deriving DecidableEq, Repr

namespace ContentType

/-- Section 5.1's codes. -/
def code : ContentType → Nat
  | .invalid => 0
  | .changeCipherSpec => 20
  | .alert => 21
  | .handshake => 22
  | .applicationData => 23

/-- The content type with code `c`, if TLS 1.3 defines it (section 5.1). -/
def ofCode? (c : Nat) : Option ContentType :=
  [ContentType.invalid, .changeCipherSpec, .alert, .handshake, .applicationData].find? (·.code = c)

end ContentType

/-- Section 5.1: "The length MUST NOT exceed 2^14 bytes", for `TLSPlaintext.length`. -/
def maxPlaintextLength : Nat := 2 ^ 14

/-- Section 5.1's `legacy_record_version` of every record but an initial ClientHello: 0x0303. -/
def legacyRecordVersion : Nat := 0x0303

/-- A record as read from the wire: section 5.1's `TLSPlaintext` or section 5.2's
`TLSCiphertext`, whose four fields have the same layout. `version` is ignored on receipt ("This
field is deprecated and MUST be ignored for all purposes"), except as part of a protected record's
additional data (Appendix E). -/
structure Record where
  type : Nat
  version : Nat
  fragment : ByteArray

/-- Section 5.1's record header and fragment: `type`, `legacy_record_version`, `uint16 length`,
`fragment`. -/
def encodeRecord (type version : Nat) (fragment : ByteArray) : ByteArray :=
  u8 type ++ u16 version ++ u16 fragment.size ++ fragment

/-- Reads one record, failing `decode_error` on a truncated header or fragment. The length limits
are the receiver's checks below. -/
def decodeRecord : Decoder Record := do
  let type ← Decoder.u8
  let version ← Decoder.u16
  let length ← Decoder.u16
  let fragment ← Decoder.take length
  pure { type, version, fragment }

/-- Section 5.1's receiver check on a `TLSPlaintext`: a length over `2^14` is `record_overflow`
("An endpoint that receives a record that exceeds this length MUST terminate the connection with
a "record_overflow" alert"), and section 5 makes an unknown record type `unexpected_message`. -/
def checkPlaintextRecord (r : Record) : Except AlertDescription ContentType := do
  if r.fragment.size > maxPlaintextLength then throw .recordOverflow
  match ContentType.ofCode? r.type with
  | some t => if t = .invalid then throw .unexpectedMessage else pure t
  | none => throw .unexpectedMessage

/-- The index of the last nonzero byte below `n`, scanning "from the end toward the beginning"
(section 5.4); the scan visits each byte once, so `n` bounds it. -/
def lastNonzero (b : ByteArray) : Nat → Option Nat
  | 0 => none
  | n + 1 => if b[n]! ≠ 0 then some n else lastNonzero b n

/-- Section 5.4's receiver: "the receiving implementation scans the field from the end toward the
beginning until it finds a non-zero octet. This non-zero octet is the content type of the
message." No nonzero octet is `unexpected_message` ("If a receiving implementation does not find
a non-zero octet in the cleartext, it MUST terminate the connection with an "unexpected_message"
alert"). A Handshake or Alert record with zero-length content is `unexpected_message` (section
5.4). Content over `2^14` bytes is `record_overflow` (section 6.2: "a record decrypted to a
TLSPlaintext record with more than 2^14 bytes"). A content type TLS 1.3 does not define is
`unexpected_message` (section 5). -/
def parseInnerPlaintext (inner : ByteArray) : Except AlertDescription (ContentType × ByteArray) := do
  let some i := lastNonzero inner inner.size | throw .unexpectedMessage
  let content := inner.extract 0 i
  if content.size > maxPlaintextLength then throw .recordOverflow
  let some t := ContentType.ofCode? inner[i]!.toNat | throw .unexpectedMessage
  if t = .invalid then throw .unexpectedMessage
  if (t = .handshake ∨ t = .alert) ∧ content.size = 0 then throw .unexpectedMessage
  pure (t, content)

/-- Section 5.3: a sequence number is 64 bits; "If a TLS implementation would need to wrap a
sequence number, it MUST either rekey (Section 4.7.3) or terminate the connection." -/
def maxSequenceNumber : Nat := 2 ^ 64 - 1

/-- Section 5.2's record protection of `content` of type `type` with `paddingLength` zeros under
`key`, `iv` and sequence number `seq`: the `TLSCiphertext` bytes. `none` when the inner plaintext
is over `2^14 + 1` bytes, the sequence number over 64 bits, or the AEAD refuses. -/
def protectRecord (suite : CipherSuite) (key iv : ByteArray) (seq : Nat) (type : ContentType)
    (content : ByteArray) (paddingLength : Nat) : Option ByteArray :=
  if seq > maxSequenceNumber then none
  else Aead.Spec.Tls13.protect suite.aeadSuite key iv (UInt64.ofNat seq)
    (Aead.Spec.Tls13.innerPlaintext content (UInt8.ofNat type.code) paddingLength)

/-- Section 5.2's deprotection of a received protected record: a length over `2^14 + 256` is
`record_overflow`; an outer type other than application_data is `unexpected_message` (section 5:
"If a TLS implementation receives an unexpected record type, it MUST terminate the connection with
an "unexpected_message" alert"); "If the decryption fails, the receiver MUST terminate the
connection with a "bad_record_mac" alert"; then section 5.4's scan.

The additional data is the received header, `TLSCiphertext.opaque_type || legacy_record_version
|| TLSCiphertext.length` (section 5.2), not `Aead.Spec.Tls13.additionalData`'s fixed 0x0303.
Appendix E: "The value of TLSCiphertext.legacy_record_version is included in the additional data
for deprotection but MAY otherwise be ignored", and section 5.1 makes the field one that "MUST be
ignored for all purposes". So a record authenticated under another version deprotects, and only a
header altered after protection fails, as `bad_record_mac` through the AEAD. -/
def deprotectRecord (suite : CipherSuite) (key iv : ByteArray) (seq : Nat) (r : Record) :
    Except AlertDescription (ContentType × ByteArray) := do
  if r.fragment.size > Aead.Spec.Tls13.maxCiphertextLength then throw .recordOverflow
  if r.type ≠ ContentType.applicationData.code then throw .unexpectedMessage
  if seq > maxSequenceNumber ∨ iv.size ≠ suite.ivLength then throw .badRecordMac
  let header := u8 r.type ++ u16 r.version ++ u16 r.fragment.size
  let some inner := suite.aead.decrypt key
      (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq)) header r.fragment
    | throw AlertDescription.badRecordMac
  parseInnerPlaintext inner

/-- Section 5: "An implementation may receive an unencrypted record of type change_cipher_spec
consisting of the single byte value 0x01 at any time after the first ClientHello message has been
sent or received and before the peer's Finished message has been received and MUST simply drop
it"; "An implementation which receives any other change_cipher_spec value or which receives a
protected change_cipher_spec record MUST abort the handshake with an "unexpected_message" alert",
and one received after the peer's Finished "MUST be treated as an unexpected record type". `true`
when the record is to be dropped. -/
def acceptChangeCipherSpec (beforePeerFinished : Bool) (r : Record) : Except AlertDescription Bool :=
  if r.type = ContentType.changeCipherSpec.code ∧ beforePeerFinished ∧ bytesEq r.fragment (u8 1)
  then pure true
  else throw .unexpectedMessage

end Tls.Spec
