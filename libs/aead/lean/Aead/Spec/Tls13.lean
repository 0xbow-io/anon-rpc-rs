import Aead.Spec.Rfc5116

/-!
# TLS 1.3 record protection (RFC 8446 sections 5.2 and 5.3)

The per-record nonce (section 5.3), the additional data (section 5.2), and the protection and
deprotection of one record under the three AEAD cipher suites (Appendix B.4). The traffic keys and
IVs come from the key schedule (section 7.3), which is outside this package. Parsing the content
type and padding out of a deprotected `TLSInnerPlaintext` (section 5.4) belongs to the record
layer, so `deprotect` returns the whole decrypted `TLSInnerPlaintext`.
-/

namespace Aead.Spec.Tls13

open Aead.Spec

/-- Appendix B.4's AEAD cipher suites with an AEAD in this package. -/
inductive CipherSuite where
  /-- `TLS_AES_128_GCM_SHA256 {0x13,0x01}`: AEAD_AES_128_GCM. -/
  | aes128GcmSha256
  /-- `TLS_AES_256_GCM_SHA384 {0x13,0x02}`: AEAD_AES_256_GCM. -/
  | aes256GcmSha384
  /-- `TLS_CHACHA20_POLY1305_SHA256 {0x13,0x03}`: AEAD_CHACHA20_POLY1305. -/
  | chacha20Poly1305Sha256

/-- The suite's AEAD algorithm (Appendix B.4, RFC 5116 sections 5.1 and 5.2, RFC 8439
section 2.8). -/
def CipherSuite.aead : CipherSuite → Rfc5116.Algorithm
  | .aes128GcmSha256 => Rfc5116.aes128Gcm
  | .aes256GcmSha384 => Rfc5116.aes256Gcm
  | .chacha20Poly1305Sha256 => Rfc5116.chacha20Poly1305

/-- Section 5.3: "`iv_length` is set to the larger of 8 bytes and `N_MIN` for the AEAD
algorithm"; 12 for all three suites. -/
def ivLength (alg : Rfc5116.Algorithm) : Nat := max 8 alg.nMin

/-- Section 5.3's per-record nonce: the 64-bit record sequence number "encoded in network byte
order and padded to the left with zeros to `iv_length`", XORed with the static
`client_write_iv` or `server_write_iv`. The IV is `iv_length` octets. -/
def perRecordNonce (iv : ByteArray) (seq : UInt64) : ByteArray :=
  xorBytes (zeros (iv.size - 8) ++ numToBeBytes seq.toNat 8) iv

/-- Section 5.2's `TLSInnerPlaintext`: `content`, the `ContentType` octet, then
`length_of_padding` zero octets. -/
def innerPlaintext (content : ByteArray) (type : UInt8) (paddingLength : Nat) : ByteArray :=
  content.push type ++ zeros paddingLength

/-- Section 5.2's `additional_data = TLSCiphertext.opaque_type || legacy_record_version ||
TLSCiphertext.length`: `23`, `0x0303`, and the length as a `uint16`. It is also the record
header. -/
def additionalData (length : Nat) : ByteArray :=
  ⟨#[23, 0x03, 0x03, UInt8.ofNat (length / 256), UInt8.ofNat length]⟩

/-- Section 5.2's limit on `TLSCiphertext.length`: `2^14 + 256` octets. -/
def maxCiphertextLength : Nat := 2 ^ 14 + 256

/-- Section 5.4's limit on the encoded `TLSInnerPlaintext`: `2^14 + 1` octets. -/
def maxInnerPlaintextLength : Nat := 2 ^ 14 + 1

/-- Section 5.2's record protection: the `TLSCiphertext` (header, then `encrypted_record`) for an
encoded `TLSInnerPlaintext` under `write_key` and `write_iv` with sequence number `seq`:
`AEADEncrypted = AEAD-Encrypt(write_key, nonce, additional_data, plaintext)`. `length` is the
inner plaintext's length plus the AEAD's expansion, its tag. `none` when the inner plaintext is
longer than section 5.4 allows or the IV is not `iv_length` octets. -/
def protect (suite : CipherSuite) (writeKey writeIv : ByteArray) (seq : UInt64)
    (inner : ByteArray) : Option ByteArray := do
  let alg := suite.aead
  if writeIv.size ≠ ivLength alg ∨ maxInnerPlaintextLength < inner.size then none
  let header := additionalData (inner.size + alg.tagLen)
  let encrypted ← alg.encrypt writeKey (perRecordNonce writeIv seq) header inner
  pure (header ++ encrypted)

/-- Section 5.2's record deprotection: the `TLSInnerPlaintext` of a `TLSCiphertext`, `plaintext of
encrypted_record = AEAD-Decrypt(peer_write_key, nonce, additional_data, AEADEncrypted)`. `none`
when the header is not `23`, `0x0303` and the length of the rest, the length exceeds
`2^14 + 256` (section 5.2's "record_overflow"), or the AEAD fails ("bad_record_mac"). -/
def deprotect (suite : CipherSuite) (peerWriteKey peerWriteIv : ByteArray) (seq : UInt64)
    (record : ByteArray) : Option ByteArray := do
  let alg := suite.aead
  if peerWriteIv.size ≠ ivLength alg ∨ record.size < 5 then none
  let length := record.size - 5
  if maxCiphertextLength < length then none
  let header := slice record 0 5
  if header.data ≠ (additionalData length).data then none
  alg.decrypt peerWriteKey (perRecordNonce peerWriteIv seq) header (slice record 5 record.size)

end Aead.Spec.Tls13
