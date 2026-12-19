import Sha2.Spec.Hmac
import Sha2.Spec.Bytes
import Tls.Spec.Bytes
import Aead.Spec.Tls13

/-!
# Cipher suites (RFC 9846 appendix B.4, section 5.3)

The three TLS 1.3 cipher suites this client offers. Each names the AEAD of record protection and
the hash of HKDF and the transcript. The AEADs and their parameters are `aead_lean`'s
(`Aead.Spec.Tls13.CipherSuite.aead`), so the key, IV and tag lengths here are read from them.
-/

namespace Tls.Spec

open Sha2.Spec

/-- Appendix B.4's cipher suites with a hash and AEAD this client implements. -/
inductive CipherSuite where
  /-- `TLS_AES_128_GCM_SHA256 {0x13,0x01}`. -/
  | aes128GcmSha256
  /-- `TLS_AES_256_GCM_SHA384 {0x13,0x02}`. -/
  | aes256GcmSha384
  /-- `TLS_CHACHA20_POLY1305_SHA256 {0x13,0x03}`. -/
  | chacha20Poly1305Sha256
  deriving DecidableEq, Repr

namespace CipherSuite

/-- Appendix B.4's two-byte value, as the `uint16` it occupies on the wire. -/
def code : CipherSuite → Nat
  | .aes128GcmSha256 => 0x1301
  | .aes256GcmSha384 => 0x1302
  | .chacha20Poly1305Sha256 => 0x1303

/-- The suite with value `c`, if this client implements it. -/
def ofCode? (c : Nat) : Option CipherSuite :=
  [CipherSuite.aes128GcmSha256, .aes256GcmSha384, .chacha20Poly1305Sha256].find? (·.code = c)

/-- The suite's "hash algorithm used with HKDF" (appendix B.4), also the transcript hash
(section 4.1). -/
def hash : CipherSuite → HashFunction
  | .aes128GcmSha256 => .sha256
  | .aes256GcmSha384 => .sha384
  | .chacha20Poly1305Sha256 => .sha256

/-- The suite as `aead_lean` names it, for its AEAD and record protection. -/
def aeadSuite : CipherSuite → Aead.Spec.Tls13.CipherSuite
  | .aes128GcmSha256 => .aes128GcmSha256
  | .aes256GcmSha384 => .aes256GcmSha384
  | .chacha20Poly1305Sha256 => .chacha20Poly1305Sha256

/-- The suite's AEAD algorithm (RFC 5116 sections 5.1 and 5.2, RFC 8439 section 2.8). -/
def aead (s : CipherSuite) : Aead.Spec.Rfc5116.Algorithm := s.aeadSuite.aead

/-- Section 7.3's `key_length`: the AEAD's `K_LEN`. -/
def keyLength (s : CipherSuite) : Nat := s.aead.kLen

/-- Section 5.3's `iv_length`, "the larger of 8 bytes and N_MIN for the AEAD algorithm". -/
def ivLength (s : CipherSuite) : Nat := Aead.Spec.Tls13.ivLength s.aead

/-- The AEAD's expansion, its tag length. -/
def tagLength (s : CipherSuite) : Nat := s.aead.tagLen

end CipherSuite

end Tls.Spec
