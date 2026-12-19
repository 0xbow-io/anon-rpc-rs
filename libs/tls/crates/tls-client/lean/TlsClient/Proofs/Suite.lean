import TlsClient.Proofs.Bytes
import Tls.Spec.Suite

/-!
# Cipher suites

The Rust suites, hashes and AEADs against `Tls.Spec.Suite`: each suite's code, hash and key
length are the specification's.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SuiteP

/-- The specification's suite for a Rust suite. -/
def specSuite : suite.CipherSuite → Tls.Spec.CipherSuite
  | .Aes128GcmSha256 => .aes128GcmSha256
  | .Aes256GcmSha384 => .aes256GcmSha384
  | .ChaCha20Poly1305Sha256 => .chacha20Poly1305Sha256

/-- The specification's hash function for a Rust hash. -/
def specHash : suite.HashAlg → Sha2.Spec.HashFunction
  | .Sha256 => .sha256
  | .Sha384 => .sha384

theorem specHash_L (a : suite.HashAlg) : (specHash a).L ≤ 48 ∧ 0 < (specHash a).L := by
  cases a <;> decide

theorem len_spec (a : suite.HashAlg) :
    suite.HashAlg.len a ⦃ n => n.val = (specHash a).L ⦄ := by
  cases a <;> simp [suite.HashAlg.len, suite.HashAlg.len_u8, specHash,
    Sha2.Spec.HashFunction.sha256, Sha2.Spec.HashFunction.sha384]

theorem hash_spec (s : suite.CipherSuite) :
    suite.CipherSuite.hash s ⦃ a => specHash a = (specSuite s).hash ⦄ := by
  cases s <;> simp [suite.CipherSuite.hash, specHash, specSuite, Tls.Spec.CipherSuite.hash]

theorem key_len_spec (s : suite.CipherSuite) :
    suite.CipherSuite.aead s ⦃ a => suite.Aead.key_len a ⦃ n =>
      n.val = (specSuite s).keyLength ⦄ ⦄ := by
  cases s <;> simp [suite.CipherSuite.aead, suite.Aead.key_len, specSuite,
    Tls.Spec.CipherSuite.keyLength, Tls.Spec.CipherSuite.aead, Tls.Spec.CipherSuite.aeadSuite,
    Aead.Spec.Tls13.CipherSuite.aead, Aead.Spec.Rfc5116.aes128Gcm, Aead.Spec.Rfc5116.aes256Gcm,
    Aead.Spec.Rfc5116.chacha20Poly1305, Aead.Spec.Rfc5116.gcm] <;> rfl

theorem code_spec (s : suite.CipherSuite) :
    suite.CipherSuite.code s ⦃ c => c.val = (specSuite s).code ⦄ := by
  cases s <;> simp [suite.CipherSuite.code, specSuite, Tls.Spec.CipherSuite.code]

end TlsClient.SuiteP
