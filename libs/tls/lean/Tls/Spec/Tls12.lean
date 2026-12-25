import Sha2.Spec.Hmac
import Tls.Spec.Bytes

/-!
# The TLS 1.2 key schedule (RFC 5246 sections 5, 6.3 and 7.4.9; RFC 7627 section 4)

The client's TLS 1.2 fallback derives every secret from one pseudorandom function. RFC 5246
section 5 defines it over the suite's hash, "SHA-256 for all cipher suites defined in this document
... New cipher suites MUST explicitly specify a PRF"; RFC 5289 section 3.2 gives the SHA-384 suites
SHA-384. The client requires the extended master secret (RFC 7627), so the master secret is
derived from the session hash and never from the two randoms.
-/

namespace Tls.Spec.Tls12

open Sha2.Spec

/-- Section 5's
```
P_hash(secret, seed) = HMAC_hash(secret, A(1) + seed) +
                       HMAC_hash(secret, A(2) + seed) + ...
A(0) = seed
A(i) = HMAC_hash(secret, A(i-1))
```
iterated until it covers `length` octets, then cut to `length`. -/
def pHash (H : HashFunction) (secret seed : ByteArray) (length : Nat) : ByteArray :=
  let rec go : Nat → ByteArray → ByteArray → ByteArray
    | 0, _, acc => acc
    | n + 1, a, acc =>
      let next := hmac H secret a
      go n next (acc ++ hmac H secret (next ++ seed))
  (go ((length + H.L - 1) / H.L) seed ByteArray.empty).extract 0 length

/-- Section 5's `PRF(secret, label, seed) = P_<hash>(secret, label + seed)`, the label in ASCII
without a length byte or trailing null. -/
def prf (H : HashFunction) (secret : ByteArray) (label : String) (seed : ByteArray)
    (length : Nat) : ByteArray :=
  pHash H secret (ascii label ++ seed) length

/-- Section 8.1: "The master secret is always exactly 48 bytes in length." -/
def masterSecretLength : Nat := 48

/-- Section 7.4.9: "Any cipher suite which does not explicitly specify verify_data_length has a
verify_data_length equal to 12." -/
def verifyDataLength : Nat := 12

/-- RFC 7627 section 4: `master_secret = PRF(pre_master_secret, "extended master secret",
session_hash)[0..47]`, the session hash being the hash of the handshake messages through
ClientKeyExchange. -/
def extendedMasterSecret (H : HashFunction) (preMasterSecret sessionHash : ByteArray) :
    ByteArray :=
  prf H preMasterSecret "extended master secret" sessionHash masterSecretLength

/-- Section 6.3: `key_block = PRF(SecurityParameters.master_secret, "key expansion",
SecurityParameters.server_random + SecurityParameters.client_random)`, cut into
`client_write_key`, `server_write_key`, `client_write_IV` and `server_write_IV` in that order (the
MAC keys are empty for AEAD suites). -/
def keyBlock (H : HashFunction) (master serverRandom clientRandom : ByteArray) (length : Nat) :
    ByteArray :=
  prf H master "key expansion" (serverRandom ++ clientRandom) length

/-- Section 7.4.9: `verify_data = PRF(master_secret, finished_label,
Hash(handshake_messages))[0..verify_data_length-1]`, the label "client finished" or
"server finished". -/
def verifyData (H : HashFunction) (master : ByteArray) (label : String)
    (handshakeHash : ByteArray) : ByteArray :=
  prf H master label handshakeHash verifyDataLength

end Tls.Spec.Tls12
