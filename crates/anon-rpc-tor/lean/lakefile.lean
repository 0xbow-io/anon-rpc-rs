import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- ct-choice's extraction and proofs: the relay digest check runs its `ct_eq`. -/
require ct_lean from ".." / ".." / ".." / "libs" / "ct" / "lean"

/-- FIPS 197's AES and FIPS 180-4's SHA-1, which `Parity.lean` runs the tor1 specification with. -/
require aead_lean from ".." / ".." / ".." / "libs" / "aead" / "lean"
require rsa_lean from ".." / ".." / ".." / "libs" / "rsa" / "lean"

/-- The proved primitives the extraction's externals bind to (`AnonRpcTor/External`): AES and
POLYVAL, SHA-1, SHA-3 and SHAKE, SHA-256 and HMAC, X25519, Ed25519, RSA, X.509 and base64. -/
require aes_gcm_lean from ".." / ".." / ".." / "libs" / "aead" / "crates" / "aes-gcm" / "lean"
require sha1_lean from ".." / ".." / ".." / "libs" / "sha1" / "lean"
require keccak_kmac_lean from ".." / ".." / ".." / "libs" / "keccak" / "lean" / "kmac"
require sha2_hmac_lean from ".." / ".." / ".." / "libs" / "sha2" / "crates" / "sha2-hmac" / "lean"
require x25519_lean from ".." / ".." / ".." / "libs" / "ecc" / "crates" / "x25519" / "lean"
require ed25519_lean from ".." / ".." / ".." / "libs" / "ecc" / "crates" / "ed25519" / "lean"
require rsa_verify_lean from ".." / ".." / ".." / "libs" / "rsa" / "crates" / "rsa-verify" / "lean"
require x509_verify_lean from ".." / ".." / ".." / "libs" / "x509" / "crates" / "x509-verify" / "lean"
require ct_base64_lean from ".." / ".." / ".." / "libs" / "ct" / "crates" / "base64" / "lean"

/-- `TlsTarget.carryOver` (`TlsClient.Carry.Transport`), which carries the host's theorems to the
target extractions (`AnonRpcTor/<Target>/Transport.lean`). Only that module is imported. -/
require tls_client_lean from ".." / ".." / ".." / "libs" / "tls" / "crates" / "tls-client" / "lean"

package «anon_rpc_tor_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «AnonRpcTor» {}
