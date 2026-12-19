import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- tls-client's extraction and proofs: the laws the provider meets and the client they compose. -/
require tls_client_lean from ".." / ".." / "tls-client" / "lean"

/-- x509-verify's extraction and proofs: the verifier that certificate validation calls. -/
require x509_verify_lean from ".." / ".." / ".." / ".." / "x509" / "crates" / "x509-verify" / "lean"

/-- The extraction and proofs of each primitive the provider runs. -/
require sha2_hmac_lean from ".." / ".." / ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"
require aead_ciphers_lean from
  ".." / ".." / ".." / ".." / "aead" / "crates" / "aead-ciphers" / "lean"
require aes_gcm_lean from ".." / ".." / ".." / ".." / "aead" / "crates" / "aes-gcm" / "lean"
require chacha20_poly1305_lean from
  ".." / ".." / ".." / ".." / "aead" / "crates" / "chacha20-poly1305" / "lean"
require ecc_p256_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "p256" / "lean"
require ecc_p384_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "p384" / "lean"
require ecc_25519_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "curve25519" / "lean"
require x25519_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "x25519" / "lean"
require ed25519_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "ed25519" / "lean"
require rsa_verify_lean from ".." / ".." / ".." / ".." / "rsa" / "crates" / "rsa-verify" / "lean"
require ml_dsa_verify_lean from
  ".." / ".." / ".." / ".." / "ml-dsa" / "crates" / "ml-dsa-verify" / "lean"
require ml_kem_crate_lean from
  ".." / ".." / ".." / ".." / "xwing-mlkem" / "crates" / "ml-kem" / "lean"

package «tls_client_floor_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «TlsClientFloor» {}
