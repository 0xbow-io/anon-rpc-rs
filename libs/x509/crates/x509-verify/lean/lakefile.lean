import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The DER, X.509 and MTC specification the proofs relate the extracted Rust to. -/
require x509_lean from ".." / ".." / ".." / "lean"

/-- Merkle Tree certificates hash with sha2-hmac's SHA-256, whose proofs come from its package. -/
require sha2_hmac_lean from ".." / ".." / ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"

/-- rsa-verify's extraction and proofs: its identifier functions resolve RSA algorithms. -/
require rsa_verify_lean from ".." / ".." / ".." / ".." / "rsa" / "crates" / "rsa-verify" / "lean"

/-- ecc-p256's extraction: `X509Verify/TypesExternal.lean` imports its types, so that the instances
Aeneas generates for the two crates' `Error` types get different names. -/
require ecc_p256_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "p256" / "lean"

package «x509_verify_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «X509Verify» {}
