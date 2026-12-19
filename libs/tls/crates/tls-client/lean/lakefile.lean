import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The TLS 1.3 client specification the proofs relate the extracted Rust to. -/
require tls_lean from ".." / ".." / ".." / "lean"

/-- x509-verify's extraction and proofs: they discharge what the client asks of its trust store. -/
require x509_verify_lean from ".." / ".." / ".." / ".." / "x509" / "crates" / "x509-verify" / "lean"

/-- rsa-verify's extraction, which declares the identifiers an RSA key carries. -/
require rsa_verify_lean from ".." / ".." / ".." / ".." / "rsa" / "crates" / "rsa-verify" / "lean"

/-- ct-choice's extraction and proofs: `ct_equal` is its slice compare. -/
require ct_lean from ".." / ".." / ".." / ".." / "ct" / "lean"

package «tls_client_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «TlsClient» {}
