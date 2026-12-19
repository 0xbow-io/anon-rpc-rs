import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The RSA specification the proofs relate the extracted Rust to, with the SHA-2 specification
it requires. -/
require rsa_lean from ".." / ".." / ".." / "lean"

/-- ecc-field's extraction and proofs: RSAVP1 runs on that crate's Montgomery arithmetic. -/
require ecc_field_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "field" / "lean"

/-- sha2-hmac's extraction and proofs: `Sha2` hashes through that crate. -/
require sha2_hmac_lean from ".." / ".." / ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"

package «rsa_verify_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «RsaVerify» {}
