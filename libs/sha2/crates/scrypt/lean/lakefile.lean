import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The specification the proofs relate the extracted Rust to: RFC 7914's scrypt. -/
require sha2_lean from ".." / ".." / ".." / "lean"

/-- sha2-hmac's extraction and proofs: the HMAC and hashes this crate calls, and their laws. -/
require sha2_hmac_lean from ".." / ".." / "sha2-hmac" / "lean"

/-- The PBKDF2 crate's extraction and proofs: the blocks scrypt expands and absorbs with. -/
require pbkdf2_lean from ".." / ".." / "pbkdf2" / "lean"

package «scrypt_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «Scrypt» {}
