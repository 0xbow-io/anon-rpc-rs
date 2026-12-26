import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The ML-DSA specification the proofs relate the extracted Rust to, with the Keccak and SHA-2
specifications it requires. -/
require ml_dsa_lean from ".." / ".." / ".." / "lean"

/-- sha2-hmac's extraction and proofs: HashML-DSA's SHA-2 pre-hashes call that crate. -/
require sha2_hmac_lean from ".." / ".." / ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"

/-- keccak-kmac's extraction and proofs: the matrix, the challenge, the message representative and
the SHA-3 and SHAKE pre-hashes call that crate. -/
require keccak_kmac_lean from ".." / ".." / ".." / ".." / "keccak" / "lean" / "kmac"

/-- rsa-verify's types, so that no name of this extraction clashes with that one's
(`MlDsaVerify/TypesExternal.lean`). -/
require rsa_verify_lean from ".." / ".." / ".." / ".." / "rsa" / "crates" / "rsa-verify" / "lean"

package «ml_dsa_verify_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «MlDsaVerify» {}
