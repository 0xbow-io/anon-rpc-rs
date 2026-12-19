import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The ML-KEM, X-Wing and hybrid KEM specification the proofs relate the extracted Rust to. -/
require xwing_mlkem_lean from ".." / ".." / ".." / "lean"

/-- ml-kem's extraction and proofs: both hybrids run its ML-KEM-768 and ML-KEM-1024. -/
require ml_kem_crate_lean from ".." / ".." / "ml-kem" / "lean"

/-- ecc-p384's extraction: MLKEM1024-P384's nominal group runs its `hybrid` functions. -/
require ecc_p384_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "p384" / "lean"

/-- x25519's extraction and proofs: X-Wing's X25519 runs its functions. -/
require x25519_lean from ".." / ".." / ".." / ".." / "ecc" / "crates" / "x25519" / "lean"

/-- keccak-kmac's extraction and proofs: every hash and XOF runs its sponges. -/
require keccak_kmac_lean from ".." / ".." / ".." / ".." / "keccak" / "lean" / "kmac"

package «xwing_mlkem_crate_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «XwingMlkemCrate» {}
