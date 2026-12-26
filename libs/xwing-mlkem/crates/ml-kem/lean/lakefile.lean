import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The ML-KEM specification the proofs relate the extracted Rust to. -/
require xwing_mlkem_lean from ".." / ".." / ".." / "lean"

/-- ct-choice's extraction and proofs: the implicit rejection's selection runs on its `Choice`. -/
require ct_lean from ".." / ".." / ".." / ".." / "ct" / "lean"

/-- ct-wipe's extraction, which `Proofs/External.lean` compares this crate's wipe models with. -/
require ct_wipe_lean from ".." / ".." / ".." / ".." / "ct" / "crates" / "wipe" / "lean"

/-- sha2-hmac's extraction: `<[T]>::as_chunks`, which every package importing this one shares. -/
require sha2_hmac_lean from ".." / ".." / ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"

/-- keccak-kmac's extraction and proofs: every hash and XOF runs its sponges. -/
require keccak_kmac_lean from ".." / ".." / ".." / ".." / "keccak" / "lean" / "kmac"

package «ml_kem_crate_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «MlKemCrate» {}
