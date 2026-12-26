import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- FIPS 180-4's bit strings, words, padding and parsing, which SHA-1 shares with SHA-256. -/
require sha2_lean from ".." / ".." / "sha2" / "lean"

/-- The byte-list model of that preprocessing and its proof against the bit-string one. -/
require sha2_hmac_lean from ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"

/-- The models of the Arm instructions the FEAT_SHA1 kernel's intrinsics run. -/
require arm_a64_lean from ".." / ".." / ".." / "lean" / "arm-a64"

package «sha1_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «Sha1» {}

/-- Evaluates the spec on the known-answer vectors under `vectors/` and NIST's CAVP response
files, and exits nonzero on any mismatch. -/
lean_exe «sha1-vectors» where
  root := `Sha1Vectors
