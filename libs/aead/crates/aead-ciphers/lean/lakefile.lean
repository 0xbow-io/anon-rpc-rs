import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The models of the Arm loads and stores both AEADs' aarch64 backends run. -/
require arm_a64_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "arm-a64"

package «aead_ciphers_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «AeadCiphers» {}
