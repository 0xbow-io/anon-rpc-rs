import Lake
open Lake DSL

/-! The Rust names of the Neon types and intrinsics that more than one extraction reaches
(sha2-hmac's and keccak-kmac's), defined once so a package can import both extractions. A package
of its own because the definitions need Aeneas's `Result`, and the instruction models in `ArmA64`
import only Lean's core library. sha2-hmac's and keccak-kmac's checks compile it. -/

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The models of the Arm instructions the intrinsics run. -/
require arm_a64_lean from ".."

package «arm_a64_rust_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «ArmA64Rust» {}
