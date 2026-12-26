import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- The field the theorems target comes from the elliptic-curve specification.
require ecc_lean from "../../../lean"
-- `Choice` and its barrier come from ct-choice, whose theorems the proofs build on.
require ct_lean from "../../../../ct/lean"

package «ecc_field_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «EccField» {}
