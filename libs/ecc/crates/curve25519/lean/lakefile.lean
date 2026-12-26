import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- The curves and the maps between them the theorems target come from the elliptic-curve
-- specification.
require ecc_lean from "../../../lean"
-- The scalars run on ecc-field's elements, and the field inverts through its safegcd, whose
-- proofs come from ecc-field's package.
require ecc_field_lean from "../../field/lean"

package «ecc_25519_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «Ecc25519» {}
