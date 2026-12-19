import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- The curve the theorems target comes from the elliptic-curve specification.
require ecc_lean from "../../../lean"
-- The extracted code runs on ecc-field's elements, whose proofs come from ecc-field's package.
require ecc_field_lean from "../../field/lean"
-- A DER signature is decoded by ecc-ecdsa, whose proofs come from its package.
require ecc_ecdsa_lean from "../../ecdsa/lean"

package «ecc_p384_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «EccP384» {}
