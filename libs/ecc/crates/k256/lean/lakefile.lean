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
-- Nonces come from ecc-ecdsa's RFC 6979 generator, whose proofs come from its package.
require ecc_ecdsa_lean from "../../ecdsa/lean"

-- ecc-p256's types, so that no name of this extraction clashes with that one's
-- (`EccK256/TypesExternal.lean`).
require ecc_p256_lean from "../../p256/lean"

package «ecc_k256_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «EccK256» {}
