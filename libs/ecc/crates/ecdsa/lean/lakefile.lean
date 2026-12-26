import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- The DER encoding and RFC 6979's nonces that the theorems target come from the elliptic-curve
-- specification.
require ecc_lean from "../../../lean"
-- The byte conversions between the code's slices and the specification's octet strings.
require ecc_field_lean from "../../field/lean"
-- The nonces run on sha2-hmac's HMAC-SHA-256, whose proofs come from its package.
require sha2_hmac_lean from "../../../../sha2/crates/sha2-hmac/lean"

package «ecc_ecdsa_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «EccEcdsa» {}
