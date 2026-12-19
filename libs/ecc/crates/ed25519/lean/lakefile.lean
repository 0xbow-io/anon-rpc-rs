import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- Ed25519 as the specification states it (Ecc.Spec.Ed25519).
require ecc_lean from "../../../lean"
-- The field, Edwards25519 and the scalars modulo `L` Ed25519 computes with, with their proofs,
-- and ecc-field's under them.
require ecc_25519_lean from "../../curve25519/lean"
require ecc_field_lean from "../../field/lean"
-- Ed25519 hashes with sha2-hmac's SHA-512, whose proofs come from its package.
require sha2_hmac_lean from "../../../../sha2/crates/sha2-hmac/lean"
-- ecc-p384's types, so that no name of this extraction clashes with that one's
-- (`Ed25519/TypesExternal.lean`).
require ecc_p384_lean from "../../p384/lean"

package «ed25519_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «Ed25519» {}
