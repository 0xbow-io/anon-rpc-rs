import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- x509-verify's types, so that no name of this extraction clashes with that one's or those
-- under it (`CtBase64/TypesExternal.lean`).
require x509_verify_lean from "../../../../x509/crates/x509-verify/lean"

package «ct_base64_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «CtBase64» {}
