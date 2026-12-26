import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- The chunked decoder reads hex digits with ct-hex, which is proved in its own package, whose
-- extraction this one binds.
require ct_hex_lean from "../../../../ct/crates/hex/lean"

package «http1_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

@[default_target]
lean_lib «Http1» where
  globs := #[.submodules `Http1]
