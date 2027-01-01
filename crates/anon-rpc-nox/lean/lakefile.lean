import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

package «anon_rpc_nox_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

@[default_target]
lean_lib «AnonRpcNox» where
  globs := #[.submodules `AnonRpcNox]
