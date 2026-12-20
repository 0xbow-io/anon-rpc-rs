import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- ct-choice's extraction and proofs: the relay digest check runs its `ct_eq`. -/
require ct_lean from ".." / ".." / ".." / "libs" / "ct" / "lean"

/-- FIPS 197's AES and FIPS 180-4's SHA-1, which `Parity.lean` runs the tor1 specification with. -/
require aead_lean from ".." / ".." / ".." / "libs" / "aead" / "lean"
require rsa_lean from ".." / ".." / ".." / "libs" / "rsa" / "lean"

package «anon_rpc_tor_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «AnonRpcTor» {}
