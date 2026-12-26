import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"
-- X25519 as the specification states it (Ecc.Spec.X25519, Ecc.Spec.Montgomery).
require ecc_lean from "../../../lean"
-- The field, Edwards25519 and the fixed-base comb the ladder and `x25519_base` call, with their
-- proofs, and ecc-field's under them.
require ecc_25519_lean from "../../curve25519/lean"
require ecc_field_lean from "../../field/lean"
-- The X25519 lanes run on WebAssembly's simd128, whose intrinsics' models are shared.
require wasm_simd128_lean from "../../../../../lean/wasm-simd128"

package «x25519_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «X25519» {}
