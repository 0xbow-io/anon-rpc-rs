import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The SHA-2, HMAC, HKDF and MGF1 specification the proofs relate the extracted Rust to. -/
require sha2_lean from ".." / ".." / ".." / "lean"

/-- The models of the Arm instructions the aarch64 backend's intrinsics run. -/
require arm_a64_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "arm-a64"

/-- The Rust names of the Neon type and intrinsic this extraction shares with another. -/
require arm_a64_rust_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "arm-a64" / "rust"

/-- The models of the x86_64 backend's SSE and SHA intrinsics. -/
require x86_64_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "x86-64"

/-- The models of the WebAssembly backend's simd128 intrinsics. -/
require wasm_simd128_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "wasm-simd128"

package «sha2_hmac_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «Sha2Hmac» {}
