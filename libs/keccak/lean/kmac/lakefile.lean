import Lake
open Lake DSL

/-! The proofs about keccak-kmac's extracted Rust. A package of its own inside the specification's
directory, so the packages that require only the specification (`keccak_lean`) don't build
Aeneas's library. -/

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The FIPS 202 and SP 800-185 specification the proofs meet. -/
require keccak_lean from ".."

/-- The models of the Arm instructions the SHA-3 node permutation's intrinsics run. -/
require arm_a64_lean from ".." / ".." / ".." / ".." / "lean" / "arm-a64"

/-- The Rust names of the Neon type and intrinsic this extraction shares with another. -/
require arm_a64_rust_lean from ".." / ".." / ".." / ".." / "lean" / "arm-a64" / "rust"

/-- The models of the WebAssembly simd128 intrinsics the two- and four-state permutations call. -/
require wasm_simd128_lean from ".." / ".." / ".." / ".." / "lean" / "wasm-simd128"

/-- sha2-hmac's `carry`, which proves each target's functions equal to the host's. -/
require sha2_hmac_lean from ".." / ".." / ".." / "sha2" / "crates" / "sha2-hmac" / "lean"

package «keccak_kmac_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «KeccakKmac» {}
