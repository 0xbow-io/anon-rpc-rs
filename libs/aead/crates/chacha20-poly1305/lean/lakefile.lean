import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The ChaCha20-Poly1305 specification the proofs relate the extracted Rust to. -/
require aead_lean from ".." / ".." / ".." / "lean"

/-- aead-ciphers' extraction and proofs: the error, the tag compare and the vector forms' buffers. -/
require aead_ciphers_lean from ".." / "aead-ciphers" / "lean"

/-- The models of the Arm instructions the aarch64 backends' intrinsics run. -/
require arm_a64_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "arm-a64"

/-- The models of the WebAssembly simd128 intrinsics the wasm32 backend calls. -/
require wasm_simd128_lean from ".." / ".." / ".." / ".." / ".." / "lean" / "wasm-simd128"

package «chacha20_poly1305_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «Chacha20Poly1305» {}
