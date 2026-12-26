import Lake
open Lake DSL

/-
The specification needs Lean's core library, the Keccak library's FIPS 202 specification for
SHAKE128, SHAKE256 and SHA-3, and the SHA-2 library's FIPS 180-4 specification for HashML-DSA's
SHA-256 and SHA-512 pre-hashes. It joins a workspace as one `require` per library. A proof
package over extracted Rust adds Aeneas as `libs/u256num/lean/lakefile.lean` does.
-/
package «ml_dsa_lean»

require «keccak_lean» from ".." / ".." / "keccak" / "lean"
require «sha2_lean» from ".." / ".." / "sha2" / "lean"

@[default_target]
lean_lib «MlDsa» {}

/-- Evaluates the specification on the known-answer vectors under `vectors/` and exits nonzero on
any mismatch. -/
@[default_target]
lean_exe «ml-dsa-vectors» where
  root := `MlDsaVectors

/-- The official-set runner that `ml-dsa-vectors` imports, as a library so Lake rebuilds it. -/
lean_lib «MlDsaOfficialVectors» {}
