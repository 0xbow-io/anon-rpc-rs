import Lake
open Lake DSL

/-
The specification needs Lean's core library and two other first-party specifications: Keccak for
SHA-3 and SHAKE, and P-384 for MLKEM1024-P384's nominal group. It joins a workspace as one
`require`. A proof package over extracted Rust adds Aeneas as `libs/u256num/lean/lakefile.lean`
does.
-/
package «xwing_mlkem_lean»

require «keccak_lean» from ".." / ".." / "keccak" / "lean"
require «ecc_lean» from ".." / ".." / "ecc" / "lean"

@[default_target]
lean_lib «XwingMlkem» {}

/-- Evaluates the specification on the known-answer vectors under `../crates/ml-kem/tests/data`
and `../crates/xwing-mlkem/tests/data` and exits nonzero on any mismatch. -/
@[default_target]
lean_exe «xwing-mlkem-vectors» where
  root := `XwingMlkemVectors

/-- The official-set runner that `xwing-mlkem-vectors` imports, as a library so Lake rebuilds it. -/
lean_lib «XwingMlkemOfficialVectors» {}
