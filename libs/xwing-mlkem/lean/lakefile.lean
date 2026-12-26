import Lake
open Lake DSL

/-
The specification needs Lean's core library and one other first-party specification: Keccak for
SHA-3 and SHAKE. It joins a workspace as one `require`. A proof package over extracted Rust adds
Aeneas as `libs/u256num/lean/lakefile.lean` does.
-/
package «xwing_mlkem_lean»

require «keccak_lean» from ".." / ".." / "keccak" / "lean"

@[default_target]
lean_lib «XwingMlkem» {}

/-- Evaluates the specification on the known-answer vectors under `../crates/ml-kem/tests/data`
and exits nonzero on any mismatch. -/
@[default_target]
lean_exe «xwing-mlkem-vectors» where
  root := `XwingMlkemVectors

/-- The official-set runner that `xwing-mlkem-vectors` imports, as a library so Lake rebuilds it. -/
lean_lib «XwingMlkemOfficialVectors» {}
