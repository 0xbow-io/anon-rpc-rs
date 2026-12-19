import Lake
open Lake DSL

/-
The specification needs Lean's core library and Keccak-256 from the first-party Keccak
specification, for EVM addresses. It joins a workspace as one `require`. A proof package over
extracted Rust adds Aeneas as `libs/u256num/lean/lakefile.lean` does.
-/
package «ecc_lean»

require «keccak_lean» from ".." / ".." / "keccak" / "lean"

@[default_target]
lean_lib «Ecc» {}

/-- Evaluates the specification on the known-answer vectors under `vectors/` and exits nonzero on
any mismatch. -/
lean_exe «ecc-vectors» where
  root := `Vectors
