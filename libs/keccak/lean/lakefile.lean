import Lake
open Lake DSL

/-! The spec imports only Lean's core library, so this package needs no Aeneas or Mathlib and
`lake` never touches the shared, read-only Aeneas install. The proof package that relates the
extracted Rust to this spec adds `require aeneas` the way `libs/u256num/lean/lakefile.lean` does. -/

package «keccak_lean»

lean_lib «Keccak» {}

/-- Evaluates the spec on the known-answer vectors under `vectors/` and exits nonzero on any
mismatch. -/
lean_exe «keccak-vectors» where
  root := `KeccakVectors
