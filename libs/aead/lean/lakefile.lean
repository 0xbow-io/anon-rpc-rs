import Lake
open Lake DSL

/-! The spec imports only Lean's core library, so this package needs no Aeneas or Mathlib and
`lake` never touches the shared, read-only Aeneas install. The proof package that relates the
extracted Rust to this spec adds `require aeneas` the way `libs/u256num/lean/lakefile.lean` does. -/

package «aead_lean»

lean_lib «Aead» {}

/-- Evaluates the spec on the known-answer vectors under `vectors/` and exits nonzero on any
mismatch, unreadable line, missing or unexpected file, or case count that differs from its
source's. -/
lean_exe «aead-vectors» where
  root := `AeadVectors
