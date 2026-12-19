import Lake
open Lake DSL

/-! The specification imports only Lean's core library, so this package needs no Aeneas or
Mathlib. -/

package «inflate_lean»

lean_lib «Inflate» {}

/-- Evaluates the specification on `../vectors/inflate.txt` and exits nonzero on any mismatch,
unreadable line or wrong case count. -/
lean_exe «inflate-vectors» where
  root := `InflateVectors
