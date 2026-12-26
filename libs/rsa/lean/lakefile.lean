import Lake
open Lake DSL

/-
The specification needs Lean's core library and the SHA-2 library's specification for the
hashes, the DigestInfo values and MGF1. It joins a workspace as one `require` per library. A
proof package over extracted Rust adds Aeneas as `libs/u256num/lean/lakefile.lean` does.
-/
package «rsa_lean»

require «sha2_lean» from ".." / ".." / "sha2" / "lean"

@[default_target]
lean_lib «Rsa» {}

/-- Evaluates the specification on the known-answer vectors under `vectors/` and exits nonzero on
any mismatch, unreadable line, empty suite or wrong case count. -/
@[default_target]
lean_exe «rsa-vectors» where
  root := `RsaVectors
