import Lake
open Lake DSL

/-! The Arm A64 instruction models import only Lean's core library, so this package needs no
Aeneas or Mathlib. The proof packages that use them (sha2-hmac's and keccak-kmac's) add
`require aeneas` the way `libs/u256num/lean/lakefile.lean` does. -/

package «arm_a64_lean»

lean_lib «ArmA64» {}

/-- Evaluates the instruction models on the CPU's known answers under `vectors/` and exits
nonzero on any mismatch. -/
lean_exe «arm-a64-kat» where
  root := `ArmA64Kat
