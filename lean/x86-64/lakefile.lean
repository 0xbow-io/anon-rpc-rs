import Lake
open Lake DSL

/-! The Intel 64 instruction models import Lean's core library and `ArmA64`'s bit-vector and AES
primitives, so this package needs no Aeneas or Mathlib. -/

/-- The bit-vector elements, the S-box and the known-answer line format the models share. -/
require arm_a64_lean from ".." / "arm-a64"

package «x86_64_lean»

lean_lib «X86_64» {}

/-- Evaluates the instruction models on the known answers under `vectors/` and exits nonzero on
any mismatch. -/
lean_exe «x86-64-kat» where
  root := `X86_64Kat
