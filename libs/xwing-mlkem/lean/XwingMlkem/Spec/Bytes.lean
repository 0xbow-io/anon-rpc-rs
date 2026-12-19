/-!
# Byte strings

FIPS 203 §2.3 writes `𝔹` for the set `{0, …, 255}` and `𝔹ˡ` for byte arrays of length `ℓ`, and
`B[a : b]` for the subarray `B[a], …, B[b − 1]`. The drafts this package transcribes use the same
slicing convention (`pk[0:1184]`) and `concat`.
-/

namespace XwingMlkem.Spec

/-- A byte array, first byte first. -/
abbrev Bytes := List UInt8

/-- FIPS 203 §2.3 `B[a : b]`: the bytes at indices `a` to `b − 1`. -/
def slice (B : Bytes) (a b : Nat) : Bytes :=
  (B.drop a).take (b - a)

/-- The byte with value `x mod 256`, as FIPS 203 writes a small integer used as one byte (the `k`
in `G(d‖k)` and the indices in `ρ‖j‖i`). -/
def byte (x : Nat) : UInt8 :=
  UInt8.ofNat x

end XwingMlkem.Spec
