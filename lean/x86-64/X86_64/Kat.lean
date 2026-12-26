import ArmA64.Kat
import X86_64.Intrinsics
import X86_64.AesInverse

/-!
# Evaluating one known-answer line

The line format is `ArmA64.Kat`'s: an intrinsic's name and `key=value` fields in hexadecimal, as
aes-gcm's `examples/aes_gcm_x86_kat.rs` and sha2-hmac's `examples/sha2_hmac_x86_kat.rs` print
them. `a`, `b` and `c` are registers, `x`, `y` and `x0` to `x3` scalars, `n` an immediate in
decimal, and `r` the CPU's or emulator's result.
-/

namespace X86_64.Kat

open ArmA64.Kat

/-- The model's result for the line's intrinsic, as a number. -/
def model (name : String) (fs : Fields) : Except String Nat := do
  let r2 (f : BitVec 128 → BitVec 128 → BitVec 128) : Except String Nat := do
    pure (f (← fs.reg "a") (← fs.reg "b")).toNat
  match name with
  | "_mm_aesenc_si128" => r2 _mm_aesenc_si128
  | "_mm_aesenclast_si128" => r2 _mm_aesenclast_si128
  | "_mm_aesdec_si128" => r2 _mm_aesdec_si128
  | "_mm_aesdeclast_si128" => r2 _mm_aesdeclast_si128
  | "_mm_aesimc_si128" => pure (_mm_aesimc_si128 (← fs.reg "a")).toNat
  | "_mm_clmulepi64_si128" => r2 (_mm_clmulepi64_si128 (← fs.dec "n"))
  | "_mm_xor_si128" => r2 _mm_xor_si128
  | "_mm_setzero_si128" => pure _mm_setzero_si128.toNat
  | "_mm_set_epi64x" =>
    pure (_mm_set_epi64x (BitVec.ofNat 64 (← fs.hex "x")) (BitVec.ofNat 64 (← fs.hex "y"))).toNat
  | "_mm_cvtsi128_si64" => pure (_mm_cvtsi128_si64 (← fs.reg "a")).toNat
  | "_mm_unpackhi_epi64" => r2 _mm_unpackhi_epi64
  | "_mm_set_epi32" => do
    let x (k : String) : Except String (BitVec 32) := do pure (BitVec.ofNat 32 (← fs.hex k))
    pure (_mm_set_epi32 (← x "x3") (← x "x2") (← x "x1") (← x "x0")).toNat
  | "_mm_add_epi32" => r2 _mm_add_epi32
  | "_mm_shuffle_epi32" => do pure (_mm_shuffle_epi32 (← fs.dec "n") (← fs.reg "a")).toNat
  | "_mm_shuffle_epi8" => r2 _mm_shuffle_epi8
  | "_mm_alignr_epi8" => r2 (_mm_alignr_epi8 (← fs.dec "n"))
  | "_mm_blend_epi16" => r2 (_mm_blend_epi16 (← fs.dec "n"))
  | "_mm_extract_epi32" => do pure (_mm_extract_epi32 (← fs.dec "n") (← fs.reg "a")).toNat
  | "_mm_sha256rnds2_epu32" => do
    pure (_mm_sha256rnds2_epu32 (← fs.reg "a") (← fs.reg "b") (← fs.reg "c")).toNat
  | "_mm_sha256msg1_epu32" => r2 _mm_sha256msg1_epu32
  | "_mm_sha256msg2_epu32" => r2 _mm_sha256msg2_epu32
  | _ => throw s!"unknown intrinsic '{name}'"

/-- `none` for a blank or comment line, else the intrinsic's name and whether the model's result
equals the line's `r`, with both. -/
def evalLine (line : String) : Except String (Option (String × Bool × Nat × Nat)) := do
  match (line.splitOn " ").filter (· ≠ "") with
  | [] => pure none
  | w :: rest =>
    if w.startsWith "#" then pure none else
    let fs ← parseFields rest
    let got ← model w fs
    let expected ← fs.hex "r"
    pure (some (w, got == expected, got, expected))

end X86_64.Kat
