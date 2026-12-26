import MlDsa.Spec.Ntt
import MlDsa.Spec.Encode
import MlDsa.Vectors.Harness

/-!
# Vectors for the NTT table, the rounding functions and hint decoding

`vectors/generate.py` writes these files from formulations other than FIPS 204's pseudocode (see
its docstring): Appendix B's zetas table, the reference implementation's `rounding.c` at every
boundary of Decompose (including the corner case `r⁺ − r₀ = q − 1`) and of Power2Round, the
same functions fingerprinted over all of `ℤ_q`, and HintBitUnpack's accepted encodings and each
of its rejections (Algorithm 21 lines 4, 9 and 17).
-/

namespace MlDsa.Vectors

open MlDsa.Spec

/-- FIPS 204 Appendix B: `zetas k` against the standard's table, for `k = 1, …, 255`. -/
def zetasSuite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "fips204-zetas.txt")
  runSuite "FIPS 204 Appendix B zetas" 255 rs fun r =>
    if (zetas (num r[0]!)).val == num r[1]! then none else some s!"k = {r[0]!}"

/-- The `γ₂` a rounding file names: `88` for `(q − 1)/88`, `32` for `(q − 1)/32`. -/
def gamma2 (s : String) : Nat := (q - 1) / num s

/-- Decompose, HighBits, LowBits and UseHint at the boundaries, and Power2Round at its own. -/
def roundingSuite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "rounding-boundaries.txt")
  runSuite "rounding boundaries (Decompose corner case included)" 8972 rs fun r =>
    match r[0]! with
    | "decompose" =>
      let γ₂ := gamma2 r[1]!
      let x : Zq := toZq (int r[2]!)
      let ok := Decompose γ₂ x == (int r[3]!, int r[4]!) && HighBits γ₂ x == int r[3]! &&
        LowBits γ₂ x == int r[4]! && UseHint γ₂ true x == int r[5]! &&
        UseHint γ₂ false x == int r[3]!
      if ok then none else s!"decompose γ₂ = (q-1)/{r[1]!}, r = {r[2]!}: {Decompose γ₂ x}"
    | "power2round" =>
      let x : Zq := toZq (int r[1]!)
      if Power2Round x == (int r[2]!, int r[3]!) then none
      else s!"power2round r = {r[1]!}: {Power2Round x}"
    | other => s!"unknown record {other}"

/-- `acc ↦ (acc · 1000003 + v) mod (2⁶¹ − 1)` over `v(0), …, v(q − 1)`, as `generate.py`
computes it. -/
def fingerprint (v : Nat → Int) : Nat := Id.run do
  let m : Int := 2 ^ 61 - 1
  let mut acc : Int := 0
  for r in [0:q] do
    acc := (acc * 1000003 + v r) % m
  return acc.toNat

/-- Decompose, UseHint(1, ·) and Power2Round on every element of `ℤ_q`, fingerprinted. -/
def exhaustiveSuite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "rounding-exhaustive.txt")
  runSuite "rounding over all of ℤ_q (fingerprints)" 5 rs fun r =>
    let z (x : Nat) : Zq := toZq x
    let got := match r[0]! with
      | "decompose" =>
        let γ₂ := gamma2 r[1]!
        fingerprint fun x =>
          let (r₁, r₀) := Decompose γ₂ (z x)
          (r₁ + 64) * 2 ^ 24 + (r₀ + 2 ^ 23)
      | "usehint1" => fingerprint fun x => UseHint (gamma2 r[1]!) true (z x)
      | _ =>
        fingerprint fun x =>
          let (r₁, r₀) := Power2Round (z x)
          r₁ * 2 ^ 24 + (r₀ + 2 ^ 23)
    if got == num r[2]! then none else some s!"{r[0]!} {r[1]!}: {got}"

/-- The positions of a hint as `poly.coefficient`, comma-separated, `-` when empty. -/
def hintPositions (h : Hint) : String :=
  let ps := (List.range h.size).flatMap fun i =>
    (List.range 256).filterMap fun j => if h[i]![j]! then some s!"{i}.{j}" else none
  if ps.isEmpty then "-" else ",".intercalate ps

/-- HintBitUnpack on accepted encodings (the decoded positions) and on each rejection. -/
def hintSuite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "hint-unpack.txt")
  runSuite "HintBitUnpack (Algorithm 21 rejections at lines 4, 9 and 17)" 354 rs fun r =>
    let P := paramSet r[0]!
    match HintBitUnpack P (hex r[1]!), r[2]! with
    | none, "reject" => none
    | some h, "ok" =>
      if hintPositions h == r[3]! && HintBitPack P h == hex r[1]! then none
      else some s!"{r[0]!} {r[1]!}: decoded {hintPositions h}"
    | got, want => some s!"{r[0]!} {r[1]!}: {want} expected, got {got.isSome}"

end MlDsa.Vectors
