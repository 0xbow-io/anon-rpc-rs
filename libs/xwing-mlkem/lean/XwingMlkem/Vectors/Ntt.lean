import XwingMlkem.Spec.MlKem.Ntt
import XwingMlkem.Spec.MlKem.Encode
import XwingMlkem.Vectors.Harness

/-!
# NTT constants and transcription checks

FIPS 203 Appendix A prints the two constant tables the NTT uses; the spec computes them from
`ζ = 17` and BitRev7, so comparing the two checks BitRev7 and the exponents. The other checks
evaluate properties FIPS 203 states for the algorithms it defines: (4.9) `f ×_{R_q} g =
NTT⁻¹(f̂ ×_{T_q} ĝ)` against schoolbook multiplication modulo `X²⁵⁶ + 1`, NTT⁻¹ inverting NTT,
§4.2.1's `Compress_d(Decompress_d(y)) = y`, and ByteDecode inverting ByteEncode.
-/

namespace XwingMlkem.Vectors

open XwingMlkem.Spec XwingMlkem.Spec.MlKem

/-- FIPS 203 Appendix A: `ζ^BitRev7(i) mod q` for `i = 0, …, 127`. -/
def appendixAZetas : List Nat :=
  [1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746,
   296, 2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
   289, 331, 3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915,
   2319, 1435, 807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
   17, 2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
   1703, 1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641,
   1584, 2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594,
   2804, 1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154]

/-- FIPS 203 Appendix A: `ζ^(2·BitRev7(i)+1) mod q` for `i = 0, …, 127`, printed there as signed
representatives; the first of each pair below, the second is its negation modulo `q`. -/
def appendixAGammas : List Int :=
  [17, 2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
   1703, 1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641,
   1584, 2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594,
   2804, 1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154]
  |>.flatMap fun g => [g, -g]

/-- A deterministic pseudorandom polynomial (a linear congruential generator), for the property
checks. -/
def testPoly (seed : Nat) : Poly :=
  Vector.ofFn fun i => toZq ((seed * 6364136223846793005 + (i.val + 1) * 1442695040888963407) / 2 ^ 17)

/-- Schoolbook multiplication in `R_q = ℤ_q[X]/(X²⁵⁶ + 1)`. -/
def schoolbook (f g : Poly) : Poly := Id.run do
  let mut h : Array Int := Array.replicate 256 0
  for i in [0:256] do
    for j in [0:256] do
      let prod : Int := (f[i]!.val * g[j]!.val : Nat)
      if i + j < 256 then h := h.modify (i + j) (· + prod)
      else h := h.modify (i + j - 256) (· - prod)
  return Vector.ofFn fun i => toZq (h[i]! % (q : Int)).toNat

def nttSuite : IO Bool := do
  let mut s : Suite := { name := "FIPS 203 Appendix A zeta table" }
  for i in [0:128] do
    s := s.check ((zetaPow (BitRev7 i)).val == appendixAZetas[i]!) s!"i = {i}"
  let ok1 ← s.report 128
  s := { name := "FIPS 203 Appendix A gamma table" }
  for i in [0:128] do
    s := s.check ((zetaPow (2 * BitRev7 i + 1)).val == (appendixAGammas[i]! % (q : Int)).toNat)
      s!"i = {i}"
  let ok2 ← s.report 128
  s := { name := "NTT: (4.9) and NTT⁻¹ ∘ NTT = id" }
  for t in [0:8] do
    let f := testPoly (2 * t + 1)
    let g := testPoly (2 * t + 2)
    s := s.check (NTTInv (NTT f) == f) s!"roundtrip {t}"
    s := s.check (NTTInv (MultiplyNTTs (NTT f) (NTT g)) == schoolbook f g) s!"product {t}"
  let ok3 ← s.report 16
  s := { name := "Compress_d ∘ Decompress_d = id, d = 1..11" }
  for d in [1:12] do
    let mut ok := true
    for y in [0:2 ^ d] do
      ok := ok && (Compress d (Decompress d (toZ2d d y))).val == y
    s := s.check ok s!"d = {d}"
  let ok4 ← s.report 11
  s := { name := "ByteDecode_d ∘ ByteEncode_d = id, d = 1..12" }
  for d in [1:12] do
    let F : Vector (Fin (2 ^ d)) 256 := Vector.ofFn fun i => toZ2d d (testPoly d)[i].val
    s := s.check (ByteDecode d (ByteEncode d F) == F && (ByteEncode d F).length == 32 * d)
      s!"d = {d}"
  let F := testPoly 12
  s := s.check (ByteDecode12 (ByteEncode 12 F) == F && (ByteEncode 12 F).length == 384) "d = 12"
  let ok5 ← s.report 12
  return ok1 && ok2 && ok3 && ok4 && ok5

end XwingMlkem.Vectors
