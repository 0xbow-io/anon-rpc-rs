import XwingMlkem.Spec.MlKem.Kem
import XwingMlkem.Vectors.Harness

/-!
# ML-KEM vectors

NIST ACVP (`ML-KEM-keyGen-FIPS203` and `ML-KEM-encapDecap-FIPS203` internal projections) and
Wycheproof (`mlkem_{768,1024}_*`), as xwing-mlkem's `tests/data/convert.py` compacted them into
ml-kem's `tests/data`. Fields named `*_sha3` hold the SHA3-256 of the value. The ACVP key-check groups and Wycheproof's invalid cases
exercise the §7.2 modulus check and the §7.3 hash check, including their rejections.
-/

namespace XwingMlkem.Vectors

open XwingMlkem.Spec XwingMlkem.Spec.MlKem

/-- The vector file for a parameter set: ML-KEM-768 files keep their original names, ML-KEM-1024
files carry `_1024`. -/
def fileFor (data : System.FilePath) (P : ParamSet) (name : String) : System.FilePath :=
  data / (if P == MLKEM1024 then name ++ "_1024.txt" else name ++ ".txt")

/-- The suite name for a parameter set. -/
def label (P : ParamSet) (what : String) : String :=
  s!"ML-KEM-{if P == MLKEM1024 then 1024 else if P == MLKEM768 then 768 else 512} {what}"

/-- ACVP keyGen: `KeyGen_internal(d, z)` against the digests of `ek` and `dk`. -/
def acvpKeyGen (data : System.FilePath) (P : ParamSet) : IO Bool := do
  let mut s : Suite := { name := label P "ACVP keyGen" }
  for r in ← records (fileFor data P "acvp_keygen") do
    let ok := match KeyGen_internal P (hex r[1]!) (hex r[2]!) with
      | some (ek, dk) => SHA3_256 ek == hex r[3]! && SHA3_256 dk == hex r[4]!
      | none => false
    s := s.check ok s!"tcId {r[0]!}"
  s.report 25

/-- ACVP encapsulation: Algorithm 20 with `m` as input, against the ciphertext digest and `K`. -/
def acvpEncaps (data : System.FilePath) (P : ParamSet) : IO Bool := do
  let mut s : Suite := { name := label P "ACVP encapsulation" }
  for r in ← records (fileFor data P "acvp_encaps") do
    let ok := match MlKem.Encaps P (hex r[1]!) (hex r[2]!) with
      | some (K, c) => SHA3_256 c == hex r[3]! && K == hex r[4]!
      | none => false
    s := s.check ok s!"tcId {r[0]!}"
  s.report 25

/-- ACVP decapsulation: Algorithm 21, against `K`; the group includes implicit rejections. -/
def acvpDecaps (data : System.FilePath) (P : ParamSet) : IO Bool := do
  let mut s : Suite := { name := label P "ACVP decapsulation" }
  for r in ← records (fileFor data P "acvp_decaps") do
    s := s.check (MlKem.Decaps P (hex r[1]!) (hex r[2]!) == some (hex r[3]!)) s!"tcId {r[0]!}"
  s.report 10

/-- ACVP encapsulationKeyCheck and decapsulationKeyCheck: the §7.2 and §7.3 key checks against
the expected verdicts, five accepted and five rejected keys each. -/
def acvpKeyChecks (data : System.FilePath) (P : ParamSet) : IO Bool := do
  let mut s : Suite := { name := label P "ACVP §7.2 modulus and §7.3 hash checks" }
  for r in ← records (fileFor data P "acvp_ek_check") do
    s := s.check (encapsKeyCheck P (hex r[2]!) == (r[1]! == "1")) s!"ek tcId {r[0]!}"
  for r in ← records (fileFor data P "acvp_dk_check") do
    s := s.check (decapsKeyCheck P (hex r[2]!) == (r[1]! == "1")) s!"dk tcId {r[0]!}"
  s.report 20

/-- Wycheproof keygen_seed: `KeyGen_internal(seed[0:32], seed[32:64])`. -/
def wycheproofKeyGen (data : System.FilePath) (P : ParamSet) : IO Bool := do
  let mut s : Suite := { name := label P "Wycheproof keygen_seed" }
  for r in ← records (fileFor data P "wycheproof_keygen_seed") do
    let seed := hex r[2]!
    let ok := r[1]! == "valid" && match KeyGen_internal P (slice seed 0 32) (slice seed 32 64) with
      | some (ek, dk) => SHA3_256 ek == hex r[3]! && SHA3_256 dk == hex r[4]!
      | none => false
    s := s.check ok s!"tcId {r[0]!}"
  s.report 100

/-- Wycheproof mlkem_test: key generation from the seed, then decapsulation. Cases whose seed or
ciphertext has the wrong length are the invalid ones: §7.3's type checks reject them. -/
def wycheproofDecaps (data : System.FilePath) (P : ParamSet) (expected : Nat) : IO Bool := do
  let mut s : Suite := { name := label P "Wycheproof mlkem_test" }
  for r in ← records (fileFor data P "wycheproof_mlkem") do
    let seed := hex r[2]!
    let c := hex r[4]!
    let keys := if seed.length == 64 then KeyGen_internal P (slice seed 0 32) (slice seed 32 64)
      else none
    let ok := match keys with
      | none => r[1]! == "invalid"
      | some (ek, dk) =>
        SHA3_256 ek == hex r[3]! &&
        match MlKem.Decaps P dk c with
        | some K => r[1]! == "valid" && K == hex r[5]!
        | none => r[1]! == "invalid"
    s := s.check ok s!"tcId {r[0]!}"
  s.report expected

/-- Wycheproof encaps_test: Algorithm 20 with `m` as input. Invalid keys (wrong length, or a
coefficient at or above `q`, the `ModulusOverflow` cases) fail the §7.2 check. -/
def wycheproofEncaps (data : System.FilePath) (P : ParamSet) (expected : Nat) : IO Bool := do
  let mut s : Suite := { name := label P "Wycheproof encaps_test" }
  for r in ← records (fileFor data P "wycheproof_encaps") do
    let ok := match MlKem.Encaps P (hex r[2]!) (hex r[3]!) with
      | some (K, c) => r[1]! == "valid" && SHA3_256 c == hex r[4]! && K == hex r[5]!
      | none => r[1]! == "invalid"
    s := s.check ok s!"tcId {r[0]!}"
  s.report expected

/-- Wycheproof semi_expanded_decaps_test: Algorithm 21 on an expanded key. Invalid cases fail
§7.3's type checks or its hash check (`InvalidDecapsulationKey`). -/
def wycheproofSemiExpanded (data : System.FilePath) (P : ParamSet) : IO Bool := do
  let mut s : Suite := { name := label P "Wycheproof semi_expanded_decaps_test" }
  for r in ← records (fileFor data P "wycheproof_semi_expanded_decaps") do
    let ok := match MlKem.Decaps P (hex r[2]!) (hex r[3]!) with
      | some K => r[1]! == "valid" && K == hex r[4]!
      | none => r[1]! == "invalid"
    s := s.check ok s!"tcId {r[0]!}"
  s.report 9

/-- Every ML-KEM suite for one parameter set. -/
def mlkemSuites (data : System.FilePath) (P : ParamSet) (mlkemTest encapsTest : Nat) :
    IO Bool := do
  let results := [← acvpKeyGen data P, ← acvpEncaps data P, ← acvpDecaps data P,
    ← acvpKeyChecks data P, ← wycheproofKeyGen data P, ← wycheproofDecaps data P mlkemTest,
    ← wycheproofEncaps data P encapsTest, ← wycheproofSemiExpanded data P]
  return results.all id

end XwingMlkem.Vectors
