/-
Evaluates the specification on NIST's ACVP-Server ML-DSA sets and Wycheproof's, as
`vectors-official/official.py` writes them into `vectors-full/` (which git ignores), and exits
nonzero on any mismatch or unreadable line, or when a file holds a different number of cases
than `expectedCounts` lists. `ml-dsa-vectors` runs `officialMain` when its first argument is
`vectors-full`. Each line is one case; `official.py`'s docstring gives the line kinds, each source
and the verdict rules.

ACVP's external-μ groups and Wycheproof's Internal cases give ML-DSA.Sign_internal's and
ML-DSA.Verify_internal's message representative `μ` in place of the message, the option FIPS 204
Algorithms 7 and 8 allow at their lines 6 and 7. `signMu` and `verifyMu` are those algorithms
with `μ` given, built from the specification's own definitions; their other lines repeat
`Sign_internal` and `Verify_internal`.
-/
import MlDsa.Spec.External
import MlDsa.Vectors.Harness

open MlDsa.Spec MlDsa.Vectors

namespace MlDsaOfficial

/-- Each vector file and the number of cases it holds. -/
def expectedCounts : List (String × Nat) :=
  [("acvp-keygen.txt", 75), ("acvp-siggen-tr1.txt", 720), ("acvp-siggen.txt", 360),
   ("acvp-sigver.txt", 180), ("wycheproof-sign-44.txt", 157), ("wycheproof-sign-65.txt", 181),
   ("wycheproof-sign-87.txt", 163), ("wycheproof-verify-44.txt", 180),
   ("wycheproof-verify-65.txt", 210), ("wycheproof-verify-87.txt", 241)]

/-- The pre-hash function ACVP names. -/
def preHashOf? : String → Option PreHash
  | "SHA2-224" => some PreHash.SHA224
  | "SHA2-256" => some PreHash.SHA256
  | "SHA2-384" => some PreHash.SHA384
  | "SHA2-512" => some PreHash.SHA512
  | "SHA2-512/224" => some PreHash.SHA512_224
  | "SHA2-512/256" => some PreHash.SHA512_256
  | "SHA3-224" => some PreHash.SHA3_224
  | "SHA3-256" => some PreHash.SHA3_256
  | "SHA3-384" => some PreHash.SHA3_384
  | "SHA3-512" => some PreHash.SHA3_512
  | "SHAKE-128" => some PreHash.SHAKE128
  | "SHAKE-256" => some PreHash.SHAKE256
  | _ => none

/-- FIPS 204 Algorithm 7 with line 6's `μ` given: `Sign_internal` without its own `μ`. -/
def signMu (P : ParamSet) (sk μ rnd : Bytes) : Option Bytes := do
  if sk.length ≠ P.skLen ∨ rnd.length ≠ 32 ∨ μ.length ≠ 64 then none
  let (ρ, K, _, s₁, s₂, t₀) := skDecode P sk
  let AHat ← ExpandA P ρ
  Sign_internal.loop P AHat (NTTVec s₁.toPolyVec) (NTTVec s₂.toPolyVec) (NTTVec t₀.toPolyVec) μ
    (H (K ++ rnd ++ μ) 64) 0

/-- FIPS 204 Algorithm 8 with line 7's `μ` given: `Verify_internal` without its own `μ`. -/
def verifyMu (P : ParamSet) (pk μ σ : Bytes) : Option Bool := do
  if pk.length ≠ P.pkLen ∨ σ.length ≠ P.sigLen ∨ μ.length ≠ 64 then return false
  let (ρ, t₁) := pkDecode P pk
  let (cTilde, z, h) := sigDecode P σ
  match h with
  | none => return false
  | some h =>
    let AHat ← ExpandA P ρ
    let c ← SampleInBall P cTilde
    let t1Scaled : PolyVec := t₁.map fun p => p.map fun x => toZq (x * 2 ^ d)
    let wApprox := NTTInvVec (SubVectorNTT
      (MatrixVectorNTT P.k P.ℓ AHat (NTTVec z.toPolyVec))
      (ScalarVectorNTT (NTT c.toPoly) (NTTVec t1Scaled)))
    let w₁' := UseHintVec P.γ₂ h wApprox
    let cTilde' := H (μ ++ w1Encode P w₁') (P.lam / 4)
    return decide (z.norm < P.γ₁ - P.β) && cTilde == cTilde'

/-- A parameter set by its suffix. -/
def setOf? : String → Option ParamSet
  | "44" => some MLDSA44
  | "65" => some MLDSA65
  | "87" => some MLDSA87
  | _ => none

/-- `valid` is `true`, `invalid` is `false`. -/
def resultOf? : String → Option Bool
  | "valid" => some true
  | "invalid" => some false
  | _ => none

/-- One line's check: `none` when it passes, otherwise what differs. -/
def evalLine (r : Array String) : Option String :=
  let what := s!"{r[0]!} ML-DSA-{r[1]!} {r[2]!}"
  match r[0]!, setOf? r[1]! with
  | "keygen", some P =>
    if r.size != 6 then some s!"{what}: {r.size} fields" else
    match KeyGen_internal P (hex r[3]!) with
    | some (pk, sk) => if pk == hex r[4]! && sk == hex r[5]! then none else some s!"{what}: keys"
    | none => some s!"{what}: no key"
  | "sign", some P =>
    if r.size != 13 then some s!"{what}: {r.size} fields" else
    match resultOf? r[12]! with
    | none => some s!"{what}: unknown result {r[12]!}"
    | some want =>
      let key : Except String (Option Bytes) :=
        if r[7]! == "-" then .ok (some (hex r[8]!))
        else match KeyGen_internal P (hex r[7]!) with
          | none => .ok none
          | some (pk, sk) =>
            if (r[9]! != "-" && pk != hex r[9]!) || (r[8]! != "-" && sk != hex r[8]!) then
              .error "the seed's keys differ"
            else .ok (some sk)
      match key with
      | .error e => some s!"{what}: {e}"
      | .ok key =>
        let (ctx, M) := (hex r[5]!, hex r[10]!)
        let rnd := if r[6]! == "-" then List.replicate 32 0 else hex r[6]!
        let σ : Except String (Option Bytes) := match key with
          | none => .ok none
          | some sk => match r[3]!, preHashOf? r[4]! with
            | "pure", _ => .ok (Sign P sk M ctx rnd)
            | "prehash", some PH => .ok (HashSign P sk M ctx PH rnd)
            | "internal", _ => .ok (Sign_internal P sk M rnd)
            | "mu", _ => .ok (signMu P sk M rnd)
            | i, _ => .error s!"unknown interface {i} or hash {r[4]!}"
        match σ with
        | .error e => some s!"{what}: {e}"
        | .ok σ =>
          if want then
            if σ == some (hex r[11]!) then none
            else some s!"{what} {r[3]!} {r[4]!}: {if σ.isSome then "signature differs" else "no signature"}"
          else if σ.isNone then none
          else some s!"{what} {r[3]!}: expected no signature"
  | "verify", some P =>
    if r.size != 10 then some s!"{what}: {r.size} fields" else
    match resultOf? r[9]! with
    | none => some s!"{what}: unknown result {r[9]!}"
    | some want =>
      let (ctx, pk, M, σ) := (hex r[5]!, hex r[6]!, hex r[7]!, hex r[8]!)
      let got : Except String (Option Bool) := match r[3]!, preHashOf? r[4]! with
        | "pure", _ => .ok (Verify P pk M σ ctx)
        | "prehash", some PH => .ok (HashVerify P pk M σ ctx PH)
        | "internal", _ => .ok (Verify_internal P pk M σ)
        | "mu", _ => .ok (verifyMu P pk M σ)
        | i, _ => .error s!"unknown interface {i} or hash {r[4]!}"
      match got with
      | .error e => some s!"{what}: {e}"
      | .ok got =>
        if (got == some true) == want then none
        else some s!"{what} {r[3]!} {r[4]!}: expected {r[9]!}, got {got}"
  | k, _ => some s!"{what}: unknown kind {k} or parameter set"

/-- One file: `(cases, failure messages)`. Lines run on `n` dedicated tasks, round-robin. -/
def runFile (path : System.FilePath) (n : Nat) : IO (Nat × Array String) := do
  let rs ← records path
  let shards := (List.range n).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range rs.size).filterMap fun i =>
        if i % n = s then (evalLine rs[i]!).map (i, ·) else none
  let failures := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let name := path.fileName.getD ""
  return (rs.size, failures.map fun (i, m) => s!"{name} case {i + 1}: {m}")

/-- Whether a runner's first argument is an official vector directory, `vectors-official` or
`vectors-full`, which `officialMain` reads. -/
def handles : List String → Bool
  | d :: _ => [some "vectors-official", some "vectors-full"].contains (System.FilePath.mk d).normalize.fileName
  | [] => false

def officialMain (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors-full"
  let n ← threads
  let entries ← if ← dir.isDir then dir.readDir else pure #[]
  let files := (entries.filter (·.path.extension == some "txt")).map (·.fileName) |>.qsort (· < ·)
  let mut ok := true
  let mut total := 0
  for f in files do
    let start ← IO.monoMsNow
    let (cases, failures) ← runFile (dir / f) n
    total := total + cases
    let countOk := expectedCounts.lookup f == some cases
    let pass := failures.isEmpty && countOk
    ok := ok && pass
    IO.println s!"{if pass then "PASS" else "FAIL"} {f}: {cases} cases, {failures.size} failures, {(← IO.monoMsNow) - start} ms"
    for m in failures.toList.take 20 do IO.println s!"  {m}"
    unless countOk do IO.println s!"  expected {expectedCounts.lookup f} cases"
  for (name, _) in expectedCounts do
    unless files.contains name do
      ok := false
      IO.println s!"FAIL {name}: missing from {dir}"
  IO.println s!"{files.size} files, {total} cases: {if ok && total > 0 then "PASS" else "FAIL"}"
  return if ok && total > 0 then 0 else 1

end MlDsaOfficial
