import Rsa.Vectors.Run

/-!
# The known-answer vector runner

`rsa-vectors [directory] [suite prefix]…` evaluates every suite the directory has in `suites`
(or those whose file name starts with a given prefix) from the vector directory (default
`vectors`). A suite fails on any mismatch or unreadable line, and when its file holds a different
number of cases than the source does (`suites` records each count), so a file that loses or gains
cases fails. The run fails when any suite fails, when a selected suite's file is missing, or when
no suite ran. Lines run on `RSA_VECTORS_THREADS` dedicated tasks (default 4, the lane's thread
share). `vectors-official` holds a committed sample of NIST's CAVP and ACVP-Server sets and
Wycheproof's; `vectors-full`, which git ignores, holds the official cases that sample leaves out,
written by `vectors-official/official.py --full`.
-/

open Rsa.Vectors

/-- Each vector file of a directory and the number of cases its source holds. Each file's header
names its source; `vectors/generate.py` and `vectors-official/official.py` write every file and
assert the same counts. -/
def suites : String → List (String × Nat)
  | "vectors-official" => [
  ("acvp-rsa.txt", 410),
  ("cavp-pkcs1.txt", 359),
  ("cavp-pss.txt", 418),
  ("wycheproof-pkcs1.txt", 301),
  ("wycheproof-pkcs1-gen.txt", 114),
  ("wycheproof-pss.txt", 194)]
  | "vectors-full" => [
  ("cavp-pkcs1-1.txt", 515),
  ("cavp-pkcs1-2.txt", 457),
  ("cavp-pkcs1-3.txt", 117),
  ("cavp-pss-1.txt", 511),
  ("cavp-pss-2.txt", 405),
  ("cavp-pss-3.txt", 114),
  ("wycheproof-pkcs1-1.txt", 824),
  ("wycheproof-pkcs1-2.txt", 739),
  ("wycheproof-pkcs1-3.txt", 561),
  ("wycheproof-pkcs1-4.txt", 485),
  ("wycheproof-pkcs1-5.txt", 425),
  ("wycheproof-pkcs1-6.txt", 373),
  ("wycheproof-pkcs1-7.txt", 216),
  ("wycheproof-pkcs1-8.txt", 216),
  ("wycheproof-pkcs1-9.txt", 216),
  ("wycheproof-pkcs1-10.txt", 39),
  ("wycheproof-pkcs1-gen.txt", 44),
  ("wycheproof-pss-1.txt", 811),
  ("wycheproof-pss-2.txt", 608),
  ("wycheproof-pss-3.txt", 421),
  ("wycheproof-pss-4.txt", 449),
  ("wycheproof-pss-5.txt", 234)]
  | _ => [
  ("digest-info.txt", 7),
  ("sha1.txt", 134),
  ("keys.txt", 28),
  ("pss-vect.txt", 60),
  ("ring-pss-verify.txt", 54),
  ("ring-pss-sign.txt", 20),
  ("ring-pkcs1-verify.txt", 217),
  ("ring-pkcs1-sign.txt", 74),
  ("ring-primitive.txt", 9),
  ("rustcrypto-rsa.txt", 14),
  ("chromium.txt", 25),
  ("crafted-pss.txt", 628),
  ("crafted-pkcs1.txt", 328),
  ("crafted-tls.txt", 120),
  ("crafted-x509.txt", 488),
  ("tor-unprefixed.txt", 112)]

structure Line where
  number : Nat
  text : String
  deriving Inhabited

/-- Runs one suite; `true` when it passes. -/
def runSuite (dir : System.FilePath) (threads : Nat) (file : String) (expected : Nat) :
    IO Bool := do
  let path := dir / file
  unless ← path.pathExists do
    IO.println s!"FAIL {file}: missing"
    return false
  let text ← IO.FS.readFile path
  let lines := ((text.splitOn "\n").zipIdx.map fun (t, i) =>
    ({ number := i + 1, text := t } : Line)).toArray
  let shards := (List.range threads).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range lines.size).filterMap fun i =>
        if i % threads = s then some (i, evalLine lines[i]!.text) else none
  let results := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let mut cases := 0
  let mut failures : Array String := #[]
  let mut tally : List (String × Nat) := []
  for (i, r) in results do
    match r with
    | .error e => failures := failures.push s!"{file}:{i + 1}: unreadable: {e}"
    | .ok none => pure ()
    | .ok (some o) =>
      cases := cases + 1
      let key := s!"{o.kind} {o.got}"
      tally := match tally.lookup key with
        | some n => (key, n + 1) :: tally.filter (·.1 ≠ key)
        | none => (key, 1) :: tally
      if let some f := o.failure then
        failures := failures.push s!"{file}:{i + 1}: {o.kind}: {f}"
  let countOk := cases == expected && cases > 0
  let ok := failures.isEmpty && countOk
  IO.println s!"{if ok then "PASS" else "FAIL"} {file}: {cases} cases, {failures.size} failures"
  for (key, n) in tally.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"    {key}: {n}"
  for f in failures.toList.take 20 do
    IO.println s!"  {f}"
  unless countOk do
    IO.println s!"  expected {expected} cases"
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors"
  let only := args.drop 1
  let threads := ((← IO.getEnv "RSA_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let mut ok := true
  let mut ran := 0
  for (file, expected) in suites ((dir.normalize.fileName).getD "") do
    if only.isEmpty || only.any (file.startsWith ·) then
      ran := ran + 1
      ok := (← runSuite dir threads file expected) && ok
  if ok && ran > 0 then
    IO.println s!"all {ran} suites passed"
    return 0
  else
    IO.println "FAILED"
    return 1
