import X509.Vectors.Run
import X509OfficialVectors

/-!
# The known-answer vector runner

`x509-vectors [directory] [suite prefix]…` evaluates every suite in `suites` (or those whose file
name starts with a given prefix) from the vector directory (default `vectors`). A suite fails on
any mismatch or unreadable line, and when its file holds a different number of cases than the
source does (`suites` records each count), so a file that loses or gains cases fails. The run
fails when any suite fails, when a selected suite's file is missing, or when no suite ran. Work
runs on `X509_VECTORS_THREADS` dedicated tasks (default 4, the lane's thread share): a suite's
lines are spread over them, except in `mtc-merkle.txt`, whose lines run in turn and spread their
own trees over them. A directory named `vectors-official` or `vectors-full` runs
`X509OfficialVectors` instead.
-/

open X509.Vectors

/-- Each vector file and the number of cases its source holds. Each file's header names its
source; `vectors/generate.py` writes every file and asserts the same counts. -/
def suites : List (String × Nat) := [
  ("der.txt", 118),
  ("mtc-merkle.txt", 19),
  ("chromium-signed-data.txt", 37),
  ("webpki.txt", 6),
  ("platform-verifier.txt", 21),
  ("rustls-names.txt", 191),
  ("rfc9881.txt", 18),
  ("pkits.txt", 72),
  ("generated-certs.txt", 84),
  ("generated-chains.txt", 125),
  ("generated-bounds.txt", 10),
  ("generated-mtc.txt", 32),
  ("fuzz-differential.txt", 13)]

/-- Suites whose lines run one after another, each spreading its own work over the threads. -/
def sequentialSuites : List String := ["mtc-merkle.txt"]

/-- Runs one suite; `true` when it passes. -/
def runSuite (dir : System.FilePath) (threads : Nat) (file : String) (expected : Nat) :
    IO Bool := do
  let path := dir / file
  unless ← path.pathExists do
    IO.println s!"FAIL {file}: missing"
    return false
  let text ← IO.FS.readFile path
  let lines := (text.splitOn "\n").toArray
  let results : Array (Nat × Except String (Option Outcome)) :=
    if sequentialSuites.contains file then
      lines.zipIdx.map fun (l, i) => (i, evalLine threads l)
    else
      let shards := (List.range threads).map fun s =>
        Task.spawn (prio := .dedicated) fun _ =>
          (List.range lines.size).filterMap fun i =>
            if i % threads = s then some (i, evalLine 1 lines[i]!) else none
      (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let mut cases := 0
  let mut failures : Array String := #[]
  let mut tally : List (String × Nat) := []
  for (i, r) in results do
    match r with
    | .error e => failures := failures.push s!"{file}:{i + 1}: unreadable: {e}"
    | .ok none => pure ()
    | .ok (some o) =>
      cases := cases + 1
      let key := s!"{o.kind} {o.got.take 60}"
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
  for f in failures.toList.take 40 do
    IO.println s!"  {f}"
  unless countOk do
    IO.println s!"  expected {expected} cases"
  return ok

def main (args : List String) : IO UInt32 := do
  if X509Official.handles args then return (← X509Official.officialMain args)
  let dir : System.FilePath := args.headD "vectors"
  let only := args.drop 1
  let threads := ((← IO.getEnv "X509_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let mut ok := true
  let mut ran := 0
  for (file, expected) in suites do
    if only.isEmpty || only.any (file.startsWith ·) then
      ran := ran + 1
      ok := (← runSuite dir threads file expected) && ok
  if ok && ran > 0 then
    IO.println s!"all {ran} suites passed"
    return 0
  else
    IO.println "FAILED"
    return 1
