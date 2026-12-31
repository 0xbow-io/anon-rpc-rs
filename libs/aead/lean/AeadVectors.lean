import Aead.Vectors.Run

/-!
# The known-answer vector runner

`aead-vectors [directory]` evaluates every line of every `.txt` file in the directory (default
`vectors`) and exits with status 1 on any mismatch or unreadable line, on a file missing from or
absent in the directory's `expectedCounts`, or when a file's vector count differs from its entry
there. The counts are those of the sources each file was read from (`vectors/generate.py` and
`vectors-official/official.py` check them as they read), so a file that lost or gained cases
fails here too. `vectors-official` holds a committed sample of NIST's CAVP and ACVP-Server sets
and Wycheproof's; `vectors-full`, which git ignores, holds the official cases that sample leaves
out, written by `vectors-official/official.py --full`. Lines run on `AEAD_VECTORS_THREADS` tasks
(default 4, the lane's thread share).
-/

open Aead.Vectors

/-- Each vector file of a directory and the number of vectors it holds, `<name>/tag-bit-flip`
reruns included. -/
def expectedCounts : String → List (String × Nat)
  | "vectors-full" =>
    [("cavp-gcm-1.txt", 2310), ("cavp-gcm-2.txt", 1706), ("cavp-gcm-3.txt", 3520),
     ("cavp-gcm-4.txt", 2688), ("cavp-gcm-5.txt", 2357), ("cavp-gcm-6.txt", 1809),
     ("cavp-gcm-7.txt", 2935), ("cavp-gcm-8.txt", 2919), ("cavp-gcm-9.txt", 2401),
     ("cavp-gcm-10.txt", 2116), ("cavp-gcm-11.txt", 1595), ("cavp-gcm-12.txt", 3565),
     ("cavp-gcm-13.txt", 2647), ("cavp-gcm-14.txt", 805)]
  | "vectors-official" =>
    [("acvp-aes.txt", 3770), ("cavp-aes.txt", 3608), ("cavp-gcm-1.txt", 4558),
     ("cavp-gcm-2.txt", 5781), ("cavp-gcm-3.txt", 5145), ("cavp-gcm-4.txt", 4828),
     ("cavp-gcm-5.txt", 5282), ("wycheproof-aead.txt", 3003)]
  | _ =>
    [("fips197.txt", 764), ("gcm-spec.txt", 267), ("go-stdlib.txt", 188), ("oracle.txt", 555),
     ("refusals.txt", 28), ("rfc8439.txt", 70), ("rfc8448.txt", 108), ("rfc8452.txt", 92),
     ("ring.txt", 678), ("rustcrypto-aes.txt", 6936), ("rustcrypto.txt", 3927),
     ("xchacha-draft03.txt", 17)]

structure Line where
  file : String
  number : Nat
  text : String
  deriving Inhabited

/-- A value as hex, or `error` for a refusal. -/
def showValue : Option ByteArray → String
  | some b => toHex b
  | none => "error"

inductive Verdict where
  | pass (name : String)
  | fail (name : String) (message : String)

def judge (l : Line) : List Verdict :=
  match evalLine l.text l.number with
  | .error e => [.fail "unreadable" s!"{l.file}:{l.number}: {e}"]
  | .ok outcomes => outcomes.map fun (name, o) =>
    if o.ok then .pass name
    else
      .fail name (s!"{l.file}:{l.number}: {name} mismatch\n  expected {showValue o.expected}" ++
        s!"\n  got      {showValue o.got}")

def bump (counts : List (String × Nat × Nat)) (name : String) (pass : Bool) :
    List (String × Nat × Nat) :=
  let (p, f) := (counts.lookup name).getD (0, 0)
  (name, if pass then (p + 1, f) else (p, f + 1)) :: counts.filter (·.1 ≠ name)

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors"
  let expected := expectedCounts ((dir.normalize.fileName).getD "")
  let entries ← if ← dir.isDir then dir.readDir else pure #[]
  let files := (entries.filter (·.path.extension == some "txt")).qsort
    (fun a b => a.fileName < b.fileName)
  let mut lines : Array Line := #[]
  for f in files do
    let text ← IO.FS.readFile f.path
    for (t, i) in (text.splitOn "\n").zipIdx do
      lines := lines.push { file := f.fileName, number := i + 1, text := t }
  let threads := ((← IO.getEnv "AEAD_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let shards := (List.range threads).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range lines.size).filterMap fun i =>
        if i % threads = s then some (i, judge lines[i]!) else none
  let results := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let mut counts : List (String × Nat × Nat) := []
  let mut perFile : List (String × Nat) := []
  let mut failures := 0
  for (i, vs) in results do
    let file := lines[i]!.file
    for v in vs do
      perFile := (file, (perFile.lookup file).getD 0 + 1) :: perFile.filter (·.1 ≠ file)
      match v with
      | .pass name => counts := bump counts name true
      | .fail name message =>
        failures := failures + 1
        IO.eprintln message
        counts := bump counts name false
  for (name, p, f) in counts.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{name}: {p} passed, {f} failed"
  let mut countErrors := 0
  for f in files do
    let got := (perFile.lookup f.fileName).getD 0
    match expected.lookup f.fileName with
    | some n =>
      IO.println s!"{f.fileName}: {got} vectors"
      if got ≠ n then
        countErrors := countErrors + 1
        IO.eprintln s!"{f.fileName}: {got} vectors, expected {n}"
    | none =>
      countErrors := countErrors + 1
      IO.eprintln s!"{f.fileName}: not in the expected counts ({got} vectors)"
  for (name, _) in expected do
    unless files.any (·.fileName == name) do
      countErrors := countErrors + 1
      IO.eprintln s!"{name}: missing from {dir}"
  let total := counts.foldl (fun acc (_, p, f) => acc + p + f) 0
  IO.println s!"{files.size} files, {total} vectors, {failures} failed, {countErrors} count errors"
  if failures > 0 || countErrors > 0 || total = 0 then return 1 else return 0
