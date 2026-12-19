import Sha2.Vectors.Run

/-!
# The known-answer vector runner

`sha2-vectors [file or directory]…` evaluates every line of every `.txt` file it is given
(default `vectors`) and exits with status 1 on any mismatch or unreadable line, or when it found
no vectors. Lines run on `SHA2_VECTORS_THREADS` tasks (default 4, the lane's thread share).
`vectors-official` holds a committed sample of NIST's CAVP and ACVP-Server sets and Wycheproof's;
`vectors-full`, which git ignores, holds the official cases that sample leaves out, written by
`vectors-official/official.py --full`.
-/

open Sha2.Vectors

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
  | skip
  | pass (name : String)
  | fail (name : String) (message : String)

def judge (l : Line) : Verdict :=
  match evalLine l.text with
  | .error e => .fail "parse" s!"{l.file}:{l.number}: {e}"
  | .ok none => .skip
  | .ok (some (name, o)) =>
    if o.ok then .pass name
    else
      .fail name (s!"{l.file}:{l.number}: {name} mismatch\n  expected {showValue o.expected}" ++
        s!"\n  got      {showValue o.got}")

partial def collect (path : System.FilePath) : IO (Array System.FilePath) := do
  if ← path.isDir then
    let entries ← path.readDir
    let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
    sorted.foldlM (fun acc e => return acc ++ (← collect e.path)) #[]
  else if path.extension == some "txt" then
    return #[path]
  else
    return #[]

def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then ["vectors"] else args
  let mut files := #[]
  for r in roots do
    files := files ++ (← collect r)
  let mut lines : Array Line := #[]
  for f in files do
    let text ← IO.FS.readFile f
    for (t, i) in (text.splitOn "\n").zipIdx do
      lines := lines.push { file := f.toString, number := i + 1, text := t }
  let threads := ((← IO.getEnv "SHA2_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let shards := (List.range threads).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range lines.size).filterMap fun i =>
        if i % threads = s then some (i, judge lines[i]!) else none
  let results := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let mut counts : List (String × Nat × Nat) := []
  let mut failures := 0
  for (_, v) in results do
    match v with
    | .skip => pure ()
    | .pass name =>
      counts := match counts.lookup name with
        | some (p, f) => (name, p + 1, f) :: counts.filter (·.1 ≠ name)
        | none => (name, 1, 0) :: counts
    | .fail name message =>
      failures := failures + 1
      IO.eprintln message
      counts := match counts.lookup name with
        | some (p, f) => (name, p, f + 1) :: counts.filter (·.1 ≠ name)
        | none => (name, 0, 1) :: counts
  let sorted := counts.toArray.qsort (fun a b => a.1 < b.1)
  for (name, p, f) in sorted do
    IO.println s!"{name}: {p} passed, {f} failed"
  let total := sorted.foldl (fun acc (_, p, f) => acc + p + f) 0
  IO.println s!"{files.size} files, {total} vectors, {failures} failed"
  if failures > 0 || total = 0 then return 1 else return 0
