import Sha1.Vectors.Run

/-!
# The known-answer vector runner

`sha1-vectors [file or directory]…` evaluates the specification on every `.txt` and `.rsp` file
it is given (default `vectors`), prints a count for each kind of vector, and exits with status 1
on any mismatch or unreadable line, or when it found no vectors.
-/

open Sha1.Vectors Sha2.Vectors

/-- The vector files under `path`, sorted by name; `path` itself if it is one. -/
partial def collect (path : System.FilePath) : IO (Array System.FilePath) := do
  if ← path.isDir then
    let entries ← path.readDir
    let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
    sorted.foldlM (fun acc e => return acc ++ (← collect e.path)) #[]
  else if path.extension == some "txt" || path.extension == some "rsp" then
    return #[path]
  else
    return #[]

/-- The outcomes of one file, or the message of its first unreadable line. -/
def evalFile (path : System.FilePath) : IO (Except String (Array Outcome)) := do
  let text ← IO.FS.readFile path
  if path.extension == some "rsp" then
    return (evalRsp text).mapError fun e => s!"{path}: {e}"
  let mut out := #[]
  for (line, i) in (text.splitOn "\n").zipIdx do
    match evalLine line with
    | .error e => return .error s!"{path}:{i + 1}: {e}"
    | .ok none => pure ()
    | .ok (some o) => out := out.push o
  return .ok out

def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then ["vectors"] else args
  let mut files := #[]
  for r in roots do
    files := files ++ (← collect r)
  let mut counts : List (String × Nat × Nat) := []
  let mut failures := 0
  for f in files do
    match ← evalFile f with
    | .error e =>
      IO.eprintln e
      failures := failures + 1
    | .ok outcomes =>
      for o in outcomes do
        let (p, q) := (counts.lookup o.name).getD (0, 0)
        let (p, q) ← if o.ok then pure (p + 1, q) else do
          IO.eprintln s!"{f}: {o.name} mismatch\n  expected {toHex o.expected}\n  got      {toHex o.got}"
          pure (p, q + 1)
        if !o.ok then failures := failures + 1
        counts := (o.name, p, q) :: counts.filter (·.1 ≠ o.name)
  let sorted := counts.toArray.qsort (fun a b => a.1 < b.1)
  for (name, p, q) in sorted do
    IO.println s!"{name}: {p} passed, {q} failed"
  let total := sorted.foldl (fun acc (_, p, q) => acc + p + q) 0
  IO.println s!"{files.size} files, {total} vectors, {failures} failed"
  if failures > 0 || total = 0 then return 1 else return 0
