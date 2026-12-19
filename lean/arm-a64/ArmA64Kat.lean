import ArmA64.Kat

/-!
# The hardware known-answer runner

`arm-a64-kat [file or directory]…` evaluates every line of every `.txt` file it is given (default
`vectors`) with the instruction models and exits with status 1 on any line where the model's
result differs from the CPU's, on an unreadable line, or when it found no lines. It prints the
count of lines per intrinsic. `vectors/` holds a committed sample of the CPU's answers; `kat.sh`
writes the full run (100,000 per intrinsic) outside the repository and runs this on it.
-/

open ArmA64.Kat

partial def collect (path : System.FilePath) : IO (Array System.FilePath) := do
  if ← path.isDir then
    let entries ← path.readDir
    let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
    sorted.foldlM (fun acc e => return acc ++ (← collect e.path)) #[]
  else if path.extension == some "txt" then
    return #[path]
  else
    return #[]

/-- The most mismatches printed before the runner only counts them. -/
def maxReported : Nat := 20

structure Tally where
  counts : List (String × Nat) := []
  failures : Nat := 0

def Tally.add (t : Tally) (name : String) : Tally :=
  let n := (t.counts.lookup name).getD 0
  { t with counts := (name, n + 1) :: t.counts.filter (·.1 ≠ name) }

partial def runFile (file : System.FilePath) (t : Tally) : IO Tally := do
  let h ← IO.FS.Handle.mk file .read
  let rec go (number : Nat) (t : Tally) : IO Tally := do
    let line ← h.getLine
    if line.isEmpty then return t
    let text := String.ofList (line.toList.reverse.dropWhile Char.isWhitespace).reverse
    match evalLine text with
    | .error e =>
      if t.failures < maxReported then IO.eprintln s!"{file}:{number}: {e}"
      go (number + 1) { t with failures := t.failures + 1 }
    | .ok none => go (number + 1) t
    | .ok (some (name, ok, got, expected)) =>
      let t := t.add name
      if ok then go (number + 1) t else
        if t.failures < maxReported then
          IO.eprintln s!"{file}:{number}: {name} mismatch\n  cpu   {expected}\n  model {got}"
        go (number + 1) { t with failures := t.failures + 1 }
  go 1 t

def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then ["vectors"] else args
  let mut files : Array System.FilePath := #[]
  for r in roots do
    files := files ++ (← collect r)
  let mut t : Tally := { }
  for f in files do
    t ← runFile f t
  let total := t.counts.foldl (fun acc (_, n) => acc + n) 0
  for (name, n) in t.counts.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{name}: {n}"
  IO.println s!"{total} lines in {files.size} files, {t.failures} failures"
  if total == 0 || t.failures > 0 then return 1
  return 0
