import MlDsa.Spec.Params

/-!
# Known-answer harness

Reads the compact vector files under `vectors/` (one case per line, space-separated fields, hex
bytes, `-` for an empty value, `#` for comments) and checks each case. A suite fails when any
case mismatches or when it runs a different number of cases than it expects, so a vector file
that loses cases fails too. Cases run on at most `threads` dedicated threads, round-robin.
-/

namespace MlDsa.Vectors

open MlDsa.Spec

/-- One hexadecimal digit, or `none`. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Decodes a hex string; `-` is the empty string. Panics on malformed input, because a
malformed vector file is a broken harness, not a specification finding. -/
def hex (s : String) : Bytes :=
  if s == "-" then [] else
  let cs := s.toList
  if cs.length % 2 != 0 then panic! s!"odd-length hex: {s}" else
  let rec go : List Char → Bytes
    | a :: b :: rest =>
      match hexDigit a, hexDigit b with
      | some x, some y => UInt8.ofNat (16 * x + y) :: go rest
      | _, _ => panic! s!"bad hex: {s}"
    | _ => []
  go cs

/-- Encodes bytes as lowercase hex, for mismatch reports. -/
def toHex (b : Bytes) : String :=
  let d (x : Nat) : Char := "0123456789abcdef".toList[x]!
  String.ofList (b.flatMap fun x => [d (x.toNat / 16), d (x.toNat % 16)])

/-- The records of a vector file: its non-comment lines split on spaces. -/
def records (path : System.FilePath) : IO (Array (Array String)) := do
  let text ← IO.FS.readFile path
  return ((text.splitOn "\n").filterMap fun line =>
    if line.isEmpty || line.startsWith "#" then none
    else some (line.splitOn " ").toArray).toArray

/-- A decimal field, panicking on anything else (a broken harness). -/
def num (s : String) : Nat := s.toNat!

/-- A signed decimal field. -/
def int (s : String) : Int := s.toInt!

/-- The parameter set a vector file names by its suffix. -/
def paramSet (s : String) : ParamSet :=
  match s with
  | "44" => MLDSA44
  | "65" => MLDSA65
  | "87" => MLDSA87
  | _ => panic! s!"unknown parameter set {s}"

/-- The number of worker threads, from `MLDSA_VECTOR_THREADS` (default 4, the lane's limit). -/
def threads : IO Nat := do
  let n := ((← IO.getEnv "MLDSA_VECTOR_THREADS").bind String.toNat?).getD 4
  return max n 1

/-- Runs `check` on every case on dedicated threads and reports the suite: `check` returns
`none` for a match and a description otherwise. Passes when nothing mismatched and exactly
`expected` cases ran. -/
def runSuite {α : Type} [Inhabited α] (name : String) (expected : Nat) (cases : Array α)
    (check : α → Option String) : IO Bool := do
  let n ← threads
  let t0 ← IO.monoMsNow
  let chunks := (List.range n).map fun t =>
    (List.range cases.size).filter (· % n == t) |>.map (cases[·]!)
  let tasks := chunks.map fun chunk =>
    Task.spawn (prio := .dedicated) fun _ => chunk.filterMap check
  let mut failures : Array String := #[]
  for t in tasks do
    failures := failures ++ (← IO.wait t).toArray
  let t1 ← IO.monoMsNow
  let countOk := cases.size == expected
  let ok := failures.isEmpty && countOk
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}: {cases.size} cases, \
    {failures.size} mismatches ({t1 - t0} ms)"
  for f in failures.toList.take 10 do
    IO.println s!"  {f}"
  unless countOk do
    IO.println s!"  expected {expected} cases"
  return ok

end MlDsa.Vectors
