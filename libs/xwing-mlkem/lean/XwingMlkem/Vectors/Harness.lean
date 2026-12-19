import XwingMlkem.Spec.Bytes

/-!
# Known-answer harness

Reads the compact vector files under `crates/ml-kem/tests/data` and
`crates/xwing-mlkem/tests/data` (one case per line, space-separated fields, hex bytes, `-` for an
empty value) and records each mismatch. The `xwing-mlkem-vectors` executable exits nonzero when
any suite has a mismatch or runs a different number of cases than it expects, so a vector file
that loses cases fails too.
-/

namespace XwingMlkem.Vectors

open XwingMlkem.Spec

/-- One hexadecimal digit, or `none`. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Decodes a hex string; `-` is the empty string. Panics on malformed input, because a
malformed vector file is a broken harness, not a spec finding. -/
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
def records (path : System.FilePath) : IO (List (Array String)) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").filterMap fun line =>
    if line.isEmpty || line.startsWith "#" then none
    else some (line.splitOn " ").toArray

/-- The outcome of one suite. -/
structure Suite where
  name : String
  cases : Nat := 0
  failures : Array String := #[]

/-- Records one case, a failure when `ok` is false. -/
def Suite.check (s : Suite) (ok : Bool) (what : String) : Suite :=
  { s with cases := s.cases + 1, failures := if ok then s.failures else s.failures.push what }

/-- Prints the suite's verdict and returns whether it passed with `expected` cases. -/
def Suite.report (s : Suite) (expected : Nat) : IO Bool := do
  let countOk := s.cases == expected
  let ok := s.failures.isEmpty && countOk
  IO.println s!"{if ok then "PASS" else "FAIL"} {s.name}: {s.cases} cases, {s.failures.size} mismatches"
  for f in s.failures.toList.take 10 do
    IO.println s!"  {f}"
  unless countOk do
    IO.println s!"  expected {expected} cases"
  return ok

end XwingMlkem.Vectors
