import Inflate

/-!
# The known-answer vector runner

`inflate-vectors [file]` evaluates every line of the vector file (default
`../vectors/inflate.txt`) with `Inflate.Spec.decompress` and exits with status 1 on any mismatch
or unreadable line, or when the file holds other than `expectedCases` cases. A line is
`W CAP IN ok OUT REST` or `W CAP IN err NAME`, as `vectors/generate.py` describes.
-/

open Inflate.Spec

/-- The cases `vectors/generate.py` writes. -/
def expectedCases : Nat := 881

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex (s : String) : Except String ByteArray := do
  if s == "-" then return ByteArray.empty
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then throw s!"odd-length hex"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => throw s!"bad hex digit"
  return out

def toHex (b : ByteArray) : String :=
  if b.size == 0 then "-" else
  let digits := "0123456789abcdef".toList.toArray
  b.foldl (fun acc x => acc.push digits[x.toNat / 16]! |>.push digits[x.toNat % 16]!) ""

def verdict : Except Fault (ByteArray × Nat) → String
  | .ok (out, rest) => s!"ok {toHex out} {rest}"
  | .error fault => s!"err {fault.name}"

/-- The spec's verdict on a line and the line's own, or why the line is unreadable. -/
def judge (line : String) : Except String (String × String) := do
  match line.splitOn " " with
  | wrapper :: cap :: stream :: expected =>
    let wrapper ← match wrapper with
      | "z" => pure Wrapper.zlib
      | "g" => pure Wrapper.gzip
      | _ => throw s!"unknown wrapper {wrapper}"
    let cap ← if cap == "-" then pure none else match cap.toNat? with
      | some n => pure (some n)
      | none => throw s!"bad cap {cap}"
    let input ← parseHex stream
    return (verdict (decompress wrapper input cap), " ".intercalate expected)
  | _ => throw "too few fields"

def main (args : List String) : IO UInt32 := do
  let path := args.headD "../vectors/inflate.txt"
  let lines := (← IO.FS.lines path).toList.filter (fun l => !l.startsWith "#" && !l.isEmpty)
  let mut failures := 0
  let mut number := 0
  for line in lines do
    number := number + 1
    match judge line with
    | .error e =>
      IO.eprintln s!"{path} case {number}: unreadable: {e}"
      failures := failures + 1
    | .ok (got, want) =>
      if got != want then
        IO.eprintln s!"{path} case {number}: want {want.take 80}, got {got.take 80}"
        failures := failures + 1
  if lines.length != expectedCases then
    IO.eprintln s!"{path} holds {lines.length} cases, want {expectedCases}"
    return 1
  if failures > 0 then
    IO.eprintln s!"{failures} of {lines.length} cases failed"
    return 1
  IO.println s!"{path}: {lines.length} cases passed"
  return 0
