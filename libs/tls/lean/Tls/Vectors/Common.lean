import Sha2.Vectors.Hex
import Tls

/-!
# Vector files and checks

A vector line is an action name followed by `key=value` fields; `#` starts a comment line. Every
comparison a suite makes is one check, recorded with its name, so the runner can report and count
them. An unreadable line or field is an error of the whole file, not a skipped check.
-/

namespace Tls.Vectors

open Tls.Spec

/-- A line's fields. -/
abbrev Fields := List (String × String)

/-- One vector line: its action, its fields, and where it came from. -/
structure Line where
  action : String
  fields : Fields
  number : Nat

/-- The fields of `key=value` words. -/
def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

/-- The vector lines of a file's text: blank and `#` lines skipped. -/
def parseLines (text : String) : Except String (List Line) := do
  let mut out := #[]
  for (t, i) in (text.splitOn "\n").zipIdx do
    let t := t.trimAscii.toString
    if t.isEmpty || t.startsWith "#" then continue
    match t.splitOn " " |>.filter (· ≠ "") with
    | [] => continue
    | action :: words =>
      match parseFields words with
      | .ok fields => out := out.push { action, fields, number := i + 1 }
      | .error e => throw s!"line {i + 1}: {e}"
  return out.toList

def Fields.str (fs : Fields) (k : String) : Except String String :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def Fields.hex (fs : Fields) (k : String) : Except String ByteArray := do
  Sha2.Vectors.parseHex (← fs.str k)

def Fields.hex? (fs : Fields) (k : String) : Except String (Option ByteArray) :=
  match fs.lookup k with
  | some v => some <$> Sha2.Vectors.parseHex v
  | none => pure none

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  let v ← fs.str k
  if v.startsWith "0x" then
    let b ← Sha2.Vectors.parseHex (v.drop 2).toString
    pure (bytesToNat b)
  else match v.toNat? with
    | some n => pure n
    | none => throw s!"field '{k}' is not a number: '{v}'"

def toHex (b : ByteArray) : String := Sha2.Vectors.toHex b

/-- One comparison's outcome. -/
structure Check where
  name : String
  ok : Bool
  detail : String

/-- An evaluation: records checks, or fails on unreadable input. -/
abbrev Eval := StateT (Array Check) (Except String)

def Eval.fail {α : Type} (msg : String) : Eval α := throw msg

def liftE {α : Type} : Except String α → Eval α
  | .ok a => pure a
  | .error e => throw e

def check (name : String) (ok : Bool) (detail : String := "") : Eval Unit :=
  modify (·.push { name, ok, detail })

def checkBytes (name : String) (expected got : ByteArray) : Eval Unit :=
  check name (bytesEq expected got) s!"expected {toHex expected}\n  got      {toHex got}"

def checkOpt (name : String) (expected : ByteArray) (got : Option ByteArray) : Eval Unit :=
  match got with
  | some g => checkBytes name expected g
  | none => check name false s!"expected {toHex expected}\n  got      none"

def checkEq {α : Type} [DecidableEq α] [Repr α] (name : String) (expected got : α) : Eval Unit :=
  check name (decide (expected = got)) s!"expected {repr expected}\n  got      {repr got}"

/-- The value of an `Option`, or an error naming what was missing. -/
def need {α : Type} (what : String) : Option α → Eval α
  | some a => pure a
  | none => throw s!"cannot compute {what}"

/-- The value of an `Except`, or an error naming what failed. -/
def needE {ε α : Type} [Repr ε] (what : String) : Except ε α → Eval α
  | .ok a => pure a
  | .error e => throw s!"{what}: {repr e}"

end Tls.Vectors
