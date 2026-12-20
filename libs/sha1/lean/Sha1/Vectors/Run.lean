import Sha1.Spec
import Sha2.Vectors.Hex

/-!
# Evaluating SHA-1 vectors

A `.txt` line is a function name followed by `key=value` fields, with `#` starting a comment:

* `sha1 msg=<M> md=<digest>`: `Spec.Bytes.sha1 M` is `digest`.
* `sha1-compress state=<H> block=<B> out=<H'>`: `Spec.Bytes.sha1Compress H B` is `H'`.

Hex fields take `Sha2.Vectors.parseHex`'s forms, `rep:<count>:<hex>` included.

A `.rsp` file is one of NIST CAVP's SHA-1 response files, read as CAVP writes them: `Len`, `Msg`
and `MD` records, where `Len = 0` stands for the empty message whatever `Msg` holds, and the Monte
Carlo file's `Seed` followed by one `MD` per checkpoint.
-/

namespace Sha1.Vectors

open Sha2.Vectors

/-- The result of one vector: its kind, and the computed and expected values. -/
structure Outcome where
  name : String
  got : ByteArray
  expected : ByteArray

def Outcome.ok (o : Outcome) : Bool := o.got.data == o.expected.data

abbrev Fields := List (String × String)

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

def Fields.hex (fs : Fields) (k : String) : Except String ByteArray :=
  match fs.lookup k with
  | some v => parseHex v
  | none => throw s!"missing field '{k}'"

/-- One `.txt` line: `none` for a blank or comment line. -/
def evalLine (line : String) : Except String (Option Outcome) := do
  let t := line.trimAscii.toString
  if t.isEmpty || t.startsWith "#" then return none
  match t.splitOn " " |>.filter (· ≠ "") with
  | [] => return none
  | name :: words =>
    let fs ← parseFields words
    match name with
    | "sha1" =>
      return some ⟨name, Spec.Bytes.sha1 (← fs.hex "msg"), ← fs.hex "md"⟩
    | "sha1-compress" =>
      return some ⟨name, Spec.Bytes.sha1Compress (← fs.hex "state") (← fs.hex "block"),
        ← fs.hex "out"⟩
    | _ => throw s!"unknown function '{name}'"

/-- A `key = value` line of a CAVP response file. -/
def rspField (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | [k, v] => some (k.trimAscii.toString, v.trimAscii.toString)
  | _ => none

/-- The Monte Carlo test of NIST's SHA Validation System: from `seed`, each checkpoint
hashes the last three digests concatenated, 1000 times, and the last digest seeds the next. -/
def monteCheckpoint (seed : ByteArray) : ByteArray := Id.run do
  let mut md0 := seed
  let mut md1 := seed
  let mut md2 := seed
  for _ in [0:1000] do
    let next := Spec.Bytes.sha1 (md0 ++ md1 ++ md2)
    md0 := md1
    md1 := md2
    md2 := next
  return md2

/-- Every record of a CAVP response file, in order. -/
def evalRsp (text : String) : Except String (Array Outcome) := do
  let mut out : Array Outcome := #[]
  let mut len : Option Nat := none
  let mut msg : Option ByteArray := none
  let mut seed : Option ByteArray := none
  for line in text.splitOn "\n" do
    let some (k, v) := rspField line | continue
    match k with
    | "Len" =>
      let some n := v.toNat? | throw s!"bad Len '{v}'"
      len := some n
    | "Msg" => msg := some (← parseHex v)
    | "Seed" => seed := some (← parseHex v)
    | "MD" =>
      let expected ← parseHex v
      match seed, len, msg with
      | some s, _, _ =>
        let md := monteCheckpoint s
        out := out.push ⟨"cavp-monte", md, expected⟩
        seed := some md
      | none, some n, some m =>
        if n % 8 ≠ 0 then throw s!"Len {n} is not whole bytes"
        let m := if n = 0 then ByteArray.empty else m
        out := out.push ⟨"cavp-msg", Spec.Bytes.sha1 m, expected⟩
        len := none
        msg := none
      | none, _, _ => throw "MD before Len and Msg"
    | _ => pure ()
  return out

end Sha1.Vectors
