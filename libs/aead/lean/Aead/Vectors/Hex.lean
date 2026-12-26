/-!
# Hexadecimal fields of the vector files

A field is hexadecimal octets, empty for the empty string, `rep:<count>:<hex>` for `<hex>`
repeated `<count>` times, `seq:<n>` for the `n` octets `0, 1, 2, …` modulo 256, or several of
these joined by `+`. The last three keep long generated messages short.
-/

namespace Aead.Vectors

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parsePlainHex (s : String) : Except String ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then throw s!"odd-length hex '{s}'"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => throw s!"bad hex digit in '{s}'"
  return out

def parsePart (s : String) : Except String ByteArray := do
  match s.splitOn ":" with
  | ["rep", count, hex] =>
    let some n := count.toNat? | throw s!"bad repeat count in '{s}'"
    let unit ← parsePlainHex hex
    let mut out := ByteArray.emptyWithCapacity (n * unit.size)
    for _ in [0:n] do
      out := out ++ unit
    return out
  | ["seq", count] =>
    let some n := count.toNat? | throw s!"bad sequence length in '{s}'"
    return ⟨Array.ofFn (n := n) fun i => UInt8.ofNat i.val⟩
  | [hex] => parsePlainHex hex
  | _ => throw s!"bad field '{s}'"

def parseHex (s : String) : Except String ByteArray := do
  let parts ← (s.splitOn "+").mapM parsePart
  return parts.foldl (· ++ ·) ByteArray.empty

/-- A hexadecimal number of any length, most significant digit first. -/
def parseHexNat (s : String) : Except String Nat :=
  if s.isEmpty then throw "empty number"
  else s.foldl (fun acc c => do
    let some d := hexDigit? c | throw s!"bad hex digit in '{s}'"
    pure ((← acc) * 16 + d)) (pure 0)

def toHex (b : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  b.foldl (fun acc x => acc.push digits[x.toNat / 16]! |>.push digits[x.toNat % 16]!) ""

end Aead.Vectors
