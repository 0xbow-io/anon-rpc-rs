/-
The Lean model of the link handshake's loops, for the parity runner (`Parity.lean`). Aeneas
can't extract `negotiate`, `versions_body`, `Certs::parse` with `get` and `only`, or
`Netinfo::parse`: they loop over iterators or return early from loops. `run` gives a vector's
result line, its
kind first, or the kind and `error` for a line the kind cannot read. `parity/link.py` writes the
vectors. The model is the specification (`AnonRpcTor.Spec.Link`) with the client's versions,
4 and 5.

- `link-versions HEX`: the link protocol the VERSIONS body `HEX` gives, `ok V`, or `odd` for an
  odd length and `none` for no common version.
- `link-versions-body -`: the client's VERSIONS body in hex.
- `link-certs HEX`: `truncated` when the CERTS body `HEX` ends first. Otherwise `ok`, then the
  certificates as `TYPE:HEX` joined by `,` (`-` for none). Then, for each type 0 to 7, what
  `only` returns: `o` for one, `m` for missing, `d` for duplicate. Last, what `get` returns, joined
  by `,`: `=` and the first certificate's octets in hex, or `-` for none.
- `link-netinfo HEX`: `truncated` when the NETINFO body `HEX` ends first, or `ok TIME ADDR` with
  `ADDR` as `v4:HEX`, `v6:HEX` or `other`.
-/
import AnonRpcTor.Spec.Link

open AnonRpcTor.Spec AnonRpcTor.Spec.Link

namespace Parity.Link

/-- The client's link protocol versions. -/
def ours : List Nat := [4, 5]

/-- The value of a hexadecimal digit. -/
def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The octets a hexadecimal string spells. -/
def unhex : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: rest => do
    let hi ← digit a
    let lo ← digit b
    let tail ← unhex rest
    some ((16 * hi + lo) :: tail)
  | [_] => none

/-- Octets in lowercase hexadecimal. -/
def hex (l : List Nat) : String :=
  String.join (l.map fun x =>
    let d := fun n => "0123456789abcdef".toList.getD n '0'
    String.ofList [d (x / 16), d (x % 16)])

def versions (body : List Nat) : String :=
  match negotiate ours body with
  | .ok v => s!"ok {v}"
  | .error .oddLength => "odd"
  | .error .noCommon => "none"

def certsLine (body : List Nat) : String :=
  match certs body with
  | none => "truncated"
  | some cs =>
    let entries := if cs.isEmpty then "-"
      else ",".intercalate (cs.map fun c => s!"{c.1}:{hex c.2}")
    let types := List.range 8
    let onlys := String.ofList (types.map fun t => match onlyCert cs t with
      | .ok _ => 'o'
      | .error .missing => 'm'
      | .error .duplicate => 'd')
    let gets := ",".intercalate (types.map fun t =>
      match cs.find? (·.1 = t) with
      | some c => "=" ++ hex c.2
      | none => "-")
    s!"ok {entries} {onlys} {gets}"

def addr : Addr → String
  | .v4 o => s!"v4:{hex o}"
  | .v6 o => s!"v6:{hex o}"
  | .other => "other"

def netinfoLine (body : List Nat) : String :=
  match netinfo body with
  | none => "truncated"
  | some (t, a) => s!"ok {t} {addr a}"

/-- One vector's result line: its kind, then the kind's result, or `error` for a line the kind
cannot read. -/
def run (line : String) : String :=
  match line.splitOn " " with
  | [kind, field] =>
    let body := unhex field.toList
    let result := match kind, body with
      | "link-versions", some b => some (versions b)
      | "link-versions-body", _ => some (hex (versionsBody ours))
      | "link-certs", some b => some (certsLine b)
      | "link-netinfo", some b => some (netinfoLine b)
      | _, _ => none
    kind ++ " " ++ result.getD "error"
  | _ => "error"

end Parity.Link
