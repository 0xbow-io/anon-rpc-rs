/-
The Lean model of the state file decoders and the consensus parameter table, for the parity
runner (`Parity.lean`). Aeneas can't extract `decode_guards`, `decode_cbt` or
`NetParams::from_pairs`: they split on str patterns, collect into vectors and match on string
names. `run` gives a vector's result line, its kind first, or the kind and `error` for a line the
kind cannot read. `parity/state.py` writes the vectors. The models are the specifications
(`AnonRpcTor.Spec.State`, `AnonRpcTor.Spec.Params`).

- `state-guards HEX`: the guard file `HEX` decoded: `ok`, then each sampled guard as
  `ED:RSA:ADDED:CONFIRMED:UNLISTED:A.B.C.D:PORT:IPV6` with `-` for a field it lacks and `IPV6` as
  `HEX/PORT`, joined by `,`, then the confirmed guards' positions in the sample, joined by `,`.
  An empty list is `-`. A refusal is its name, with the line number where it has one.
- `state-cbt HEX`: the timeout file `HEX` decoded: `ok` and the entries joined by `,`, or `-`
  for none, or the refusal as for `state-guards`.
- `params PAIRS NAMES`: `NetParams::from_pairs` on `PAIRS`, `name=value` joined by `,` or `-`
  for none, then `get` of each of `NAMES`, joined by `,`: `ok` and the values, `-` for a name the
  client doesn't read, or `too-many` for a refused list.
-/
import AnonRpcTor.Spec.Params
import AnonRpcTor.Spec.State
import AnonRpcTor.Parity.Link

open AnonRpcTor.Spec.State

namespace Parity.State

/-- A refusal as the vectors name it. -/
def error : Error → String
  | .tooLong => "too-long"
  | .missingNewline => "missing-newline"
  | .badHeader => "bad-header"
  | .tooManyLines => "too-many-lines"
  | .badLine n => s!"bad-line {n}"
  | .unknownConfirmed n => s!"unknown-confirmed {n}"
  | .duplicateConfirmed n => s!"duplicate-confirmed {n}"
  | .tooManyGuards => "too-many-guards"
  | .overlappingIds => "overlapping-ids"

/-- A list joined by `,`, or `-` for none. -/
def joined (l : List String) : String := if l.isEmpty then "-" else ",".intercalate l

def opt : Option Nat → String
  | some v => toString v
  | none => "-"

def guard (g : Guard) : String :=
  let hex := Parity.Link.hex
  let (octets, port) := g.ipv4
  let v6 := match g.ipv6 with
    | some (ip, p) => s!"{hex ip}/{p}"
    | none => "-"
  s!"{hex g.ids.1}:{hex g.ids.2}:{g.added}:{opt g.confirmed}:{opt g.unlisted}:" ++
    ".".intercalate (octets.map toString) ++ s!":{port}:{v6}"

def guardsLine (input : List Nat) : String :=
  match decodeGuards input with
  | .ok (sample, confirmed) =>
    let positions := confirmed.map fun i =>
      toString ((sample.map (·.ids)).idxOf i)
    s!"ok {joined (sample.map guard)} {joined positions}"
  | .error e => error e

def cbtLine (input : List Nat) : String :=
  match decodeCbt input with
  | .ok times => s!"ok {joined (times.map toString)}"
  | .error e => error e

def pairs (s : String) : Option (List (String × Int)) :=
  if s = "-" then some [] else
  (s.splitOn ",").mapM fun p => match p.splitOn "=" with
    | [k, v] => v.toInt?.map (k, ·)
    | _ => none

def paramsLine (ps : List (String × Int)) (names : List String) : String :=
  match AnonRpcTor.Spec.Params.fromPairs ps with
  | some values =>
    let got := names.map fun n => match AnonRpcTor.Spec.Params.get values n with
      | some v => toString v
      | none => "-"
    s!"ok {joined got}"
  | none => "too-many"

/-- One vector's result line: its kind, then the kind's result, or `error` for a line the kind
cannot read. -/
def run (line : String) : String :=
  let result := match line.splitOn " " with
    | ["state-guards", field] => (Parity.Link.unhex field.toList).map guardsLine
    | ["state-cbt", field] => (Parity.Link.unhex field.toList).map cbtLine
    | ["params", ps, names] => (pairs ps).map (paramsLine · (names.splitOn ","))
    | _ => none
  match line.splitOn " " with
  | kind :: _ => kind ++ " " ++ result.getD "error"
  | [] => "error"

end Parity.State
