/-
A router status entry's `w` item (dir-spec consensus-formats.md, item `w`): `"w" Keyword=value ..`,
at most once. `Bandwidth` and `Measured` values are 32-bit unsigned integers in decimal, and
`Unmeasured=1` marks a bandwidth not based on three or more measurements.

The client reads the line as Arti 0.49 does (tor-netdoc `RelayBandwidth` from `ParamValues<u32>`):
- the arguments are the pieces between single spaces, empty pieces skipped (`splitSp`);
- each piece is `key=value`, split at its first `=`, and its value must read as a `u32`, as
  `u32::from_str` reads it (`decU32`: decimal digits, an optional leading `+`). dir-spec says to
  ignore unknown keywords; a piece without `=` or with a value that is not a `u32` is refused
  whatever its keyword, as Arti refuses it;
- a later pair for a key replaces an earlier one, and more than `pairsMax` distinct keys are
  refused (`pairsRead`);
- `weightOf`: no `Bandwidth` is an unmeasured weight of 0; `Unmeasured` absent or 0 makes the
  bandwidth measured, 1 unmeasured, and another value is refused.
-/
import AnonRpcTor.Spec.DirSplit

namespace AnonRpcTor.Spec.Netdoc

/-- The pieces of `l` between single spaces (0x20), the empty ones left out. -/
def splitSp (l : List Nat) : List (List Nat) := pieces 32 true l

example : splitSp (ascii "Bandwidth=20  Unmeasured=1 ") = [ascii "Bandwidth=20", ascii "Unmeasured=1"] := by
  decide

/-- An ASCII decimal digit. -/
def isDigit (b : Nat) : Bool := 48 ≤ b && b ≤ 57

/-- The value of a string of decimal digits, most significant first. -/
def digitsVal (l : List Nat) : Nat := l.foldl (fun acc d => acc * 10 + (d - 48)) 0

/-- `u32::MAX`. -/
def u32Max : Nat := 4294967295

/-- A 32-bit unsigned integer in decimal (dir-spec), with the optional leading `+` that
`u32::from_str` takes. -/
def decU32 (l : List Nat) : Option Nat :=
  let ds := match l with
    | 43 :: d :: r => d :: r
    | _ => l
  if ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ u32Max then some (digitsVal ds) else none

example : decU32 (ascii "4294967295") = some 4294967295 := by decide
example : decU32 (ascii "4294967296") = none := by decide
example : decU32 (ascii "+7") = some 7 := by decide
example : decU32 (ascii "+") = none := by decide
example : decU32 (ascii "") = none := by decide
example : decU32 (ascii "1x") = none := by decide

/-- A `Keyword=value` piece: the key before the first `=`, and the value after it as a `u32`. -/
def keyValue (p : List Nat) : Option (List Nat × Nat) :=
  let k := p.takeWhile (· != 61)
  if k.length = p.length then none else (decU32 (p.drop (k.length + 1))).map (k, ·)

example : keyValue (ascii "Bandwidth=20") = some (ascii "Bandwidth", 20) := by decide
example : keyValue (ascii "Bandwidth") = none := by decide
example : keyValue (ascii "=5") = some ([], 5) := by decide

/-- The client's limit on distinct keys (`PARAMS_MAX`). -/
def pairsMax : Nat := 1024

/-- The distinct keys of `acc`, in the order they first appear. -/
def keysOf (acc : List (List Nat × Nat)) : List (List Nat) :=
  acc.foldl (fun ks kv => if kv.1 ∈ ks then ks else ks ++ [kv.1]) []

example : keysOf [(ascii "a", 1), (ascii "b", 2), (ascii "a", 3)] = [ascii "a", ascii "b"] := by
  decide

/-- Why a `w` line is refused. -/
inductive WRefusal where
  | invalid | tooMany
  deriving DecidableEq, Repr

/-- Read one piece after the pairs `acc`: a piece that is not a `Keyword=value` pair refuses the
line, as does a pair after which more than `pairsMax` distinct keys have been read. -/
def pairStep (acc : List (List Nat × Nat)) (p : List Nat) : Except WRefusal (List (List Nat × Nat)) :=
  match keyValue p with
  | none => .error .invalid
  | some kv => if pairsMax < (keysOf (acc ++ [kv])).length then .error .tooMany else .ok (acc ++ [kv])

/-- The pairs of the pieces `ps` after `acc`, read in order. -/
def pairsRead (acc : List (List Nat × Nat)) (ps : List (List Nat)) :
    Except WRefusal (List (List Nat × Nat)) :=
  foldPieces pairStep acc ps

/-- The value of the last pair for key `k`. -/
def lookupLast (acc : List (List Nat × Nat)) (k : List Nat) : Option Nat :=
  (acc.reverse.find? (fun kv => kv.1 == k)).map (·.2)

example : lookupLast [(ascii "a", 1), (ascii "b", 2), (ascii "a", 3)] (ascii "a") = some 3 := by
  decide

/-- A relay's weight: measured, or not. -/
inductive WeightOf where
  | measured (n : Nat) | unmeasured (n : Nat)
  deriving DecidableEq, Repr

/-- The weight of a `w` line with pairs `acc` (item `w`; Arti's `RelayBandwidth`). -/
def weightOf (acc : List (List Nat × Nat)) : Option WeightOf :=
  match lookupLast acc (ascii "Bandwidth") with
  | none => some (.unmeasured 0)
  | some bw =>
    match lookupLast acc (ascii "Unmeasured") with
    | none => some (.measured bw)
    | some 0 => some (.measured bw)
    | some 1 => some (.unmeasured bw)
    | some _ => none

example : (pairsRead [] (splitSp (ascii "Bandwidth=20 Unmeasured=1"))).toOption.bind weightOf =
    some (.unmeasured 20) := by decide
example : (pairsRead [] (splitSp (ascii "Bandwidth=20 Measured=19"))).toOption.bind weightOf =
    some (.measured 20) := by decide
example : (pairsRead [] (splitSp (ascii "Measured=19"))).toOption.bind weightOf =
    some (.unmeasured 0) := by decide
example : (pairsRead [] (splitSp (ascii "Bandwidth=x"))).toOption = none := by decide

end AnonRpcTor.Spec.Netdoc
