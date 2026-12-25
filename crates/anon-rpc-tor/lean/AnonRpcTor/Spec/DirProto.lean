/-
A router status entry's `pr` item (dir-spec consensus-formats.md, item `pr`), whose arguments are
the entries of a relay descriptor's `proto` item (server-descriptor-format.md, item `proto`;
tor-spec subprotocol-versioning.md):

    entry = Keyword "=" Values
    Values = | Value | Value "," Values
    Value = Int | Int "-" Int

A _Keyword_ is 1 to 100 alphanumeric or `-` characters; an _Int_ is at most 63. The client reads
the line as C Tor does, which the `proto` section notes allow: an _Int_ may begin with 0, 0 is an
_Int_ (it names no capability), ranges may overlap or be unsorted, and a later entry for a
keyword already read is ignored. As Arti 0.49 does (tor-protover, `UNKNOWN_PROTOCOLS_MAX`), it
refuses a line whose entries for unrecognized keywords that list a capability number more than
`unknownMax`.
-/
import AnonRpcTor.Spec.DirSplit
import AnonRpcTor.Spec.DirWeight

namespace AnonRpcTor.Spec.Netdoc

/-- The recognized protocol keywords, by numeric id (subprotocol-versioning.md). -/
def knownProtos : List (List Nat) :=
  [ascii "Link", ascii "LinkAuth", ascii "Relay", ascii "DirCache", ascii "HSDir",
    ascii "HSIntro", ascii "HSRend", ascii "Desc", ascii "Microdesc", ascii "Cons",
    ascii "Padding", ascii "FlowCtrl", ascii "Conflux"]

/-- An ASCII letter, digit or `-`. -/
def isAlnumDash (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) || b == 45

/-- A _Keyword_ of a `proto` entry: 1 to 100 letters, digits or `-`. -/
def validKeyword (k : List Nat) : Bool :=
  1 ≤ k.length && k.length ≤ 100 && k.all isAlnumDash

/-- The highest capability number. -/
def capMax : Nat := 63

/-- An _Int_: decimal digits, leading zeros allowed, at most `capMax`. -/
def protoInt (l : List Nat) : Option Nat :=
  if l ≠ [] ∧ l.all isDigit = true ∧ digitsVal l ≤ capMax then some (digitsVal l) else none

/-- A _Value_, split at its first `-`: the range it covers. -/
def protoRange (p : List Nat) : Option (Nat × Nat) :=
  let lo := p.takeWhile (· != 45)
  let ab := if lo.length = p.length then (p, p) else (lo, p.drop (lo.length + 1))
  match protoInt ab.1, protoInt ab.2 with
  | some x, some y => if x ≤ y then some (x, y) else none
  | _, _ => none

/-- Read one _Value_ after the ranges `rs`. -/
def rangeStep (rs : List (Nat × Nat)) (p : List Nat) : Except Unit (List (Nat × Nat)) :=
  match protoRange p with
  | some r => .ok (rs ++ [r])
  | none => .error ()

/-- The ranges of _Values_: none for the empty text, else the pieces between commas. -/
def protoValues (v : List Nat) : Except Unit (List (Nat × Nat)) :=
  if v = [] then .ok [] else foldPieces rangeStep [] (pieces 44 false v)

/-- Whether the ranges `rs` list capability `k`: 0 is no capability. -/
def capOf (rs : List (Nat × Nat)) (k : Nat) : Bool :=
  k != 0 && rs.any (fun r => r.1 ≤ k && k ≤ r.2)

/-- Whether the ranges list any capability. -/
def listsCap (rs : List (Nat × Nat)) : Bool := (List.range (capMax + 1)).any (capOf rs)

/-- Why a `pr` line is refused. -/
inductive ProtoRefusal where
  | invalid | tooMany
  deriving DecidableEq, Repr

/-- The most entries for unrecognized keywords that list a capability. -/
def unknownMax : Nat := 64

/-- Read one entry after `n` entries for unrecognized keywords that list a capability. -/
def entryStep (n : Nat) (p : List Nat) : Except ProtoRefusal Nat :=
  let k := p.takeWhile (· != 61)
  if k.length = p.length then .error .invalid
  else if k ∉ knownProtos ∧ validKeyword k = false then .error .invalid
  else match protoValues (p.drop (k.length + 1)) with
    | .error () => .error .invalid
    | .ok rs =>
      if k ∈ knownProtos ∨ listsCap rs = false then .ok n
      else if unknownMax ≤ n then .error .tooMany
      else .ok (n + 1)

/-- The entries of a `pr` line, between spaces, read in order. -/
def protoRead (l : List Nat) : Except ProtoRefusal Nat :=
  foldPieces entryStep 0 (pieces 32 true l)

/-- The refusal of a `pr` line, if it is refused. -/
def protoRefusal (l : List Nat) : Option ProtoRefusal :=
  match protoRead l with
  | .error r => some r
  | .ok _ => none

example : (protoRead (ascii "Cons=1-2 Desc=1-2 DirCache=2 FlowCtrl=1-2 HSDir=2 Link=1-5")).toOption =
    some 0 := by decide
example : (protoRead (ascii "Link=0-5,01 Link=7 Foo-bar=3 Zelda=")).toOption = some 1 := by decide
example : protoRefusal (ascii "Link=64") = some .invalid := by decide
example : protoRefusal (ascii "Link=3-1") = some .invalid := by decide
example : protoRefusal (ascii "Link") = some .invalid := by decide
example : protoRefusal (ascii "Li_nk=1") = some .invalid := by decide
example : protoRefusal (ascii "Link=1,") = some .invalid := by decide
example : (protoRead (ascii "Foo=0")).toOption = some 0 := by decide

end AnonRpcTor.Spec.Netdoc
