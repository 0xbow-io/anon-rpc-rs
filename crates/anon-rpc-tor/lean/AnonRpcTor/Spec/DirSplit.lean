/-
How directory items split their arguments into pieces (dir-spec §1.2, §3.4.1; tor-spec
"Subprotocol versioning"): at a separator octet, either keeping every piece (`pr` version lists
`1,3-5`) or leaving out the empty ones (the space-separated `Keyword=Values` of `w` and `pr`). A
reading of the pieces is a fold that may refuse (`foldPieces`).
-/
import AnonRpcTor.Spec.DirRelay

namespace AnonRpcTor.Spec.Netdoc

/-- The pieces of the rest after the piece `cur` so far, split at each `sep`, the empty ones left
out. -/
def splitGo (sep : Nat) (cur : List Nat) : List Nat → List (List Nat)
  | [] => if cur = [] then [] else [cur]
  | c :: r => if c = sep then (if cur = [] then [] else [cur]) ++ splitGo sep [] r
    else splitGo sep (cur ++ [c]) r

/-- The pieces of the rest after the piece `cur` so far, split at each `sep`, empty ones kept. -/
def splitAllGo (sep : Nat) (cur : List Nat) : List Nat → List (List Nat)
  | [] => [cur]
  | c :: r => if c = sep then cur :: splitAllGo sep [] r else splitAllGo sep (cur ++ [c]) r

/-- The pieces of `l` between the octets `sep`; with `skip`, the empty ones are left out. -/
def pieces (sep : Nat) (skip : Bool) (l : List Nat) : List (List Nat) :=
  if skip then splitGo sep [] l else splitAllGo sep [] l

example : pieces 32 true (ascii "a  b ") = [ascii "a", ascii "b"] := by decide
example : pieces 44 false (ascii "1,,3") = [ascii "1", [], ascii "3"] := by decide
example : pieces 44 false [] = [[]] := by decide
example : pieces 32 true [] = [] := by decide

/-- Read the pieces in order with `f` from `s`; the first refusal ends the reading. -/
def foldPieces {σ ε : Type} (f : σ → List Nat → Except ε σ) : σ → List (List Nat) → Except ε σ
  | s, [] => .ok s
  | s, p :: ps => match f s p with
    | .ok s' => foldPieces f s' ps
    | .error e => .error e

end AnonRpcTor.Spec.Netdoc
