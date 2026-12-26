/-
A router status entry's `s` item (dir-spec §3.4.1, "s" SP Flags NL): a series of space-separated
status flags, in lexical order as ASCII byte strings. `Words` reads an item's arguments with
`nextArg` (dir-spec §1.2), `flagBit` is the bit each flag of §3.4.1 has in the client's flag set,
`flagsOf` is the set an `s` line names, and `flagsRefusal` the refusal of a line whose flags are
out of order or too many.

Lexical order lists each flag once, so a flag that repeats the one before it, or comes before it,
is out of order. dir-spec names no limit on the flags of a line; the client keeps at most 64
(`FLAGS_MAX`), which every flag set of §3.4.1 meets.
-/
import AnonRpcTor.Spec.DirArgs

namespace AnonRpcTor.Spec.Netdoc

/-- `Words l ws`: `ws` are the arguments of `l`, taken by `nextArg` one after another. -/
inductive Words : List Nat → List (List Nat) → Prop
  | done {l r : List Nat} : nextArg l = (none, r) → Words l []
  | step {l w r : List Nat} {ws : List (List Nat)} :
      nextArg l = (some w, r) → Words r ws → Words l (w :: ws)

/-- `WordsFrom l ws r`: `ws` are the first arguments of `l`, and `r` follows them. -/
inductive WordsFrom : List Nat → List (List Nat) → List Nat → Prop
  | nil (l : List Nat) : WordsFrom l [] l
  | step {l w r r' : List Nat} {ws : List (List Nat)} :
      nextArg l = (some w, r) → WordsFrom r ws r' → WordsFrom l (w :: ws) r'

example : Words (ascii " Fast  Running") [ascii "Fast", ascii "Running"] :=
  .step (r := ascii " Running") (by decide) (.step (r := []) (by decide) (.done (r := []) (by decide)))

/-- The bit dir-spec §3.4.1's flag `w` has in the relay's flag set; an unknown flag has none. -/
def flagBit (w : List Nat) : Nat :=
  if w = ascii "Authority" then 1 else
  if w = ascii "BadExit" then 2 else
  if w = ascii "Exit" then 4 else
  if w = ascii "Fast" then 8 else
  if w = ascii "Guard" then 16 else
  if w = ascii "HSDir" then 32 else
  if w = ascii "MiddleOnly" then 64 else
  if w = ascii "NoEdConsensus" then 128 else
  if w = ascii "Stable" then 256 else
  if w = ascii "StaleDesc" then 512 else
  if w = ascii "Running" then 1024 else
  if w = ascii "Valid" then 2048 else
  if w = ascii "V2Dir" then 4096 else 0

/-- The flag set of an `s` line with words `ws`, added to the flags `implicit` the caller gives. -/
def flagsOf (implicit : Nat) (ws : List (List Nat)) : Nat :=
  ws.foldl (fun acc w => acc ||| flagBit w) implicit

example : flagsOf (1024 ||| 2048) [ascii "Fast", ascii "Guard", ascii "Unknown"] = 3096 := by
  decide

/-- Octet strings in lexicographic order, a proper prefix first: `str`'s `<`. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else lexLt xs ys

example : lexLt (ascii "Exit") (ascii "Fast") = true := by decide
example : lexLt (ascii "Run") (ascii "Running") = true := by decide
example : lexLt (ascii "Valid") (ascii "Valid") = false := by decide

/-- Each word comes after the one before it. -/
def ascending : List (List Nat) → Bool
  | a :: b :: t => lexLt a b && ascending (b :: t)
  | _ => true

/-- The client's limit on the flags of one line (`FLAGS_MAX`). -/
def flagsMax : Nat := 64

/-- Why an `s` line's flags are refused. -/
inductive FlagsRefusal where
  | unordered | tooMany
  deriving DecidableEq, Repr

/-- The refusal of an `s` line with words `ws`, read in order: two words out of lexical order
among the first `flagsMax + 1`, else more than `flagsMax` words; `none` for a line the client
takes. -/
def flagsRefusal (ws : List (List Nat)) : Option FlagsRefusal :=
  if ascending (ws.take (flagsMax + 1)) = false then some .unordered
  else if flagsMax < ws.length then some .tooMany
  else none

example : flagsRefusal [ascii "Exit", ascii "Fast", ascii "Running"] = none := by decide
example : flagsRefusal [ascii "Fast", ascii "Exit"] = some .unordered := by decide
example : flagsRefusal [ascii "Fast", ascii "Fast"] = some .unordered := by decide
example : flagsRefusal ((List.range 65).map (fun i => [65 + i / 26, 65 + i % 26])) = some .tooMany := by
  decide

end AnonRpcTor.Spec.Netdoc
