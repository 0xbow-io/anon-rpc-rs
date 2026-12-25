/-
An item's arguments (dir-spec §1.2, netdoc `Arguments`): words split on SP and TAB. `nextArg`
skips leading whitespace and takes the word up to the next SP or TAB, then skips that one octet.
-/
import AnonRpcTor.Spec.Lex

namespace AnonRpcTor.Spec.Netdoc

/-- The next argument of `l` and what follows it; `none` when only whitespace is left. -/
def nextArg (l : List Nat) : Option (List Nat) × List Nat :=
  match l.dropWhile isWs with
  | [] => (none, [])
  | t => (some (t.takeWhile (fun b => !isWs b)), (t.dropWhile (fun b => !isWs b)).drop 1)

example : nextArg (ascii "  ab\tc d") = (some (ascii "ab"), ascii "c d") := by decide
example : nextArg (ascii "x") = (some (ascii "x"), []) := by decide
example : nextArg (ascii " \t ") = (none, []) := by decide
example : nextArg (ascii "a  b") = (some (ascii "a"), ascii " b") := by decide

end AnonRpcTor.Spec.Netdoc
