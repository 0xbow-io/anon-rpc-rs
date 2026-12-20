/-
The parity runner: the Lean models of the code Aeneas can't extract, run on `parity/vectors.txt`
against `parity/expected.txt`; `tests/lean_parity` runs the crate on the same files.
`Parity <file>` prints one line per vector of the file, in order. A vector's first word is its
kind, and the module of its model documents it:

- `weight`, `cbt`: path selection's weight table and timeout estimate (`AnonRpcTor.Parity.Path`).
- `tor1-send`, `tor1-reply`, `tor1-recv`, `tor1-through`: the tor1 relay cell crypto's layer
  loops (`AnonRpcTor.Parity.Tor1`).
- `head`, `lex`: the directory client's response-head reader and the document lexer
  (`AnonRpcTor.Parity.Dir`).
- `link-versions`, `link-certs`, `link-netinfo`: the link handshake's VERSIONS, CERTS and
  NETINFO loops (`AnonRpcTor.Parity.Link`).
- `state-guards`, `state-cbt`, `params`: the state file decoders and the consensus parameter
  table (`AnonRpcTor.Parity.State`).
-/
import AnonRpcTor.Parity.Dir
import AnonRpcTor.Parity.Link
import AnonRpcTor.Parity.Path
import AnonRpcTor.Parity.State
import AnonRpcTor.Parity.Tor1

/-- A vector's result line, or an error for a line its kind cannot read. -/
def judge (line : String) : Except String String :=
  match line.splitOn " " with
  | kind :: _ =>
    if kind.startsWith "tor1-" then .ok (Parity.Tor1.run line)
    else if kind.startsWith "link-" then .ok (Parity.Link.run line)
    else if kind.startsWith "state-" ∨ kind = "params" then .ok (Parity.State.run line)
    else if kind = "head" ∨ kind = "lex" then Parity.Dir.judge line
    else Parity.Path.judge line
  | [] => .error "empty vector"

def main (args : List String) : IO UInt32 := do
  let path := args.headD "parity/vectors.txt"
  for line in ← IO.FS.lines path do
    match judge line with
    | .ok out => IO.println out
    | .error e =>
      IO.eprintln s!"{path}: {e}: {line.take 80}"
      return 1
  return 0
