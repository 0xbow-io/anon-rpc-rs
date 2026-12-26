/-
The Lean models of the directory client's response-head reader and of the document lexer, whose
loops and str patterns Aeneas can't extract, for the parity runner (`Parity.lean`). `judge` gives
a vector's result line, or an error for a line it cannot read. `parity/dir.py` writes the
vectors. A vector's first word is its kind:

- `head HEX`: `dirclient::read_head` on the octets `HEX`, modelled by `Spec.Http.readHead`. The
  line is `more`, the `HeadError` variant, or `ok STATUS USED =REASON CE PLAIN ANONYMIZED`, with
  the reason in hex, `CE` the Content-Encoding value as `=HEX` or `-` for none, and the codings
  `Head::encoding` gives without and with anonymity (`identity`, `deflate`, `zstd` or `none`),
  modelled by `Spec.Http.encoding`.
- `lex HEX`: `dir::Lexer::next_item` called on the UTF-8 text `HEX` until it returns no item or
  an error, modelled by `Spec.Netdoc.lex`. Each item prints `iEND:KEYWORD:OBJECT`, with the
  lexer's position after it, the keyword in hex and 1 when the item has an object. When the text
  is ASCII, `:HASH` follows: the FNV-1a 64-bit hash of the item's `Debug` string, which shows its
  line, arguments, object label and object data. The line ends with `end`, or with
  `err:ERROR:POSITION` for the `ParseError` variant and the position after it.
-/
import AnonRpcTor.Spec.DirClient
import AnonRpcTor.Spec.Lex

namespace Parity.Dir

open AnonRpcTor.Spec

/-! ## Hex -/

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else .error s!"bad hex digit {c}"

def unhex : List Char → Except String (List Nat)
  | [] => .ok []
  | [_] => .error "odd hex length"
  | a :: b :: rest => do
    let hi ← hexDigit a
    let lo ← hexDigit b
    return (16 * hi + lo) :: (← unhex rest)

def nibble (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def hex (l : List Nat) : String :=
  String.ofList (l.flatMap fun b => [nibble (b / 16), nibble (b % 16)])

/-- `n` in lower-case hex with no leading zeros. -/
def hexNat (n : Nat) : String :=
  String.ofList ((Nat.toDigits 16 n).map Char.toLower)

/-! ## Response heads -/

def headError : Http.HeadError → String
  | .version => "Version"
  | .status => "Status"
  | .reason => "Reason"
  | .headerName => "HeaderName"
  | .headerValue => "HeaderValue"
  | .newLine => "NewLine"
  | .tooManyHeaders => "TooManyHeaders"
  | .tooLong => "TooLong"

def coding : Option Http.Encoding → String
  | none => "none"
  | some .identity => "identity"
  | some .deflate => "deflate"
  | some .zstd => "zstd"

def head (octets : List Nat) : String :=
  match Http.readHead octets with
  | .more => "more"
  | .error e => headError e
  | .done (h, used) _ =>
    let ce := match h.contentEncoding with
      | none => "-"
      | some v => "=" ++ hex v
    s!"ok {h.status} {used} ={hex h.reason} {ce} {coding (Http.encoding h.contentEncoding false)} \
      {coding (Http.encoding h.contentEncoding true)}"

/-! ## Documents -/

def lexError : Netdoc.LexError → String
  | .keyword => "Keyword"
  | .objectDelimiters => "ObjectDelimiters"
  | .objectLabels => "ObjectLabels"
  | .objectMissingFooter => "ObjectMissingFooter"

/-- Rust's `Debug` for an ASCII `str`: quoted, with `\0`, `\t`, `\r`, `\n`, `\"` and `\\`
escaped and the other control octets as `\u{..}`. -/
def debugStr (l : List Nat) : String :=
  "\"" ++ String.join (l.map fun b =>
    if b = 0 then "\\0"
    else if b = 9 then "\\t"
    else if b = 10 then "\\n"
    else if b = 13 then "\\r"
    else if b = 0x22 then "\\\""
    else if b = 0x5c then "\\\\"
    else if 0x20 ≤ b ∧ b < 0x7f then (Char.ofNat b).toString
    else "\\u{" ++ hexNat b ++ "}") ++ "\""

/-- `Debug` of `dir::Item`. -/
def debugItem (item : Netdoc.Item) : String :=
  let object := match item.object with
    | none => "None"
    | some o => s!"Some(Object \{ label: {debugStr o.label}, data: {debugStr o.data} })"
  s!"Item \{ keyword: {debugStr item.keyword}, line: {debugStr item.line}, \
    args: {debugStr item.args}, object: {object} }"

/-- FNV-1a, 64 bits, over the octets of an ASCII string. -/
def fnv (s : String) : UInt64 :=
  s.toList.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hash64 (s : String) : String :=
  let digits := hexNat (fnv s).toNat
  String.ofList (List.replicate (16 - digits.length) '0') ++ digits

def lex (text : List Nat) : String :=
  let ascii := text.all (· < 0x80)
  let (items, stop) := Netdoc.lex text
  let items := items.map fun (item, after) =>
    let base := s!"i{after}:{hex item.keyword}:{if item.object.isSome then 1 else 0}"
    if ascii then base ++ ":" ++ hash64 (debugItem item) else base
  let stop := match stop with
    | none => "end"
    | some (e, position) => s!"err:{lexError e}:{position}"
  " ".intercalate (items ++ [stop])

def judge (line : String) : Except String String := do
  match line.splitOn " " with
  | ["head", octets] => return head (← unhex octets.toList)
  | ["lex", text] => return lex (← unhex text.toList)
  | _ => throw "unknown vector"

end Parity.Dir
