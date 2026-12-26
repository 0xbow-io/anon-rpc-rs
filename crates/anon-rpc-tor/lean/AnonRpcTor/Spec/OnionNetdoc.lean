/-
The onion service descriptor's outer document as items, from rend-spec-v3 section 2.4 ("Hidden
service descriptors: outer wrapper") over dir-spec's netdoc meta-format (`netdoc.md`):

    Document ::= (Item | NL)+
    Item ::= KeywordLine Object?
    KeywordLine ::= Keyword (WS Argument)* NL
    Keyword ::= KeywordStart KeywordChar*, KeywordStart ::= [A-Za-z0-9], KeywordChar ::= [A-Za-z0-9-]
    Object ::= BeginLine Base64-encoded-data EndLine
    BeginLine ::= "-----BEGIN " Keyword (" " Keyword)* "-----" NL
    EndLine ::= "-----END " Keyword (" " Keyword)* "-----" NL

A text is refused when it starts with a byte order mark, holds a NUL or ends inside a line. Items
are read one line at a time: `itemAt` reads the KeywordLine at a position (after an optional
`opt `; an `@` annotation keyword is allowed when there is no `opt `), and its object when the
next line starts `-----BEGIN ` (`Netdoc.objectAt`). Positions are octet offsets into the text,
and an item keeps the spans of its keyword, its arguments and its object's tag and data.

Section 2.4's outer document: the first item is `hs-descriptor 3`, the last is `signature`, and
the signature covers the text from the start of the first item up to the start of the `signature`
item. `descriptor-lifetime` is 30 to 720 minutes; `descriptor-signing-key-cert` holds an
`ED25519 CERT` object; `revision-counter` is an unsigned integer; `superencrypted` holds a
`MESSAGE` object; `signature` is the base64 of the 64-octet Ed25519 signature. Each of the six
appears exactly once.
-/
import AnonRpcTor.Spec.Lex
import AnonRpcTor.Spec.LexerOps
import AnonRpcTor.Spec.DirParse

namespace AnonRpcTor.Spec.OnionNetdoc

open AnonRpcTor.Spec.Netdoc (ascii peekLine objectAt)
open AnonRpcTor.Spec.Dir (isAlnum)

/-- A space, or a tab where tabs split words. -/
def isSep (tab : Bool) (b : Nat) : Bool := b == 32 || (tab && b == 9)

/-- The end of the separators from `i`. -/
def sepsEnd (bs : List Nat) (i : Nat) (tab : Bool) : Nat :=
  i + ((bs.drop i).takeWhile (isSep tab)).length

/-- The first separator from `i`, or the end. -/
def sepFrom (bs : List Nat) (i : Nat) (tab : Bool) : Nat :=
  i + ((bs.drop i).takeWhile (fun b => !isSep tab b)).length

/-- The octets from `a` to `b`. -/
def slice (bs : List Nat) (a b : Nat) : List Nat := (bs.drop a).take (b - a)

/-- The first word of `rest` and the text after it; tabs split words. -/
def nextWord (rest : List Nat) : Option (List Nat) × List Nat :=
  let s := sepsEnd rest 0 true
  let e := sepFrom rest s true
  let w := slice rest s e
  (if w = [] then none else some w, rest.drop e)

/-- The word at `index`, counting from 0. -/
def nthWord (rest : List Nat) : Nat → Option (List Nat)
  | 0 => (nextWord rest).1
  | k + 1 =>
    match nextWord rest with
    | (none, _) => none
    | (some _, r) => nthWord r k

/-- A keyword octet. -/
def keywordByte (b : Nat) : Bool := isAlnum b || b == 45

/-- A Keyword, with a leading `@` allowed when `annotation`. -/
def keywordOk (kw : List Nat) (annotation : Bool) : Bool :=
  let bare := if annotation && kw.head? == some 64 then 1 else 0
  kw ≠ [] && kw[bare]? != some 45 && ((kw.drop bare).all keywordByte)

/-- A tag: space-separated Keywords. -/
def tagOk (t : List Nat) : Bool :=
  let w := t.takeWhile (· != 32)
  keywordOk w false && (if h : w.length < t.length then tagOk (t.drop (w.length + 1)) else true)
termination_by t.length
decreasing_by simp only [List.length_drop]; omega

/-- An object data octet: base64 or NL. -/
def objectByte (b : Nat) : Bool := isAlnum b || b == 43 || b == 47 || b == 61 || b == 10

/-- The refusals of the item reader. -/
inductive Refusal where
  | byteOrderMark | nul | truncatedLine | emptyLine | badKeyword
  | badObjectBeginTag | badObject | badObjectBase64
  deriving DecidableEq, Repr

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Obj where
  tag : Span
  data : Span
  deriving DecidableEq, Repr

structure Item where
  keyword : Span
  args : Span
  object : Option Obj
  deriving DecidableEq, Repr

/-- The text under a span. -/
def Span.of (s : Span) (text : List Nat) : List Nat := slice text s.start s.stop

/-- The object at `p`, when the line there is a BeginLine, and the position after it. -/
def objectOf (text : List Nat) (p : Nat) : Except Refusal (Option Obj × Nat) :=
  if (ascii "-----BEGIN ").isPrefixOf (text.drop p) then
    match objectAt text p with
    | .error _ => .error .badObject
    | .ok (o, q) =>
      if !tagOk o.label then .error .badObjectBeginTag
      else if !o.data.all objectByte then .error .badObjectBase64
      else
        let t := p + 11
        let d := t + o.label.length + 6
        .ok (some ⟨⟨t, t + o.label.length⟩, ⟨d, d + o.data.length⟩⟩, q)
  else .ok (none, p)

/-- The item whose KeywordLine starts at `pos`, and the position after it. -/
def itemAt (text : List Nat) (pos : Nat) : Except Refusal (Item × Nat) :=
  match peekLine (text.drop pos) with
  | none => .error .truncatedLine
  | some (line, n) =>
    if line = [] then .error .emptyLine else
    let (body, annotation) :=
      if (ascii "opt ").isPrefixOf line then (sepsEnd line 4 true, false) else (0, true)
    let kwEnd := sepFrom line body true
    if !keywordOk (slice line body kwEnd) annotation then .error .badKeyword else
    let argsStart := sepsEnd line kwEnd true
    match objectOf text (pos + n) with
    | .error e => .error e
    | .ok (o, q) => .ok (⟨⟨pos + body, pos + kwEnd⟩, ⟨pos + argsStart, pos + line.length⟩, o⟩, q)

/-- The items from `pos` to the end of the text. -/
def itemsFrom (text : List Nat) (pos : Nat) : Except Refusal (List Item) :=
  if pos < text.length then
    match itemAt text pos with
    | .error e => .error e
    | .ok (it, q) =>
      if pos < q then
        match itemsFrom text q with
        | .error e => .error e
        | .ok its => .ok (it :: its)
      else .ok [it]
  else .ok []
termination_by text.length - pos

/-- The text's refusal before any item: a byte order mark, a NUL, a last line without NL. -/
def textRefusal (text : List Nat) : Option Refusal :=
  if [0xEF, 0xBB, 0xBF].isPrefixOf text || [0xEF, 0xBF, 0xBE].isPrefixOf text then
    some .byteOrderMark
  else if 0 ∈ text then some .nul
  else if text ≠ [] ∧ text.getLast? ≠ some 10 then some .truncatedLine
  else none

/-- The text's items. -/
def items (text : List Nat) : Except Refusal (List Item) :=
  match textRefusal text with
  | some e => .error e
  | none => itemsFrom text 0

/-- An unsigned decimal, with an optional `+`, below 2^64. -/
def parseUnsigned (t : List Nat) : Option Nat :=
  let d := if t.head? = some 43 then t.drop 1 else t
  if d ≠ [] ∧ d.all (fun b => 48 ≤ b && b ≤ 57) then
    let v := d.foldl (fun v b => 10 * v + (b - 48)) 0
    if v < 2 ^ 64 then some v else none
  else none

/-- An item's keyword and its argument at `i`. -/
def Item.kw (it : Item) (text : List Nat) : List Nat := it.keyword.of text
def Item.arg (it : Item) (text : List Nat) (i : Nat) : Option (List Nat) :=
  nthWord (it.args.of text) i

/-- The outer document's six keywords. -/
def outerKeywords : List (List Nat) :=
  [ascii "hs-descriptor", ascii "descriptor-lifetime", ascii "descriptor-signing-key-cert",
    ascii "revision-counter", ascii "superencrypted", ascii "signature"]

/-! The text and the items of a small descriptor. -/

def sample : List Nat :=
  ascii "hs-descriptor 3\ndescriptor-lifetime 180\nx\n-----BEGIN A B-----\nAAAA\n-----END A B-----\nsignature  s\n"

#guard textRefusal sample = none
#guard (items sample).toOption.map (·.length) = some 4
#guard (items sample).toOption.map (·.map (·.kw sample)) =
  some [ascii "hs-descriptor", ascii "descriptor-lifetime", ascii "x", ascii "signature"]
#guard (items sample).toOption.map (fun its => its.filterMap (·.object)) =
  some [⟨⟨53, 56⟩, ⟨62, 67⟩⟩]
#guard ((items sample).toOption.bind (·[3]?)).map (·.arg sample 0) = some (some (ascii "s"))
#guard ((items sample).toOption.bind (·[1]?)).bind (fun it => (it.arg sample 0).bind parseUnsigned)
  = some 180
#guard slice sample 53 56 = ascii "A B"
#guard slice sample 62 67 = ascii "AAAA\n"
#guard items (ascii "a\n\n") = .error .emptyLine
#guard items (ascii "-a\n") = .error .badKeyword
#guard items (ascii "@a\n") = .ok [⟨⟨0, 2⟩, ⟨2, 2⟩, none⟩]
#guard items (ascii "opt @a\n") = .error .badKeyword
#guard items (ascii "a") = .error .truncatedLine
#guard items (ascii "a\n-----BEGIN a-----\nAA\n-----END b-----\n") = .error .badObject
#guard items (ascii "a\n-----BEGIN a-----\nA!\n-----END a-----\n") = .error .badObjectBase64
#guard tagOk (ascii "ED25519 CERT") && !tagOk (ascii "A  B") && !tagOk [] && !tagOk (ascii "A ")
#guard parseUnsigned (ascii "+18446744073709551615") = some (2 ^ 64 - 1)
#guard parseUnsigned (ascii "18446744073709551616") = none
#guard parseUnsigned (ascii "+") = none
#guard nthWord (ascii " a\tb  c") 2 = some (ascii "c") ∧ nthWord (ascii "a b") 2 = none

end AnonRpcTor.Spec.OnionNetdoc
