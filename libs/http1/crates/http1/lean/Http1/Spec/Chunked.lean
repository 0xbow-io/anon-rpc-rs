/-
The chunked transfer coding (RFC 9112 7.1) that the client accepts, as a byte automaton over
naturals, and the grammar it recognizes.

RFC 9112 7.1 writes a chunked body as chunks, each a chunk-size line (hex digits, optional
extensions, CRLF), that many data octets and a CRLF, then a last chunk of size zero, a trailer
section of field lines and a final CRLF. The automaton accepts exactly that grammar, with the
client's caps:

* a chunk-size line is 1 to 16 hex digits of either case, then `chunk-ext`, then CRLF; with its
  CRLF it is at most 4096 octets. `chunk-ext` is `*( BWS ";" BWS ext-name [ BWS "=" BWS ext-val ] )`
  (7.1.1), with `ext-name` a token and `ext-val` a token or a quoted-string (RFC 9110 5.6.2,
  5.6.4). The octets of the extensions after each line's first `;`, CRs aside, are at most
  16383 in the whole body, as hyper 1.13 counts them;
* every line ends in CRLF: a bare LF or a CR before any other octet is no body (RFC 9112 2.2
  lets a recipient refuse a bare LF, and 7.1 writes CRLF);
* after the last chunk, the trailer section is field lines `field-name ":" *field-byte CRLF`, a
  token name and octets that are HTAB, SP, visible ASCII or from 0x80 (RFC 9110 5.5), ended by
  CRLF; at most 100 lines and 16383 octets, as hyper 1.13 bounds them.

`step` is that automaton, one octet at a time, and `feed` runs it over a list of octets until the
body ends. The examples at the end are bodies from the grammar above with the data they carry,
and inputs the grammar refuses.
-/
import Aeneas
import CtHex.Proofs.Digit

namespace Http1.Chunked

/-- The most octets of one chunk-size line, its CRLF included. -/
def lineMax : Nat := 4096

/-- The most octets of the trailer section, its last line included. -/
def trailerMax : Nat := 16383

/-- The most octets of chunk extensions in a body. -/
def extensionMax : Nat := 16383

/-- The most field lines in the trailer section. -/
def fieldsMax : Nat := 100

/-- The most hex digits of a chunk size: every `u64`. -/
def digitsMax : Nat := 16

/-- A hex digit's value, of either case. -/
def hex (b : Nat) : Option Nat := ct_hex.hexValue true b

/-- SP or HTAB, the octets of BWS. -/
def isSpace (b : Nat) : Bool := b = 32 || b = 9

/-- A `tchar` of RFC 9110 5.6.2. -/
def isTchar (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126].contains b

/-- A `qdtext` of RFC 9110 5.6.4: HTAB, SP, `!`, `#` to `[`, `]` to `~`, or from 0x80. -/
def isQdtext (b : Nat) : Bool :=
  b = 9 || b = 32 || b = 33 || (35 ≤ b && b ≤ 91) || (93 ≤ b && b ≤ 126) || 128 ≤ b

/-- HTAB, SP, a visible ASCII octet or one from 0x80: an octet of a field value (RFC 9110 5.5)
and the octet after a backslash in a quoted-string (5.6.4). -/
def isFieldByte (b : Nat) : Bool := b = 9 || (32 ≤ b && b ≤ 126) || 128 ≤ b

/-- Where a chunk-size line is after its digits. -/
inductive Line where
  /-- In the hex digits. -/
  | digits
  /-- In BWS after the digits. -/
  | space
  /-- After `;` and any BWS, before an extension's name. -/
  | nameStart
  /-- In an extension's name. -/
  | name
  /-- In BWS after a name. -/
  | nameEnd
  /-- After `=` and any BWS, before the value. -/
  | valueStart
  /-- In a token value. -/
  | token
  /-- In a quoted-string value. -/
  | quoted
  /-- After a backslash in a quoted-string. -/
  | escape
  /-- After a quoted-string's closing quote. -/
  | closed
  /-- In BWS after a value. -/
  | valueEnd
  /-- After the line's CR. -/
  | lf
  deriving DecidableEq

/-- Where a trailer line is. -/
inductive Field where
  /-- At a line's start. -/
  | start
  /-- In a field name. -/
  | name
  /-- In a field value. -/
  | value
  /-- After a field line's CR. -/
  | lf
  /-- After the empty line's CR. -/
  | endLf
  deriving DecidableEq

/-- Where the decoder is in the body. -/
inductive Phase where
  /-- In a chunk-size line: the size so far, its digit count, and where the line is. -/
  | size (value digits : Nat) (line : Line)
  /-- In a chunk's data, with this many octets left (at least one). -/
  | data (left : Nat)
  /-- After a chunk's data, before its CRLF; `cr` once the CR arrived. -/
  | dataEnd (cr : Bool)
  /-- In the trailer section. -/
  | trailer (field : Field)
  /-- After the body's last octet. -/
  | done
  deriving DecidableEq

/-- The decoder's state: the phase, the octets of the size line so far, of the trailer section so
far and of the extensions so far, and the trailer lines so far. -/
structure St where
  phase : Phase
  line : Nat
  trailer : Nat
  ext : Nat
  fields : Nat
  deriving DecidableEq

/-- Before the first chunk. -/
def init : St := ⟨.size 0 0 .digits, 0, 0, 0, 0⟩

/-- Whether the line is inside its extensions, where hyper counts octets. -/
def inExtension : Line → Bool
  | .digits | .space | .lf => false
  | _ => true

/-- After a token or a quoted-string value: BWS, the next extension or the CR. -/
def afterValue (b : Nat) : Option Line :=
  if isSpace b then some .valueEnd
  else if b = 59 then some .nameStart
  else if b = 13 then some .lf
  else none

/-- The next place in a chunk-size line after an octet that is no digit of the size. -/
def lineNext : Line → Nat → Option Line
  | .digits, b =>
    if isSpace b then some .space else if b = 59 then some .nameStart
    else if b = 13 then some .lf else none
  | .space, b =>
    if isSpace b then some .space else if b = 59 then some .nameStart
    else if b = 13 then some .lf else none
  | .nameStart, b =>
    if isSpace b then some .nameStart else if isTchar b then some .name else none
  | .name, b =>
    if b = 13 then some .lf else if isTchar b then some .name
    else if isSpace b then some .nameEnd else if b = 61 then some .valueStart
    else if b = 59 then some .nameStart else none
  | .nameEnd, b =>
    if isSpace b then some .nameEnd else if b = 59 then some .nameStart
    else if b = 61 then some .valueStart else if b = 13 then some .lf else none
  | .valueStart, b =>
    if isSpace b then some .valueStart else if b = 34 then some .quoted
    else if isTchar b then some .token else none
  | .token, b => if isTchar b then some .token else afterValue b
  | .quoted, b =>
    if b = 34 then some .closed else if b = 92 then some .escape
    else if isQdtext b then some .quoted else none
  | .escape, b => if isFieldByte b then some .quoted else none
  | .closed, b => afterValue b
  | .valueEnd, b =>
    if isSpace b then some .valueEnd else if b = 59 then some .nameStart
    else if b = 13 then some .lf else none
  | .lf, _ => none

/-- The next place in a trailer line, before its LF. -/
def fieldNext : Field → Nat → Option Field
  | .start, b => if b = 13 then some .endLf else if isTchar b then some .name else none
  | .name, b => if isTchar b then some .name else if b = 58 then some .value else none
  | .value, b => if b = 13 then some .lf else if isFieldByte b then some .value else none
  | .lf, _ | .endLf, _ => none

/-- The LF that ends a chunk-size line: the chunk's data, or the trailer section after the last
chunk. -/
def lineEnd (value b : Nat) : Option Phase :=
  if b ≠ 10 then none else some (if value = 0 then .trailer .start else .data value)

/-- An octet of a chunk-size line past its digits, counted among the extensions inside them. -/
def extensionByte (value digits : Nat) (line : Line) (ext b : Nat) : Option (Phase × Nat) :=
  let ext := ext + if inExtension line && b ≠ 13 then 1 else 0
  if extensionMax < ext then none
  else (lineNext line b).map fun l => (.size value digits l, ext)

/-- One octet of a chunk-size line: the next phase, line count and extension count. -/
def sizeByte (value digits : Nat) (line : Line) (count ext b : Nat) :
    Option (Phase × Nat × Nat) :=
  if lineMax < count + 1 then none
  else match line with
    | .lf => (lineEnd value b).map fun p => (p, 0, ext)
    | .digits => match hex b with
      | some x => if digitsMax ≤ digits then none
        else some (.size (16 * value + x) (digits + 1) .digits, count + 1, ext)
      | none => if digits = 0 then none
        else (extensionByte value digits .digits ext b).map fun (p, e) => (p, count + 1, e)
    | l => (extensionByte value digits l ext b).map fun (p, e) => (p, count + 1, e)

/-- One octet of the trailer section: the next phase and count of lines. -/
def trailerByte (field : Field) (fields b : Nat) : Option (Phase × Nat) :=
  match field with
  | .lf => if b ≠ 10 ∨ fieldsMax ≤ fields then none else some (.trailer .start, fields + 1)
  | .endLf => if b = 10 then some (.done, fields) else none
  | f => (fieldNext f b).map fun f' => (.trailer f', fields)

/-- One octet: the next state and the data octets it gives, or `none` where the body can't go
on. -/
def step (s : St) (b : Nat) : Option (St × List Nat) :=
  match s.phase with
  | .size value digits line =>
    (sizeByte value digits line s.line s.ext b).map fun (p, l, e) =>
      (⟨p, l, s.trailer, e, s.fields⟩, [])
  | .data left =>
    some (⟨if left = 1 then .dataEnd false else .data (left - 1), s.line, s.trailer, s.ext,
      s.fields⟩, [b])
  | .dataEnd false =>
    if b = 13 then some (⟨.dataEnd true, s.line, s.trailer, s.ext, s.fields⟩, []) else none
  | .dataEnd true =>
    if b = 10 then some (⟨.size 0 0 .digits, s.line, s.trailer, s.ext, s.fields⟩, []) else none
  | .trailer field =>
    if trailerMax < s.trailer + 1 then none
    else (trailerByte field s.fields b).map fun (p, n) =>
      (⟨p, s.line, s.trailer + 1, s.ext, n⟩, [])
  | .done => none

/-- The octets fed in order, stopping after the body's last: the state, the data octets and how
many octets were taken, or `none` at an octet the body can't take. -/
def feed : St → List Nat → Option (St × List Nat × Nat)
  | s, [] => some (s, [], 0)
  | s, b :: bs =>
    if s.phase = .done then some (s, [], 0)
    else match step s b with
      | none => none
      | some (s', o) => (feed s' bs).map fun (t, o', n) => (t, o ++ o', n + 1)

theorem feed_nil (s : St) : feed s [] = some (s, [], 0) := by simp [feed]

theorem feed_done (s : St) (bs : List Nat) (h : s.phase = .done) : feed s bs = some (s, [], 0) := by
  cases bs <;> simp [feed, h]

theorem feed_cons (s : St) (b : Nat) (bs : List Nat) (h : s.phase ≠ .done) :
    feed s (b :: bs) = match step s b with
      | none => none
      | some (s', o) => (feed s' bs).map fun (t, o', n) => (t, o ++ o', n + 1) := by
  simp [feed, h]

/-- `k` octets of chunk data, at most what is left of the chunk, pass to the output as they are. -/
theorem feed_data (k left l t e f : Nat) (bs : List Nat) (hk : 0 < k) (hl : k ≤ left)
    (hb : k ≤ bs.length) :
    feed ⟨.data left, l, t, e, f⟩ bs =
      (feed ⟨if k = left then .dataEnd false else .data (left - k), l, t, e, f⟩ (bs.drop k)).map
        fun (s, o, n) => (s, bs.take k ++ o, n + k) := by
  induction k generalizing left bs with
  | zero => omega
  | succ k ih =>
    match bs with
    | [] => simp at hb
    | b :: bs =>
      rw [feed_cons _ _ _ (by simp)]
      simp only [step]
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · by_cases h1 : left = 1 <;> simp [h1]
      · have h1 : left ≠ 1 := by omega
        simp only [h1, ite_false]
        rw [ih (left - 1) bs hk' (by omega) (by simp at hb; omega)]
        have e1 : (k = left - 1) = (k + 1 = left) := by apply propext; omega
        have e2 : left - 1 - k = left - (k + 1) := by omega
        simp [Option.map_map, Function.comp_def, e1, e2, Nat.add_assoc]

/-- The octets of an ASCII string. -/
def ascii (t : String) : List Nat := t.toList.map Char.toNat

/-- Two chunks, the last chunk and an empty trailer section: the data is the chunks' octets. -/
example : feed init (ascii "4\r\nWiki\r\n5\r\npedia\r\n0\r\n\r\n") =
    some (⟨.done, 0, 2, 0, 0⟩, ascii "Wikipedia", 24) := by decide

/-- Extensions and trailer fields are read past; octets after the body are left. -/
example : feed init (ascii "3;a=b\r\nabc\r\n0 ;x\r\nT: 1\r\n\r\nNEXT") =
    some (⟨.done, 0, 8, 4, 1⟩, ascii "abc", 26) := by decide

/-- A quoted-string extension value with a quoted pair. -/
example : feed init (ascii "1;a=\"b\\\"\"\r\nx\r\n0\r\n\r\n") =
    some (⟨.done, 0, 2, 7, 0⟩, ascii "x", 19) := by decide

/-- Spaces and tabs may end a size line after the size or after a whole extension, as hyper
1.13 reads them, though RFC 9112 section 7.1 allows them only before a `;`. -/
example : feed init (ascii "1 \t\r\na\r\n0;a \r\n\r\n") =
    some (⟨.done, 0, 2, 2, 0⟩, ascii "a", 16) := by decide
example : feed init (ascii "1;a=b \r\na\r\n0;c=\"d\"\t\r\n\r\n") =
    some (⟨.done, 0, 2, 10, 0⟩, ascii "a", 23) := by decide

/-- A size line without digits, or with a byte that is no hex digit, is no body. -/
example : feed init (ascii "\r\n") = none := by decide
example : feed init (ascii "1x\r\n") = none := by decide

/-- A bare LF ends no line: after the size, after the data, or in the trailer section. -/
example : feed init (ascii "0\n\n") = none := by decide
example : feed init (ascii "1\r\na\n0\r\n\r\n") = none := by decide
example : feed init (ascii "0\r\nA: 1\n\r\n") = none := by decide
example : feed init (ascii "0\r\n\n") = none := by decide

/-- A CR before any octet but LF, and malformed extensions, are no body. -/
example : feed init (ascii "1\rx") = none := by decide
example : feed init (ascii "1 ;\r\n") = none := by decide
example : feed init (ascii "1; a=\r\n") = none := by decide
example : feed init (ascii "1;\r\n") = none := by decide
example : feed init (ascii "1;a=\r\n") = none := by decide
example : feed init (ascii "1;a=\"b\r\n") = none := by decide

/-- A trailer line that is no field line, or an end of several CRs, is no body. -/
example : feed init (ascii "0\r\nA 1\r\n") = none := by decide
example : feed init (ascii "0\r\nA: 1\r\n\r\r\n") = none := by decide

end Http1.Chunked
