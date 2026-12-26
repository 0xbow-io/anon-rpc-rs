/-
A response head (RFC 9112 2.1, 2.2, 4 and 5, with RFC 9110 5.5, 5.6.2 and 5.6.3) as the client
reads it: the grammar of a head, the crate's bounds on it, and the reader that names each refusal.

RFC 9112 2.1 writes a response as `status-line *( field-line CRLF ) CRLF [ message-body ]`. Here:

* `Head` is one head's parts and `Head.bytes` its octets. `Head.Grammar` is the grammar: the
  status line of section 4, the field lines of section 5 (a token name, a colon, OWS, the field
  value of RFC 9110 5.5, OWS) and the empty line that ends the head, with the crate's reading of
  sections 2.2 and 2.3 named below. `Head.Bounded` adds the crate's three bounds.
* `readHead` reads a head from the start of a list of octets, octet by octet in order, and says
  where it stops: a whole head, more octets needed (`Stop.more`) or the refusal of an octet
  (`Stop.invalid`) with the error the crate names. `parseHead` is `readHead` on the first
  `headBytesMax` octets, with `Error.tooLarge` once that many hold no head.

Where the crate reads less or more than the RFC's grammar, the difference is a named definition
here, with the row of the README ("What it reads" and "Bounds", and the table "Differences from
httparse and hyper") that states it:

* `Eol.lf`: a bare LF ends a line ("What it reads": line ends are CRLF or a bare LF). RFC 9112
  2.2 lets a recipient recognize it.
* `Head.empty`: empty lines before the status line are skipped ("What it reads"). RFC 9112 2.2
  asks this of a server before a request line; the crate does it before a status line too.
* `minors`: the version is `HTTP/1.0` or `HTTP/1.1` ("What it reads"). RFC 9112 2.3 allows any
  digit after `HTTP/` and after the dot.
* `Head.reason`: the status line may end right after the code, without the SP that section 4
  writes before an empty reason phrase ("What it reads": a line end or one space and a reason).
* `statusMin`: a code from 000 to 099 is refused (table, first row). Section 4 allows any 3
  digits.
* `headBytesMax`: a head with its empty line is at most 65,536 octets ("Bounds" and the table's
  second row).
* `headersMax`: at most 100 field lines ("Bounds").

obs-fold (RFC 9112 5.2) and whitespace before the colon (5.1) are not in the grammar, and the
crate refuses both ("What it reads"). Every refusal of a field line, of the empty lines before the
status line, or of the empty line at the end is `Error.header`, as hyper maps httparse's
`HeaderName`, `HeaderValue` and `NewLine` errors (the README's note under the table).
-/

namespace Http1.Head

/-! ## Octets (RFC 5234 B.1; RFC 9110 5.5, 5.6.2 and 5.6.3) -/

/-- `DIGIT`. -/
def isDigit (b : Nat) : Bool := 48 ≤ b && b ≤ 57

/-- `VCHAR`: visible ASCII. -/
def isVchar (b : Nat) : Bool := 33 ≤ b && b ≤ 126

/-- `obs-text` (RFC 9110 5.5). -/
def isObsText (b : Nat) : Bool := 128 ≤ b && b ≤ 255

/-- SP or HTAB, the octets of OWS (RFC 9110 5.6.3). -/
def isWs (b : Nat) : Bool := b = 32 || b = 9

/-- A `tchar` of RFC 9110 5.6.2. -/
def isTchar (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126].contains b

/-- `field-vchar = VCHAR / obs-text` (RFC 9110 5.5). -/
def isFieldVchar (b : Nat) : Bool := isVchar b || isObsText b

/-- SP, HTAB or a `field-vchar`: an octet of a field value (RFC 9110 5.5), and of a reason phrase,
`reason-phrase = 1*( HTAB / SP / VCHAR / obs-text )` (RFC 9112 4). -/
def isValueByte (b : Nat) : Bool := isWs b || isFieldVchar b

/-- ASCII lowercase: `A` to `Z` become `a` to `z`. Field names are case-insensitive (RFC 9110
5.1); the crate gives them in lowercase. -/
def lower (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-! ## The grammar -/

/-- A line end: CRLF (RFC 9112 2.1), or a bare LF, which section 2.2 lets a recipient recognize
and the crate does (README, "What it reads"). -/
inductive Eol where
  | crlf
  | lf
  deriving DecidableEq

def Eol.bytes : Eol → List Nat
  | .crlf => [13, 10]
  | .lf => [10]

/-- The minor versions the crate reads: `HTTP/1.0` and `HTTP/1.1` (README, "What it reads"). -/
def minors : List Nat := [0, 1]

/-- `HTTP-version = HTTP-name "/" DIGIT "." DIGIT` with major version 1 (RFC 9112 2.3). -/
def httpVersion (minor : Nat) : List Nat := [72, 84, 84, 80, 47, 49, 46, 48 + minor]

/-- `HTTP/1.`, what every version the crate reads starts with. -/
def versionPrefix : List Nat := [72, 84, 84, 80, 47, 49, 46]

/-- The least status code the crate reads (README's table, first row: 000 to 099 are refused). -/
def statusMin : Nat := 100

/-- The most octets of a head, its empty line included (README, "Bounds"). -/
def headBytesMax : Nat := 65536

/-- The most field lines of a head (README, "Bounds"). -/
def headersMax : Nat := 100

/-- A field line, `field-name ":" OWS field-value OWS` and its line end (RFC 9112 5). -/
structure FieldLine where
  name : List Nat
  before : List Nat
  value : List Nat
  after : List Nat
  eol : Eol

def FieldLine.bytes (f : FieldLine) : List Nat :=
  f.name ++ 58 :: (f.before ++ f.value ++ f.after ++ f.eol.bytes)

/-- `field-value = *field-content` and
`field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]` (RFC 9110 5.5): empty,
or value octets that start and end with a `field-vchar`. -/
def FieldValue (v : List Nat) : Prop :=
  (∀ b ∈ v, isValueByte b) ∧ (∀ b, v.head? = some b → isFieldVchar b) ∧
    (∀ b, v.getLast? = some b → isFieldVchar b)

/-- `field-name = token` (RFC 9110 5.1, 5.6.2), OWS of SP and HTAB, and a field value. -/
def FieldLine.Grammar (f : FieldLine) : Prop :=
  f.name ≠ [] ∧ (∀ b ∈ f.name, isTchar b) ∧ (∀ b ∈ f.before, isWs b) ∧
    FieldValue f.value ∧ (∀ b ∈ f.after, isWs b)

/-- A response head: the empty lines the crate skips before the status line (README, "What it
reads"), the status line (RFC 9112 4) `HTTP-version SP status-code [ SP reason-phrase ]` and its
line end, the field lines, and the empty line that ends the head. `reason` is `none` for a status
line that ends after the code, which the crate reads though section 4 writes an SP there
(README, "What it reads"). -/
structure Head where
  empty : List Eol
  minor : Nat
  code : List Nat
  reason : Option (List Nat)
  statusEol : Eol
  fields : List FieldLine
  last : Eol

def reasonBytes : Option (List Nat) → List Nat
  | none => []
  | some r => 32 :: r

def Head.bytes (h : Head) : List Nat :=
  (h.empty.map Eol.bytes).flatten ++ httpVersion h.minor ++ 32 :: h.code ++ reasonBytes h.reason ++
    h.statusEol.bytes ++ (h.fields.map FieldLine.bytes).flatten ++ h.last.bytes

/-- The value of a status code's digits. -/
def codeValue (code : List Nat) : Nat := code.foldl (fun n d => 10 * n + (d - 48)) 0

def Head.status (h : Head) : Nat := codeValue h.code

/-- The grammar: a version the crate reads, `status-code = 3DIGIT`, a reason phrase of HTAB, SP,
VCHAR and obs-text (RFC 9112 4; empty, as `[ reason-phrase ]` allows), and field lines of
section 5. -/
def Head.Grammar (h : Head) : Prop :=
  h.minor ∈ minors ∧ h.code.length = 3 ∧ (∀ b ∈ h.code, isDigit b) ∧
    (∀ r, h.reason = some r → ∀ b ∈ r, isValueByte b) ∧ ∀ f ∈ h.fields, f.Grammar

/-- The crate's bounds: a status of at least `statusMin`, at most `headersMax` field lines and
at most `headBytesMax` octets. -/
def Head.Bounded (h : Head) : Prop :=
  statusMin ≤ h.status ∧ h.fields.length ≤ headersMax ∧ h.bytes.length ≤ headBytesMax

/-- What the reader gives for a head: the minor version, the status, each field line's name in
lowercase and its value, and the octets the head takes. -/
structure Parsed where
  minor : Nat
  status : Nat
  fields : List (List Nat × List Nat)
  used : Nat
  deriving DecidableEq

def Head.parsed (h : Head) : Parsed :=
  ⟨h.minor, h.status, h.fields.map (fun f => (f.name.map lower, f.value)), h.bytes.length⟩

/-! ## The reader -/

/-- What the crate names a refusal. -/
inductive Error where
  | version
  | status
  | header
  | tooLarge
  deriving DecidableEq

/-- Where a read stops short of a head: more octets needed, or an octet refused. -/
inductive Stop where
  | more
  | invalid (e : Error)
  deriving DecidableEq

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- A read: its value and the octets after what it took, or where it stopped. -/
abbrev Read (α : Type) := Except Stop (α × List Nat)

/-- The octet `w`, or the refusal `e`. -/
def expect (w : Nat) (e : Error) : List Nat → Read Unit
  | [] => .error .more
  | b :: r => if b = w then .ok ((), r) else .error (.invalid e)

/-- A line end, CRLF or a bare LF, or the refusal `e`. -/
def eol (e : Error) : List Nat → Read Unit
  | [] => .error .more
  | b :: r => if b = 13 then expect 10 e r else if b = 10 then .ok ((), r) else .error (.invalid e)

/-- The empty lines before the status line: the octets after them. -/
def skipEmpty : List Nat → Except Stop (List Nat)
  | [] => .error .more
  | b :: r =>
    if b = 13 then
      match r with
      | [] => .error .more
      | c :: r => if c = 10 then skipEmpty r else .error (.invalid .header)
    else if b = 10 then skipEmpty r
    else .ok (b :: r)

/-- The version: its minor digit. -/
def version (bs : List Nat) : Read Nat :=
  if 8 ≤ bs.length then
    if bs.take 8 = httpVersion 0 then .ok (0, bs.drop 8)
    else if bs.take 8 = httpVersion 1 then .ok (1, bs.drop 8)
    else .error (.invalid .version)
  else if bs = versionPrefix.take bs.length then .error .more
  else .error (.invalid .version)

/-- A digit of the status code: its value. -/
def digit : List Nat → Read Nat
  | [] => .error .more
  | b :: r => if isDigit b then .ok (b - 48, r) else .error (.invalid .status)

/-- `status-code = 3DIGIT`: its value. -/
def statusCode (bs : List Nat) : Read Nat :=
  match digit bs with
  | .error e => .error e
  | .ok (a, r) =>
    match digit r with
    | .error e => .error e
    | .ok (b, r) =>
      match digit r with
      | .error e => .error e
      | .ok (c, r) => .ok (100 * a + 10 * b + c, r)

/-- A reason phrase and its line end. -/
def reason : List Nat → Read Unit
  | [] => .error .more
  | b :: r =>
    if b = 13 then expect 10 .status r else if b = 10 then .ok ((), r)
    else if isValueByte b then reason r else .error (.invalid .status)

/-- What follows the code: SP and a reason phrase, or the line end. -/
def statusEnd : List Nat → Read Unit
  | [] => .error .more
  | b :: r =>
    if b = 32 then reason r else if b = 13 then expect 10 .status r
    else if b = 10 then .ok ((), r) else .error (.invalid .status)

/-- The status line, after any empty lines: the minor version and the status. -/
def statusLine (bs : List Nat) : Read (Nat × Nat) :=
  match skipEmpty bs with
  | .error e => .error e
  | .ok r =>
    match version r with
    | .error e => .error e
    | .ok (m, r) =>
      match expect 32 .version r with
      | .error e => .error e
      | .ok ((), r) =>
        match statusCode r with
        | .error e => .error e
        | .ok (c, r) =>
          match statusEnd r with
          | .error e => .error e
          | .ok ((), r) => .ok ((m, c), r)

/-- The octets before the last that is no SP or HTAB, and that one. -/
def trimEnd (v : List Nat) : List Nat := (v.reverse.dropWhile isWs).reverse

/-- A field line from its first octet: the name and the value without the OWS around it. -/
def fieldLine (bs : List Nat) : Read (List Nat × List Nat) :=
  match bs.dropWhile isTchar with
  | [] => .error .more
  | b :: r =>
    if b ≠ 58 then .error (.invalid .header)
    else match r.dropWhile isWs with
      | [] => .error .more
      | c :: s =>
        if isValueByte c then
          match eol .header ((c :: s).dropWhile isValueByte) with
          | .ok ((), t) => .ok ((bs.takeWhile isTchar, trimEnd ((c :: s).takeWhile isValueByte)), t)
          | .error e => .error e
        else if c = 13 ∨ c = 10 then
          match eol .header (c :: s) with
          | .ok ((), t) => .ok ((bs.takeWhile isTchar, []), t)
          | .error e => .error e
        else .error (.invalid .header)

/-- The field lines and the empty line after them, given those read so far. `fuel` bounds the
lines; `fieldLines` gives it the input's length, which each line shortens by more than one octet,
so it never runs out before the input. -/
def fieldLinesFuel : Nat → List (List Nat × List Nat) → List Nat →
    Read (List (List Nat × List Nat))
  | 0, _, _ => .error .more
  | _ + 1, _, [] => .error .more
  | n + 1, acc, b :: r =>
    if b = 13 then
      match expect 10 .header r with
      | .ok ((), t) => .ok (acc, t)
      | .error e => .error e
    else if b = 10 then .ok (acc, r)
    else if isTchar b then
      match fieldLine (b :: r) with
      | .ok (f, t) =>
        if acc.length = headersMax then .error (.invalid .tooLarge)
        else fieldLinesFuel n (acc ++ [f]) t
      | .error e => .error e
    else .error (.invalid .header)

def fieldLines (bs : List Nat) : Read (List (List Nat × List Nat)) :=
  fieldLinesFuel bs.length [] bs

/-- A head from the start of `bs`: the minor version, the status, the field lines with their
names in lowercase, and the octets the head takes. A status under `statusMin` is refused once
the head is whole. -/
def readHead (bs : List Nat) : Except Stop Parsed :=
  match statusLine bs with
  | .error e => .error e
  | .ok ((m, c), r) =>
    match fieldLines r with
    | .error e => .error e
    | .ok (fs, t) =>
      if c < statusMin then .error (.invalid .status)
      else .ok ⟨m, c, fs.map (fun (n, v) => (n.map lower, v)), bs.length - t.length⟩

/-- `parse_head`: a head in the first `headBytesMax` octets, `none` while fewer than that many
octets could still start one, and `Error.tooLarge` once that many hold no head. -/
def parseHead (bs : List Nat) : Except Error (Option Parsed) :=
  match readHead (bs.take headBytesMax) with
  | .ok x => .ok (some x)
  | .error .more => if headBytesMax ≤ bs.length then .error .tooLarge else .ok none
  | .error (.invalid e) => .error e

/-! ## Examples -/

/-- The octets of an ASCII string. -/
def ascii (t : String) : List Nat := t.toList.map Char.toNat

/-- A head with two fields: names in lowercase, values without the OWS around them, and the
octets after the empty line left. -/
example : parseHead (ascii "HTTP/1.1 200 OK\r\nContent-Length: 2 \r\nX-A:\tb c\r\n\r\nhi") =
    .ok (some ⟨1, 200, [(ascii "content-length", ascii "2"), (ascii "x-a", ascii "b c")], 49⟩) := by
  decide +kernel

/-- Bare LFs, empty lines before the status line, no reason phrase, and an empty value. -/
example : parseHead (ascii "\r\n\nHTTP/1.0 404\nA:  \n\n") =
    .ok (some ⟨0, 404, [(ascii "a", [])], 22⟩) := by decide +kernel

/-- Fewer octets than a head: more are needed. -/
example : parseHead (ascii "HTTP/1.1 200 OK\r\nA: b\r\n") = .ok none := by decide +kernel
example : parseHead (ascii "HTTP/1.") = .ok none := by decide +kernel

/-- Refusals and the errors they name. -/
example : parseHead (ascii "HTTP/1.2 200 OK\r\n\r\n") = .error .version := by decide +kernel
example : parseHead (ascii "HTTP/1.1  200 OK\r\n\r\n") = .error .status := by decide +kernel
example : parseHead (ascii "HTTP/1.1 2x0 OK\r\n\r\n") = .error .status := by decide +kernel
example : parseHead (ascii "HTTP/1.1 099 OK\r\n\r\n") = .error .status := by decide +kernel
example : parseHead (ascii "HTTP/1.1 200 OK\rX") = .error .status := by decide +kernel
example : parseHead (ascii "HTTP/1.1 200 OK\r\nA : b\r\n\r\n") = .error .header := by decide +kernel
example : parseHead (ascii "HTTP/1.1 200 OK\r\nA: b\r\n c\r\n\r\n") = .error .header :=
    by decide +kernel
example : parseHead (ascii "HTTP/1.1 200 OK\r\nA: b\x01\r\n\r\n") = .error .header :=
    by decide +kernel
example : parseHead (ascii "\rHTTP/1.1 200 OK\r\n\r\n") = .error .header := by decide +kernel
example : parseHead (ascii "HTTP/1.1 200 OK\r\n\rx") = .error .header := by decide +kernel

/-- The bounds: 65,536 octets that hold no head are too large, one fewer could still start one;
100 field lines are read and a 101st is too large. -/
example : parseHead (ascii "HTTP/1.1 200 " ++ List.replicate 65523 97) = .error .tooLarge := by
  decide +kernel
example : parseHead (ascii "HTTP/1.1 200 " ++ List.replicate 65522 97) = .ok none := by
  decide +kernel
example : (parseHead (ascii "HTTP/1.1 200\n" ++ (List.replicate 100 (ascii "a:\n")).flatten ++
    ascii "\n")).map (·.map (·.fields.length)) = .ok (some 100) := by
  decide +kernel
example : parseHead (ascii "HTTP/1.1 200\n" ++ (List.replicate 101 (ascii "a:\n")).flatten ++
    ascii "\n") = .error .tooLarge := by
  decide +kernel

end Http1.Head
