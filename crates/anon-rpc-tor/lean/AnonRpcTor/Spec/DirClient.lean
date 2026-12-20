/-
The directory client's HTTP, written from dir-spec "Standards compliance"
(`standards-compliance.md`: "Standards compliance", "HTTP headers", "HTTP status codes") and the
HTTP/1.1 documents it defers to: RFC 9112 §2.2 (message parsing and line endings), §2.3 (the
HTTP version), §3 (the request line), §4 (the status line) and §5 (field lines), and RFC 9110
§5.1, §5.5 and §5.6.2 (field names, field values, tokens), §8.4 (Content-Encoding) and §12.5.3
(Accept-Encoding).

It states:
- the characters: `tchar` (RFC 9110 §5.6.2), `fieldText`, the octets a reason phrase or a field
  value may hold (HTAB, SP, VCHAR, obs-text; RFC 9110 §5.5, RFC 9112 §4);
- `lineEnd`, a line terminator as a recipient reads it (RFC 9112 §2.2): CRLF, or a bare LF,
  which a recipient MAY recognize; a CR not followed by LF is invalid; a CR at the end of the
  input needs more octets;
- `request`, the GET request a client writes (RFC 9112 §3 and §5, dir-spec "Standards
  compliance": HTTP/1.0, an Accept-Encoding without wildcards or qvalues, written on one line
  separated by commas, and only `deflate` and `identity` on an anonymized connection);
- `readHead`, an executable model of the response head the client reads: the status line, the
  field lines up to the empty line, the first Content-Encoding field, and the client's limits
  (32 field lines, a head of fewer than 16384 octets). Where the client is stricter or more
  lenient than the RFCs, the model follows the client and names the rule it departs from; the
  module `Parity` checks the model against the crate on vectors.
- `encoding`: the content codings the client decodes (dir-spec "HTTP headers": clients MUST
  support `identity` and `deflate`; a response is encoded with a coding the client advertised).
-/
namespace AnonRpcTor.Spec.Http

/-- The octets of an ASCII string. -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-- CR LF; below, SP is 32, HTAB 9, CR 13 and LF 10. -/
def crlf : List Nat := [13, 10]

/-- DIGIT (RFC 5234 B.1). -/
def isDigit (b : Nat) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- ALPHA (RFC 5234 B.1). -/
def isAlpha (b : Nat) : Bool := (0x41 ≤ b && b ≤ 0x5a) || (0x61 ≤ b && b ≤ 0x7a)

/-- `tchar` (RFC 9110 §5.6.2): the octets of a token, such as a field name. -/
def tchar (b : Nat) : Bool := isDigit b || isAlpha b || (ascii "!#$%&'*+-.^_`|~").contains b

/-- VCHAR (RFC 5234 B.1). -/
def vchar (b : Nat) : Bool := 0x21 ≤ b && b ≤ 0x7e

/-- obs-text (RFC 9110 §5.6.4). -/
def obsText (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xff

/-- The octets of a reason phrase (RFC 9112 §4) and of a field value's content (RFC 9110 §5.5):
HTAB, SP, VCHAR and obs-text. -/
def fieldText (b : Nat) : Bool := b == 9 || b == 32 || vchar b || obsText b

/-- A line terminator at the front of the octets, as a recipient reads it. -/
inductive LineEnd where
  /-- A terminator of that many octets. -/
  | ends (len : Nat)
  /-- The octets end before the terminator does. -/
  | more
  /-- An invalid terminator: a bare CR, or no CR or LF at all. -/
  | bad
  deriving DecidableEq, Repr

/-- RFC 9112 §2.2: a line ends with CRLF; a recipient MAY recognize a bare LF and MUST treat a
bare CR as invalid. -/
def lineEnd : List Nat → LineEnd
  | [] => .more
  | b :: rest =>
    if b = 10 then .ends 1
    else if b = 13 then
      match rest with
      | [] => .more
      | c :: _ => if c = 10 then .ends 2 else .bad
    else .bad

/-! The request -/

/-- `request-line = method SP request-target SP HTTP-version CRLF` (RFC 9112 §3). -/
def requestLine (method target version : List Nat) : List Nat :=
  method ++ [32] ++ target ++ [32] ++ version ++ crlf

/-- `field-line = field-name ":" OWS field-value OWS` with one SP of OWS, then CRLF (RFC 9112
§5 and §2.1). -/
def fieldLine (name value : List Nat) : List Nat := name ++ ascii ": " ++ value ++ crlf

/-- `HTTP-message = start-line CRLF *( field-line CRLF ) CRLF` (RFC 9112 §2.1), without a
body. -/
def message (start : List Nat) (fields : List (List Nat × List Nat)) : List Nat :=
  start ++ (fields.map fun f => fieldLine f.1 f.2).flatten ++ crlf

/-- The content codings the client advertises: on an anonymized connection, dir-spec says
implementations SHOULD NOT advertise any value other than `deflate`; the client also lists
`identity`, which RFC 9110 §12.5.3 treats as acceptable unless excluded. -/
def codings (anonymized : Bool) : List (List Nat) :=
  if anonymized then [ascii "deflate", ascii "identity"]
  else [ascii "deflate", ascii "identity", ascii "x-zstd"]

/-- `Accept-Encoding = #( codings [ weight ] )` (RFC 9110 §12.5.3), one line separated by `,`
(dir-spec), with no wildcard and no qvalue. -/
def acceptEncoding (anonymized : Bool) : List Nat := (ascii ", ").intercalate (codings anonymized)

/-- The GET request for `path`, HTTP/1.0 (dir-spec "Standards compliance"), with Accept-Encoding
and, when given, If-Modified-Since. Field names are case-insensitive (RFC 9110 §5.1). -/
def request (path : List Nat) (anonymized : Bool) (ifModifiedSince : Option (List Nat)) :
    List Nat :=
  message (requestLine (ascii "GET") path (ascii "HTTP/1.0"))
    ((ascii "accept-encoding", acceptEncoding anonymized) ::
      match ifModifiedSince with
      | none => []
      | some date => [(ascii "if-modified-since", date)])

/-- dir-spec: clients MUST NOT send wildcards (`*`) or qvalue weightings (`;q=`). -/
theorem acceptEncoding_plain (anonymized : Bool) :
    (ascii "*").head! ∉ acceptEncoding anonymized ∧ (ascii ";").head! ∉ acceptEncoding anonymized := by
  cases anonymized <;> decide

/-- dir-spec: clients MUST support `identity` and `deflate`, and the client advertises both. -/
theorem codings_required (anonymized : Bool) :
    ascii "deflate" ∈ codings anonymized ∧ ascii "identity" ∈ codings anonymized := by
  cases anonymized <;> decide

/-- An anonymized request advertises no `x-zstd`. -/
theorem codings_anonymized : ascii "x-zstd" ∉ codings true := by decide

/-! The response head -/

/-- Why the client refuses a response head. -/
inductive HeadError where
  | version | status | reason | headerName | headerValue | newLine | tooManyHeaders | tooLong
  deriving DecidableEq, Repr

/-- The parts of a response head the client keeps. -/
structure Head where
  status : Nat
  reason : List Nat
  contentEncoding : Option (List Nat)
  deriving DecidableEq, Repr

/-- What reading a response head from the front of the octets gives. -/
inductive Read (α : Type) where
  /-- The octets so far are a prefix of a head the client could accept: read more. -/
  | more
  | error (e : HeadError)
  /-- The value and the octets that remain. -/
  | done (value : α) (rest : List Nat)
  deriving Repr

/-- The longest prefix whose octets satisfy `p`, and the rest. -/
def span (p : Nat → Bool) (l : List Nat) : List Nat × List Nat := (l.takeWhile p, l.dropWhile p)

/-- Empty lines before the status line. RFC 9112 §2.2 lets a server skip at least one empty line
before a request line; the client also skips any number before a status line, which no RFC
asks of it. A bad terminator among them is `newLine`. -/
def skipEmpty : List Nat → Read Unit
  | [] => .more
  | b :: rest =>
    if b = 10 then skipEmpty rest
    else if b = 13 then
      match rest with
      | [] => .more
      | c :: rest' => if c = 10 then skipEmpty rest' else .error .newLine
    else .done () (b :: rest)

/-- The versions the client accepts: `HTTP-version = HTTP-name "/" DIGIT "." DIGIT` (RFC 9112
§2.3) for major version 1, minor 0 or 1. RFC 9112 §2.3 asks a recipient to process a higher
minor version (`HTTP/1.2`) as the highest it implements; the client refuses it. -/
def versions : List (List Nat) := [ascii "HTTP/1.0", ascii "HTTP/1.1"]

/-- The value of three digits. -/
def digits3 (d : List Nat) : Nat := d.foldl (fun n b => 10 * n + (b - 0x30)) 0

/-- A line terminator, with the error that names the line it ends. -/
def endLine (rest : List Nat) (e : HeadError) : Read Unit :=
  match lineEnd rest with
  | .ends n => .done () (rest.drop n)
  | .more => .more
  | .bad => .error e

/-- `status-line = HTTP-version SP status-code SP [ reason-phrase ]` (RFC 9112 §4), with
`status-code = 3DIGIT` and `reason-phrase = 1*( HTAB / SP / VCHAR / obs-text )`. The client
also accepts a status line with no SP after the code, which RFC 9112 §4 requires, and any three
digits, where RFC 9110 §15 calls codes outside 100..599 invalid and asks a client to treat them
as 5xx. An input that ends inside the version is `more` only while it is a prefix of an accepted
version. -/
def statusLine (l : List Nat) : Read (Nat × List Nat) :=
  let (version, rest) := span (fun b => !(b == 32 || b == 13 || b == 10)) l
  if rest = [] then
    if versions.any (fun v => version.isPrefixOf v) then .more else .error .version
  else if !(versions.contains version) then .error .version
  else
    match rest with
    | [] => .error .version
    | s :: rest =>
      if s ≠ 32 then .error .version
      else
        let (code, rest) := span isDigit rest
        if rest = [] ∧ code.length < 3 then .more
        else if code.length ≠ 3 then .error .status
        else
          let status := digits3 code
          match rest with
          | [] => .more
          | b :: after =>
            if b = 32 then
              let (reason, after) := span fieldText after
              match endLine after .reason with
              | .done () rest => .done (status, reason) rest
              | .more => .more
              | .error e => .error e
            else if b = 13 ∨ b = 10 then
              match endLine rest .reason with
              | .done () rest => .done (status, []) rest
              | .more => .more
              | .error e => .error e
            else .error .status

/-- Optional whitespace removed from the end of a field value (RFC 9112 §5: `OWS` around the
value is not part of it). -/
def trimEnd (v : List Nat) : List Nat := (v.reverse.dropWhile (fun b => b == 32 || b == 9)).reverse

/-- `field-line = field-name ":" OWS field-value OWS` (RFC 9112 §5), `field-name = token`. No
whitespace is allowed between the name and the colon (RFC 9112 §5.1). The value is the longest
run of `fieldText` after the OWS, less trailing OWS. A line that starts with SP or HTAB, an
obs-fold, is refused as `headerName`, where RFC 9112 §5.2 asks a user agent to replace it with
SP. -/
def fieldLineRead (l : List Nat) : Read (List Nat × List Nat) :=
  let (name, rest) := span tchar l
  match rest with
  | [] => .more
  | c :: rest =>
    if c = 0x3a ∧ name ≠ [] then
      let rest := rest.dropWhile (fun b => b == 32 || b == 9)
      let (value, rest) := span fieldText rest
      match endLine rest .headerValue with
      | .done () rest => .done (name, trimEnd value) rest
      | .more => .more
      | .error e => .error e
    else .error .headerName

/-- The client's limit on field lines. -/
def headersMax : Nat := 32

/-- The client's limit on a head it is still reading. -/
def headersLenMax : Nat := 16384

/-- The field name whose value the client keeps. Field names are case-insensitive (RFC 9110
§5.1), but the client compares this one octet for octet, so `content-encoding` is not it. -/
def contentEncodingName : List Nat := ascii "Content-Encoding"

/-- The field lines up to the empty line that ends the head, keeping the first Content-Encoding
value. Later Content-Encoding lines, which RFC 9110 §5.3 would join to the first as a list of
codings, are ignored. `fuel` counts the lines the client still looks at: it reads at most
`headersMax` field lines and refuses a further one before reading the empty line after it. -/
def fields (status : Nat) (reason : List Nat) : Nat → Option (List Nat) → List Nat → Read Head
  | 0, _, _ => .error .tooManyHeaders
  | _ + 1, _, [] => .more
  | fuel + 1, ce, b :: rest =>
    if b = 13 ∨ b = 10 then
      match endLine (b :: rest) .newLine with
      | .done () rest => .done ⟨status, reason, ce⟩ rest
      | .more => .more
      | .error e => .error e
    else
      match fieldLineRead (b :: rest) with
      | .done (name, value) rest =>
        fields status reason fuel
          (if name = contentEncodingName ∧ ce = none then some value else ce) rest
      | .more => .more
      | .error e => .error e

/-- The response head at the front of `l`, with the number of octets it takes. -/
def parseHead (l : List Nat) : Read (Head × Nat) :=
  match skipEmpty l with
  | .more => .more
  | .error e => .error e
  | .done () rest =>
    match statusLine rest with
    | .more => .more
    | .error e => .error e
    | .done (status, reason) rest =>
      match fields status reason (headersMax + 1) none rest with
      | .more => .more
      | .error e => .error e
      | .done head rest => .done (head, l.length - rest.length) rest

/-- `parseHead`, and `tooLong` for a head still unfinished at `headersLenMax` octets. -/
def readHead (l : List Nat) : Read (Head × Nat) :=
  match parseHead l with
  | .more => if headersLenMax ≤ l.length then .error .tooLong else .more
  | r => r

/-- The content codings the client decodes. -/
inductive Encoding where
  | identity | deflate | zstd
  deriving DecidableEq, Repr

/-- The coding of a response: no Content-Encoding is `identity`; otherwise the value must be one
the client advertised. RFC 9110 §8.4.1 makes codings case-insensitive and lets the field list
several; the client accepts only the exact lower-case names, one coding each. -/
def encoding (contentEncoding : Option (List Nat)) (anonymized : Bool) : Option Encoding :=
  match contentEncoding with
  | none => some .identity
  | some v =>
    if v = ascii "identity" then some .identity
    else if v = ascii "deflate" then some .deflate
    else if v = ascii "x-zstd" ∧ !anonymized then some .zstd
    else none

/-- The name of a coding. -/
def Encoding.name : Encoding → List Nat
  | .identity => ascii "identity"
  | .deflate => ascii "deflate"
  | .zstd => ascii "x-zstd"

/-- The client decodes only codings it advertised on that connection. -/
theorem encoding_advertised (v : Option (List Nat)) (anonymized : Bool) (e : Encoding)
    (h : encoding v anonymized = some e) : e.name ∈ codings anonymized := by
  unfold encoding at h
  cases v with
  | none => cases h; cases anonymized <;> decide
  | some v =>
    simp only at h
    split at h
    · cases h; cases anonymized <;> decide
    · split at h
      · cases h; cases anonymized <;> decide
      · split at h
        · rename_i hz; cases h; cases anonymized <;> simp_all <;> decide
        · cases h

end AnonRpcTor.Spec.Http
