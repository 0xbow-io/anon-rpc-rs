/-
How a response's body ends and whether its connection persists, from RFC 9112 6.1 to 6.3 and 9.3
and RFC 9110 7.6.1 and 8.6, over the response's status, minor version and field lines and
whether the request was HEAD.

A field line is a (name, value) pair of octet lists. A parsed head holds names in lowercase
(the head parser's theorem), so the names below are compared with lowercase literals, and a
value is the field line's octets without the whitespace around them.

RFC 9112 6.3, the message body length of a response:

1. a response to HEAD, and a response with status 1xx, 204 or 304, has no body;
2. a 2xx response to CONNECT is a tunnel (the crate differs: `connectFramedByFields`);
3. with Transfer-Encoding, the body is chunked when chunked is the final coding, and runs until
   the close otherwise (Content-Length is then ignored, 6.3 rule 3);
4. otherwise a valid Content-Length gives the body's length (rule 6), and an invalid one makes the
   response unreadable (rule 5);
5. otherwise the body runs until the close (rule 8).

RFC 9112 9.3: the connection persists after the response unless a `Connection` field lists
`close` (RFC 9110 7.6.1, 9112 9.6); otherwise it persists for HTTP/1.1, and for HTTP/1.0 only with
the `keep-alive` option. A body that runs until the close ends the connection (6.3 rule 8). After
101 the connection carries the protocol named in `Upgrade` (RFC 9110 15.2.2, 7.8), so it carries
no further HTTP/1.1 response either.

The crate's differences from these rules are named definitions below, with the row of
`libs/http1/README.md` ("What it reads" or "Differences from httparse and hyper") they come from.
-/
import Aeneas

namespace Http1.Framing

/-- How the body ends. -/
inductive Body where
  /-- No body: the head is the whole response. -/
  | empty
  /-- That many octets. -/
  | length (n : Nat)
  /-- The chunked coding of RFC 9112 7.1. -/
  | chunked
  /-- Every octet until the server closes the connection. -/
  | untilClose
  deriving DecidableEq

/-- Why a response can't be framed: the crate's `HeadError` variant. -/
inductive Refusal where
  /-- An HTTP/1.0 response with Transfer-Encoding (`transferEncodingOn10`). -/
  | transferEncoding
  /-- An invalid Content-Length (RFC 9112 6.3 rule 5). -/
  | contentLength
  /-- A Content-Length past `lengthMax`. -/
  | tooLarge
  deriving DecidableEq

/-- A field line: its name and value octets. -/
abbrev FieldLine := List (List Nat × List Nat)

/-- The octets of an ASCII string. -/
def ascii (t : String) : List Nat := t.toList.map Char.toNat

/-- `A-Z` to `a-z`, every other octet as it is: the case folding of field names, tokens and
coding names (RFC 9110 5.1, 5.6.2, 7.6.1, 8.4.1). -/
def lower (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- OWS: SP or HTAB (RFC 9110 5.6.3). -/
def isOws (b : Nat) : Bool := b = 32 || b = 9

/-- HTAB, SP or visible ASCII. -/
def isText (b : Nat) : Bool := b = 9 || (32 ≤ b && b ≤ 126)

/-- The elements of a comma-separated list (RFC 9110 5.6.1), each still with its OWS. -/
def items : List Nat → List (List Nat)
  | [] => [[]]
  | b :: bs =>
    if b = 44 then [] :: items bs
    else match items bs with
      | i :: is => (b :: i) :: is
      | [] => [[b]]

/-- An element without the OWS around it. -/
def trim (l : List Nat) : List Nat := ((l.dropWhile isOws).reverse.dropWhile isOws).reverse

/-- The values of the field lines with this name, in order. -/
def valuesOf (fields : FieldLine) (key : List Nat) : List (List Nat) :=
  (fields.filter (·.1 = key)).map (·.2)

/-! ## Connection options (RFC 9110 7.6.1) -/

/-- **Difference** ("What it reads", "Body framing": hyper reads `Connection` and
`Transfer-Encoding` with `HeaderValue::to_str`): a value holding an octet other than HTAB, SP or
visible ASCII lists no option and names no coding. -/
def readableValue (v : List Nat) : Bool := v.all isText

/-- Whether a `Connection` value lists the option, a lowercase token, in any case. -/
def listsOption (v option : List Nat) : Bool :=
  readableValue v && (items v).any fun i => (trim i).map lower = option

/-- Whether any `Connection` field line lists the option. -/
def connectionHas (fields : FieldLine) (option : List Nat) : Bool :=
  (valuesOf fields (ascii "connection")).any fun v => listsOption v option

/-- RFC 9112 9.3: whether the connection persists after the response. `minor` is the minor version
of HTTP/1.x. -/
def persists (minor : Nat) (fields : FieldLine) : Bool :=
  !connectionHas fields (ascii "close") &&
    (1 ≤ minor || connectionHas fields (ascii "keep-alive"))

/-! ## Transfer-Encoding (RFC 9112 6.1, 6.3 rules 3 and 4) -/

/-- **Difference** ("What it reads", "Body framing" rule 4: the body is chunked when the last
value's last comma-separated item is `chunked`, as hyper decides it): the final coding is the
last element of the last `Transfer-Encoding` line, empty elements included, where RFC 9110 5.6.1
would skip an empty element. The element is read without OWS and in any case. -/
def finalCoding (v : List Nat) : List Nat := (trim ((v.reverse.takeWhile (· ≠ 44)).reverse)).map lower

/-- Whether the last `Transfer-Encoding` value ends in the chunked coding. -/
def endsChunked (v : List Nat) : Bool := readableValue v && finalCoding v = ascii "chunked"

/-- **Difference** ("What it reads", "Body framing" rule 4): RFC 9112 6.1 has a recipient of an
HTTP/1.0 message with Transfer-Encoding treat its framing as faulty and close the connection after
it; the crate refuses the response. -/
def transferEncodingOn10 (minor : Nat) : Bool := minor = 0

/-! ## Content-Length (RFC 9110 8.6, RFC 9112 6.3 rule 5) -/

/-- `1*DIGIT`. -/
def isDigits (l : List Nat) : Bool := !l.isEmpty && l.all fun b => 48 ≤ b && b ≤ 57

/-- The value of a numeral of decimal digits. -/
def digitsValue (l : List Nat) : Nat := l.foldl (fun v b => 10 * v + (b - 48)) 0

/-- **Difference** (README "Bounds", `CONTENT_LENGTH_MAX`): the longest body a Content-Length
may give, `u64::MAX - 2`; a longer one is `TooLarge`. -/
def lengthMax : Nat := 2 ^ 64 - 3

/-- **Difference** ("What it reads", "Body framing" rule 5): a numeral that does not fit in 64
bits is an invalid Content-Length, as RFC 9110 8.6 lets a recipient refuse a number it can't
hold. -/
def fitsU64 (n : Nat) : Bool := n < 2 ^ 64

/-- The elements of every `Content-Length` line, in order, without their OWS. RFC 9110 8.6 lets a
recipient read a list of the same value as that value. -/
def lengthItems (fields : FieldLine) : List (List Nat) :=
  (valuesOf fields (ascii "content-length")).flatMap fun v => (items v).map trim

/-- **Difference** ("What it reads", "Body framing" rule 5: every value, split at commas, must be
the same decimal number, and an empty item is an error): RFC 9110 5.6.1 would skip an empty
element, and the elements are compared as numbers. -/
def sameNumber (is : List (List Nat)) : Bool :=
  is.all fun i => isDigits i && fitsU64 (digitsValue i) && digitsValue i = digitsValue (is.headD [])

/-- The Content-Length: none without the field, or the number, or the refusal. -/
def contentLength (fields : FieldLine) : Except Refusal (Option Nat) :=
  match lengthItems fields with
  | [] => .ok none
  | is@(i :: _) => if sameNumber is then .ok (some (digitsValue i)) else .error .contentLength

/-! ## The body and the connection -/

/-- RFC 9112 6.3 rules 3 to 8, for a response that may have a body. -/
def bodyLength (minor : Nat) (fields : FieldLine) : Except Refusal Body :=
  match (valuesOf fields (ascii "transfer-encoding")).getLast? with
  | some v =>
    if transferEncodingOn10 minor then .error .transferEncoding
    else .ok (if endsChunked v then .chunked else .untilClose)
  | none =>
    match contentLength fields with
    | .error e => .error e
    | .ok none => .ok .untilClose
    | .ok (some n) => if lengthMax < n then .error .tooLarge else .ok (.length n)

/-- **Difference** (README table, "A 2xx response to CONNECT"): RFC 9112 6.3 rule 2 makes a 2xx
response to CONNECT a tunnel; `framing` knows only whether the request was HEAD, so it frames that
response by its fields like any other. The RFC's rule 1 and 2 test, for the request's method: -/
def rfcNoBody (method : List Nat) (status : Nat) : Bool :=
  method = ascii "HEAD" || (method = ascii "CONNECT" && 200 ≤ status && status ≤ 299) ||
    (100 ≤ status && status ≤ 199) || status = 204 || status = 304

/-- The crate's rule 1 test: `rfcNoBody` without the CONNECT case. -/
def connectFramedByFields (isHead : Bool) (status : Nat) : Bool :=
  isHead || (100 ≤ status && status ≤ 199) || status = 204 || status = 304

/-- The body's framing and whether the connection persists after it. -/
def framing (status minor : Nat) (fields : FieldLine) (isHead : Bool) :
    Except Refusal (Body × Bool) :=
  if status = 101 then .ok (.empty, false)
  else if connectFramedByFields isHead status then .ok (.empty, persists minor fields)
  else match bodyLength minor fields with
    | .error e => .error e
    | .ok b => .ok (b, b ≠ .untilClose && persists minor fields)

/-- The two tests agree on every method but CONNECT. -/
theorem connect_only (method : List Nat) (status : Nat) (h : method ≠ ascii "CONNECT") :
    rfcNoBody method status = connectFramedByFields (method = ascii "HEAD") status := by
  simp [rfcNoBody, connectFramedByFields, h]

/-! ## Examples, after hyper's `Client::decoder` tests -/

/-- Fields from ASCII names and values. -/
def fl (l : List (String × String)) : FieldLine := l.map fun (n, v) => (ascii n, ascii v)

example : framing 200 1 (fl [("content-length", "10")]) false = .ok (.length 10, true) := by
  decide
example : framing 200 1 (fl [("content-length", "10, 10"), ("content-length", "10")]) false =
    .ok (.length 10, true) := by decide
example : framing 200 1 (fl [("content-length", "10, 11")]) false = .error .contentLength := by
  decide
example : framing 200 1 (fl [("content-length", "+1")]) false = .error .contentLength := by
  decide
example : framing 200 1 (fl [("content-length", "1,")]) false = .error .contentLength := by
  decide
example : framing 200 1 (fl [("transfer-encoding", "gzip, Chunked"), ("content-length", "x")])
    false = .ok (.chunked, true) := by decide
example : framing 200 1 (fl [("transfer-encoding", "chunked, gzip")]) false =
    .ok (.untilClose, false) := by decide
example : framing 200 0 (fl [("transfer-encoding", "chunked")]) false =
    .error .transferEncoding := by decide
example : framing 200 0 (fl [("connection", "keep-alive")]) false = .ok (.untilClose, false) := by
  decide
example : framing 200 0 (fl [("connection", "Keep-Alive"), ("content-length", "0")]) false =
    .ok (.length 0, true) := by decide
example : framing 200 1 (fl [("connection", "x, close"), ("content-length", "1")]) false =
    .ok (.length 1, false) := by decide
example : framing 204 1 (fl [("content-length", "x")]) false = .ok (.empty, true) := by decide
example : framing 200 1 (fl [("content-length", "x")]) true = .ok (.empty, true) := by decide
example : framing 101 1 [] false = .ok (.empty, false) := by decide
example : framing 200 1 (fl [("content-length", "18446744073709551613")]) false =
    .ok (.length 18446744073709551613, true) := by decide
example : framing 200 1 (fl [("content-length", "18446744073709551614")]) false =
    .error .tooLarge := by decide
example : framing 200 1 (fl [("content-length", "18446744073709551616")]) false =
    .error .contentLength := by decide

end Http1.Framing
