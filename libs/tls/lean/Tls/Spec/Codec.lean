import Tls.Spec.Alert

/-!
# The presentation language (RFC 9846 section 3)

Decoders and encoders for the section 3 types the handshake uses: `uint8` to `uint32` (3.3),
fixed-length vectors (3.4), variable-length vectors `<floor..ceiling>` with their length prefix
(3.4), and lists of elements within a vector. Both directions are total functions with typed
errors.

The note at the end of section 6 sets the alert for each kind of failure: "a message which cannot
be parsed according to the syntax (e.g., have a length extending beyond the message boundary or
contain an out-of-range length) MUST terminate the connection with a "decode_error" alert", and a
message "syntactically correct but semantically invalid (e.g., ... an invalid enum) MUST terminate
the connection with an "illegal_parameter" alert".
-/

namespace Tls.Spec

/-- Why a byte string is not a value of a section 3 type, or is one that the protocol refuses. -/
inductive DecodeError where
  /-- A field extends beyond the end of its enclosing structure. -/
  | truncated
  /-- Bytes remain after the last field of a structure. -/
  | trailingBytes
  /-- A vector's length is below its floor (section 3.4). -/
  | belowFloor
  /-- A vector's length is above its ceiling (section 3.4). -/
  | aboveCeiling
  /-- A vector's length is not a multiple of its element size (section 3.4). -/
  | notMultiple
  /-- A field holds a value the syntax admits but the protocol forbids. -/
  | illegal
  deriving DecidableEq, Repr

/-- The note at the end of section 6: syntax failures are `decode_error`, semantic ones
`illegal_parameter`. It sets the alert wherever the text forbids a value without naming one. -/
def DecodeError.alert : DecodeError → AlertDescription
  | .illegal => .illegalParameter
  | _ => .decodeError

/-- A byte string and a read position. -/
structure Cursor where
  buf : ByteArray
  pos : Nat

/-- A decoder: reads from the cursor or fails with a `DecodeError`. -/
abbrev Decoder := StateT Cursor (Except DecodeError)

namespace Decoder

/-- The number of unread bytes. -/
def remaining : Decoder Nat := do
  let c ← get
  pure (c.buf.size - c.pos)

/-- The next `n` bytes (section 3.4's fixed-length `opaque T[n]`). -/
def take (n : Nat) : Decoder ByteArray := do
  let c ← get
  if c.pos + n ≤ c.buf.size then
    set { c with pos := c.pos + n }
    pure (c.buf.extract c.pos (c.pos + n))
  else throw .truncated

/-- A `width`-byte unsigned number in network byte order (sections 3.1 and 3.3). -/
def uint (width : Nat) : Decoder Nat := do
  pure (bytesToNat (← take width))

/-- Section 3.3's `uint8`. -/
def u8 : Decoder Nat := uint 1

/-- Section 3.3's `uint16`. -/
def u16 : Decoder Nat := uint 2

/-- Section 3.3's `uint24`. -/
def u24 : Decoder Nat := uint 3

/-- Section 3.3's `uint32`. -/
def u32 : Decoder Nat := uint 4

/-- Fails with `e` unless `c` holds. -/
def require (c : Bool) (e : DecodeError) : Decoder Unit :=
  if c then pure () else throw e

/-- Runs `d` on the whole of `b`: `trailingBytes` if it leaves any byte unread. -/
def run {α : Type} (d : Decoder α) (b : ByteArray) : Except DecodeError α := do
  let (a, c) ← StateT.run d ({ buf := b, pos := 0 } : Cursor)
  if c.pos = b.size then pure a else throw .trailingBytes

/-- Decodes `b`, the contents of an enclosing field, with `d`, which must consume all of it. -/
def within {α : Type} (b : ByteArray) (d : Decoder α) : Decoder α :=
  match run d b with
  | .ok a => pure a
  | .error e => throw e

/-- Elements decoded by `elem` until the input ends, with `fuel` as the bound: every element
consumes at least one byte (a non-consuming element is refused), so `fuel` set to the unread byte
count is never exhausted by a well-formed input. -/
def manyAux {α : Type} (elem : Decoder α) : Nat → List α → Decoder (List α)
  | 0, acc => do
    require ((← remaining) = 0) .truncated
    pure acc.reverse
  | fuel + 1, acc => do
    let before ← remaining
    if before = 0 then pure acc.reverse
    else
      let x ← elem
      require ((← remaining) < before) .illegal
      manyAux elem fuel (x :: acc)

/-- The elements filling the rest of the input. -/
def many {α : Type} (elem : Decoder α) : Decoder (List α) := do
  manyAux elem (← remaining) []

end Decoder

/-- Section 3.4: the length prefix of a vector `<floor..ceiling>` is "a number consuming as many
bytes as required to hold the vector's specified maximum (ceiling) length": the least `w ≥ 1` with
`ceiling < 256^w`. TLS's ceilings are below `2^32`, so four bytes is the bound. -/
def lengthWidth (ceiling : Nat) : Nat :=
  if ceiling < 2 ^ 8 then 1
  else if ceiling < 2 ^ 16 then 2
  else if ceiling < 2 ^ 24 then 3
  else 4

namespace Decoder

/-- Section 3.4's variable-length vector `opaque T<floor..ceiling>`: the length in
`lengthWidth ceiling` bytes, which must lie in `[floor, ceiling]`, then that many bytes. -/
def vector (floor ceiling : Nat) : Decoder ByteArray := do
  let len ← uint (lengthWidth ceiling)
  require (floor ≤ len) .belowFloor
  require (len ≤ ceiling) .aboveCeiling
  take len

/-- A vector `T<floor..ceiling>` of elements of a variable-size type `T`, decoded by `elem`. -/
def vectorOf {α : Type} (floor ceiling : Nat) (elem : Decoder α) : Decoder (List α) := do
  let b ← vector floor ceiling
  within b (many elem)

/-- A vector `uint16 T<floor..ceiling>`: "The length of an encoded vector must be an exact
multiple of the length of a single element" (section 3.4). -/
def u16Vector (floor ceiling : Nat) : Decoder (List Nat) := do
  let b ← vector floor ceiling
  require (b.size % 2 = 0) .notMultiple
  within b (many u16)

end Decoder

/-- Why a value has no encoding: a vector outside its `<floor..ceiling>` or a number too large
for its width. -/
inductive EncodeError where
  | belowFloor
  | aboveCeiling
  | tooLarge
  deriving DecidableEq, Repr

namespace Encoder

/-- A `width`-byte unsigned number (section 3.3), refused when it does not fit. -/
def uint (width x : Nat) : Except EncodeError ByteArray :=
  if x < 256 ^ width then pure (uintBytes width x) else throw .tooLarge

/-- Section 3.4's variable-length vector: the length prefix of `lengthWidth ceiling` bytes, then
the contents, refused outside `[floor, ceiling]`. -/
def vector (floor ceiling : Nat) (b : ByteArray) : Except EncodeError ByteArray :=
  if b.size < floor then throw .belowFloor
  else if ceiling < b.size then throw .aboveCeiling
  else pure (uintBytes (lengthWidth ceiling) b.size ++ b)

/-- A vector of elements, each already encoded. -/
def vectorOf (floor ceiling : Nat) (elems : List ByteArray) : Except EncodeError ByteArray :=
  vector floor ceiling (concatAll elems)

/-- A vector of `uint16` values. -/
def u16Vector (floor ceiling : Nat) (xs : List Nat) : Except EncodeError ByteArray := do
  vectorOf floor ceiling (← xs.mapM (uint 2))

end Encoder

end Tls.Spec
