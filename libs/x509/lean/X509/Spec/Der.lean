/-!
# DER (ITU-T X.690 (02/2021), clauses 8, 10 and 11)

The distinguished encoding rules for the ASN.1 types X.509 uses. An encoding is identifier
octets (§8.1.2), length octets (§8.1.3) in the definite form with the fewest octets (§10.1), and
contents octets (§8.1.4). The decoder is total: every input either decodes or is rejected with
one `Error` naming the clause it breaks, so a BER-only form (indefinite or padded length,
padded integer, `0x01` as TRUE, constructed strings, unsorted `SET OF`, an explicitly encoded
`DEFAULT` value) never decodes.

Every recursion carries a named bound: `maxDepth` for nesting and `maxElements` for the
components of one constructed value, each with its own error at the bound.
-/

namespace X509.Spec.Der

/-- An octet string, first octet first. -/
abbrev Bytes := List UInt8

/-- The class of a tag (X.690 §8.1.2.2, Table 1). -/
inductive TagClass where
  | universal
  | application
  | contextSpecific
  | «private»
  deriving DecidableEq, Repr, Inhabited

/-- A tag as the identifier octets carry it: class, the primitive/constructed bit (§8.1.2.5) and
the tag number. -/
structure Tag where
  cls : TagClass
  constructed : Bool
  number : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Why an octet string is not the DER encoding of a value. -/
inductive Error where
  /-- The input ends inside the identifier or length octets, or where an element is required. -/
  | truncated
  /-- High-tag-number form (§8.1.2.4) for a number below 31, which §8.1.2.2 encodes in one
  octet, or a first subsequent octet `0x80` (§8.1.2.4.2 c). -/
  | tagNotMinimal
  /-- A tag number of more than `maxTagNumberOctets` subsequent octets. -/
  | tagNumberOverflow
  /-- The indefinite form `0x80` (§8.1.3.6), which DER forbids (§10.1). -/
  | indefiniteLength
  /-- The reserved length octet `0xff` (§8.1.3.5 c). -/
  | reservedLength
  /-- A long form for a length below 128, or with a leading zero octet (§10.1, "the minimum
  number of octets"). -/
  | lengthNotMinimal
  /-- A length beyond the octets that follow it. -/
  | lengthBeyondInput
  /-- Octets after the last element where none may follow. -/
  | trailingData
  /-- Nesting deeper than `maxDepth`. -/
  | depthExceeded
  /-- More than `maxElements` components in one constructed value. -/
  | tooManyElements
  /-- An element whose tag isn't the one the type requires. -/
  | unexpectedTag
  /-- A primitive-only type (§8.2, §8.3, §8.8, §8.19, §8.20) or a string type (§10.2) in the
  constructed form. -/
  | constructedForm
  /-- `SEQUENCE` or `SET` in the primitive form (§8.9.1, §8.11.1). -/
  | primitiveForm
  /-- A BOOLEAN whose contents aren't one octet (§8.2.1). -/
  | booleanLength
  /-- A BOOLEAN octet other than `0x00` or `0xff` (§11.1). -/
  | booleanValue
  /-- An INTEGER with no contents octets (§8.3.1). -/
  | integerEmpty
  /-- An INTEGER whose first nine bits are all zero or all one (§8.3.2). -/
  | integerNotMinimal
  /-- A BIT STRING with no initial octet (§8.6.2). -/
  | bitStringEmpty
  /-- An initial octet above 7 (§8.6.2.2), or nonzero with no subsequent octets (§8.6.2.3). -/
  | unusedBitsRange
  /-- An unused bit set to one (§11.2.1). -/
  | unusedBitsNonzero
  /-- NULL with contents octets (§8.8.2). -/
  | nullNotEmpty
  /-- An OBJECT IDENTIFIER or RELATIVE-OID with no contents octets (§8.19.2, §8.20.2). -/
  | oidEmpty
  /-- A subidentifier whose leading octet is `0x80` (§8.19.2, §8.20.2). -/
  | oidNotMinimal
  /-- Contents whose last octet has bit 8 set, so the last subidentifier never ends
  (§8.19.2). -/
  | oidTruncated
  /-- A subidentifier of `maxArcBits` bits or more. -/
  | oidArcOverflow
  /-- A UTCTime or GeneralizedTime outside RFC 5280 §4.1.2.5's forms. -/
  | timeFormat
  /-- A date or time field out of range: month, day of month, hour, minute or second. -/
  | timeRange
  /-- A character outside the string type's character set (X.680 §41). -/
  | stringCharacter
  /-- A UTF8String that isn't UTF-8 (RFC 3629 §3 and §4). -/
  | utf8Invalid
  /-- `SET OF` components out of ascending order (§11.6). -/
  | setOfUnsorted
  /-- A component equal to its `DEFAULT` value, which DER omits (§11.5). -/
  | explicitDefault
  /-- A named bit list with trailing zero bits (§11.2.2). -/
  | namedBitsTrailingZero
  deriving DecidableEq, Repr, Inhabited

/-- Nesting bound for the generic decoder: X.509's deepest structure (a certificate, its
extensions, a name constraint's `directoryName` and its attributes) nests under 16 levels, so 32
leaves room and still bounds the stack against a hostile input. -/
def maxDepth : Nat := 32

/-- Components of one constructed value. A certificate's longest lists, `subjectAltName`'s names
and a name's attributes, stay far below this in the web PKI; the bound caps the work an input
can ask for. -/
def maxElements : Nat := 4096

/-- Subsequent identifier octets (§8.1.2.4.2): four give tag numbers below 2^28; X.509 uses
numbers below 31. -/
def maxTagNumberOctets : Nat := 4

/-- Bits in one OBJECT IDENTIFIER subidentifier. 128 covers the UUID arcs under `2.25`
(X.667), the largest arcs in deployed certificates; an implementation holds a subidentifier in
128 bits. -/
def maxArcBits : Nat := 128

/-- The big-endian integer of an octet string (X.690 §8.1.3.5 b, §8.19.2's base-128 aside). -/
def octetsToNat (b : Bytes) : Nat := b.foldl (fun x o => 256 * x + o.toNat) 0

/-- The `n` big-endian octets of `x mod 256^n`. -/
def natToOctets (x n : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat (x / 256 ^ (n - 1 - i) % 256)

/-- Octets needed for `x` in base 256: zero for `0`. -/
def octetLength (x : Nat) : Nat :=
  if x = 0 then 0 else Nat.log2 x / 8 + 1

/-! ## Identifier and length octets -/

/-- The class of bits 8 and 7 of the first identifier octet (§8.1.2.2, Table 1). -/
def classOf (b : UInt8) : TagClass :=
  match b.toNat / 64 with
  | 0 => .universal
  | 1 => .application
  | 2 => .contextSpecific
  | _ => .private

/-- The base-128 tag number of the subsequent octets (§8.1.2.4.2): each octet but the last has
bit 8 set. Returns the number and the octets after it. -/
def highTagNumber : Nat → Nat → Bytes → Except Error (Nat × Bytes)
  | 0, _, _ => throw .tagNumberOverflow
  | _ + 1, _, [] => throw .truncated
  | fuel + 1, acc, b :: rest =>
    let acc := 128 * acc + b.toNat % 128
    if b.toNat ≥ 128 then highTagNumber fuel acc rest else pure (acc, rest)

/-- Identifier octets (§8.1.2): the tag and the octets after them. -/
def decodeTag : Bytes → Except Error (Tag × Bytes)
  | [] => throw .truncated
  | b :: rest => do
    let cls := classOf b
    let constructed := b.toNat / 32 % 2 = 1
    let low := b.toNat % 32
    if low < 31 then pure (⟨cls, constructed, low⟩, rest)
    else
      match rest with
      | [] => throw .truncated
      | first :: _ =>
        if first = 0x80 then throw .tagNotMinimal
        let (n, rest) ← highTagNumber maxTagNumberOctets 0 rest
        if n < 31 then throw .tagNotMinimal
        pure (⟨cls, constructed, n⟩, rest)

/-- Length octets (§8.1.3) in DER form (§10.1): the length and the octets after them. -/
def decodeLength : Bytes → Except Error (Nat × Bytes)
  | [] => throw .truncated
  | b :: rest =>
    if b.toNat < 128 then pure (b.toNat, rest)
    else if b = 0x80 then throw .indefiniteLength
    else if b = 0xff then throw .reservedLength
    else do
      let n := b.toNat - 128
      if rest.length < n then throw .truncated
      let octets := rest.take n
      let len := octetsToNat octets
      if octets.headD 0 = 0 ∨ len < 128 then throw .lengthNotMinimal
      pure (len, rest.drop n)

/-- One encoding: its tag, its contents octets, and the whole encoding (identifier, length and
contents octets), which signatures and the Merkle Tree Certificate entry hash cover. -/
structure Tlv where
  tag : Tag
  contents : Bytes
  encoding : Bytes
  deriving Inhabited

/-- Reads one encoding (§8.1.1) from the front of the input: the encoding and the octets after
it. -/
def readTlv (input : Bytes) : Except Error (Tlv × Bytes) := do
  let (tag, rest) ← decodeTag input
  let (len, rest) ← decodeLength rest
  if rest.length < len then throw .lengthBeyondInput
  let contents := rest.take len
  let after := rest.drop len
  pure (⟨tag, contents, input.take (input.length - after.length)⟩, after)

/-! ## Encoding -/

/-- Identifier octets for a tag (§8.1.2.2 and §8.1.2.4). -/
def encodeTag (t : Tag) : Bytes :=
  let clsBits : Nat := match t.cls with
    | .universal => 0 | .application => 64 | .contextSpecific => 128 | .private => 192
  let first := clsBits + (if t.constructed then 32 else 0)
  if t.number < 31 then [UInt8.ofNat (first + t.number)]
  else
    let digits := (List.range (Nat.log2 t.number / 7 + 1)).reverse.map fun i =>
      t.number / 128 ^ i % 128
    UInt8.ofNat (first + 31) ::
      (digits.zipIdx.map fun (d, i) =>
        UInt8.ofNat (if i + 1 < digits.length then d + 128 else d))

/-- Length octets in DER form (§8.1.3.4, §8.1.3.5, §10.1). -/
def encodeLength (len : Nat) : Bytes :=
  if len < 128 then [UInt8.ofNat len]
  else
    let n := octetLength len
    UInt8.ofNat (128 + n) :: natToOctets len n

/-- The encoding of a value with tag `t` and contents octets `c` (§8.1.1). -/
def encodeTlv (t : Tag) (c : Bytes) : Bytes := encodeTag t ++ encodeLength c.length ++ c

/-! ## Universal tags (X.680 §8.6, Table 1) -/

def univ (n : Nat) : Tag := ⟨.universal, false, n⟩
def univC (n : Nat) : Tag := ⟨.universal, true, n⟩
def tagBoolean : Tag := univ 1
def tagInteger : Tag := univ 2
def tagBitString : Tag := univ 3
def tagOctetString : Tag := univ 4
def tagNull : Tag := univ 5
def tagOid : Tag := univ 6
def tagRelativeOid : Tag := univ 13
def tagSequence : Tag := univC 16
def tagSet : Tag := univC 17
def tagUtcTime : Tag := univ 23
def tagGeneralizedTime : Tag := univ 24

/-- `[n]` in the context-specific class, primitive (an IMPLICIT tag on a primitive type). -/
def ctx (n : Nat) : Tag := ⟨.contextSpecific, false, n⟩

/-- `[n]` in the context-specific class, constructed (an EXPLICIT tag, or an IMPLICIT tag on a
constructed type, §8.14). -/
def ctxC (n : Nat) : Tag := ⟨.contextSpecific, true, n⟩

/-! ## Primitive contents -/

/-- BOOLEAN contents (§8.2.1, §11.1): one octet, `0xff` for TRUE and `0x00` for FALSE. -/
def decodeBoolean (c : Bytes) : Except Error Bool :=
  match c with
  | [b] => if b = 0xff then pure true else if b = 0 then pure false else throw .booleanValue
  | _ => throw .booleanLength

/-- The two's complement integer of a nonempty octet string (§8.3.3). -/
def twosComplement (c : Bytes) : Int :=
  let u := octetsToNat c
  if (c.headD 0).toNat ≥ 128 then (u : Int) - (2 ^ (8 * c.length) : Nat) else u

/-- INTEGER contents (§8.3): at least one octet (§8.3.1), and when there are two or more the
first nine bits are neither all zero nor all one (§8.3.2). -/
def decodeInteger (c : Bytes) : Except Error Int :=
  match c with
  | [] => throw .integerEmpty
  | b₀ :: b₁ :: _ =>
    if (b₀ = 0 ∧ b₁.toNat < 128) ∨ (b₀ = 0xff ∧ b₁.toNat ≥ 128) then throw .integerNotMinimal
    else pure (twosComplement c)
  | _ => pure (twosComplement c)

/-- The fewest two's complement octets of `i` (§8.3.2): a leading `0x00` exactly when a
non-negative value's top bit is set, and for a negative value the complement of `-i - 1`'s
octets, with a leading `0xff` exactly when that complement's top bit is clear. -/
def encodeIntegerContents (i : Int) : Bytes :=
  let m := if i ≥ 0 then i.toNat else (-i - 1).toNat
  let b := natToOctets m (max 1 (octetLength m))
  let b := if (b.headD 0).toNat ≥ 128 then 0 :: b else b
  if i ≥ 0 then b else b.map (255 - ·)

/-- A BIT STRING: the number of unused bits in the last octet and the octets. -/
structure BitString where
  unused : Nat
  bytes : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- BIT STRING contents (§8.6.2): the initial octet gives the unused bits, 0 to 7 (§8.6.2.2),
and must be 0 when no octets follow (§8.6.2.3); every unused bit is zero (§11.2.1). -/
def decodeBitString (c : Bytes) : Except Error BitString :=
  match c with
  | [] => throw .bitStringEmpty
  | u :: rest =>
    if u.toNat > 7 ∨ (rest.isEmpty ∧ u ≠ 0) then throw .unusedBitsRange
    else if (rest.getLastD 0).toNat % 2 ^ u.toNat ≠ 0 then throw .unusedBitsNonzero
    else pure ⟨u.toNat, rest⟩

/-- The octets of a BIT STRING that §8.6.2 says hold whole octets: no unused bits. A public key
or a signature value is such a string. -/
def BitString.octets? (b : BitString) : Option Bytes :=
  if b.unused = 0 then some b.bytes else none

/-- Bit `i` of a BIT STRING, bit 0 first (the most significant bit of the first octet, §8.6.2.1);
bits past the end are 0. -/
def BitString.bit (b : BitString) (i : Nat) : Bool :=
  i < 8 * b.bytes.length - b.unused ∧ (b.bytes.getD (i / 8) 0).toNat / 2 ^ (7 - i % 8) % 2 = 1

/-- The named-bit-list rule (§11.2.2): "any trailing 0 bits shall be removed", so a nonempty
value's last bit is one. -/
def BitString.namedBitsMinimal (b : BitString) : Bool :=
  match b.bytes.getLast? with
  | none => true
  | some last => last.toNat / 2 ^ b.unused % 2 = 1

/-- NULL contents (§8.8.2): none. -/
def decodeNull (c : Bytes) : Except Error Unit :=
  if c.isEmpty then pure () else throw .nullNotEmpty

/-- Base-128 subidentifiers (§8.19.2, §8.20.2): each octet but a subidentifier's last has bit 8
set, a subidentifier's leading octet isn't `0x80`, and each is below `2^maxArcBits`. -/
def subidentifiers : Nat → Option Nat → Bytes → Except Error (List Nat)
  | 0, _, _ => throw .oidArcOverflow
  | _ + 1, none, [] => pure []
  | _ + 1, some _, [] => throw .oidTruncated
  | fuel + 1, acc, b :: rest => do
    if acc.isNone ∧ b = 0x80 then throw .oidNotMinimal
    let v := 128 * acc.getD 0 + b.toNat % 128
    if v ≥ 2 ^ maxArcBits then throw .oidArcOverflow
    if b.toNat ≥ 128 then subidentifiers fuel (some v) rest
    else return v :: (← subidentifiers fuel none rest)

/-- OBJECT IDENTIFIER contents (§8.19): the subidentifiers, the first of which packs the first
two arcs as `X·40 + Y` (§8.19.4), with `X` at most 2 and `Y` below 40 when `X < 2`. -/
def decodeOid (c : Bytes) : Except Error (List Nat) := do
  if c.isEmpty then throw .oidEmpty
  match ← subidentifiers (c.length + 1) none c with
  | [] => throw .oidEmpty
  | s :: rest =>
    let first := if s < 40 then [0, s] else if s < 80 then [1, s - 40] else [2, s - 80]
    pure (first ++ rest)

/-- RELATIVE-OID contents (§8.20): the subidentifiers are the arcs. -/
def decodeRelativeOid (c : Bytes) : Except Error (List Nat) := do
  if c.isEmpty then throw .oidEmpty
  subidentifiers (c.length + 1) none c

/-- One subidentifier in base 128 with the fewest octets (§8.19.2). -/
def encodeSubidentifier (v : Nat) : Bytes :=
  let digits := (List.range (if v = 0 then 1 else Nat.log2 v / 7 + 1)).reverse.map fun i =>
    v / 128 ^ i % 128
  digits.zipIdx.map fun (d, i) => UInt8.ofNat (if i + 1 < digits.length then d + 128 else d)

/-- OBJECT IDENTIFIER contents (§8.19) of at least two arcs. -/
def encodeOidContents : List Nat → Bytes
  | x :: y :: rest => ((40 * x + y) :: rest).flatMap encodeSubidentifier
  | arcs => arcs.flatMap encodeSubidentifier

/-! ## Times (§11.7, §11.8; RFC 5280 §4.1.2.5) -/

/-- A UTC date and time to the second. -/
structure DateTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Gregorian leap years. -/
def isLeap (y : Nat) : Bool := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

/-- Days in month `m` of year `y`. -/
def daysInMonth (y m : Nat) : Nat :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Days from 0000-03-01 to the given date in the proleptic Gregorian calendar, counting years
from March so February's leap day comes last. -/
def dayNumber (y m d : Nat) : Nat :=
  let y' := if m ≤ 2 then y - 1 else y
  let m' := if m ≤ 2 then m + 9 else m - 3
  365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + (d - 1)

/-- Seconds since 0000-03-01T00:00:00Z: the order in which validity checks compare times. -/
def DateTime.seconds (t : DateTime) : Nat :=
  86400 * dayNumber t.year t.month t.day + 3600 * t.hour + 60 * t.minute + t.second

/-- The value of `n` ASCII digits, or `none` if a character isn't a digit. -/
def digits? (c : Bytes) : Option Nat :=
  c.foldlM (fun acc b => if 0x30 ≤ b ∧ b ≤ 0x39 then some (10 * acc + (b.toNat - 0x30)) else none) 0

/-- `MMDDHHMMSS` then `Z`, after the year: the fields RFC 5280 §4.1.2.5.1 and §4.1.2.5.2 share. -/
def decodeTimeTail (year : Nat) (c : Bytes) : Except Error DateTime := do
  if c.length ≠ 11 ∨ c.getLast? ≠ some 0x5a then throw .timeFormat
  let field (i : Nat) : Except Error Nat :=
    match digits? ((c.drop i).take 2) with
    | some v => pure v
    | none => throw .timeFormat
  let t : DateTime :=
    ⟨year, ← field 0, ← field 2, ← field 4, ← field 6, ← field 8⟩
  if t.month < 1 ∨ t.month > 12 ∨ t.day < 1 ∨ t.day > daysInMonth year t.month ∨
      t.hour > 23 ∨ t.minute > 59 ∨ t.second > 59 then throw .timeRange
  pure t

/-- UTCTime contents in RFC 5280 §4.1.2.5.1's form `YYMMDDHHMMSSZ` (X.690 §11.8: "Z", seconds
present): `YY` of 50 or more is 19YY, below 50 is 20YY. -/
def decodeUtcTime (c : Bytes) : Except Error DateTime := do
  if c.length ≠ 13 then throw .timeFormat
  let some yy := digits? (c.take 2) | throw .timeFormat
  decodeTimeTail (if yy ≥ 50 then 1900 + yy else 2000 + yy) (c.drop 2)

/-- GeneralizedTime contents in RFC 5280 §4.1.2.5.2's form `YYYYMMDDHHMMSSZ` (X.690 §11.7:
"Z"; RFC 5280: seconds present and no fractional seconds). -/
def decodeGeneralizedTime (c : Bytes) : Except Error DateTime := do
  if c.length ≠ 15 then throw .timeFormat
  let some y := digits? (c.take 4) | throw .timeFormat
  decodeTimeTail y (c.drop 4)

/-! ## Character strings (X.680 §41, X.690 §8.23 and §10.2) -/

/-- PrintableString's characters (X.680 §41.4, Table 10): letters, digits, space and
`' ( ) + , - . / : = ?`. -/
def isPrintable (b : UInt8) : Bool :=
  (0x41 ≤ b ∧ b ≤ 0x5a) ∨ (0x61 ≤ b ∧ b ≤ 0x7a) ∨ (0x30 ≤ b ∧ b ≤ 0x39) ∨
    [0x20, 0x27, 0x28, 0x29, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x3a, 0x3d, 0x3f].contains b

/-- Continuation octets `10xxxxxx` (RFC 3629 §3). -/
def cont (b : UInt8) : Option Nat := if b.toNat / 64 = 2 then some (b.toNat % 64) else none

/-- RFC 3629 §4's UTF-8 syntax, decoded: no overlong forms, no surrogates (U+D800 to U+DFFF),
nothing above U+10FFFF. Each step consumes at least one octet, so the input's length bounds it. -/
def decodeUtf8 : Nat → Bytes → Except Error (List Nat)
  | 0, _ => throw .utf8Invalid
  | _ + 1, [] => pure []
  | fuel + 1, b :: rest => do
    let n := b.toNat
    if n < 0x80 then return n :: (← decodeUtf8 fuel rest)
    let (len, init) ← if n / 32 = 6 then pure (1, n % 32)
      else if n / 16 = 14 then pure (2, n % 16)
      else if n / 8 = 30 then pure (3, n % 8)
      else throw .utf8Invalid
    if rest.length < len then throw .utf8Invalid
    let some tail := (rest.take len).mapM cont | throw .utf8Invalid
    let cp := tail.foldl (fun acc t => 64 * acc + t) init
    let minimum := if len = 1 then 0x80 else if len = 2 then 0x800 else 0x10000
    if cp < minimum ∨ cp > 0x10ffff ∨ (0xd800 ≤ cp ∧ cp ≤ 0xdfff) then throw .utf8Invalid
    return cp :: (← decodeUtf8 fuel (rest.drop len))

/-- Groups of `k` octets as big-endian code units. -/
def units (k : Nat) (c : Bytes) : List Nat :=
  (List.range (c.length / k)).map fun i => octetsToNat ((c.drop (k * i)).take k)

/-- The code points of a character string with universal tag number `n`, checked against its
character set, or `none` when `n` isn't a string type. TeletexString (T.61) reads as ISO 8859-1,
as deployed X.509 implementations read it. -/
def decodeString (n : Nat) (c : Bytes) : Option (Except Error (List Nat)) :=
  let plain (ok : UInt8 → Bool) : Except Error (List Nat) :=
    if c.all ok then pure (c.map (·.toNat)) else throw .stringCharacter
  match n with
  | 12 => some (decodeUtf8 (c.length + 1) c)
  | 18 => some (plain fun b => b = 0x20 ∨ (0x30 ≤ b ∧ b ≤ 0x39))
  | 19 => some (plain isPrintable)
  | 20 => some (pure (c.map (·.toNat)))
  | 22 => some (plain fun b => b.toNat < 128)
  | 26 => some (plain fun b => 0x20 ≤ b ∧ b ≤ 0x7e)
  | 28 =>
    some (if c.length % 4 ≠ 0 then throw .stringCharacter else
      let cps := units 4 c
      if cps.all (fun u => u ≤ 0x10ffff ∧ ¬ (0xd800 ≤ u ∧ u ≤ 0xdfff)) then pure cps
      else throw .stringCharacter)
  | 30 =>
    some (if c.length % 2 ≠ 0 then throw .stringCharacter else
      let cps := units 2 c
      if cps.all (fun u => ¬ (0xd800 ≤ u ∧ u ≤ 0xdfff)) then pure cps else throw .stringCharacter)
  | _ => none

/-! ## SET OF ordering (§11.6) -/

/-- §11.6's order: "the encodings being compared as octet strings with the shorter components
being padded at their trailing end with 0-octets". -/
def paddedLe : Bytes → Bytes → Bool
  | [], _ => true
  | a :: as, [] => a = 0 ∧ paddedLe as []
  | a :: as, b :: bs => a < b ∨ (a = b ∧ paddedLe as bs)

/-- Whether the encodings are in §11.6's ascending order. -/
def sortedSetOf : List Bytes → Bool
  | a :: b :: rest => paddedLe a b ∧ sortedSetOf (b :: rest)
  | _ => true

/-! ## The generic decoder -/

/-- A decoded DER value. Universal types decode to their values; a context-specific,
application or private tag in the primitive form keeps its contents, since its type is
implicit, and in the constructed form decodes its components. -/
inductive Value where
  | boolean (b : Bool)
  | integer (i : Int)
  | bitString (b : BitString)
  | octetString (b : Bytes)
  | null
  | oid (arcs : List Nat)
  | relativeOid (arcs : List Nat)
  | utcTime (t : DateTime)
  | generalizedTime (t : DateTime)
  | string (tagNumber : Nat) (codePoints : List Nat)
  | sequence (items : List Value)
  | set (items : List Value)
  | primitive (tag : Tag) (contents : Bytes)
  | constructed (tag : Tag) (items : List Value)
  deriving Repr, Inhabited

/-- Universal types whose encoding is always primitive (§8.2, §8.3, §8.8, §8.19, §8.20 and the
string types of §10.2). -/
def primitiveOnly (n : Nat) : Bool :=
  [1, 2, 3, 4, 5, 6, 10, 13, 23, 24].contains n || (decodeString n []).isSome

/-- The contents of one universal primitive encoding. -/
def decodeUniversal (t : Tag) (c : Bytes) : Except Error Value :=
  match t.number with
  | 1 => .boolean <$> decodeBoolean c
  | 2 => .integer <$> decodeInteger c
  | 3 => .bitString <$> decodeBitString c
  | 4 => pure (.octetString c)
  | 5 => (fun _ => .null) <$> decodeNull c
  | 6 => .oid <$> decodeOid c
  -- §8.4: an ENUMERATED value is encoded as the INTEGER of its value, minimal as §8.3.2 says.
  | 10 => (fun _ => .primitive t c) <$> decodeInteger c
  | 13 => .relativeOid <$> decodeRelativeOid c
  | 23 => .utcTime <$> decodeUtcTime c
  | 24 => .generalizedTime <$> decodeGeneralizedTime c
  | n => match decodeString n c with
    | some r => .string n <$> r
    | none => pure (.primitive t c)

mutual
/-- Decodes one encoding of depth at most `depth`: the value and the octets after it. -/
def decodeValue : Nat → Bytes → Except Error (Value × Bytes)
  | 0, _ => throw .depthExceeded
  | depth + 1, input => do
    let (tlv, after) ← readTlv input
    let t := tlv.tag
    if t.cls = .universal then
      -- X.680 §8.6 Table 1 reserves UNIVERSAL 0 for the encoding rules, which use it only for
      -- the end-of-contents octets of the indefinite form (§8.1.5) that DER forbids.
      if t.number = 0 then throw .unexpectedTag
      if t.number = 16 ∨ t.number = 17 then
        if !t.constructed then throw .primitiveForm
        let (items, encodings) ← decodeComponents depth maxElements tlv.contents
        if t.number = 17 ∧ !sortedSetOf encodings then throw .setOfUnsorted
        pure (if t.number = 16 then .sequence items else .set items, after)
      else if t.constructed then
        if primitiveOnly t.number then throw .constructedForm
        let (items, _) ← decodeComponents depth maxElements tlv.contents
        pure (.constructed t items, after)
      else pure (← decodeUniversal t tlv.contents, after)
    else if t.constructed then
      let (items, _) ← decodeComponents depth maxElements tlv.contents
      pure (.constructed t items, after)
    else pure (.primitive t tlv.contents, after)
termination_by depth => (depth, 0)

/-- The components of a constructed encoding, at most `count` of them, with their encodings. -/
def decodeComponents : Nat → Nat → Bytes → Except Error (List Value × List Bytes)
  | _, _, [] => pure ([], [])
  | _, 0, _ :: _ => throw .tooManyElements
  | depth, count + 1, input@(_ :: _) => do
    let (v, after) ← decodeValue depth input
    let (vs, es) ← decodeComponents depth count after
    pure (v :: vs, input.take (input.length - after.length) :: es)
termination_by depth count => (depth, count + 1)
end

/-- Decodes exactly one DER encoding: no octets may follow it. -/
def decode (input : Bytes) : Except Error Value := do
  let (v, after) ← decodeValue maxDepth input
  if !after.isEmpty then throw .trailingData
  pure v

/-! ## Encoding values -/

/-- Code points as the string type's octets. -/
def encodeString (n : Nat) (cps : List Nat) : Bytes :=
  match n with
  | 12 => cps.flatMap fun cp =>
    if cp < 0x80 then [UInt8.ofNat cp]
    else if cp < 0x800 then [UInt8.ofNat (0xc0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
    else if cp < 0x10000 then
      [UInt8.ofNat (0xe0 + cp / 4096), UInt8.ofNat (0x80 + cp / 64 % 64),
        UInt8.ofNat (0x80 + cp % 64)]
    else
      [UInt8.ofNat (0xf0 + cp / 262144), UInt8.ofNat (0x80 + cp / 4096 % 64),
        UInt8.ofNat (0x80 + cp / 64 % 64), UInt8.ofNat (0x80 + cp % 64)]
  | 28 => cps.flatMap fun cp => natToOctets cp 4
  | 30 => cps.flatMap fun cp => natToOctets cp 2
  | _ => cps.map UInt8.ofNat

/-- Two-digit decimal. -/
def twoDigits (v : Nat) : Bytes := [UInt8.ofNat (0x30 + v / 10 % 10), UInt8.ofNat (0x30 + v % 10)]

/-- `MMDDHHMMSSZ`. -/
def timeTail (t : DateTime) : Bytes :=
  twoDigits t.month ++ twoDigits t.day ++ twoDigits t.hour ++ twoDigits t.minute ++
    twoDigits t.second ++ [0x5a]

/-- The DER encoding of a value (the inverse of `decode` on what it accepts). `SET` components
are encoded in the order given, so a set's order is the caller's. -/
partial def Value.encode : Value → Bytes
  | .boolean b => encodeTlv tagBoolean [if b then 0xff else 0]
  | .integer i => encodeTlv tagInteger (encodeIntegerContents i)
  | .bitString b => encodeTlv tagBitString (UInt8.ofNat b.unused :: b.bytes)
  | .octetString b => encodeTlv tagOctetString b
  | .null => encodeTlv tagNull []
  | .oid arcs => encodeTlv tagOid (encodeOidContents arcs)
  | .relativeOid arcs => encodeTlv tagRelativeOid (arcs.flatMap encodeSubidentifier)
  | .utcTime t => encodeTlv tagUtcTime (twoDigits (t.year % 100) ++ timeTail t)
  | .generalizedTime t =>
    encodeTlv tagGeneralizedTime (twoDigits (t.year / 100) ++ twoDigits (t.year % 100) ++ timeTail t)
  | .string n cps => encodeTlv (univ n) (encodeString n cps)
  | .sequence items => encodeTlv tagSequence (items.flatMap Value.encode)
  | .set items => encodeTlv tagSet (items.flatMap Value.encode)
  | .primitive t c => encodeTlv t c
  | .constructed t items => encodeTlv t (items.flatMap Value.encode)

end X509.Spec.Der
