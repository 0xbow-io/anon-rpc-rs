import Inflate.Checksum

/-!
# Inflate

A decoder for one zlib (RFC 1950) or gzip (RFC 1952) member around a deflate stream (RFC 1951),
written from the RFCs rather than from the Rust state machine. It reads the input one bit at a
time and states the verdict zlib gives when it decodes the whole input with room for one byte
more than an optional cap:

* a fault zlib reports is the `Fault` of the same name, raised where zlib raises it: after it has
  read every bit of the field it checks, and a code-length repeat only after its extra bits;
* input that ends before the member does is `truncated`, or `outputCap` when the output already
  holds more than the cap;
* a byte to write when the output holds one more than the cap is `outputCap`: a literal after its
  code, a match after its distance code and extra bits but before its distance is checked, and a
  stored byte before it is read;
* a member that ends with more output than the cap is `outputCap`.

zlib's choices where the RFCs leave room are the spec's too: an incomplete code is a fault except
a literal/length or distance code of one one-bit code; a code-length code with no codes reads one
bit per length and takes it as length 0; a literal/length or distance code with no codes refuses
each symbol after one bit; the fixed literal/length symbols 286 and 287 and distance symbols 30
and 31 are invalid codes. Loops run at most once per bit of input or once per code length, so the
spec has no recursion.
-/

namespace Inflate.Spec

/-- The faults, as the crate's `Error` names them. -/
inductive Fault where
  | headerCheck | method | windowSize | dictionary | headerFlags | headerCrc
  | blockType | storedLengths | symbolCounts | codeLengthsSet | bitLengthRepeat
  | missingEndOfBlock | literalLengthsSet | distancesSet | literalLengthCode
  | distanceCode | distanceTooFarBack | dataCheck | lengthCheck | truncated | outputCap
  deriving Repr, BEq, DecidableEq, Inhabited

def Fault.name : Fault → String
  | .headerCheck => "HeaderCheck"
  | .method => "Method"
  | .windowSize => "WindowSize"
  | .dictionary => "Dictionary"
  | .headerFlags => "HeaderFlags"
  | .headerCrc => "HeaderCrc"
  | .blockType => "BlockType"
  | .storedLengths => "StoredLengths"
  | .symbolCounts => "SymbolCounts"
  | .codeLengthsSet => "CodeLengthsSet"
  | .bitLengthRepeat => "BitLengthRepeat"
  | .missingEndOfBlock => "MissingEndOfBlock"
  | .literalLengthsSet => "LiteralLengthsSet"
  | .distancesSet => "DistancesSet"
  | .literalLengthCode => "LiteralLengthCode"
  | .distanceCode => "DistanceCode"
  | .distanceTooFarBack => "DistanceTooFarBack"
  | .dataCheck => "DataCheck"
  | .lengthCheck => "LengthCheck"
  | .truncated => "Truncated"
  | .outputCap => "OutputCap"

inductive Wrapper where
  | zlib | gzip
  deriving Repr, BEq

structure Env where
  input : ByteArray
  cap : Option Nat

structure St where
  /-- Bits of the input read so far. -/
  bits : Nat
  out : ByteArray

abbrev M := ReaderT Env (EStateM Fault St)

/-- Whether the output holds more bytes than the cap. -/
def over : M Bool := do
  match (← read).cap with
  | some cap => return (← get).out.size > cap
  | none => return false

/-- The verdict when the input runs out. -/
def starved {α : Type} : M α := do
  if ← over then throw .outputCap else throw .truncated

/-- The next bit of the input. -/
def bit : M Nat := do
  let input := (← read).input
  let s ← get
  if s.bits < 8 * input.size then
    set { s with bits := s.bits + 1 }
    return (input.get! (s.bits / 8)).toNat >>> (s.bits % 8) &&& 1
  else starved

/-- An `n`-bit field, least significant bit first. -/
def field (n : Nat) : M Nat := do
  let mut value := 0
  for i in [0:n] do
    value := value + (← bit) <<< i
  return value

def byte : M Nat := field 8

/-- Skips to the next byte boundary. -/
def align : M Unit :=
  modify fun s => { s with bits := (s.bits + 7) / 8 * 8 }

/-- Writes one byte, or stops when the output already holds one more than the cap. -/
def put (b : UInt8) : M Unit := do
  let s ← get
  if let some cap := (← read).cap then
    if s.out.size > cap then throw .outputCap
  set { s with out := s.out.push b }

/-- A canonical Huffman code (RFC 1951 section 3.2.2): how many codes each length has, the
symbols in order of length then value, and the longest length. -/
structure Code where
  counts : Array Nat
  symbols : Array Nat
  longest : Nat
  deriving Inhabited

/-- The code with these lengths, by symbol, or `none` when zlib refuses it: over-subscribed, or
incomplete unless `oneBitAllowed` and its one code is one bit long. A code with no codes stands. -/
def Code.build (lengths : Array Nat) (oneBitAllowed : Bool) : Option Code := Id.run do
  let mut counts := Array.replicate 16 0
  for length in lengths do
    counts := counts.modify length (· + 1)
  let longest := (List.range 16).foldl (fun top len => if len > 0 ∧ counts[len]! > 0 then len else top) 0
  let symbols := (List.range 16).foldl (fun acc len =>
    acc ++ ((List.range lengths.size).filter (fun s => len > 0 ∧ lengths[s]! == len)).toArray) #[]
  let code := { counts, symbols, longest }
  if longest == 0 then return some code
  let mut left : Int := 1
  for len in [1:16] do
    left := 2 * left - counts[len]!
    if left < 0 then return none
  if left > 0 ∧ !(oneBitAllowed ∧ longest == 1) then return none
  return some code

/-- The next symbol, read one bit at a time with the code's most significant bit first, or
`none` when no code matches by the longest length (by one bit for a code with no codes). -/
def Code.decode (code : Code) : M (Option Nat) := do
  let mut value := 0
  let mut first := 0
  let mut index := 0
  for len in [1:max code.longest 1 + 1] do
    value := value ||| (← bit)
    let count := code.counts[len]!
    if value < first + count then return some code.symbols[index + (value - first)]!
    index := index + count
    first := (first + count) <<< 1
    value := value <<< 1
  return none

def lengthBase : Array Nat :=
  #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258]
def lengthExtra : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]
def distanceBase : Array Nat :=
  #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
def distanceExtra : Array Nat :=
  #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
    13, 13]

/-- The order of the code length code's lengths (RFC 1951 section 3.2.7). -/
def codeLengthOrder : Array Nat :=
  #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

def fixedLiterals : Code :=
  (Code.build ((List.range 288).map (fun s =>
    if s < 144 then 8 else if s < 256 then 9 else if s < 280 then 7 else 8)).toArray false).get!

def fixedDistances : Code := (Code.build (Array.replicate 32 5) false).get!

/-- One match: its length symbol's extra bits, its distance code and extra bits, then room for a
byte, the distance against the output so far, and each byte. -/
def copyMatch (symbol : Nat) (distances : Code) : M Unit := do
  let length := lengthBase[symbol - 257]! + (← field lengthExtra[symbol - 257]!)
  let some code ← distances.decode | throw .distanceCode
  if code ≥ 30 then throw .distanceCode
  let distance := distanceBase[code]! + (← field distanceExtra[code]!)
  if let some cap := (← read).cap then
    if (← get).out.size > cap then throw .outputCap
  let produced := (← get).out.size
  if distance > produced then throw .distanceTooFarBack
  for _ in [0:length] do
    let out := (← get).out
    put (out.get! (out.size - distance))

/-- The symbols of one compressed block, up to its end of block. -/
def codes (literals distances : Code) : M Unit := do
  for _ in [0:8 * (← read).input.size + 1] do
    let some symbol ← literals.decode | throw .literalLengthCode
    if symbol < 256 then put symbol.toUInt8
    else if symbol == 256 then return
    else if symbol ≥ 286 then throw .literalLengthCode
    else copyMatch symbol distances
  starved

/-- A stored block (RFC 1951 section 3.2.4). -/
def stored : M Unit := do
  align
  let length ← field 16
  let complement ← field 16
  if length != complement ^^^ 0xffff then throw .storedLengths
  for _ in [0:length] do
    if let some cap := (← read).cap then
      if (← get).out.size > cap then throw .outputCap
    put (← byte).toUInt8

/-- One symbol of a dynamic block's code lengths: a length, or a repeat after its extra bits. -/
def codeLengthRun (code : Code) (lengths : Array Nat) (total : Nat) : M (Array Nat) := do
  let symbol ← if code.longest == 0 then do let _ ← bit; pure 0 else do
    let some symbol ← code.decode | throw .codeLengthsSet
    pure symbol
  if symbol < 16 then return lengths.push symbol
  let (length, count) ← match symbol with
    | 16 => do
      let count := 3 + (← field 2)
      if lengths.size == 0 then throw .bitLengthRepeat
      pure (lengths.back!, count)
    | 17 => do pure (0, 3 + (← field 3))
    | _ => do pure (0, 11 + (← field 7))
  if lengths.size + count > total then throw .bitLengthRepeat
  return lengths ++ Array.replicate count length

/-- A dynamic block's codes (RFC 1951 section 3.2.7). -/
def dynamicCodes : M (Code × Code) := do
  let literalCount := 257 + (← field 5)
  let distanceCount := 1 + (← field 5)
  let codeLengthCount := 4 + (← field 4)
  if literalCount > 286 ∨ distanceCount > 30 then throw .symbolCounts
  let mut codeLengths := Array.replicate 19 0
  for i in [0:codeLengthCount] do
    codeLengths := codeLengths.set! codeLengthOrder[i]! (← field 3)
  let some code := Code.build codeLengths false | throw .codeLengthsSet
  let total := literalCount + distanceCount
  let mut lengths := #[]
  for _ in [0:total] do
    if lengths.size < total then lengths ← codeLengthRun code lengths total
  if lengths[256]! == 0 then throw .missingEndOfBlock
  let some literals := Code.build (lengths.extract 0 literalCount) true
    | throw .literalLengthsSet
  let some distances := Code.build (lengths.extract literalCount total) true
    | throw .distancesSet
  return (literals, distances)

/-- The deflate stream's blocks, up to the end of the final one. -/
def blocks : M Unit := do
  for _ in [0:8 * (← read).input.size + 1] do
    let final ← bit
    match ← field 2 with
    | 0 => stored
    | 1 => codes fixedLiterals fixedDistances
    | 2 => do
      let (literals, distances) ← dynamicCodes
      codes literals distances
    | _ => throw .blockType
    if final == 1 then return
  starved

/-- A field of `n` bytes, most significant byte first. -/
def bigEndian (n : Nat) : M Nat := do
  let mut value := 0
  for _ in [0:n] do
    value := value * 256 + (← byte)
  return value

/-- The zlib header (RFC 1950 section 2.2). -/
def zlibHeader : M Unit := do
  let method ← byte
  let flags ← byte
  if (method * 256 + flags) % 31 != 0 then throw .headerCheck
  if method % 16 != 8 then throw .method
  if method / 16 + 8 > 15 then throw .windowSize
  if flags &&& 0x20 != 0 then
    let _ ← bigEndian 4
    throw .dictionary

/-- The next header byte, kept for the header's CRC. -/
def headerByte (header : ByteArray) : M (Nat × ByteArray) := do
  let b ← byte
  return (b, header.push b.toUInt8)

/-- A zero-terminated header field. -/
def zeroTerminated (header : ByteArray) : M ByteArray := do
  let mut header := header
  for _ in [0:(← read).input.size + 1] do
    let (b, next) ← headerByte header
    header := next
    if b == 0 then return header
  starved

/-- The gzip header (RFC 1952 section 2.3). -/
def gzipHeader : M Unit := do
  let mut header := ByteArray.empty
  let mut magic := #[]
  for _ in [0:2] do
    let (b, next) ← headerByte header
    header := next
    magic := magic.push b
  if magic != #[0x1f, 0x8b] then throw .headerCheck
  let (method, next) ← headerByte header
  let (flags, next) ← headerByte next
  header := next
  if method != 8 then throw .method
  if flags &&& 0xe0 != 0 then throw .headerFlags
  for _ in [0:6] do
    header := (← headerByte header).2
  if flags &&& 4 != 0 then
    let (low, next) ← headerByte header
    let (high, next) ← headerByte next
    header := next
    for _ in [0:low + 256 * high] do
      header := (← headerByte header).2
  if flags &&& 8 != 0 then header ← zeroTerminated header
  if flags &&& 16 != 0 then header ← zeroTerminated header
  if flags &&& 2 != 0 then
    let check := (← byte) + 256 * (← byte)
    if check != crc32 header % 65536 then throw .headerCrc

/-- The trailer after the deflate stream. -/
def trailer (wrapper : Wrapper) : M Unit := do
  align
  let out := (← get).out
  match wrapper with
  | .zlib => if (← bigEndian 4) != adler32 out then throw .dataCheck
  | .gzip => do
    let check ← field 32
    if check != crc32 out then throw .dataCheck
    if (← field 32) != out.size % 2 ^ 32 then throw .lengthCheck

def member (wrapper : Wrapper) : M (ByteArray × Nat) := do
  match wrapper with
  | .zlib => zlibHeader
  | .gzip => gzipHeader
  blocks
  trailer wrapper
  if ← over then throw .outputCap
  let s ← get
  return (s.out, (← read).input.size - s.bits / 8)

/-- One member of `input` decoded with an optional output cap: the output and the count of bytes
after the member, or the fault. -/
def decompress (wrapper : Wrapper) (input : ByteArray) (cap : Option Nat) :
    Except Fault (ByteArray × Nat) :=
  match (member wrapper).run { input, cap } |>.run { bits := 0, out := ByteArray.empty } with
  | .ok value _ => .ok value
  | .error fault _ => .error fault

end Inflate.Spec
