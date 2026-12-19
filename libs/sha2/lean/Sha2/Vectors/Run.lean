import Sha2
import Sha2.Spec.Scrypt
import Sha2.Vectors.Hex

/-!
# Evaluating one vector line

A line is a function name followed by `key=value` fields. `#` starts a comment line. An expected
value of `error` means the function must refuse (return `none`); a `salt=none` HKDF field means
no salt was provided (RFC 5869 section 2.2). The optional `bits` field of a hash and `valid` field
of an HMAC or HKDF line are described at `digest` and `verdict`.
-/

namespace Sha2.Vectors

open Sha2.Spec

abbrev Fields := List (String × String)

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

def Fields.str (fs : Fields) (k : String) : Except String String :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def Fields.hex (fs : Fields) (k : String) : Except String ByteArray := do
  parseHex (← fs.str k)

/-- A hex field that may be `error`, the expected value of a refusal. -/
def Fields.hexOrError (fs : Fields) (k : String) : Except String (Option ByteArray) := do
  let v ← fs.str k
  if v == "error" then pure none else some <$> parseHex v

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  let v ← fs.str k
  match v.toNat? with
  | some n => pure n
  | none => throw s!"field '{k}' is not a number: '{v}'"

/-- The result of one vector: the computed value and the expected value, `none` for a refusal. -/
structure Outcome where
  got : Option ByteArray
  expected : Option ByteArray

def Outcome.ok (o : Outcome) : Bool := (o.got.map (·.data)) == (o.expected.map (·.data))

def Outcome.of (got expected : ByteArray) : Outcome :=
  { got := some got, expected := some expected }

def hashes : List (String × HashFunction) :=
  [ ("sha224", .sha224), ("sha256", .sha256), ("sha384", .sha384), ("sha512", .sha512),
    ("sha512-224", .sha512_224), ("sha512-256", .sha512_256) ]

def Fields.hash (fs : Fields) : Except String HashFunction := do
  let n ← fs.str "hash"
  let some H := hashes.lookup n | throw s!"unknown hash '{n}'"
  pure H

/-- The big-endian bytes of 32-bit words (FIPS 180-4 section 3.1). -/
def bytes32 (ws : Array UInt32) : ByteArray :=
  Bits.toBytes (ws.foldl (fun acc w => acc ++ Bits.ofWord32 w) #[])

/-- The big-endian bytes of 64-bit words (FIPS 180-4 section 3.1). -/
def bytes64 (ws : Array UInt64) : ByteArray :=
  Bits.toBytes (ws.foldl (fun acc w => acc ++ Bits.ofWord64 w) #[])

/-- The bit-string hash functions of FIPS 180-4 section 6, for messages that are not whole
bytes. -/
def bitHashes : List (String × (Bits → Bits)) :=
  [ ("sha224", Sha256.sha224), ("sha256", Sha256.sha256), ("sha384", Sha512.sha384),
    ("sha512", Sha512.sha512), ("sha512-224", Sha512.sha512_224),
    ("sha512-256", Sha512.sha512_256) ]

/-- `<hash> msg=<M> [bits=<n>] md=<digest>`: the byte-level hash of `M`, or with `bits` the hash
of `M`'s leftmost `n` bits (FIPS 180-4 section 3.1's big-endian order, the form of NIST's
bit-oriented vectors). -/
def digest (name : String) (H : HashFunction) (fs : Fields) : Except String Outcome := do
  let md ← fs.hex "md"
  if md.size ≠ H.L then throw s!"md is {md.size} bytes, not {H.L}"
  let M ← fs.hex "msg"
  match fs.lookup "bits" with
  | none => pure (.of (H.hash M) md)
  | some v =>
    let some n := v.toNat? | throw s!"field 'bits' is not a number: '{v}'"
    if n > 8 * M.size || 8 * M.size ≥ n + 8 then throw s!"{n} bits in {M.size} bytes"
    let some f := bitHashes.lookup name | throw s!"no bit-string hash '{name}'"
    pure (.of (Bits.toBytes (f (Bits.leftmost n (Bits.ofBytes M)))) md)

/-- With `valid=<0 or 1>`, the vector states whether `expected` is the function's output: the
outcome compares that verdict with whether the computed output equals it. -/
def verdict (fs : Fields) (o : Outcome) : Except String Outcome :=
  match fs.lookup "valid" with
  | none => pure o
  | some v =>
    if v != "0" && v != "1" then throw s!"field 'valid' is not 0 or 1: '{v}'"
    else
      let given : UInt8 := if v == "1" then 1 else 0
      pure (.of (ByteArray.mk #[if o.ok then 1 else 0]) (ByteArray.mk #[given]))

/-- `sha256-compress state=<32 bytes> block=<64 bytes> out=<32 bytes>` and the SHA-512 analogue:
the bare compression function. -/
def compressVector (stateLen blockLen : Nat) (f : ByteArray → ByteArray → ByteArray)
    (fs : Fields) : Except String Outcome := do
  let state ← fs.hex "state"
  let block ← fs.hex "block"
  if state.size ≠ stateLen || block.size ≠ blockLen then throw "bad state or block size"
  pure (.of (f state block) (← fs.hex "out"))

def words32 (b : ByteArray) : Array UInt32 :=
  Array.ofFn (n := b.size / 4) fun j => Bits.word32 (Bits.ofBytes b) j.val

def words64 (b : ByteArray) : Array UInt64 :=
  Array.ofFn (n := b.size / 8) fun j => Bits.word64 (Bits.ofBytes b) j.val

/-- `sha256-rounds state=<H^(i-1)> block=<M^(i)> t=<t> vars=<a…h>`: the working variables after
section 6.2.2 step 3's iteration `t` (the NIST examples print each one); `ae=<a e>` in place of
`vars` compares `a` and `e` alone. -/
def rounds256 (fs : Fields) : Except String Outcome := do
  let H := words32 (← fs.hex "state")
  let M := words32 (← fs.hex "block")
  let t ← fs.nat "t"
  if H.size ≠ 8 || M.size ≠ 16 || t ≥ 64 then throw "bad state, block or t"
  let v := Sha256.rounds (t + 1) (Vector.ofFn fun j => H[j]!) (Vector.ofFn fun j => M[j]!)
  match fs.lookup "ae" with
  | some ae => pure (.of (bytes32 #[v.a, v.e]) (← parseHex ae))
  | none => pure (.of (bytes32 #[v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]) (← fs.hex "vars"))

/-- `sha512-rounds state=<H^(i-1)> block=<M^(i)> t=<t> vars=<a…h>` or `ae=<a e>`: as
`rounds256`, section 6.4.2. -/
def rounds512 (fs : Fields) : Except String Outcome := do
  let H := words64 (← fs.hex "state")
  let M := words64 (← fs.hex "block")
  let t ← fs.nat "t"
  if H.size ≠ 8 || M.size ≠ 16 || t ≥ 80 then throw "bad state, block or t"
  let v := Sha512.rounds (t + 1) (Vector.ofFn fun j => H[j]!) (Vector.ofFn fun j => M[j]!)
  match fs.lookup "ae" with
  | some ae => pure (.of (bytes64 #[v.a, v.e]) (← parseHex ae))
  | none => pure (.of (bytes64 #[v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]) (← fs.hex "vars"))

/-- `pad512 msg=<M> blocks=<words>`: the words of `M`'s padded and parsed blocks (sections 5.1.1
and 5.2.1), as the NIST examples print them. -/
def blocks512 (fs : Fields) : Except String Outcome := do
  let P := parse512 (pad512 (Bits.ofBytes (← fs.hex "msg")))
  pure (.of (bytes32 (P.foldl (fun acc B => acc ++ B.toArray) #[])) (← fs.hex "blocks"))

/-- `pad1024 msg=<M> blocks=<words>`: as `blocks512`, sections 5.1.2 and 5.2.2. -/
def blocks1024 (fs : Fields) : Except String Outcome := do
  let P := parse1024 (pad1024 (Bits.ofBytes (← fs.hex "msg")))
  pure (.of (bytes64 (P.foldl (fun acc B => acc ++ B.toArray) #[])) (← fs.hex "blocks"))

/-- `sha512-iv t=<t> iv=<64 bytes>`: section 5.3.6's IV generation function for `t`. -/
def ivVector (fs : Fields) : Except String Outcome := do
  pure (.of (bytes64 (Sha512.ivGen (← fs.nat "t")).toArray) (← fs.hex "iv"))

def constants : List (String × ByteArray) :=
  [ ("K256", bytes32 Sha256.K.toArray), ("H0_224", bytes32 Sha256.H0_224.toArray),
    ("H0_256", bytes32 Sha256.H0_256.toArray), ("K512", bytes64 Sha512.K.toArray),
    ("H0_384", bytes64 Sha512.H0_384.toArray), ("H0_512", bytes64 Sha512.H0_512.toArray),
    ("H0_512_224", bytes64 Sha512.H0_512_224.toArray),
    ("H0_512_256", bytes64 Sha512.H0_512_256.toArray) ]

/-- `constant name=<name> words=<bytes>`: a constant table of the spec against the words a script
read from the standard's text. -/
def constantVector (fs : Fields) : Except String Outcome := do
  let n ← fs.str "name"
  let some c := constants.lookup n | throw s!"unknown constant '{n}'"
  pure (.of c (← fs.hex "words"))

/-- `hmac hash=<h> key=<K> msg=<text> mac=<L bytes>`. -/
def hmacVector (fs : Fields) : Except String Outcome := do
  let H ← fs.hash
  let mac ← fs.hex "mac"
  if mac.size ≠ H.L then throw s!"mac is {mac.size} bytes, not {H.L}; use hmac-trunc"
  verdict fs (.of (hmac H (← fs.hex "key") (← fs.hex "msg")) mac)

/-- `hmac-trunc hash=<h> key=<K> msg=<text> mac=<t bytes>`: the left-most `t` bytes (FIPS 198-1
section 5). -/
def hmacTruncVector (fs : Fields) : Except String Outcome := do
  let H ← fs.hash
  let mac ← fs.hex "mac"
  if mac.size ≥ H.L then throw s!"mac is {mac.size} bytes, not shorter than {H.L}; use hmac"
  verdict fs (.of (hmacTruncated H (← fs.hex "key") (← fs.hex "msg") mac.size) mac)

def Fields.salt (fs : Fields) : Except String (Option ByteArray) := do
  let v ← fs.str "salt"
  if v == "none" then pure none else some <$> parseHex v

/-- `hkdf-extract hash=<h> salt=<salt|none> ikm=<IKM> prk=<PRK>`. -/
def extractVector (fs : Fields) : Except String Outcome := do
  pure (.of (Hkdf.extract (← fs.hash) (← fs.salt) (← fs.hex "ikm")) (← fs.hex "prk"))

/-- `hkdf-expand hash=<h> prk=<PRK> info=<info> len=<L> okm=<OKM|error>`. -/
def expandVector (fs : Fields) : Except String Outcome := do
  let okm ← fs.hexOrError "okm"
  let L ← fs.nat "len"
  if (okm.map (·.size)).any (· ≠ L) then throw "okm is not len bytes"
  pure { got := Hkdf.expand (← fs.hash) (← fs.hex "prk") (← fs.hex "info") L, expected := okm }

/-- `hkdf hash=<h> salt=<salt|none> ikm=<IKM> info=<info> len=<L> okm=<OKM|error>`. -/
def hkdfVector (fs : Fields) : Except String Outcome := do
  let okm ← fs.hexOrError "okm"
  let L ← fs.nat "len"
  if (okm.map (·.size)).any (· ≠ L) then throw "okm is not len bytes"
  verdict fs { got := Hkdf.hkdf (← fs.hash) (← fs.salt) (← fs.hex "ikm") (← fs.hex "info") L,
                expected := okm }

/-- `mgf1 hash=<h> seed=<mgfSeed> len=<maskLen> mask=<mask|error>`. -/
def mgf1Vector (fs : Fields) : Except String Outcome := do
  let mask ← fs.hexOrError "mask"
  let L ← fs.nat "len"
  if (mask.map (·.size)).any (· ≠ L) then throw "mask is not len bytes"
  pure { got := mgf1 (← fs.hash) (← fs.hex "seed") L, expected := mask }

/-- `stream hash=<h> unit=<byte> count=<n> md=<digest>`: the hash of `n` copies of one byte, for
messages too long to hold as bit strings (the NIST examples go to 1.6 GB, past `2^32` bits).
`finalHash H0 M` is `hashBlocks H0 (parse (M ++ padding ℓ))`, and when `M`'s first `q·B` bytes
fill `q` whole blocks, parsing splits there; so this compresses the one repeated block `q` times,
then the parsed tail `M[q·B…] ++ padding ℓ`, with the spec's `compress`, `padding` and `parse`. -/
def streamVector (fs : Fields) : Except String Outcome := do
  let name ← fs.str "hash"
  let unit ← fs.hex "unit"
  if unit.size ≠ 1 then throw "unit must be one byte"
  let n ← fs.nat "count"
  let md ← fs.hex "md"
  let ℓ := 8 * n
  let u := unit[0]!
  match name with
  | "sha224" | "sha256" =>
    let H0 := if name == "sha224" then Sha256.H0_224 else Sha256.H0_256
    let q := n / 64
    let block : Block32 := Vector.ofFn fun _ => UInt32.ofNat (u.toNat * 0x01010101)
    let H := Nat.fold q (fun _ _ H => Sha256.compress H block) H0
    let tail := Bits.ofBytes (repeatByte u (n % 64)) ++ padding 512 64 ℓ
    let out := (Sha256.hashBlocks H (parse512 tail)).toBits
    let out := if name == "sha224" then Bits.leftmost 224 out else out
    pure (.of (Bits.toBytes out) md)
  | "sha384" | "sha512" | "sha512-224" | "sha512-256" =>
    let (H0, t) := match name with
      | "sha384" => (Sha512.H0_384, 384)
      | "sha512-224" => (Sha512.H0_512_224, 224)
      | "sha512-256" => (Sha512.H0_512_256, 256)
      | _ => (Sha512.H0_512, 512)
    let q := n / 128
    let block : Block64 := Vector.ofFn fun _ => UInt64.ofNat (u.toNat * 0x0101010101010101)
    let H := Nat.fold q (fun _ _ H => Sha512.compress H block) H0
    let tail := Bits.ofBytes (repeatByte u (n % 128)) ++ padding 1024 128 ℓ
    let out := Bits.leftmost t (Sha512.hashBlocks H (parse1024 tail)).toBits
    pure (.of (Bits.toBytes out) md)
  | _ => throw s!"unknown hash '{name}'"

/-- `finish hash=<h> state=<H> tail=<bytes> len=<n> md=<digest>`: the digest of an `n`-byte
message whose first `n - |tail|` bytes (whole blocks) left the hash value `H`, finished as
`streamVector` does: the parsed `tail ++ padding (8n)` compressed from `H`. Go's tests carry such
states for messages past `2^32` bits. -/
def finishVector (fs : Fields) : Except String Outcome := do
  let name ← fs.str "hash"
  let state ← fs.hex "state"
  let tail := Bits.ofBytes (← fs.hex "tail")
  let ℓ := 8 * (← fs.nat "len")
  let md ← fs.hex "md"
  match name with
  | "sha224" | "sha256" =>
    let ws := words32 state
    if ws.size ≠ 8 then throw "state is not 32 bytes"
    let H : Sha256.HashValue := Vector.ofFn fun j => ws[j]!
    let out := (Sha256.hashBlocks H (parse512 (tail ++ padding 512 64 ℓ))).toBits
    pure (.of (Bits.toBytes (Bits.leftmost (8 * md.size) out)) md)
  | "sha384" | "sha512" | "sha512-224" | "sha512-256" =>
    let ws := words64 state
    if ws.size ≠ 8 then throw "state is not 64 bytes"
    let H : Sha512.HashValue := Vector.ofFn fun j => ws[j]!
    let out := (Sha512.hashBlocks H (parse1024 (tail ++ padding 1024 128 ℓ))).toBits
    pure (.of (Bits.toBytes (Bits.leftmost (8 * md.size) out)) md)
  | _ => throw s!"unknown hash '{name}'"

/-- `pbkdf2 hash=<h> password=<P> salt=<S> c=<c> len=<dkLen> dk=<DK|error>`. -/
def pbkdf2Vector (fs : Fields) : Except String Outcome := do
  let dk ← fs.hexOrError "dk"
  let L ← fs.nat "len"
  if (dk.map (·.size)).any (· ≠ L) then throw "dk is not len bytes"
  pure { got := Pbkdf2.pbkdf2 (← fs.hash) (← fs.hex "password") (← fs.hex "salt") (← fs.nat "c") L,
         expected := dk }

/-- `salsa20-8 in=<64 octets> out=<64 octets>` (RFC 7914 section 8). -/
def salsaVector (fs : Fields) : Except String Outcome := do
  pure (.of (Scrypt.salsa (← fs.hex "in")) (← fs.hex "out"))

/-- `blockmix r=<r> in=<128r octets> out=<128r octets>` (RFC 7914 section 9). -/
def blockMixVector (fs : Fields) : Except String Outcome := do
  pure (.of (Scrypt.blockMix (← fs.nat "r") (← fs.hex "in")) (← fs.hex "out"))

/-- `romix r=<r> n=<N> in=<128r octets> out=<128r octets>` (RFC 7914 section 10). -/
def roMixVector (fs : Fields) : Except String Outcome := do
  pure (.of (Scrypt.roMix (← fs.nat "r") (← fs.nat "n") (← fs.hex "in")) (← fs.hex "out"))

/-- `scrypt password=<P> salt=<S> n=<N> r=<r> p=<p> len=<dkLen> dk=<DK|error>`. -/
def scryptVector (fs : Fields) : Except String Outcome := do
  let dk ← fs.hexOrError "dk"
  let L ← fs.nat "len"
  if (dk.map (·.size)).any (· ≠ L) then throw "dk is not len bytes"
  pure { got := Scrypt.scrypt (← fs.hex "password") (← fs.hex "salt") (← fs.nat "n") (← fs.nat "r")
                  (← fs.nat "p") L,
         expected := dk }

def evaluators : List (String × (Fields → Except String Outcome)) :=
  (hashes.map fun (n, H) => (n, digest n H)) ++
  [ ("sha256-compress", compressVector 32 64 Bytes.sha256Compress),
    ("sha512-compress", compressVector 64 128 Bytes.sha512Compress),
    ("sha256-rounds", rounds256),
    ("sha512-rounds", rounds512),
    ("pad512", blocks512),
    ("pad1024", blocks1024),
    ("sha512-iv", ivVector),
    ("constant", constantVector),
    ("hmac", hmacVector),
    ("hmac-trunc", hmacTruncVector),
    ("hkdf-extract", extractVector),
    ("hkdf-expand", expandVector),
    ("hkdf", hkdfVector),
    ("mgf1", mgf1Vector),
    ("pbkdf2", pbkdf2Vector),
    ("salsa20-8", salsaVector),
    ("blockmix", blockMixVector),
    ("romix", roMixVector),
    ("scrypt", scryptVector),
    ("stream", streamVector),
    ("finish", finishVector) ]

/-- Evaluates a vector line: `none` for a blank or comment line, else the function name and
its outcome. -/
def evalLine (line : String) : Except String (Option (String × Outcome)) := do
  let words := (line.splitOn " ").filter (· ≠ "")
  match words with
  | [] => pure none
  | name :: rest =>
    if name.startsWith "#" then pure none
    else
      let some f := evaluators.lookup name | throw s!"unknown function '{name}'"
      let fs ← parseFields rest
      pure (some (name, ← f fs))

end Sha2.Vectors
