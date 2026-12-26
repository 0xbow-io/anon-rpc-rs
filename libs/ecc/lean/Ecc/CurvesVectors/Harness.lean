import Ecc

/-!
# Vector harness

Hex and text parsing, the blobby record format of RustCrypto's vector files, and per-suite check
counting. A suite fails on any failed check and when it runs a different number of checks than its
source holds, so a parser that silently skips vectors fails too.
-/

namespace CurvesVectors

open Ecc.Spec

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def isHex (s : String) : Bool := !s.isEmpty && s.toList.all fun c => (hexDigit? c).isSome

/-- Octets from an even number of hex digits; `-` and the empty string are the empty string. -/
def bytes? (s : String) : Option Bytes :=
  if s = "-" then some []
  else
    let rec go : List Char → Option Bytes
      | [] => some []
      | hi :: lo :: rest => do
        let h ← hexDigit? hi
        let l ← hexDigit? lo
        let tail ← go rest
        pure (UInt8.ofNat (16 * h + l) :: tail)
      | [_] => none
    go s.toList

/-- Octets from hex digits, the empty string on a parse error (callers check lengths). -/
def hex (s : String) : Bytes := (bytes? s).getD []

/-- An integer from any number of hex digits. -/
def hexNat? (s : String) : Option Nat :=
  s.toList.foldlM (fun acc c => (hexDigit? c).map (16 * acc + ·)) 0

def hexOf (b : Bytes) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length = 1 then '0' :: d else d))

def hexNatOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def ascii (s : String) : Bytes := s.toUTF8.data.toList

def lines (s : String) : List String :=
  (s.splitOn "\n").map fun l => (l.replace "\r" "").trimAscii.toString

/-- `key = value` with the key and value trimmed. -/
def keyValue? (l : String) : Option (String × String) :=
  match l.splitOn " = " with
  | [k, v] => some (k.trimAscii.toString, v.trimAscii.toString)
  | _ => none

/-- The whitespace-separated words of a line. -/
def words (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

/-! ## Blobby

RustCrypto's `.blb` files (the `blobby` crate): a header, a table of deduplicated blobs, then the
blobs, each a variable-length quantity `v` that is either an index into the table (`v` odd, index
`v >> 1`) or an inline length (`v` even, `v >> 1` octets follow). Variable-length quantities are
big-endian base-128 with a continuation bit, each continuation adding one (`v = ((v + 1) << 7) |
low7`). Version 0.3's header is the table size; version 0.4 puts the total blob count first. -/

/-- One variable-length quantity at `i`, and the index after it. -/
def vlq (d : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  let rec go (fuel acc i : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if h : i < d.size then
        let b := d[i].toNat
        let acc := acc + b % 128
        if b ≥ 128 then go fuel ((acc + 1) * 128) (i + 1) else some (acc, i + 1)
      else none
  -- A quantity of more than 10 octets exceeds every length in a vector file.
  go 10 0 i

/-- All blobs of a blobby file. `countFirst` selects version 0.4's header. -/
def blobs (d : ByteArray) (countFirst : Bool) : Option (Array Bytes) := do
  let mut i := 0
  if countFirst then
    let (_, j) ← vlq d i
    i := j
  let (n, j) ← vlq d i
  i := j
  let mut table : Array Bytes := #[]
  for _ in [0:n] do
    let (len, j) ← vlq d i
    if j + len > d.size then none
    table := table.push (d.extract j (j + len)).data.toList
    i := j + len
  let mut out : Array Bytes := #[]
  -- Each blob takes at least one octet, so the file's size bounds the count.
  for _ in [0:d.size] do
    if i ≥ d.size then break
    let (v, j) ← vlq d i
    if v % 2 = 1 then
      let b ← table[v / 2]?
      out := out.push b
      i := j
    else
      let len := v / 2
      if j + len > d.size then none
      out := out.push (d.extract j (j + len)).data.toList
      i := j + len
  if i ≠ d.size then none
  pure out

/-! ## Hash functions

The vectors hash with SHA-2; the driver passes the SHA-2 specification's functions in. -/

structure Hashes where
  sha224 : Bytes → Bytes
  sha256 : Bytes → Bytes
  sha384 : Bytes → Bytes
  sha512 : Bytes → Bytes
  /-- HMAC-SHA-256, key first. -/
  hmacSha256 : Bytes → Bytes → Bytes
  /-- HMAC-SHA-384, key first. -/
  hmacSha384 : Bytes → Bytes → Bytes

/-- A hash by the names the vector files use (`SHA-256`, `SHA256`, …). -/
def Hashes.byName? (h : Hashes) (name : String) : Option (Bytes → Bytes) :=
  match name.replace "-" "" with
  | "SHA224" => some h.sha224
  | "SHA256" => some h.sha256
  | "SHA384" => some h.sha384
  | "SHA512" => some h.sha512
  | _ => none

/-! ## Results -/

structure Suite where
  name : String
  passed : Nat := 0
  failed : Nat := 0
  messages : Array String := #[]

abbrev M := StateT Suite IO

def check (ok : Bool) (what : String) : M Unit :=
  modify fun s =>
    if ok then { s with passed := s.passed + 1 }
    else { s with failed := s.failed + 1, messages := s.messages.push what }

def runSuite (name : String) (expected : Nat) (body : M Unit) : IO Bool := do
  let start ← IO.monoMsNow
  let ((), s) ← body.run { name }
  let total := s.passed + s.failed
  let countOk := total = expected
  let ms := (← IO.monoMsNow) - start
  IO.println s!"{name}: {s.passed} passed, {s.failed} failed, {total} checks (expected {expected}), {ms} ms"
  for m in s.messages.toList.take 20 do IO.println s!"  FAIL {m}"
  if !countOk then IO.println s!"  FAIL {name}: ran {total} checks, expected {expected}"
  return s.failed = 0 ∧ countOk

end CurvesVectors
