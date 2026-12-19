import Keccak
import Keccak.Vectors.Hex

/-!
# Evaluating one vector line

A line is a function name followed by `key=value` fields. `#` starts a comment line. The
bit-length fields (`bits`, `keybits`, `outbits`) and `valid` are optional, so a line without them
reads its fields as whole bytes.
-/

namespace Keccak.Vectors

open Keccak.Spec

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

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  let v ← fs.str k
  match v.toNat? with
  | some n => pure n
  | none => throw s!"field '{k}' is not a number: '{v}'"

/-- The result of one vector: the computed bytes and the expected bytes. -/
structure Outcome where
  got : ByteArray
  expected : ByteArray

def Outcome.ok (o : Outcome) : Bool := o.got.data == o.expected.data

/-- The bits of hex field `k`: all of its bytes, or with a length field `lenKey` its first that
many bits in FIPS 202 Algorithm 10's order (`h2b`), the form of NIST's bit-oriented vectors. -/
def Fields.bits (fs : Fields) (k lenKey : String) : Except String Bits := do
  let H ← fs.hex k
  match fs.lookup lenKey with
  | none => pure (Bytes.toBits H)
  | some v =>
    let some n := v.toNat? | throw s!"field '{lenKey}' is not a number: '{v}'"
    if n > 8 * H.size || 8 * H.size ≥ n + 8 then
      throw s!"{n} bits in the {H.size} bytes of '{k}'"
    pure (h2b H n)

/-- The length in bits of an expected output field `k`: `<k>bits` if present, else all of its
bytes. -/
def Fields.outBits (fs : Fields) (k : String) : Except String Nat := do
  let H ← fs.hex k
  match fs.lookup (k ++ "bits") with
  | none => pure (8 * H.size)
  | some v =>
    let some n := v.toNat? | throw s!"field '{k}bits' is not a number: '{v}'"
    if n > 8 * H.size || 8 * H.size ≥ n + 8 then
      throw s!"{n} bits in the {H.size} bytes of '{k}'"
    pure n

/-- A line without bit-length fields runs the byte-string functions (`Keccak.Spec.Bytes`),
because those are what the ML-KEM and ML-DSA specs call; a line with them runs the bit-string
functions. -/
def Fields.bytewise (fs : Fields) : Bool :=
  ["bits", "keybits", "outbits"].all fun k => (fs.lookup k).isNone

def digest (fb : ByteArray → ByteArray) (f : Bits → Bits) (fs : Fields) :
    Except String Outcome := do
  let got ← if fs.bytewise then pure (fb (← fs.hex "msg"))
    else pure (b2h (f (← fs.bits "msg" "bits")))
  pure { got, expected := ← fs.hex "md" }

/-- An extendable output compared from byte `skip` on, for vectors that publish only a later
part of the output; `outbits` gives an output that is not whole bytes. -/
def xof (fb : ByteArray → Nat → ByteArray) (f : Bits → Nat → Bits) (fs : Fields) :
    Except String Outcome := do
  let out ← fs.hex "out"
  let skip := (fs.lookup "skip").bind String.toNat? |>.getD 0
  let full ← if fs.bytewise then pure (fb (← fs.hex "msg") (skip + out.size))
    else pure (b2h (f (← fs.bits "msg" "bits") (8 * skip + (← fs.outBits "out"))))
  pure { got := full.extract skip (skip + out.size), expected := out }

/-- With `valid=<0 or 1>`, the vector states whether `expected` is the function's output: the
outcome compares that verdict with whether the computed output equals it. -/
def verdict (fs : Fields) (o : Outcome) : Except String Outcome :=
  match fs.lookup "valid" with
  | none => pure o
  | some v =>
    let given : UInt8 := if v == "1" then 1 else 0
    if v != "0" && v != "1" then throw s!"field 'valid' is not 0 or 1: '{v}'"
    else pure { got := ByteArray.mk #[if o.ok then 1 else 0], expected := ByteArray.mk #[given] }

/-- The state of width `b(ℓ)` whose bits are `h2b(H, b)`. -/
def stateOfBytes (ℓ : Nat) (H : ByteArray) : StateArray ℓ :=
  let S := h2b H (b ℓ)
  Vector.ofFn fun i => S.getD i.val false

/-- `keccak-p l=<ℓ> rounds=<n_r> in=<state> out=<state>`, states as bytes in Appendix B.1's
order; `rounds` defaults to `12 + 2ℓ`, Keccak-f. -/
def permutation (fs : Fields) : Except String Outcome := do
  let ℓ ← fs.nat "l"
  if ℓ > 6 then throw s!"l = {ℓ} is not a Keccak-p width"
  let nr := (fs.lookup "rounds").bind String.toNat? |>.getD (12 + 2 * ℓ)
  let S := stateOfBytes ℓ (← fs.hex "in")
  pure { got := b2h (keccakP ℓ nr S).toArray, expected := ← fs.hex "out" }

/-- `keccak-c c=<c> msg=<bytes> md=<bytes>`: `KECCAK[c](M, 8·|md|)` on the bits of `M`, the
original Keccak submission's hashes. -/
def keccakCVector (fs : Fields) : Except String Outcome := do
  let c ← fs.nat "c"
  let md ← fs.hex "md"
  pure { got := b2h (keccakC c (Bytes.toBits (← fs.hex "msg")) (8 * md.size)), expected := md }

/-- `cshake128 msg=<X> n=<N> s=<S> out=<bytes>`: cSHAKE with an output of `|out|` bytes. -/
def cshake (fb : ByteArray → Nat → ByteArray → ByteArray → ByteArray)
    (f : Bits → Nat → Bits → Bits → Bits) (fs : Fields) : Except String Outcome := do
  let n ← fs.hex "n"
  let s ← fs.hex "s"
  verdict fs (← xof (fun X l => fb X l n s) (fun X L => f X L (Bytes.toBits n) (Bytes.toBits s)) fs)

/-- `kmac128 key=<K> msg=<X> s=<S> out=<bytes>`: KMAC with an output of `|out|` bytes, so the
output length `L = 8·|out|` is part of the input. -/
def kmac (fb : ByteArray → ByteArray → Nat → ByteArray → ByteArray)
    (f : Bits → Bits → Nat → Bits → Bits) (fs : Fields) : Except String Outcome := do
  let s ← fs.hex "s"
  let out ← fs.hex "out"
  let got ← if fs.bytewise then pure (fb (← fs.hex "key") (← fs.hex "msg") out.size s)
    else pure (b2h (f (← fs.bits "key" "keybits") (← fs.bits "msg" "bits") (← fs.outBits "out")
      (Bytes.toBits s)))
  verdict fs { got, expected := out }

/-- `kmacxof128 key=<K> msg=<X> s=<S> out=<bytes> [skip=<bytes>]`: the output does not depend
on `L`, so a vector may publish a later part of it. -/
def xofKmac (fb : ByteArray → ByteArray → Nat → ByteArray → ByteArray)
    (f : Bits → Bits → Nat → Bits → Bits) (fs : Fields) : Except String Outcome := do
  let s ← fs.hex "s"
  let keyBytes ← fs.hex "key"
  let key ← fs.bits "key" "keybits"
  verdict fs (← xof (fun X l => fb keyBytes X l s) (fun X L => f key X L (Bytes.toBits s)) fs)

/-- TurboSHAKE (RFC 9861 section 2.2), the one ecosystem function on Keccak-p[1600, 12], so its
vectors run Algorithm 7 with round indices 12 to 23. With `k` the index of the domain byte `D`'s
top set bit, RFC 9861's padding `M || D || 0x00… || 0x80` is pad10*1 after `M` and `D`'s bits
0 to `k - 1`. `c` is 256 for TurboSHAKE128 and 512 for TurboSHAKE256. -/
def turboshake (c : Nat) (D : UInt8) (M : ByteArray) (outLen : Nat) : ByteArray :=
  let k := (List.range 8).foldl (fun top j => if D.toNat.testBit j then j else top) 0
  let N := Bytes.toBits M ++ Bits.trunc k (h2b (ByteArray.mk #[D]) 8)
  b2h (sponge (bw := b 6) (keccakP 6 12) pad101 (1600 - c) N (8 * outLen))

/-- `turboshake c=<c> d=<byte> msg=<M> [skip=<bytes>] out=<bytes>`. -/
def turboshakeVector (fs : Fields) : Except String Outcome := do
  let c ← fs.nat "c"
  let d ← fs.hex "d"
  if d.size ≠ 1 then throw "d must be one byte"
  let out ← fs.hex "out"
  let skip := (fs.lookup "skip").bind String.toNat? |>.getD 0
  let full := turboshake c d[0]! (← fs.hex "msg") (skip + out.size)
  pure { got := full.extract skip (skip + out.size), expected := out }

def evaluators : List (String × (Fields → Except String Outcome)) :=
  [ ("sha3-224", digest Bytes.sha3_224 sha3_224),
    ("sha3-256", digest Bytes.sha3_256 sha3_256),
    ("sha3-384", digest Bytes.sha3_384 sha3_384),
    ("sha3-512", digest Bytes.sha3_512 sha3_512),
    ("shake128", xof Bytes.shake128 shake128),
    ("shake256", xof Bytes.shake256 shake256),
    ("keccak-p", permutation),
    ("keccak-c", keccakCVector),
    ("turboshake", turboshakeVector),
    ("keccak256", digest Bytes.keccak256 keccak256),
    ("cshake128", cshake Bytes.cshake128 cshake128),
    ("cshake256", cshake Bytes.cshake256 cshake256),
    ("kmac128", kmac Bytes.kmac128 kmac128),
    ("kmac256", kmac Bytes.kmac256 kmac256),
    ("kmacxof128", xofKmac Bytes.kmacxof128 kmacxof128),
    ("kmacxof256", xofKmac Bytes.kmacxof256 kmacxof256) ]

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

end Keccak.Vectors
