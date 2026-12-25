/-
What the Huffman tables are proved against, in the spec's terms:

- `find code hold` is what `Code.decode` finds when the bits it reads are those of `hold`, least
  significant first: the symbol and the length of its code, or `none` once it has read the
  longest length's bits (one bit for a code with no codes);
- `decodedOf` is what `Huffman::decode` returns from `hold` with `bits` of it held;
- `entryOf` is a table entry: a code's length and its symbol's fields;
- `pairOf` is the pair table's entry: one or two literals and the bits they take, or a miss;
- `canonical lengths s` is the code RFC 1951 section 3.2.2 assigns symbol `s`, from `bl_count` and
  `next_code`, and `msbFirst len hold` the `len` bits of `hold` read most significant first, as a
  code is packed (section 3.1.1);
- `Built h code alphabet` says the table `h` decodes `code`, and `PairsOf p code` that the pair
  table `p` pairs the literals of `code`.
-/
import Inflate.Proofs.Basic
import Inflate.Spec
open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-- Code lengths as the spec's array. -/
def lengthsOf (l : List Std.U8) : Array Nat := (nats l).toArray

/-- Whether the alphabet takes a code of one one-bit code: the literal/length and distance codes,
not the code length code. -/
def oneBitAllowed : huffman.Alphabet → Bool
  | .CodeLengths => false
  | _ => true

/-- RFC 1951 section 3.2.2 step 1: how many codes have `len` bits, none for 0. -/
def blCount (lengths : Array Nat) (len : Nat) : Nat :=
  if len = 0 then 0 else (lengths.toList.filter (· = len)).length

/-- Step 2: the smallest code of `len` bits. -/
def nextCode (lengths : Array Nat) (len : Nat) : Nat :=
  (List.range len).foldl (fun code bits => (code + blCount lengths bits) <<< 1) 0

/-- Step 3: the code of symbol `s`, its length's next code after those of the symbols before it
with that length. -/
def canonical (lengths : Array Nat) (s : Nat) : Nat :=
  nextCode lengths lengths[s]! + ((lengths.toList.take s).filter (· = lengths[s]!)).length

/-- The first `len` bits of `hold`, least significant first, as a number read most significant
first. -/
def msbFirst (len hold : Nat) : Nat :=
  (List.range len).foldl (fun value i => 2 * value + (hold >>> i) % 2) 0

/-- The Kraft sum of the lengths, in units of 2^-15: what share of the 15-bit codes the codes
take. -/
def kraft (lengths : Array Nat) : Nat :=
  (lengths.toList.map fun len => if len = 0 then 0 else 2 ^ (15 - len)).sum

/-- The symbol and code length `Code.decode` finds reading the bits of `hold`, least significant
first, or `none` when no code matches by the longest length. -/
def find (code : Code) (hold : Nat) : Option (Nat × Nat) :=
  ((List.range (max code.longest 1)).foldl
    (fun (st : Nat × Nat × Nat × Option (Nat × Nat)) i =>
      match st with
      | (value, first, index, some r) => (value, first, index, some r)
      | (value, first, index, none) =>
        let value := value ||| (hold >>> i &&& 1)
        let count := code.counts[i + 1]!
        if value < first + count then
          (value, first, index, some (code.symbols[index + (value - first)]!, i + 1))
        else (value <<< 1, (first + count) <<< 1, index + count, none))
    (0, 0, 0, none)).2.2.2

/-- What `Huffman::decode` returns for `code` from `hold` holding `bits` bits: the symbol and its
code's length when the code is held, `Invalid` once the longest length's bits are held and no
code matches, and `More` otherwise. -/
def decodedOf (code : Code) (hold bits : Nat) : huffman.Decoded :=
  match find code hold with
  | some (s, len) => if len ≤ bits then .Symbol ⟨BitVec.ofNat _ s⟩ ⟨BitVec.ofNat _ len⟩ else .More
  | none =>
    if max code.longest 1 ≤ bits then .Invalid ⟨BitVec.ofNat _ (max code.longest 1)⟩ else .More

/-- A symbol's fields in a table entry, above its four length bits: a literal or code length
symbol is the symbol; a length or distance symbol its extra bits, base and index, and bit 6; the
end of block and the invalid symbols are the symbol with bits 6 and 7. -/
def fieldsOf : huffman.Alphabet → Nat → Nat
  | .CodeLengths, s => s <<< 8
  | .Literals, s =>
    if s < 256 then s <<< 8
    else if 257 ≤ s ∧ s < 286 then
      64 ||| lengthExtra[s - 257]! <<< 8 ||| lengthBase[s - 257]! <<< 12 ||| (s - 257) <<< 27
    else s <<< 8 ||| 192
  | .Distances, s =>
    if s < 30 then 64 ||| distanceExtra[s]! <<< 8 ||| distanceBase[s]! <<< 12 ||| s <<< 27
    else s <<< 8 ||| 192

/-- The entry of a code of `len` bits for `s`. -/
def entryOf (alphabet : huffman.Alphabet) (s len : Nat) : Std.U32 :=
  ⟨BitVec.ofNat _ (len ||| fieldsOf alphabet s)⟩

/-- The entry that sends a lookup to the walk: no length, bits 6 and 7. -/
def walkEntry : Std.U32 := ⟨BitVec.ofNat _ 192⟩

/-- The pair table's entry for `hold`: the first literal and the bits it takes; with bit 7, a
second literal's after it in the next byte and the bits both take, when both codes fit the fast
table and twelve bits; or a miss, bit 6, when the first code is not a literal's in the fast
table. -/
def pairOf (code : Code) (hold : Nat) : Std.U32 :=
  ⟨BitVec.ofNat _ (match find code hold with
    | some (b, u) =>
      if b < 256 ∧ u ≤ 10 then
        match find code (hold >>> u) with
        | some (c, v) =>
          if c < 256 ∧ v ≤ 10 ∧ u + v ≤ 12 then (u + v) ||| 128 ||| b <<< 8 ||| c <<< 16
          else u ||| b <<< 8
        | none => u ||| b <<< 8
      else 64
    | none => 64)⟩

/-- The table `h` decodes `code` over `alphabet`: `decode` returns `decodedOf`, from a `hold`
below 128 for the code length code, which the decoder masks to seven bits; and for the literal
and distance codes `entry` returns the entry of the code `hold` starts with, or the alphabet's
fault, and `fast_entry` that entry when the code has at most ten bits and the walk's otherwise. -/
def Built (h : huffman.Huffman) (code : Code) (alphabet : huffman.Alphabet) : Prop :=
  h.alphabet = alphabet ∧
  (∀ (hold : Std.U64) (bits : Std.U32), (alphabet = .CodeLengths → hold.val < 128) →
    h.decode hold bits = ok (decodedOf code hold.val bits.val)) ∧
  (alphabet ≠ .CodeLengths → ∀ hold : Std.U64,
    h.entry hold = ok (match find code hold.val with
      | some (s, len) => .Ok (entryOf alphabet s len)
      | none => .Err (match alphabet with
        | .Distances => .DistanceCode
        | _ => .LiteralLengthCode))) ∧
  (alphabet ≠ .CodeLengths → ∀ hold : Std.U64,
    h.fast_entry hold = ok (match find code hold.val with
      | some (s, len) => if len ≤ 10 then entryOf alphabet s len else walkEntry
      | none => walkEntry))

/-- The pair table `p` pairs the literals of `code`. -/
def PairsOf (p : huffman.Pairs) (code : Code) : Prop :=
  ∀ hold : Std.U64, p.entry hold = ok (pairOf code hold.val)

end inflate_decoder
