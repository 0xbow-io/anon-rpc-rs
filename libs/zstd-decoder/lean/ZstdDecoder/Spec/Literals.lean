/-
RFC 8878 section 4.2.2's Huffman-coded streams, written from the RFC rather than from the Rust.
A stream is read backward from just below its last byte's highest set bit (section 4.1); each
symbol is decoded from the next Max_Number_of_Bits bits, which are zero past the stream's start,
and consumes its Number_of_Bits. The decoder knows how many symbols the stream holds (the
Regenerated_Size of section 3.1.1.3.1.1, or its quarter for four streams), and a stream that ends
anywhere but exactly at its first bit is corrupt.
-/
module
public import ZstdDecoder.Spec.Bits
public import ZstdDecoder.Spec.Huffman
@[expose] public section

namespace zstd_decoder.spec

/-- The `maxBits` bits of `bytes` just below bit `p`, zero below bit 0. -/
def window (bytes : List Nat) (p maxBits : Nat) : Nat := le bytes * 2 ^ maxBits / 2 ^ p % 2 ^ maxBits

/-- Section 4.2.2: `count` symbols read from bit `p` down, and the bit the reading ends at;
`none` when a code needs bits below the stream's start. -/
def decodeFrom (full : List Nat) (maxBits : Nat) (bytes : List Nat) : Nat → Nat → Option (List Nat × Nat)
  | 0, p => some ([], p)
  | c + 1, p =>
    match decodeWindow full maxBits (window bytes p maxBits) with
    | some (s, n) => if n ≤ p then (decodeFrom full maxBits bytes c (p - n)).map fun r => (s :: r.1, r.2)
      else none
    | none => none

/-- What decoding a stream gives. -/
inductive Stream
  /-- The stream's symbols. -/
  | ok (symbols : List Nat)
  /-- Section 4.1: no set bit in the last byte, or no byte. -/
  | noMark
  /-- A code needs bits below the stream's start. -/
  | pastStart
  /-- The stream holds bits beyond its symbols. -/
  | bitsLeft
  deriving DecidableEq, Repr

/-- Section 4.2.2: the `count` symbols of a Huffman-coded stream. -/
def decodeStream (full : List Nat) (maxBits : Nat) (bytes : List Nat) (count : Nat) : Stream :=
  match streamTop bytes with
  | none => .noMark
  | some t =>
    match decodeFrom full maxBits bytes count t with
    | none => .pastStart
    | some (l, 0) => .ok l
    | some _ => .bitsLeft

/-- The RFC's example tree (section 4.2.1.3: codes `1`, `01`, `001`, `0000`, `0001`) sending the
symbols 0, 1 and 2: their codes `1 01 001` below the mark bit make the one byte `0b1101001`. -/
theorem example_stream_decode :
    decodeStream [4, 3, 2, 0, 1, 1] 4 [0b1101001] 3 = .ok [0, 1, 2] ∧
      decodeStream [4, 3, 2, 0, 1, 1] 4 [0b1101001] 2 = .bitsLeft ∧
      decodeStream [4, 3, 2, 0, 1, 1] 4 [0b1101001] 4 = .pastStart ∧
      decodeStream [4, 3, 2, 0, 1, 1] 4 [0] 1 = .noMark := by decide

/-- What decoding four streams gives. -/
inductive Four
  /-- The four streams' symbols, in order. -/
  | ok (symbols : List Nat)
  /-- Too few symbols to share among four streams. -/
  | quarters
  /-- The first stream, in order, that does not decode, and what it gives. -/
  | stream (k : Nat) (result : Stream)
  deriving DecidableEq, Repr

/-- The symbols of stream `k` of four (section 3.1.1.3.1, Jump_Table): each of the first three
holds `(n + 3) / 4` of the `n` symbols, and the last the rest. -/
def quarterCount (n k : Nat) : Nat := if k < 3 then (n + 3) / 4 else n - 3 * ((n + 3) / 4)

/-- Streams `k` on, decoded in order after the symbols `acc`; the first that fails gives the
result. -/
def fourFrom (full : List Nat) (maxBits n : Nat) : Nat → List (List Nat) → List Nat → Four
  | _, [], acc => .ok acc
  | k, bytes :: rest, acc =>
    match decodeStream full maxBits bytes (quarterCount n k) with
    | .ok l => fourFrom full maxBits n (k + 1) rest (acc ++ l)
    | r => .stream k r

/-- Four streams decoding `n` symbols. A split whose first three quarters pass `n` has no last
stream, so it is corrupt; so is `n` below 6, which the reference decoder also refuses
(`HUF_decompress4X` needs 6 bytes). Otherwise the first stream to fail gives the result. -/
def decodeFour (full : List Nat) (maxBits : Nat) (streams : List (List Nat)) (n : Nat) : Four :=
  if n < 6 ∨ n < 3 * ((n + 3) / 4) then .quarters else fourFrom full maxBits n 0 streams []

/-- Four copies of the example stream, each three symbols of the RFC's example tree: twelve
symbols in all, and with one stream emptied of its mark, that stream's refusal. -/
theorem example_four :
    decodeFour [4, 3, 2, 0, 1, 1] 4 [[0b1101001], [0b1101001], [0b1101001], [0b1101001]] 12 =
      .ok [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] ∧
    decodeFour [4, 3, 2, 0, 1, 1] 4 [[0b1101001], [0], [0b1101001], [0b1101001]] 12 =
      .stream 1 .noMark ∧
    decodeFour [4, 3, 2, 0, 1, 1] 4 [[0b1101001], [0b1101001], [0b1101001], [0b1101001]] 5 =
      .quarters := by decide

end zstd_decoder.spec
