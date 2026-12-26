/-
RFC 8878 section 4.2.1's Huffman tree description, written from the RFC rather than from the
Rust: the weights a tree header gives (section 4.2.1.1), the last weight they imply and
Max_Number_of_Bits (section 4.2.1), and the prefix codes the weights stand for (section 4.2.1.3).
`decodeWindow` reads a symbol off the next Max_Number_of_Bits bits of a stream, as section 4.2.2
decodes one: the symbol whose prefix code those bits start with, and its Number_of_Bits.

Beyond the RFC's own refusals, `weights` refuses a tree with fewer than two symbols of weight 1,
which the reference decoder (libzstd's `HUF_readStats`) refuses as corrupt.
-/
module
@[expose] public section

namespace zstd_decoder.spec

/-- Section 4.2.1: a symbol of weight `w > 0` takes `2^(w-1)` of the `2^Max_Number_of_Bits`
prefix-code space; a symbol of weight 0 is absent. -/
def huffShare (w : Nat) : Nat := if w = 0 then 0 else 2 ^ (w - 1)

/-- Section 4.2.1: Number_of_Bits = Max_Number_of_Bits + 1 - Weight, and 0 for weight 0. -/
def numberOfBits (maxBits w : Nat) : Nat := if w = 0 then 0 else maxBits + 1 - w

/-- What becomes of the weights a tree header gives explicitly, one per symbol from 0. -/
inductive Tree where
  /-- The tree: every symbol's weight, the last symbol's included, and Max_Number_of_Bits. -/
  | tree (weights : List Nat) (maxBits : Nat)
  /-- Section 4.2.1: no symbol has a weight, so no power of two completes them. -/
  | empty
  /-- Section 4.2.1: Max_Number_of_Bits above 11. -/
  | longCodes
  /-- Section 4.2.1: the space left is not a power of two, so no last weight completes it. -/
  | incomplete
  /-- Section 4.2.1.1: 256 explicit weights leave no symbol for the last weight. -/
  | tooMany
  /-- The reference decoder's rule: fewer than two symbols of weight 1. -/
  | fewOnes
  deriving DecidableEq

/-- Section 4.2.1: the last symbol's weight completes the shares of the explicit weights `ws` to
the next power of two, 2^Max_Number_of_Bits, which must not pass 2^11. -/
def weights (ws : List Nat) : Tree :=
  let total := (ws.map huffShare).sum
  if total = 0 then .empty
  else
    let maxBits := Nat.log2 total + 1
    if 11 < maxBits then .longCodes
    else
      let left := 2 ^ maxBits - total
      if ¬ left.isPowerOfTwo then .incomplete
      else if 255 < ws.length then .tooMany
      else
        let full := ws ++ [Nat.log2 left + 1]
        if full.count 1 < 2 then .fewOnes else .tree full maxBits

/-- Section 4.2.1.3: the symbols in the order prefix codes are handed out, by weight from the
lowest, and by symbol within a weight; symbols of weight 0 have none. -/
def codeOrder (full : List Nat) (maxBits : Nat) : List Nat :=
  (List.range maxBits).flatMap fun i => (List.range full.length).filter fun s => full.getD s 0 = i + 1

/-- Where a symbol's code starts in the `2^Max_Number_of_Bits` space: the shares of the symbols
before it in `codeOrder`. -/
def codeStart (full : List Nat) (maxBits s : Nat) : Nat :=
  (((codeOrder full maxBits).takeWhile (· ≠ s)).map fun t => huffShare (full.getD t 0)).sum

/-- Section 4.2.1.3: the prefix code of symbol `s`, a value of `numberOfBits` bits. Codes are
handed out in `codeOrder`, each one after the last in the code space. -/
def code (full : List Nat) (maxBits s : Nat) : Nat :=
  codeStart full maxBits s / huffShare (full.getD s 0)

/-- Section 4.2.2: the symbol whose prefix code the `maxBits`-bit window `x` starts with, read
from its highest bit, and that code's Number_of_Bits. -/
def decodeWindow (full : List Nat) (maxBits x : Nat) : Option (Nat × Nat) :=
  ((codeOrder full maxBits).find? fun s =>
      x / 2 ^ (maxBits - numberOfBits maxBits (full.getD s 0)) = code full maxBits s).map
    fun s => (s, numberOfBits maxBits (full.getD s 0))

/-- Section 4.2.1.1: a header byte of 128 or more gives `header - 127` weights directly, two to a
byte, the first in the high half; they take `(header - 127 + 1) / 2` bytes. -/
def directWeights (n : Nat) (packed : List Nat) : List Nat :=
  (List.range n).map fun i => if i % 2 = 0 then packed.getD (i / 2) 0 / 16 else packed.getD (i / 2) 0 % 16

/-! The example of section 4.2.1.3: symbols 0 to 5 of weights 4, 3, 2, 0, 1 and the last, 1,
take the prefix codes 1, 01, 001, none, 0000 and 0001. -/

theorem example_weights : weights [4, 3, 2, 0, 1] = .tree [4, 3, 2, 0, 1, 1] 4 := by decide

theorem example_bits :
    [0, 1, 2, 3, 4, 5].map (fun s => numberOfBits 4 ([4, 3, 2, 0, 1, 1].getD s 0)) =
      [1, 2, 3, 0, 4, 4] := by decide

theorem example_codes :
    [0, 1, 2, 4, 5].map (code [4, 3, 2, 0, 1, 1] 4) = [0b1, 0b01, 0b001, 0b0000, 0b0001] := by decide

theorem example_decode :
    (List.range 16).map (decodeWindow [4, 3, 2, 0, 1, 1] 4) =
      [some (4, 4), some (5, 4), some (2, 3), some (2, 3), some (1, 2), some (1, 2), some (1, 2),
        some (1, 2), some (0, 1), some (0, 1), some (0, 1), some (0, 1), some (0, 1), some (0, 1),
        some (0, 1), some (0, 1)] := by decide

/-- The example's five explicit weights, written directly: header byte 132 and the bytes
`0x43 0x20 0x10`. -/
theorem example_direct : directWeights (132 - 127) [0x43, 0x20, 0x10] = [4, 3, 2, 0, 1] := by decide

end zstd_decoder.spec
