/-
RFC 8878 section 4.1's bit streams, written from the RFC rather than from the Rust. A stream's
bytes are one little-endian number, bit 0 the lowest bit of the first byte; it is read backward,
from its end towards its start, each field highest bit first. The last byte's highest set bit
marks the end, and reading starts just below it; a last byte of 0 is corrupt.
-/
module
public import ZstdDecoder.Spec.Frame
@[expose] public section

namespace zstd_decoder.spec

/-- The `n` bits of `bytes` just below bit `p`, read as a number whose highest bit is bit
`p - 1`: the next field a backward reader at `p` reads. -/
def bitsBelow (bytes : List Nat) (p n : Nat) : Nat := le bytes / 2 ^ (p - n) % 2 ^ n

/-- Section 4.1: where reading starts, just below the highest set bit of the last byte; `none`
for an empty stream or a last byte of 0. -/
def streamTop (bytes : List Nat) : Option Nat :=
  match bytes.getLast? with
  | some b => if b = 0 then none else some (8 * (bytes.length - 1) + Nat.log2 b)
  | none => none

/-- Two bytes `0b1011_0000 0b0000_0101`: the mark is bit 2 of the last byte, so reading starts
at bit 10 and reads `01`, then `1011`. -/
theorem example_stream :
    streamTop [0b1011_0000, 0b0000_0101] = some 10 ∧
      bitsBelow [0b1011_0000, 0b0000_0101] 10 2 = 0b01 ∧
      bitsBelow [0b1011_0000, 0b0000_0101] 8 4 = 0b1011 := by decide

end zstd_decoder.spec
