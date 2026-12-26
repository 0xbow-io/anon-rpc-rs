/-
RFC 8878 sections 4.1.1 and 4.2.1.2, written from the RFC rather than from the Rust: the FSE
table description (normalized counts), the decoding table a description builds, and the Huffman
weights an FSE-compressed tree description carries.
-/
module
public import ZstdDecoder.Spec.Bits
public import ZstdDecoder.Spec.Fse
@[expose] public section

namespace zstd_decoder.spec

/-- The `n` bits of `bytes` from bit `p` up, read forward as section 4.1.1 reads a table
description: bit `p` is the value's lowest. Bits past the end read as 0. -/
def bitsAt (bytes : List Nat) (p n : Nat) : Nat := le bytes / 2 ^ p % 2 ^ n

/-- Section 4.1.1: one value of a table description, read at bit `p` while `left` of the
2^Accuracy_Log probability points are still to share. The value lies in `0 ..= left + 1`, so it
takes `n` bits, `n` the bit length of `left + 1`; the `2^n - 2 - left` lowest values of the
codes that would be left over take only `n - 1` bits. Gives the value and the bits it takes. -/
def countValue (bytes : List Nat) (p left : Nat) : Nat × Nat :=
  let n := Nat.log2 (left + 1) + 1
  let v := bitsAt bytes p n
  let low := v % 2 ^ (n - 1)
  let short := 2 ^ n - 2 - left
  if low < short then (low, n - 1) else (if v < 2 ^ (n - 1) then v else v - short, n)

/-- Section 4.1.1: the repeat flags after a probability of 0. Each 2-bit flag at `p` adds that
many more symbols of probability 0, and a flag of 3 means another flag follows. `none` when
the symbols pass `cap`, the number of symbols the table may describe. `fuel` bounds the flags;
`cap + 1` is enough, as each flag of 3 adds three symbols. -/
def zeroFlags (cap : Nat) (bytes : List Nat) : Nat → Nat → List Int → Option (Nat × List Int)
  | 0, _, _ => none
  | fuel + 1, p, acc =>
    if bitsAt bytes p 2 < 3 then some (p + 2, acc ++ List.replicate (bitsAt bytes p 2) 0)
    else if cap < acc.length + 3 then none
    else zeroFlags cap bytes fuel (p + 2) (acc ++ List.replicate 3 0)

/-- What reading a table description gives. -/
inductive Counts where
  /-- The probabilities, symbol by symbol from 0, and the bit after the description. -/
  | ok (counts : List Int) (bit : Nat)
  /-- More than `cap` symbols, or probabilities past 2^Accuracy_Log. -/
  | malformed
  /-- The description runs past its bytes. -/
  | cut
  deriving DecidableEq, Repr

/-- Section 4.1.1: the probabilities from bit `p`, while `left` points are still to share, after
the probabilities `acc`, for a table of at most `cap` symbols. Each value gives the probability
`value - 1`, where -1 is a "less than 1" probability that takes one point. `fuel` bounds the
symbols; `cap + 1` is enough, as each round adds one and more than `cap` refuses. -/
def countsLoop (cap : Nat) (bytes : List Nat) : Nat → Nat → Nat → List Int → Counts
  | 0, _, _, _ => .malformed
  | fuel + 1, p, left, acc =>
    if left = 0 then (if cap < acc.length then .malformed else .ok acc p)
    else if cap ≤ acc.length then .malformed
    else
      let c : Int := ((countValue bytes p left).1 : Int) - 1
      if left < c.natAbs then .malformed
      else if c = 0 then
        match zeroFlags cap bytes (cap + 1) (p + (countValue bytes p left).2) (acc ++ [c]) with
        | none => .malformed
        | some (p', acc') =>
          if 8 * bytes.length < p' then .cut else countsLoop cap bytes fuel p' (left - c.natAbs) acc'
      else if 8 * bytes.length < p + (countValue bytes p left).2 then .cut
      else countsLoop cap bytes fuel (p + (countValue bytes p left).2) (left - c.natAbs) (acc ++ [c])

/-- What reading a whole table description gives. -/
inductive ReadCounts where
  /-- Its Accuracy_Log, the probabilities, and the bytes it takes. -/
  | ok (log : Nat) (counts : List Int) (used : Nat)
  /-- An Accuracy_Log past `maxLog`, more than `cap` symbols, or probabilities past
  2^Accuracy_Log. -/
  | counts
  /-- The description runs past its bytes. -/
  | cut
  deriving DecidableEq, Repr

/-- Section 4.1.1: a table description starts with Accuracy_Log minus 5 in its low four bits;
the probabilities follow, and the description takes the bytes up to its last bit. -/
def readCounts (cap maxLog : Nat) (bytes : List Nat) : ReadCounts :=
  let log := bitsAt bytes 0 4 + 5
  if maxLog < log then .counts else
  match countsLoop cap bytes (cap + 1) 4 (2 ^ log) [] with
  | .malformed => .counts
  | .cut => .cut
  | .ok cs p => if bytes.length < (p + 7) / 8 then .cut else .ok log cs ((p + 7) / 8)

/-- Section 4.1.1, building the decoding table: the symbol of state `i`, as the spread gives. -/
def stateSym (log : Nat) (counts : List Int) (i : Nat) : Nat := (spreadTable log counts).getD i 0

/-- Section 4.1.1: a symbol's states, in increasing order, count up from its probability (1 for
a probability of -1); state `i`'s count. -/
def stateNext (log : Nat) (counts : List Int) (i : Nat) : Nat :=
  weight counts (stateSym log counts i) + ((spreadTable log counts).take i).count (stateSym log counts i)

/-- Section 4.1.1: Number_of_Bits of state `i`, Accuracy_Log minus the highest bit of its count. -/
def stateBits (log : Nat) (counts : List Int) (i : Nat) : Nat := log - Nat.log2 (stateNext log counts i)

/-- Section 4.1.1: Baseline of state `i`, its count shifted by Number_of_Bits, less the table
size. -/
def stateBase (log : Nat) (counts : List Int) (i : Nat) : Nat :=
  stateNext log counts i * 2 ^ stateBits log counts i - 2 ^ log

/-- Section 4.2.1.2: the weights from two interleaved states, `a` the next to decode, with `p`
bits of the stream left. Each decoded state moves on to its Baseline plus its next
Number_of_Bits bits. When those are more bits than are left, the other state's symbol is the
last weight. At most 255 weights come before the last. -/
def weightsLoop (log : Nat) (counts : List Int) (bytes : List Nat) :
    Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, p, a, b, acc =>
    if p < stateBits log counts a then some (acc ++ [stateSym log counts a, stateSym log counts b])
    else weightsLoop log counts bytes fuel (p - stateBits log counts a) b
      (stateBase log counts a + bitsBelow bytes p (stateBits log counts a)) (acc ++ [stateSym log counts a])

/-- What an FSE-compressed tree description gives. -/
inductive FseWeights where
  /-- The explicit weights, from symbol 0. -/
  | ok (weights : List Nat)
  /-- The description passes the block's bytes. -/
  | cut
  /-- A malformed table description. -/
  | counts
  /-- A stream with no mark bit. -/
  | noMark
  /-- A stream too short for its two states, or holding more than 256 weights. -/
  | corrupt
  deriving DecidableEq, Repr

/-- Section 4.2.1.2: a header byte below 128 gives the size of an FSE-compressed description of
the weights, an FSE table description of Accuracy_Log at most 6 followed by a backward bit
stream of two interleaved states, read first the first state then the second. -/
def fseWeights (bytes : List Nat) (header : Nat) : FseWeights :=
  if bytes.length < header then .cut else
  let data := bytes.take header
  match readCounts 256 6 data with
  | .counts => .counts
  | .cut => .cut
  | .ok log counts used =>
    if (spreadOrder counts).length + (lows counts).length ≠ 2 ^ log then .counts else
    let stream := data.drop used
    match streamTop stream with
    | none => .noMark
    | some top =>
      if top < 2 * log then .corrupt else
      match weightsLoop log counts stream 255 (top - 2 * log) (bitsBelow stream top log)
          (bitsBelow stream (top - log) log) [] with
      | none => .corrupt
      | some ws => .ok ws

/-- A table description of Accuracy_Log 5 (low four bits 0) giving the probabilities 15, 12 and
5 to symbols 0 to 2, so its 32 points are shared: the values 16, 13 and 6, the last in 3 bits. -/
theorem example_counts : countsLoop 256 [0x00, 0xdb, 0x01] 257 4 32 [] = .ok [15, 12, 5] 17 := by decide

/-- A tree description of 5 bytes: the table description above, of 3 bytes, then the stream
`0x00 0x49`, whose mark is bit 6 of its last byte. The two states read 5 bits each from bit 14
down, and the decode gives the weights 2, 1, 1 and 0 before the stream runs out. -/
theorem example_fse_weights : fseWeights [0x00, 0xdb, 0x01, 0x00, 0x49] 5 = .ok [2, 1, 1, 0] := by
  decide +kernel

end zstd_decoder.spec
