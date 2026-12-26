/-
RFC 8878 section 3.1.1.3.2, written from the RFC rather than from the Rust: a block's
Sequences_Section. Number_of_Sequences (section 3.1.1.3.2.1), the Symbol_Compression_Modes byte,
the three tables by their modes, with Repeat_Mode taking the previous block's (section
3.1.1.3.2.1), and the bitstream to the block's end (section 3.1.1.3.2.2), executed as
`execBlock` does.
-/
module
public import ZstdDecoder.Spec.Sequences
public import ZstdDecoder.Spec.FseWeights
public import ZstdDecoder.Spec.SeqCodes
@[expose] public section

namespace zstd_decoder.spec

/-- Section 3.1.1.3.2.1: Number_of_Sequences, from one to three bytes, and the bytes it takes. -/
def seqCount : List Nat → Option (Nat × Nat)
  | [] => none
  | b :: rest =>
    if b < 128 then some (b, 1)
    else if b < 255 then
      match rest with
      | [] => none
      | c :: _ => some ((b - 128) * 256 + c, 2)
    else
      match rest with
      | c :: d :: _ => some (c + 256 * d + 0x7F00, 3)
      | _ => none

/-- One byte below 128; two bytes from 128; three from 255, the last two little-endian plus
0x7F00. -/
theorem example_count :
    seqCount [5] = some (5, 1) ∧ seqCount [0x81, 2] = some (258, 2) ∧
      seqCount [255, 1, 0] = some (32513, 3) ∧ seqCount [0x81] = none := by decide

/-- Section 4.1.1 with section 3.1.1.3.2.1.1: state `i` of the decoding table of a distribution
of `codes`: its code's Baseline and extra bits, and the state's Number_of_Bits and Baseline. -/
def fseCell (codes : List (Nat × Nat)) (log : Nat) (counts : List Int) (i : Nat) : Cell :=
  let c := codes.getD (stateSym log counts i) (0, 0)
  ⟨c.1, c.2, stateBits log counts i, stateBase log counts i⟩

instance (log : Nat) (counts : List Int) : Decidable (Fills log counts) :=
  inferInstanceAs (Decidable (_ = _))

/-- Section 3.1.1.3.2.1: the decoding table of one sequence code: its Accuracy_Log and the cell
of each of its `2^log` states. -/
structure SeqTable where
  log : Nat
  cell : Nat → Cell

/-- One kind of sequence code (section 3.1.1.3.2.1.1): Baseline and Number_of_Bits by code, the
predefined distribution and its Accuracy_Log (section 3.1.1.3.2.2), and the largest
Accuracy_Log a block may give (section 3.1.1.3.2.1: 9 for lengths, 8 for offsets). -/
structure CodeKind where
  codes : List (Nat × Nat)
  log : Nat
  counts : List Int
  maxLog : Nat

def literalLengthKind : CodeKind := ⟨literalLengthCodes, 6, literalLengthDefault, 9⟩
def offsetKind : CodeKind := ⟨offsetCodes, 5, offsetDefault, 8⟩
def matchLengthKind : CodeKind := ⟨matchLengthCodes, 6, matchLengthDefault, 9⟩

/-- The table of a distribution (section 4.1.1): each state's code, its Number_of_Bits and Baseline. -/
def fseTable (k : CodeKind) (log : Nat) (counts : List Int) : SeqTable := ⟨log, fseCell k.codes log counts⟩

/-- Section 3.1.1.3.2.1: a table by its two-bit mode, from `bytes`, with `prev` the table of
the same kind that the previous block with sequences used; the table and the bytes after it.
Predefined_Mode (0) is the predefined distribution. RLE_Mode (1) is one byte, a code, every state
giving it with no state bits. FSE_Compressed_Mode (2) is a distribution (section 4.1.1), which must
fill its table. Repeat_Mode (3) is the previous table, `none` when there is none. -/
def readTable (k : CodeKind) (mode : Nat) (prev : Option SeqTable) (bytes : List Nat) :
    Option (SeqTable × List Nat) :=
  match mode with
  | 0 => some (fseTable k k.log k.counts, bytes)
  | 1 => match bytes with
    | [] => none
    | b :: rest =>
      if b < k.codes.length then
        some (⟨0, fun _ => ⟨(k.codes.getD b (0, 0)).1, (k.codes.getD b (0, 0)).2, 0, 0⟩⟩, rest)
      else none
  | 2 => match readCounts k.codes.length k.maxLog bytes with
    | .ok log counts used => if Fills log counts then some (fseTable k log counts, bytes.drop used) else none
    | _ => none
  | _ => prev.map (·, bytes)

/-- The tables of the last block with sequences, for Repeat_Mode. -/
structure Repeats where
  literals : Option SeqTable
  offsets : Option SeqTable
  lengths : Option SeqTable

/-- Section 3.1.1.3.2: a block's Sequences_Section, `bytes` the block after its literals, `out` the
frame's output so far, `lits` the block's literals and `history` the repeated offsets. It gives the
output with the block, the repeated offsets and the tables for the next block.

Number_of_Sequences comes first (section 3.1.1.3.2.1). With none, the section ends there and the
block is its literals. Otherwise the Symbol_Compression_Modes byte follows, Literals_Lengths_Mode in
bits 7-6, Offsets_Mode in bits 5-4, Match_Lengths_Mode in bits 3-2 and bits 1-0 reserved, which must
be 0; then the three tables in that order, and the bitstream to the block's end (section
3.1.1.3.2.2), read from its last set bit. -/
def sequencesSection (prev : Repeats) (bytes : List Nat) (cap : Nat) (history : Nat × Nat × Nat)
    (out lits : List Nat) : Option (List Nat × (Nat × Nat × Nat) × Repeats) :=
  match seqCount bytes with
  | none => none
  | some (count, k) =>
    if count = 0 then
      if bytes.length = k ∧ out.length + lits.length ≤ cap then some (out ++ lits, history, prev)
      else none
    else match bytes.drop k with
    | [] => none
    | m :: rest =>
      if m % 4 ≠ 0 then none
      else match readTable literalLengthKind (m / 64 % 4) prev.literals rest with
      | none => none
      | some (L, r1) =>
        match readTable offsetKind (m / 16 % 4) prev.offsets r1 with
        | none => none
        | some (O, r2) =>
          match readTable matchLengthKind (m / 4 % 4) prev.lengths r2 with
          | none => none
          | some (M, r3) =>
            match streamTop r3 with
            | none => none
            | some t =>
              (execBlock r3 0 t cap L.cell O.cell M.cell (0, 0, 0) (L.log, O.log, M.log) count history
                out lits).map fun r => (r.1, r.2, ⟨some L, some O, some M⟩)

/-- A section of no sequences is its literals. -/
theorem example_section :
    (sequencesSection ⟨none, none, none⟩ [0] 10 (1, 4, 8) [5] [6, 7]).map (·.1) = some [5, 6, 7] := by
  decide

end zstd_decoder.spec
