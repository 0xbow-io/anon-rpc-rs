/-
RFC 8878 section 3.1.1, written from the RFC rather than from the Rust: a frame's blocks
(section 3.1.1.2), a compressed block's Literals_Section (section 3.1.1.3.1) followed by its
Sequences_Section (`sequencesSection`, section 3.1.1.3.2), and the whole frame: the header
(`verdict`, section 3.1.1.1), the blocks up to the last, and the Content_Checksum.

`decodeFrame input room` decodes a frame whose output may take at most `room` bytes, the room
the caller gives; a frame that declares a Frame_Content_Size decodes to exactly that many bytes.
Beyond the RFC's own refusals, the decoder refuses, and the spec with it:
- a nonzero Dictionary_ID and an 8-byte Frame_Content_Size of 2^64-2 or more (`verdict`);
- a frame whose output would pass `room` (here, and as `cap` in `sequencesSection`);
- a Huffman tree with fewer than two symbols of weight 1 (`weights`, the reference decoder's
  rule), and four streams for fewer than 6 literals (`decodeFour`, as `HUF_decompress4X`);
- bytes left in a block after a Sequences_Section of no sequences (`sequencesSection`).
The decoder reads the 4-byte Content_Checksum and does not check it, so the spec takes the bytes
and ignores their value. `decode` adds the refusals of its interface (a frame past
`usize::MAX / 8` bytes, a window past the caller's limit, and output room it cannot allocate),
which the theorems about it state.
-/
module
public import ZstdDecoder.Spec.Frame
public import ZstdDecoder.Spec.Literals
public import ZstdDecoder.Spec.Section
@[expose] public section

namespace zstd_decoder.spec

/-- A Huffman table, by every symbol's weight and Max_Number_of_Bits (section 4.2.1). -/
structure HuffTable where
  full : List Nat
  maxBits : Nat
deriving DecidableEq

/-- Section 4.2.1.1: a Huffman_Tree_Description's explicit weights and the bytes it takes. A
header byte of 128 or more gives `header - 127` weights directly, two to a byte; one below 128
is the size of an FSE-compressed description (section 4.2.1.2). -/
def treeDescription : List Nat → Option (List Nat × Nat)
  | [] => none
  | hd :: rest =>
    if 128 ≤ hd then
      if rest.length < (hd - 127 + 1) / 2 then none
      else some (directWeights (hd - 127) (rest.take ((hd - 127 + 1) / 2)), 1 + (hd - 127 + 1) / 2)
    else match fseWeights rest hd with
      | .ok ws => some (ws, 1 + hd)
      | _ => none

/-- Section 3.1.1.3.1.1: the Raw or RLE literals header, Size_Format in bits 3-2 of its first
byte: `x0` is one byte with Regenerated_Size in its top 5 bits, `01` two bytes and `11` three,
with Regenerated_Size in all their bits above the first 4. The header's size and
Regenerated_Size. -/
def plainHeader (bytes : List Nat) : Option (Nat × Nat) :=
  let format := bytes.getD 0 0 / 4 % 4
  let n := if format % 2 = 0 then 1 else if format = 1 then 2 else 3
  if bytes.length < n then none
  else some (n, field bytes 0 n / (if format % 2 = 0 then 8 else 16))

/-- Section 3.1.1.3.1.1: the Compressed or Treeless literals header. Size_Format `00` and `01`
are three bytes with Regenerated_Size and Compressed_Size of 10 bits each, `10` four bytes of 14
bits each and `11` five bytes of 18 bits each, both sizes above the header's first 4 bits.
The header's size, Regenerated_Size and Compressed_Size. -/
def huffmanHeader (bytes : List Nat) : Option (Nat × Nat × Nat) :=
  let format := bytes.getD 0 0 / 4 % 4
  let n := if format < 2 then 3 else if format = 2 then 4 else 5
  let bits := if format < 2 then 10 else if format = 2 then 14 else 18
  if bytes.length < n then none
  else
    let sizes := field bytes 0 n / 16
    some (n, sizes % 2 ^ bits, sizes / 2 ^ bits % 2 ^ bits)

/-- Section 3.1.1.3.1: the Huffman-coded streams of `size` literals. Size_Format `00` is one
stream; the others are four, after a Jump_Table of three 2-byte stream sizes, the fourth stream
taking the rest. -/
def huffmanStreams (T : HuffTable) (oneStream : Bool) (streams : List Nat) (size : Nat) :
    Option (List Nat) :=
  if oneStream then
    match decodeStream T.full T.maxBits streams size with
    | .ok l => some l
    | _ => none
  else if streams.length < 6 then none
  else
    let s1 := field streams 0 2
    let s2 := field streams 2 2
    let s3 := field streams 4 2
    let body := streams.drop 6
    if body.length < s1 + s2 + s3 then none
    else
      match decodeFour T.full T.maxBits [body.take s1, (body.drop s1).take s2,
          (body.drop (s1 + s2)).take s3, body.drop (s1 + s2 + s3)] size with
      | .ok l => some l
      | _ => none

/-- Section 3.1.1.3.1: a block's Literals_Section, `prev` the Huffman table the last
Compressed_Literals_Block of the frame described, `blockMax` the frame's Block_Maximum_Size. It
gives the literals, the bytes after the section and the table for the next blocks.
Literals_Block_Type is the first byte's low 2 bits: Raw (0) is Regenerated_Size bytes, RLE (1)
one byte repeated, Compressed (2) a Huffman_Tree_Description and the streams, which together
take Compressed_Size bytes, and Treeless (3) the streams alone, decoded with `prev`. A section of
more literals than Block_Maximum_Size is corrupt. -/
def literalsSection (prev : Option HuffTable) (blockMax : Nat) (bytes : List Nat) :
    Option (List Nat × List Nat × Option HuffTable) :=
  match bytes with
  | [] => none
  | b0 :: _ =>
    if b0 % 4 < 2 then
      match plainHeader bytes with
      | none => none
      | some (n, size) =>
        if blockMax < size then none
        else
          let rest := bytes.drop n
          if b0 % 4 = 0 then
            if rest.length < size then none else some (rest.take size, rest.drop size, prev)
          else match rest with
            | [] => none
            | x :: r => some (List.replicate size x, r, prev)
    else
      match huffmanHeader bytes with
      | none => none
      | some (n, size, compressed) =>
        if blockMax < size then none
        else
          let rest := bytes.drop n
          if rest.length < compressed then none
          else
            let c := rest.take compressed
            let table : Option (HuffTable × List Nat) :=
              if b0 % 4 = 2 then
                match treeDescription c with
                | none => none
                | some (ws, used) =>
                  match weights ws with
                  | .tree full B => some (⟨full, B⟩, c.drop used)
                  | _ => none
              else prev.map (·, c)
            match table with
            | none => none
            | some (T, streams) =>
              (huffmanStreams T (b0 / 4 % 4 = 0) streams size).map
                fun l => (l, rest.drop compressed, some T)

/-- Where a frame's decoding stands between blocks: the output so far, the Huffman table for
Treeless literals, the sequence tables for Repeat_Mode and the repeated offsets. -/
structure Blocks where
  out : List Nat
  huffman : Option HuffTable
  repeats : Repeats
  history : Nat × Nat × Nat

/-- Section 3.1.1.3: a Compressed_Block's content, its Literals_Section then its
Sequences_Section; the block decodes to at most Block_Maximum_Size bytes (section 3.1.1.2.4) and
the frame to at most `room`. -/
def compressedBlock (st : Blocks) (blockMax room : Nat) (content : List Nat) : Option Blocks :=
  match literalsSection st.huffman blockMax content with
  | none => none
  | some (lits, rest, T) =>
    (sequencesSection st.repeats rest (min room (st.out.length + blockMax)) st.history st.out lits).map
      fun r => ⟨r.1, T, r.2.2, r.2.1⟩

/-- Section 3.1.1.2: one block from `bytes`. The 3-byte little-endian Block_Header holds
Last_Block in bit 0, Block_Type in bits 2-1 and Block_Size above; Block_Size is at most
Block_Maximum_Size. A Raw_Block's content is Block_Size bytes, copied; an RLE_Block's one byte,
repeated Block_Size times; a Compressed_Block's Block_Size bytes, decoded; type 3 is reserved.
The state after it, whether it was the last, and the bytes it took. -/
def blockStep (st : Blocks) (blockMax room : Nat) (bytes : List Nat) : Option (Blocks × Bool × Nat) :=
  if bytes.length < 3 then none
  else
    let header := field bytes 0 3
    let size := header / 8
    let last := header % 2 = 1
    let rest := bytes.drop 3
    if blockMax < size then none
    else match header / 2 % 4 with
      | 0 =>
        if rest.length < size ∨ room < st.out.length + size then none
        else some ({ st with out := st.out ++ rest.take size }, last, 3 + size)
      | 1 =>
        match rest with
        | [] => none
        | x :: _ =>
          if room < st.out.length + size then none
          else some ({ st with out := st.out ++ List.replicate size x }, last, 4)
      | 2 =>
        if rest.length < size then none
        else (compressedBlock st blockMax room (rest.take size)).map (·, last, 3 + size)
      | _ => none

/-- The blocks from `bytes` to the one marked last: the state after it and the bytes they took.
Each block takes 3 bytes or more, so `fuel` of `bytes.length` blocks is enough. -/
def blocks (blockMax room : Nat) : Nat → Blocks → List Nat → Option (Blocks × Nat)
  | 0, _, _ => none
  | fuel + 1, st, bytes =>
    match blockStep st blockMax room bytes with
    | none => none
    | some (st', last, used) =>
      if last then some (st', used)
      else (blocks blockMax room fuel st' (bytes.drop used)).map fun r => (r.1, used + r.2)

/-- The state at a frame's start: no output, no tables, and the repeated offsets 1, 4 and 8
(section 3.1.2.5). -/
def frameStart : Blocks := ⟨[], none, ⟨none, none, none⟩, (1, 4, 8)⟩

/-- Section 3.1.1: a frame from the start of `input` whose output takes at most `room` bytes:
its Window_Size, its output and the bytes it takes. The header (section 3.1.1.1) gives
Window_Size and Block_Maximum_Size, the smaller of Window_Size and 128 KiB (section 3.1.1.2.4);
the blocks follow, then the 4-byte Content_Checksum when the header's flag is set, taken and not
checked. A declared Frame_Content_Size bounds the output and must equal it. -/
def decodeFrame (input : List Nat) (room : Nat) : Option (Nat × List Nat × Nat) :=
  match verdict input with
  | .header window content checksum size =>
    if ∃ c, content = some c ∧ room < c then none
    else
      match blocks (min window 131072) (content.getD room) input.length frameStart (input.drop size) with
      | none => none
      | some (st, used) =>
        let taken := size + used + (if checksum then 4 else 0)
        if input.length < taken then none
        else if ∃ c, content = some c ∧ st.out.length ≠ c then none
        else some (window, st.out, taken)
  | _ => none

/-- A frame of one Raw_Block: a single segment declaring 3 bytes, the last block raw with the
bytes 1, 2 and 3, then a byte past the frame. -/
theorem example_raw :
    decodeFrame [0x28, 0xb5, 0x2f, 0xfd, 0x20, 3, 25, 0, 0, 1, 2, 3, 9] 3 = some (3, [1, 2, 3], 12) ∧
      decodeFrame [0x28, 0xb5, 0x2f, 0xfd, 0x20, 3, 25, 0, 0, 1, 2, 3, 9] 2 = none := by
  decide

/-- A frame of an RLE_Block and then a Compressed_Block of RLE literals and no sequences, with
the Content_Checksum after them: 2 bytes of 7, then 3 of 5. -/
theorem example_rle :
    decodeFrame [0x28, 0xb5, 0x2f, 0xfd, 0x24, 5, 0x12, 0, 0, 7, 0x1d, 0, 0, 0x19, 5, 0,
      1, 2, 3, 4] 5 = some (5, [7, 7, 5, 5, 5], 20) := by
  decide

end zstd_decoder.spec
