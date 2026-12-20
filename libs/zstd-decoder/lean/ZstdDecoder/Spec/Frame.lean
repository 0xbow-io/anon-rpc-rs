/-
RFC 8878 section 3.1.1.1's frame header, written from the RFC rather than from the Rust: the magic
number, the Frame_Header_Descriptor, and the Window_Descriptor, Dictionary_ID and
Frame_Content_Size fields, whose sizes the descriptor gives. `verdict` reads the start of a frame
as the decoder does. Beyond the RFC's own refusals (a wrong magic number, a set reserved bit, too
few bytes), it refuses a nonzero dictionary ID, which the decoder doesn't support, and an 8-byte
content size of 2^64-2 or 2^64-1, which the zstd format 0.4.8 reserves.
-/
module
@[expose] public section

namespace zstd_decoder.spec

/-- The magic number 0xFD2FB528, in the little-endian order of the frame's first 4 bytes. -/
def magic : List Nat := [0x28, 0xb5, 0x2f, 0xfd]

/-- The value of little-endian bytes: section 3.1.1 stores every field little-endian. -/
def le : List Nat → Nat
  | [] => 0
  | b :: l => b + 256 * le l

/-- The `n`-byte little-endian field at offset `offset`. -/
def field (bytes : List Nat) (offset n : Nat) : Nat := le ((bytes.drop offset).take n)

/-- Bit `i` of the byte `d`, bit 0 the lowest. -/
def bit (d i : Nat) : Bool := d / 2 ^ i % 2 = 1

/-- Section 3.1.1.1.1: bit 5 of the descriptor, Single_Segment_Flag. -/
def singleSegment (d : Nat) : Bool := bit d 5

/-- Section 3.1.1.1.1: bit 3 of the descriptor, the reserved bit, which must be 0. -/
def reserved (d : Nat) : Bool := bit d 3

/-- Section 3.1.1.1.1: bit 2 of the descriptor, Content_Checksum_Flag. -/
def checksum (d : Nat) : Bool := bit d 2

/-- Section 3.1.1.1.2: a Window_Descriptor byte follows the descriptor unless the frame is a single
segment. -/
def windowDescriptorSize (d : Nat) : Nat := if singleSegment d then 0 else 1

/-- Section 3.1.1.1.1: Dictionary_ID_Flag, bits 1 and 0, gives the Dictionary_ID field 0, 1, 2 or 4
bytes. -/
def dictionaryIdSize (d : Nat) : Nat :=
  match d % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

/-- Section 3.1.1.1.1: Frame_Content_Size_Flag, bits 7 and 6, gives the Frame_Content_Size field
0 bytes (1 for a single segment), 2, 4 or 8. -/
def contentSizeSize (d : Nat) : Nat :=
  match d / 64 with
  | 0 => if singleSegment d then 1 else 0
  | 1 => 2
  | 2 => 4
  | _ => 8

/-- Section 3.1.1.1.2: Window_Size from the Window_Descriptor's exponent (its top 5 bits) and
mantissa (its low 3). -/
def windowSize (w : Nat) : Nat :=
  let windowBase := 2 ^ (10 + w / 8)
  windowBase + windowBase / 8 * (w % 8)

/-- Section 3.1.1.1.4: a 2-byte Frame_Content_Size is offset by 256. -/
def contentSize (d value : Nat) : Nat := if contentSizeSize d = 2 then value + 256 else value

/-- What the decoder makes of a frame's first bytes: a header with its window size, its content
size when the frame declares one, its checksum flag, and the bytes the header takes (magic number
included), or the first fault, in the order the fields come. -/
inductive Verdict where
  | header (window : Nat) (content : Option Nat) (checksum : Bool) (size : Nat)
  | short
  | notZstd
  | reservedBit
  | dictionary
  | reservedContent
  deriving DecidableEq

/-- The decoder's verdict on the bytes `b`, which run from the start of a frame. -/
def verdict (b : List Nat) : Verdict :=
  if b.length < 4 then .short
  else if b.take 4 ≠ magic then .notZstd
  else if b.length < 5 then .short
  else
    let d := b.getD 4 0
    if reserved d then .reservedBit
    else
      let dictionaryAt := 5 + windowDescriptorSize d
      let contentAt := dictionaryAt + dictionaryIdSize d
      let size := contentAt + contentSizeSize d
      if b.length < contentAt then .short
      else if field b dictionaryAt (dictionaryIdSize d) ≠ 0 then .dictionary
      else if b.length < size then .short
      else
        let content := contentSize d (field b contentAt (contentSizeSize d))
        if contentSizeSize d = 8 ∧ 2 ^ 64 - 2 ≤ content then .reservedContent
        else
          .header (if singleSegment d then content else windowSize (b.getD 5 0))
            (if contentSizeSize d = 0 then none else some content) (checksum d) size

end zstd_decoder.spec
