/-
RFC 8878 section 3.1.1.3.2 (the sequences bitstream) and section 3.1.1.5 (repeat offsets),
written from the RFC rather than from the Rust: one sequence read from a backward bit stream with
the three table states, and the offset its Offset_Value stands for.
-/
module
public import ZstdDecoder.Spec.Bits
@[expose] public section

namespace zstd_decoder.spec

/-- What one state of a sequence table gives (sections 3.1.1.3.2.1.1 and 4.1): the Baseline and
Number_of_Bits of the state's code, and the state's own Number_of_Bits and the Baseline of the
next state. -/
structure Cell where
  base : Nat
  extra : Nat
  bits : Nat
  next : Nat

/-- One sequence as section 3.1.1.3.2.2 reads it from the bit stream at `p`: Offset_Value, then
Match_Length, then Literals_Length, each its code's Baseline plus its extra bits; then, unless it
is the last sequence, the next Literals_Length, Match_Length and Offset states, each the state's
next Baseline plus its Number_of_Bits. -/
structure SeqRead where
  literals : Nat
  offset : Nat
  length : Nat
  states : Nat × Nat × Nat
  used : Nat

def readSequence (bytes : List Nat) (p : Nat) (ll of ml : Cell) (states : Nat × Nat × Nat)
    (last : Bool) : SeqRead :=
  let ofv := of.base + bitsBelow bytes p of.extra
  let p1 := p - of.extra
  let mlv := ml.base + bitsBelow bytes p1 ml.extra
  let p2 := p1 - ml.extra
  let llv := ll.base + bitsBelow bytes p2 ll.extra
  let p3 := p2 - ll.extra
  if last then ⟨llv, ofv, mlv, states, of.extra + ml.extra + ll.extra⟩
  else
    let ls := ll.next + bitsBelow bytes p3 ll.bits
    let p4 := p3 - ll.bits
    let ms := ml.next + bitsBelow bytes p4 ml.bits
    let p5 := p4 - ml.bits
    let os := of.next + bitsBelow bytes p5 of.bits
    ⟨llv, ofv, mlv, (ls, os, ms), of.extra + ml.extra + ll.extra + ll.bits + ml.bits + of.bits⟩

/-- Section 3.1.1.5: the offset an Offset_Value stands for, given the Literals_Length and the
three repeated offsets, and the repeated offsets after it. Above 3 it is a new offset,
Offset_Value - 3. Otherwise it names a repeated offset, shifted by one when Literals_Length is 0,
the last shift giving Repeated_Offset1 - 1. An offset of 0 is corrupt: `none`. -/
def repeatOffset (ofv ll : Nat) (r : Nat × Nat × Nat) : Option (Nat × (Nat × Nat × Nat)) :=
  if 3 < ofv then some (ofv - 3, (ofv - 3, r.1, r.2.1))
  else
    let chosen : Nat × (Nat × Nat × Nat) :=
      match (if ll = 0 then ofv + 1 else ofv) with
      | 1 => (r.1, r)
      | 2 => (r.2.1, (r.2.1, r.1, r.2.2))
      | 3 => (r.2.2, (r.2.2, r.1, r.2.1))
      | _ => (r.1 - 1, (r.1 - 1, r.1, r.2.1))
    if chosen.1 = 0 then none else some chosen

/-- With repeated offsets 1, 4 and 8: Offset_Value 5 is the new offset 2; Offset_Value 1 after
Literals_Length 0 is Repeated_Offset2; Offset_Value 3 after Literals_Length 0 is
Repeated_Offset1 - 1, here 0, which is corrupt. -/
theorem example_repeat :
    repeatOffset 5 7 (1, 4, 8) = some (2, (2, 1, 4)) ∧
      repeatOffset 1 0 (1, 4, 8) = some (4, (4, 1, 8)) ∧
      repeatOffset 3 0 (1, 4, 8) = none := by decide

end zstd_decoder.spec
