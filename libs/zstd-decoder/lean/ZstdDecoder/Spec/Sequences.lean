/-
RFC 8878 section 3.1.1.3.2 (the sequences bitstream), section 3.1.1.5 (repeat offsets) and
section 3.1.2 (sequence execution), written from the RFC rather than from the Rust: one sequence
read from a backward bit stream with the three table states, the offset its Offset_Value stands
for, its execution on the output, and a block's sequences in turn.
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

/-- Section 3.1.2: a match of `n` bytes at offset `off`, one byte at a time, so that it may copy
bytes it has just written. -/
def copyMatch (out : List Nat) (off : Nat) : Nat → List Nat
  | 0 => out
  | n + 1 => copyMatch (out ++ [out.getD (out.length - off) 0]) off n

/-- Section 3.1.2: one sequence executed on the frame's output so far, `lits` the literals not
yet copied: Literals_Length literals, then the match. `none` when it needs more literals than
are left or its offset reaches before the frame's first byte. -/
def execSequence (out lits : List Nat) (ll off ml : Nat) : Option (List Nat × List Nat) :=
  if lits.length < ll then none
  else if out.length + ll < off then none
  else some (copyMatch (out ++ lits.take ll) off ml, lits.drop ll)

/-- Section 3.1.1.3.2.2 and section 3.1.2: where sequence decoding stands. `p` is the bit
position the backward stream is read below, `states` the three FSE states (Literals_Length,
Offset, Match_Length), `history` the repeated offsets, `out` the frame's output so far, `lits`
the block's literals not yet copied. -/
structure SeqState where
  p : Nat
  states : Nat × Nat × Nat
  history : Nat × Nat × Nat
  out : List Nat
  lits : List Nat
deriving DecidableEq

/-- One sequence: read it below `p` (section 3.1.1.3.2.2), resolve its offset (section 3.1.1.5)
and execute it (section 3.1.2). `none` when it would read below the stream's first bit at
`start`, when its offset is 0 or reaches before the frame, when it needs more literals than are
left, or when the block's output would pass `cap` bytes (section 3.1.1.2.4: a block decodes to
at most `Block_Maximum_Size` bytes, and a frame to at most its `Frame_Content_Size`). -/
def seqStep (bytes : List Nat) (start cap : Nat) (L O M : Nat → Cell) (last : Bool)
    (s : SeqState) : Option SeqState :=
  let R := readSequence bytes s.p (L s.states.1) (O s.states.2.1) (M s.states.2.2) s.states last
  if s.p < start + R.used then none
  else
    match repeatOffset R.offset R.literals s.history with
    | none => none
    | some (off, h) =>
      match execSequence s.out s.lits R.literals off R.length with
      | none => none
      | some (out, lits) =>
        if cap < out.length + lits.length then none
        else some ⟨s.p - R.used, R.states, h, out, lits⟩

/-- `n` sequences in turn; the last one reads no state update (section 3.1.1.3.2.2). -/
def seqRun (bytes : List Nat) (start cap : Nat) (L O M : Nat → Cell) : Nat → SeqState → Option SeqState
  | 0, s => some s
  | n + 1, s =>
    match seqStep bytes start cap L O M (decide (n = 0)) s with
    | none => none
    | some s' => seqRun bytes start cap L O M n s'


/-- One last sequence read below bit 8 of the byte 0: Literals_Length 2, Offset_Value 2 (one
extra bit, 0), Match_Length 3. After Literals_Length 2, Offset_Value 2 is Repeated_Offset2, 4: the
literals 7, 9 and then 3 bytes from 4 back, one bit used. -/
theorem example_run :
    seqRun [0] 0 100 (fun _ => ⟨2, 0, 0, 0⟩) (fun _ => ⟨2, 1, 0, 0⟩) (fun _ => ⟨3, 0, 0, 0⟩) 1
        ⟨8, (0, 0, 0), (1, 4, 8), [1, 2, 3], [7, 9]⟩ =
      some ⟨7, (0, 0, 0), (4, 1, 8), [1, 2, 3, 7, 9, 2, 3, 7], []⟩ := by decide

/-- Section 3.1.1.3.2.2: a block's sequences. The bitstream at `start..top` first gives the
initial Literals_Length, Offset and Match_Length states, `logs` bits each (as state numbers
from `F`, where each table's states are numbered), then the `count` sequences; it must end exactly
at `start`. Section 3.1.2: the literals left after the last sequence follow it, and the block
decodes to at most `cap` bytes of the frame's output. The result is the output and the repeated
offsets. -/
def execBlock (bytes : List Nat) (start top cap : Nat) (L O M : Nat → Cell) (F logs : Nat × Nat × Nat)
    (count : Nat) (history : Nat × Nat × Nat) (out lits : List Nat) :
    Option (List Nat × (Nat × Nat × Nat)) :=
  let p1 := top - logs.1
  let p2 := p1 - logs.2.1
  let p3 := p2 - logs.2.2
  if top < start + logs.1 + logs.2.1 + logs.2.2 then none
  else
    let states := (F.1 + bitsBelow bytes top logs.1, F.2.1 + bitsBelow bytes p1 logs.2.1,
      F.2.2 + bitsBelow bytes p2 logs.2.2)
    match seqRun bytes start cap L O M count ⟨p3, states, history, out, lits⟩ with
    | none => none
    | some X =>
      if X.p = start ∧ X.out.length + X.lits.length ≤ cap then some (X.out ++ X.lits, X.history)
      else none

/-- With no sequence bits and no sequences, a block is its literals; a stream left unread is
refused. -/
theorem example_block :
    execBlock [0] 8 8 10 (fun _ => ⟨0, 0, 0, 0⟩) (fun _ => ⟨0, 0, 0, 0⟩) (fun _ => ⟨0, 0, 0, 0⟩)
        (0, 0, 0) (0, 0, 0) 0 (1, 4, 8) [1, 2] [3] = some ([1, 2, 3], (1, 4, 8)) ∧
      execBlock [0] 0 8 100 (fun _ => ⟨2, 0, 0, 0⟩) (fun _ => ⟨2, 1, 0, 0⟩) (fun _ => ⟨3, 0, 0, 0⟩)
        (0, 0, 0) (0, 0, 0) 1 (1, 4, 8) [1, 2, 3] [7, 9] = none := by decide

end zstd_decoder.spec
