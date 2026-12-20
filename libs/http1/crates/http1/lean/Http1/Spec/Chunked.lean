/-
The chunked transfer coding (RFC 9112 7.1) that the client accepts, as a byte automaton over
naturals, and the grammar it recognizes.

RFC 9112 7.1 writes a chunked body as chunks, each a chunk-size line (hex digits, optional
extensions, CRLF), that many data octets and a CRLF, then a last chunk of size zero, a trailer
section of field lines and a final CRLF. The subset accepted here, with the client's caps:

* a chunk-size line is 1 to 16 hex digits of either case, then optionally a tail that starts with
  `;`, a space, a tab or a CR and holds no LF, then an LF; with its LF it is at most 4096 octets.
  Extensions are ignored (7.1.1 lets a recipient ignore them) and their syntax is not checked;
* a line ends at an LF with or without a CR before it (RFC 9112 2.2 lets a recipient take a bare
  LF as a line terminator);
* after the last chunk, the trailer section is the lines up to the first that holds only CRs, all
  of them ignored, at most 16384 octets in all.

`step` is that automaton, one octet at a time, and `feed` runs it over a list of octets until the
body ends. The examples at the end are bodies from the grammar above with the data they carry.
-/
import Aeneas
import CtHex.Proofs.Digit

namespace Http1.Chunked

/-- The most octets of one chunk-size line, its LF included. -/
def lineMax : Nat := 4096

/-- The most octets of the trailer section, its last line included. -/
def trailerMax : Nat := 16384

/-- The most hex digits of a chunk size: every `u64`. -/
def digitsMax : Nat := 16

/-- A hex digit's value, of either case. -/
def hex (b : Nat) : Option Nat := ct_hex.hexValue true b

/-- Where the decoder is in the body. -/
inductive Phase where
  /-- In a chunk-size line: the size so far, its digit count, and whether the digits ended. -/
  | size (value digits : Nat) (tail : Bool)
  /-- In a chunk's data, with this many octets left (at least one). -/
  | data (left : Nat)
  /-- After a chunk's data, before its line end; `cr` once a CR arrived. -/
  | dataEnd (cr : Bool)
  /-- In the trailer section; `blank` while the line so far holds only CRs. -/
  | trailer (blank : Bool)
  /-- After the body's last octet. -/
  | done
  deriving DecidableEq

/-- The decoder's state: the phase, the octets of the size line so far and of the trailer
section so far. -/
structure St where
  phase : Phase
  line : Nat
  trailer : Nat
  deriving DecidableEq

/-- Before the first chunk. -/
def init : St := ⟨.size 0 0 false, 0, 0⟩

/-- One octet of a chunk-size line. -/
def sizeByte (value digits : Nat) (tail : Bool) (line b : Nat) : Option (Phase × Nat) :=
  if lineMax < line + 1 then none
  else if b = 10 then
    if digits = 0 then none
    else some (if value = 0 then .trailer true else .data value, 0)
  else if tail ∨ b = 13 then some (.size value digits true, line + 1)
  else if (b = 59 ∨ b = 32 ∨ b = 9) ∧ 0 < digits then some (.size value digits true, line + 1)
  else match hex b with
    | none => none
    | some x => if digitsMax ≤ digits then none
      else some (.size (16 * value + x) (digits + 1) false, line + 1)

/-- One octet of the trailer section. -/
def trailerByte (blank : Bool) (b : Nat) : Phase :=
  if b ≠ 10 then .trailer (blank ∧ b = 13)
  else if blank then .done
  else .trailer true

/-- One octet: the next state and the data octets it gives, or `none` where the body can't go
on. -/
def step (s : St) (b : Nat) : Option (St × List Nat) :=
  match s.phase with
  | .size value digits tail =>
    (sizeByte value digits tail s.line b).map fun (p, l) => (⟨p, l, s.trailer⟩, [])
  | .data left => some (⟨if left = 1 then .dataEnd false else .data (left - 1), s.line, s.trailer⟩, [b])
  | .dataEnd false =>
    if b = 13 then some (⟨.dataEnd true, s.line, s.trailer⟩, [])
    else if b = 10 then some (⟨.size 0 0 false, s.line, s.trailer⟩, [])
    else none
  | .dataEnd true =>
    if b = 10 then some (⟨.size 0 0 false, s.line, s.trailer⟩, []) else none
  | .trailer blank =>
    if trailerMax < s.trailer + 1 then none
    else some (⟨trailerByte blank b, s.line, s.trailer + 1⟩, [])
  | .done => none

/-- The octets fed in order, stopping after the body's last: the state, the data octets and how
many octets were taken, or `none` at an octet the body can't take. -/
def feed : St → List Nat → Option (St × List Nat × Nat)
  | s, [] => some (s, [], 0)
  | s, b :: bs =>
    if s.phase = .done then some (s, [], 0)
    else match step s b with
      | none => none
      | some (s', o) => (feed s' bs).map fun (t, o', n) => (t, o ++ o', n + 1)

theorem feed_nil (s : St) : feed s [] = some (s, [], 0) := by simp [feed]

theorem feed_done (s : St) (bs : List Nat) (h : s.phase = .done) : feed s bs = some (s, [], 0) := by
  cases bs <;> simp [feed, h]

theorem feed_cons (s : St) (b : Nat) (bs : List Nat) (h : s.phase ≠ .done) :
    feed s (b :: bs) = match step s b with
      | none => none
      | some (s', o) => (feed s' bs).map fun (t, o', n) => (t, o ++ o', n + 1) := by
  simp [feed, h]

/-- `k` octets of chunk data, at most what is left of the chunk, pass to the output as they are. -/
theorem feed_data (k left l t : Nat) (bs : List Nat) (hk : 0 < k) (hl : k ≤ left)
    (hb : k ≤ bs.length) :
    feed ⟨.data left, l, t⟩ bs =
      (feed ⟨if k = left then .dataEnd false else .data (left - k), l, t⟩ (bs.drop k)).map
        fun (s, o, n) => (s, bs.take k ++ o, n + k) := by
  induction k generalizing left bs with
  | zero => omega
  | succ k ih =>
    match bs with
    | [] => simp at hb
    | b :: bs =>
      rw [feed_cons _ _ _ (by simp)]
      simp only [step]
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · by_cases h1 : left = 1 <;> simp [h1]
      · have h1 : left ≠ 1 := by omega
        simp only [h1, ite_false]
        rw [ih (left - 1) bs hk' (by omega) (by simp at hb; omega)]
        have e1 : (k = left - 1) = (k + 1 = left) := by apply propext; omega
        have e2 : left - 1 - k = left - (k + 1) := by omega
        simp [Option.map_map, Function.comp_def, e1, e2, Nat.add_assoc]

/-- The octets of an ASCII string. -/
def ascii (t : String) : List Nat := t.toList.map Char.toNat

/-- Two chunks, the last chunk and an empty trailer section: the data is the chunks' octets. -/
example : feed init (ascii "4\r\nWiki\r\n5\r\npedia\r\n0\r\n\r\n") =
    some (⟨.done, 0, 2⟩, ascii "Wikipedia", 24) := by decide

/-- Extensions after the size and trailer fields are read past; octets after the body are left. -/
example : feed init (ascii "3;a=b\r\nabc\n0 ;x\r\nT: 1\r\n\r\nNEXT") =
    some (⟨.done, 0, 8⟩, ascii "abc", 25) := by decide

/-- A size line without digits, or with a byte that is no hex digit, is no body. -/
example : feed init (ascii "\r\n") = none := by decide
example : feed init (ascii "1x\r\n") = none := by decide

end Http1.Chunked
