/-
The zlib and gzip framing against RFC 1950 and RFC 1952, and the decoder's run over a member. `Ph`
relates the decoder in each phase (the header, the blocks, the trailer) to the specification's
member cut at that phase; `HdrM` says, mode by mode, what the specification has left of the header.
`hdr_step` says each step in the header keeps the relation and lowers the measure, waits for input
where the specification stops for input, or stops where the specification stops. `trailer_sim`
does the same for the trailer, `stream_run_spec` for a whole run with both checksums.
`inflate_fed` says each call of `inflate` on a decoder from `Inflate::new` agrees with the
specification over the whole stream, whatever the split of the input, the room per call and the
bytes the caller drops from the front of its buffer down to the last window, and
`decompress_spec` says `decompress` returns what the specification's `decompress` does. The one size
premise is that the stream fits a slice, at most `isize::MAX` bytes, from which `isize_le` and
`I.size + 16 ≤ Usize.max` follow.
-/

import Inflate.Proofs.Fast
import Inflate.Proofs.Adler32Kernel
import Inflate.Proofs.Crc32Kernel

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The spec only appends to its output

A spec computation leaves the bytes written before it in place: `Mono`. The decoder's checksum
covers bytes as it writes them, so the relation needs the spec's output to only grow. -/

/-- `b` extends `a`. -/
def Ext (a b : ByteArray) : Prop := a.size ≤ b.size ∧ ∀ i < a.size, b.get! i = a.get! i

theorem ext_refl (a : ByteArray) : Ext a a := ⟨le_refl _, fun _ _ => rfl⟩

theorem ext_trans {a b c : ByteArray} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (by have := h1.1; omega), h1.2 i hi]⟩

theorem ext_push (a : ByteArray) (b : UInt8) : Ext a (a.push b) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hi' : i < a.data.size := hi
  show (a.data.push b)[i]! = a.data[i]!
  rw [getElem!_pos (a.data.push b) i (by simp; omega), getElem!_pos a.data i hi',
    Array.getElem_push_lt hi']

def outOf {α : Type} : EStateM.Result Fault St α → ByteArray
  | .ok _ s => s.out
  | .error _ s => s.out

/-- A computation that only appends to the output. -/
def Mono {α : Type} (p : M α) : Prop := ∀ env s, Ext s.out (outOf (p env s))

theorem mono_pure {α : Type} (a : α) : Mono (pure a : M α) := fun _ s => ext_refl s.out
theorem mono_throw {α : Type} (f : Fault) : Mono (throw f : M α) := fun _ s => ext_refl s.out
theorem mono_get : Mono (get : M St) := fun _ s => ext_refl s.out
theorem mono_read : Mono (read : M Env) := fun _ s => ext_refl s.out

theorem mono_bind {α β : Type} {x : M α} {f : α → M β} (hx : Mono x) (hf : ∀ a, Mono (f a)) :
    Mono (x >>= f) := by
  intro env s
  rw [bind_run]
  have h1 := hx env s
  cases h : x env s with
  | ok a s' => rw [h] at h1; exact ext_trans h1 (hf a env s')
  | error e s' => rw [h] at h1; exact h1

theorem mono_ite {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : Mono x) (hy : Mono y) :
    Mono (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem mono_forIn_list {α β : Type} (l : List α) (b : β) (f : α → β → M (ForInStep β))
    (hf : ∀ a b, Mono (f a b)) : Mono (forIn l b f) := by
  induction l generalizing b with
  | nil => exact mono_pure b
  | cons a l ih =>
    rw [List.forIn_cons]
    apply mono_bind (hf a b)
    intro st
    cases st with
    | done b' => exact mono_pure b'
    | yield b' => exact ih b'

theorem mono_forIn_range {β : Type} (r : Std.Legacy.Range) (b : β) (f : Nat → β → M (ForInStep β))
    (hf : ∀ a b, Mono (f a b)) : Mono (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact mono_forIn_list _ b f hf

theorem mono_rep {β : Type} (n : Nat) (b : β) (f : β → M (ForInStep β)) (hf : ∀ b, Mono (f b)) :
    Mono (rep n b f) := mono_forIn_list _ b _ (fun _ b => hf b)

theorem mono_bit : Mono bit := by
  intro env s
  rw [bit_run]
  split
  · exact ext_refl _
  · exact ext_refl _

theorem mono_starved {α : Type} : Mono (starved : M α) := by
  intro env s; rw [starved_run]; exact ext_refl _

theorem mono_put (b : UInt8) : Mono (put b) := by
  intro env s
  rw [put_run]
  split
  · split
    · exact ext_refl _
    · exact ext_push _ _
  · exact ext_push _ _

theorem mono_align : Mono align := fun _ s => ext_refl s.out

theorem mono_field (n : Nat) : Mono (field n) := by
  unfold field
  apply mono_bind _ (fun _ => mono_pure _)
  apply mono_forIn_range
  intro _ _
  exact mono_bind mono_bit (fun _ => mono_pure _)

theorem mono_byte : Mono byte := mono_field 8

set_option hygiene false in
/-- Splits a spec computation into the pieces `Mono` closes over. -/
macro "mono_step" : tactic => `(tactic| (first
  | with_reducible exact mono_bit | with_reducible exact mono_put _
  | with_reducible exact mono_align | with_reducible exact mono_starved
  | with_reducible exact mono_field _ | with_reducible exact mono_byte
  | with_reducible exact mono_pure _ | with_reducible exact mono_throw _
  | with_reducible exact mono_get | with_reducible exact mono_read
  | with_reducible assumption
  | (with_reducible apply mono_bind <;> [skip; intro _])
  | (with_reducible apply mono_ite) | split
  | (with_reducible apply mono_forIn_range; intro _ _)
  | (with_reducible apply mono_forIn_list; intro _ _)
  | (with_reducible apply mono_rep; intro _)
  | (beta_reduce; dsimp only) | (dsimp only)))

macro "mono" : tactic => `(tactic| repeat mono_step)


theorem mono_decode (code : Code) : Mono code.decode := by unfold Code.decode; mono
set_option maxHeartbeats 2000000 in
theorem mono_copyMatch (sym : Nat) (d : Code) : Mono (copyMatch sym d) := by
  unfold copyMatch
  apply mono_bind (mono_field _); intro x
  apply mono_bind (mono_decode d); intro y
  split
  · mono
  · mono
set_option hygiene false in
/-- `mono` with the spec's codes and matches as pieces. -/
macro "mono'" : tactic => `(tactic| repeat (first
  | with_reducible exact mono_decode _ | with_reducible exact mono_copyMatch _ _ | mono_step))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem mono_codes (l d : Code) : Mono (codes l d) := by unfold codes; mono'
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem mono_stored : Mono stored := by
  unfold stored
  apply mono_bind mono_align; intro _
  apply mono_bind (mono_field _); intro _
  apply mono_bind (mono_field _); intro _
  apply mono_ite (mono_throw _)
  beta_reduce
  apply mono_bind _ (fun _ => mono_pure _)
  apply mono_forIn_range; intro _ _
  mono'
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem mono_clr (code : Code) (L : _root_.Array Nat) (t : Nat) : Mono (codeLengthRun code L t) := by
  unfold codeLengthRun; mono'

set_option hygiene false in
macro "mono''" : tactic => `(tactic| repeat (first
  | with_reducible exact mono_decode _ | with_reducible exact mono_copyMatch _ _
  | with_reducible exact mono_codes _ _ | with_reducible exact mono_stored
  | with_reducible exact mono_clr _ _ _ | mono_step))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem mono_dynamicCodes : Mono dynamicCodes := by unfold dynamicCodes; mono''

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem mono_blocks : Mono blocks := by
  unfold blocks
  repeat (first | with_reducible exact mono_dynamicCodes | with_reducible exact mono_codes _ _ | with_reducible exact mono_stored | mono_step)

set_option hygiene false in
/-- `mono` with every lemma below as a piece. -/
macro "monoA" : tactic => `(tactic| repeat (first
  | with_reducible exact mono_decode _ | with_reducible exact mono_copyMatch _ _
  | with_reducible exact mono_codes _ _ | with_reducible exact mono_stored
  | with_reducible exact mono_clr _ _ _ | with_reducible exact mono_dynamicCodes
  | with_reducible exact mono_blocks | with_reducible exact mono_blockOf _
  | with_reducible exact mono_blocksK _ | with_reducible exact mono_storedByte
  | with_reducible exact mono_storedBody | with_reducible exact mono_storedCopy _
  | with_reducible exact mono_clcBody _ _ | with_reducible exact mono_clcFrom _ _ _
  | with_reducible exact mono_lensBody _ _ _ | with_reducible exact mono_lensBuild _ _ _
  | with_reducible exact mono_lensFinish _ _ _ | with_reducible exact mono_lensK _ _ _ _ _
  | with_reducible exact mono_dynFrom _ _ _ _ _ | with_reducible exact mono_codesBody _ _
  | with_reducible exact mono_codesK _ _ _ | with_reducible exact mono_cmLoop _ _
  | with_reducible exact mono_cmCheck _ _ | with_reducible exact mono_cmCopy _ _
  | with_reducible exact mono_cmDist _ _ | with_reducible exact mono_afterBlock _ _
  | mono_step))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem mono_blockOf (t : Nat) : Mono (blockOf t) := by unfold blockOf; monoA
theorem mono_blocksK (n : Nat) : Mono (blocksK n) := by unfold blocksK; monoA
theorem mono_afterBlock (l : Bool) (n : Nat) : Mono (afterBlock l n) := by unfold afterBlock; monoA
theorem mono_storedByte : Mono storedByte := by unfold storedByte; monoA
theorem mono_storedBody : Mono storedBody := by unfold storedBody; monoA
theorem mono_storedCopy (L : Nat) : Mono (storedCopy L) := by unfold storedCopy; monoA
theorem mono_clcBody (i : Nat) (cl : _root_.Array Nat) : Mono (clcBody i cl) := by unfold clcBody; monoA
theorem mono_clcFrom (i n : Nat) (cl : _root_.Array Nat) : Mono (clcFrom i n cl) := by
  unfold clcFrom; exact mono_forIn_list _ _ _ (fun a b => mono_clcBody a b)
theorem mono_lensBody (c : Code) (t : Nat) (L : _root_.Array Nat) : Mono (lensBody c t L) := by
  unfold lensBody; monoA
theorem mono_lensBuild (lc t : Nat) (L : _root_.Array Nat) : Mono (lensBuild lc t L) := by
  unfold lensBuild; monoA
theorem mono_lensFinish (lc t : Nat) (L : _root_.Array Nat) : Mono (lensFinish lc t L) := by
  unfold lensFinish; monoA
theorem mono_lensK (c : Code) (lc t m : Nat) (L : _root_.Array Nat) : Mono (lensK c lc t m L) := by
  unfold lensK; monoA
theorem mono_dynFrom (lc dc cc h : Nat) (cl : _root_.Array Nat) : Mono (dynFrom lc dc cc h cl) := by
  unfold dynFrom; monoA
theorem mono_codesBody (l d : Code) : Mono (codesBody l d) := by unfold codesBody; monoA
theorem mono_codesK (l d : Code) (n : Nat) : Mono (codesK l d n) := by unfold codesK; monoA
theorem mono_cmLoop (l d : Nat) : Mono (cmLoop l d) := by unfold cmLoop; monoA
theorem mono_cmCheck (l d : Nat) : Mono (cmCheck l d) := by unfold cmCheck; monoA
theorem mono_cmCopy (l d : Nat) : Mono (cmCopy l d) := by unfold cmCopy; monoA
theorem mono_cmDist (l : Nat) (d : Code) : Mono (cmDist l d) := by unfold cmDist; monoA

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The member's framing, one decoder mode at a time

`member` is the header, the blocks, the trailer and the cap check. The definitions below are the
spec's own code cut where the decoder's modes start. -/

/-- `n` header bytes, each kept for the header's CRC. -/
def hbytes (n : Nat) (header : ByteArray) : M ByteArray :=
  rep n header (fun h => do let x ← headerByte h; pure (ForInStep.yield x.2))

def gzCrcK (flags : Nat) (header : ByteArray) : M Unit :=
  if (flags &&& 2 != 0) = true then do
    let a ← byte
    let b ← byte
    if (a + 256 * b != crc32 header % 65536) = true then throw Fault.headerCrc else pure ()
  else pure ()

def gzCommentK (flags : Nat) (header : ByteArray) : M Unit :=
  if (flags &&& 16 != 0) = true then do
    let h ← zeroTerminated header
    gzCrcK flags h
  else gzCrcK flags header

def gzNameK (flags : Nat) (header : ByteArray) : M Unit :=
  if (flags &&& 8 != 0) = true then do
    let h ← zeroTerminated header
    gzCommentK flags h
  else gzCommentK flags header

def gzExtraK (flags : Nat) (header : ByteArray) : M Unit :=
  if (flags &&& 4 != 0) = true then do
    let (low, next) ← headerByte header
    let (high, next) ← headerByte next
    let h ← hbytes (low + 256 * high) next
    gzNameK flags h
  else gzNameK flags header

def gzTimeK (flags : Nat) (header : ByteArray) : M Unit := do
  let h ← hbytes 6 header
  gzExtraK flags h

def gzFlagsK (header : ByteArray) : M Unit := do
  let (method, next) ← headerByte header
  let (flags, next) ← headerByte next
  if (method != 8) = true then throw Fault.method
  if (flags &&& 224 != 0) = true then throw Fault.headerFlags
  gzTimeK flags next

theorem rep_one {β : Type} (b : β) (f : β → M (ForInStep β)) :
    rep 1 b f = f b >>= fun st => match st with
      | .done b' => pure b'
      | .yield b' => pure b' := by
  rw [rep_succ 0]; rfl

theorem gzipHeader_eq : gzipHeader = (do
    let (b0, h0) ← headerByte ByteArray.empty
    let (b1, h1) ← headerByte h0
    if (#[b0, b1] != #[31, 139]) = true then throw Fault.headerCheck
    gzFlagsK h1) := by
  unfold gzipHeader gzFlagsK gzTimeK gzExtraK gzNameK gzCommentK gzCrcK hbytes
  simp only [forIn_range_rep]
  rw [rep_succ 1]
  simp only [rep_one, bind_assoc, pure_bind]
  rfl

/-! ## Reading whole bytes in the spec -/

/-- Where a read stops when the input runs out: a starve verdict. -/
def Starves {α : Type} (env : Env) (r : EStateM.Result Fault St α) (O : ByteArray) : Prop :=
  ∃ s', r = .error (starveF env O) s'

theorem byte_run' (env : Env) (s : St) (hs : s.bits ≤ 8 * env.input.size) :
    byte env s = if s.bits + 8 ≤ 8 * env.input.size
      then .ok (bitsAt env.input s.bits 8) { s with bits := s.bits + 8 } else starve env s :=
  field_run env 8 s hs

theorem headerByte_run (h : ByteArray) (env : Env) (s : St) (hs : s.bits ≤ 8 * env.input.size) :
    headerByte h env s = if s.bits + 8 ≤ 8 * env.input.size
      then .ok (bitsAt env.input s.bits 8, h.push (bitsAt env.input s.bits 8).toUInt8)
        { s with bits := s.bits + 8 } else starve env s := by
  unfold headerByte
  rw [bind_run, byte_run' env s hs]
  by_cases hc : s.bits + 8 ≤ 8 * env.input.size
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc]; rfl

theorem starve_bind {α β : Type} (x : M α) (f : α → M β) (env : Env) (s : St)
    (h : x env s = starve env s) : Starves env ((x >>= f) env s) s.out := by
  rw [bind_run, h]; exact ⟨_, rfl⟩

theorem bytesOf_push (L : List Std.U8) (b : Std.U8) :
    bytesOf (L ++ [b]) = (bytesOf L).push (UInt8.ofNat b.val) := by
  simp [bytesOf, ByteArray.push, List.map_append]

theorem byte_of_input (I : ByteArray) (c : Nat) (b : Std.U8) (hb : b.val = (I.get! c).toNat) :
    (bitsAt I (8 * c) 8).toUInt8 = UInt8.ofNat b.val := by
  rw [bitsAt_byte, hb]

/-- `n` whole bytes of the header from byte `c`, kept: the bytes of a slice of the input. -/
theorem hbytes_ok (I : ByteArray) (ocap : Option Nat) (n c : Nat) (L ib : List Std.U8) (s : St)
    (hs : s.bits = 8 * c) (hk : c + n ≤ I.size) (hl : ib.length = n)
    (hib : ∀ j < n, (ib[j]!).val = (I.get! (c + j)).toNat) :
    hbytes n (bytesOf L) (envOf I ocap) s = .ok (bytesOf (L ++ ib)) { s with bits := s.bits + 8 * n } := by
  induction n generalizing c L ib s with
  | zero =>
    have : ib = [] := List.eq_nil_of_length_eq_zero hl
    subst this; simp only [List.append_nil, Nat.mul_zero, Nat.add_zero]; rfl
  | succ n ih =>
    obtain ⟨b, ib', rfl⟩ : ∃ b ib', ib = b :: ib' := by
      cases ib with
      | nil => simp at hl
      | cons b ib' => exact ⟨b, ib', rfl⟩
    unfold hbytes at ih ⊢
    rw [rep_succ, bind_run, bind_run, headerByte_run _ _ _ (by simp only [envOf]; omega),
      if_pos (by simp only [envOf]; omega)]
    simp only [pure_run]
    have hb0 : b.val = (I.get! c).toNat := by have := hib 0 (by omega); simpa using this
    rw [hs, byte_of_input I c b hb0, ← bytesOf_push]
    have := ih (c + 1) (L ++ [b]) ib' { s with bits := 8 * c + 8 } (by simp only; omega) (by omega)
      (by simpa using hl) (fun j hj => by
        have := hib (j + 1) (by omega)
        simpa [show c + (j + 1) = c + 1 + j by omega] using this)
    rw [this]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    congr 2; omega

theorem hbytes_short (I : ByteArray) (ocap : Option Nat) (n c : Nat) (H : ByteArray) (s : St)
    (hs : s.bits = 8 * c) (hc : c ≤ I.size) (hk : I.size < c + n) :
    Starves (envOf I ocap) (hbytes n H (envOf I ocap) s) s.out := by
  induction n generalizing c H s with
  | zero => omega
  | succ n ih =>
    unfold hbytes at ih ⊢
    rw [rep_succ, bind_run, bind_run, headerByte_run _ _ _ (by simp only [envOf]; omega)]
    by_cases hlt : s.bits + 8 ≤ 8 * (envOf I ocap).input.size
    · rw [if_pos hlt]
      simp only [pure_run]
      exact ih (c + 1) _ _ (by simp only; omega) (by simp only [envOf] at hlt; omega) (by omega)
    · rw [if_neg hlt]; exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder

/-! ## The run loop's body, one mode at a time

The generated body repeats, for each mode, the step and the match on its result; the Check mode
sums the output first. `body_eq` folds the repeats into one. -/

abbrev StepOut := core.result.Result inflate.Step Error × inflate.Inflate × Slice Std.U8 ×
  output.Output × (output.Output → output.Output)

abbrev RunTup := (output.Output → alloc.vec.Vec Std.U8) × inflate.Inflate × Slice Std.U8 ×
  output.Output × Std.Usize

abbrev RunRes := core.result.Result Status Error × inflate.Inflate × Slice Std.U8 ×
  output.Output × (output.Output → output.Output)

/-- What the body does with a step's result. -/
def bodyK (out : output.Output) (back : output.Output → alloc.vec.Vec Std.U8) (sm : Std.Usize)
    (out1 : output.Output) (x : StepOut) : Result (ControlFlow RunTup RunRes) :=
  match x with
  | (r, self1, input1, out2, step_back) =>
    match r with
    | .Ok (.Next .Done) =>
      ok (ControlFlow.done (.Ok .StreamEnd, { self1 with mode := .Done }, input1, out2,
        fun out3 => { out with bytes := back { out1 with bytes := (step_back { out2 with bytes := out3.bytes }).bytes } }))
    | .Ok (.Next m) =>
      ok (ControlFlow.cont (fun o => back { out1 with bytes := (step_back o).bytes },
        { self1 with mode := m }, input1, out2, sm))
    | .Ok .Wait => do
      let self2 ← inflate.Inflate.sum_out self1 out2 sm
      ok (ControlFlow.done (.Ok .Pending, self2, input1, out2,
        fun out3 =>
          let ⟨ v, _, _, _ ⟩ := { out2 with bytes := out3.bytes }
          let v1 := back { out1 with bytes := (step_back { out2 with bytes := v }).bytes }
          { out with bytes := v1 }))
    | .Err error =>
      ok (ControlFlow.done (.Err error, self1, input1, out2,
        fun out3 => { out with bytes := back { out1 with bytes := (step_back { out2 with bytes := out3.bytes }).bytes } }))

set_option maxHeartbeats 4000000 in
theorem body_eq (out : output.Output) (back : output.Output → alloc.vec.Vec Std.U8)
    (self : inflate.Inflate) (input : Slice Std.U8) (out1 : output.Output) (summed : Std.Usize) :
    inflate.Inflate.run_loop.body out back self input out1 summed =
      (match self.mode with
      | .Check => (do
        let self1 ← inflate.Inflate.sum_out self out1 summed
        let x ← inflate.Inflate.step self1 input out1
        bodyK out back out1.at out1 x)
      | _ => (do
        let x ← inflate.Inflate.step self input out1
        bodyK out back summed out1 x)) := by
  unfold inflate.Inflate.run_loop.body
  cases self.mode <;> dsimp only <;>
  first
  | (apply congrArg (Std.bind _); funext x; obtain ⟨r, self1, input1, out2, sb⟩ := x
     rcases r with (s | e)
     · rcases s with (m | _)
       · cases m <;> rfl
       · rfl
     · rfl)
  | (apply congrArg (Std.bind _); funext y; apply congrArg (Std.bind _); funext x
     obtain ⟨r, self1, input1, out2, sb⟩ := x
     rcases r with (s | e)
     · rcases s with (m | _)
       · cases m <;> rfl
       · rfl
     · rfl)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The member cut at the decoder's phases -/

/-- The cap check and the result after the trailer. -/
def finK : M (ByteArray × Nat) := do
  if ← over then throw .outputCap
  let s ← get
  return (s.out, (← read).input.size - s.bits / 8)

def trlK (w : Inflate.Spec.Wrapper) : M (ByteArray × Nat) := do
  trailer w
  finK

def blkK (w : Inflate.Spec.Wrapper) : M (ByteArray × Nat) := do
  blocks
  trlK w

def hdrOf : Inflate.Spec.Wrapper → M Unit
  | .zlib => zlibHeader
  | .gzip => gzipHeader

theorem member_eq (w : Inflate.Spec.Wrapper) : member w = (hdrOf w >>= fun _ => blkK w) := by
  cases w <;> simp only [member, hdrOf, blkK, trlK, finK, bind_assoc] <;> rfl

/-- A run continued by `k` when it ends normally. -/
def bindR {α β : Type} (T : EStateM.Result Fault St α) (k : α → St → EStateM.Result Fault St β) :
    EStateM.Result Fault St β :=
  match T with
  | .ok a s' => k a s'
  | .error e s' => .error e s'

theorem bind_bindR {α β : Type} (x : M α) (f : α → M β) (env : Env) (s : St) :
    (x >>= f) env s = bindR (x env s) (fun a s' => f a env s') := bind_run x f env s

/-- A zero-terminated field with `n` rounds left. -/
def ztK : Nat → ByteArray → M ByteArray
  | 0, _ => starved
  | n + 1, h => do
    let (b, next) ← headerByte h
    if (b == 0) = true then pure next else ztK n next

theorem zt_loop (n : Nat) (h : ByteArray) :
    (do
      let r ← forIn (m := M) (List.replicate n ()) ((none : Option ByteArray), h) (fun _ r => do
        let (b, next) ← headerByte r.2
        if (b == 0) = true then pure (ForInStep.done (some next, next))
        else pure (ForInStep.yield (none, next)))
      match r.1 with
      | some r => pure r
      | none => starved) = ztK n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.forIn_cons]
    simp only [ztK, bind_assoc]
    congr 1; funext x; obtain ⟨b, next⟩ := x
    by_cases hb : (b == 0) = true
    · simp only [hb, if_true, pure_bind]
    · simp only [hb, if_false, pure_bind, Bool.false_eq_true]
      rw [← ih next]

theorem zeroTerminated_eq (h : ByteArray) :
    zeroTerminated h = (do let e ← read; ztK (e.input.size + 1) h) := by
  unfold zeroTerminated
  simp only [forIn_range_rep]
  congr 1; funext e
  rw [← zt_loop]
  unfold rep
  congr 1
  funext r; obtain ⟨a, b⟩ := r; cases a <;> rfl

theorem hbytes_add (a b : Nat) (h : ByteArray) :
    hbytes (a + b) h = (hbytes a h >>= fun h' => hbytes b h') := by
  induction a generalizing h with
  | zero => simp only [Nat.zero_add, hbytes, rep_zero, pure_bind]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    unfold hbytes at ih ⊢
    simp only [rep_succ, bind_assoc, pure_bind]
    congr 1; funext x
    exact ih x.2

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The checksum pass and bit facts -/

/-- The check a wrapper keeps: RFC 1950's Adler-32 for zlib, RFC 1952's CRC-32 for gzip. -/
def cksOf : inflate_decoder.Wrapper → ByteArray → Nat
  | .Zlib => Inflate.Spec.adler32
  | .Gzip => Inflate.Spec.crc32

theorem sum_spec (σ : inflate.Inflate) (L : List Std.U8)
    (hc : σ.check.val = cksOf σ.wrapper (bytesOf L)) (bytes : Slice Std.U8) :
    σ.sum bytes ⦃ r => r = { σ with check := r.check } ∧
      r.check.val = cksOf σ.wrapper (bytesOf (L ++ bytes.val)) ⦄ := by
  unfold inflate.Inflate.sum
  cases hw : σ.wrapper with
  | Zlib =>
    simp only [hw, cksOf] at hc ⊢
    apply WP.spec_bind (adler32_rfc1950 L σ.check hc bytes)
    intro r hr
    exact (WP.spec_ok _).mpr ⟨rfl, hr⟩
  | Gzip =>
    simp only [hw, cksOf] at hc ⊢
    apply WP.spec_bind (crc32_rfc1952 L σ.check hc bytes)
    intro r hr
    exact (WP.spec_ok _).mpr ⟨rfl, hr⟩

theorem sum_out_spec (σ : inflate.Inflate) (L : List Std.U8)
    (hc : σ.check.val = cksOf σ.wrapper (bytesOf L)) (out : output.Output) (fr : Std.Usize)
    (h1 : fr.val ≤ out.at.val) (h2 : out.at.val ≤ out.bytes.length) :
    σ.sum_out out fr ⦃ r => r = { σ with check := r.check } ∧
      r.check.val = cksOf σ.wrapper (bytesOf (L ++ out.bytes.val.slice fr.val out.at.val)) ⦄ := by
  unfold inflate.Inflate.sum_out
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get, alloc.vec.Vec.deref]
  have hc1 : fr ≤ out.at ∧ out.at ≤ (Slice.from out.bytes.val out.bytes.property).length := by
    refine ⟨by scalar_tac, ?_⟩
    simp only [Slice.length, Slice.from_val]; exact h2
  simp only [hc1, and_self, if_true, bind_ok, core.option.Option.unwrap_or_default]
  apply WP.spec_mono (sum_spec σ L hc _)
  intro r hr
  simpa [Slice.from_val] using hr

/-- The portable and NEON Adler-32 from any reduced check. -/
theorem adler32_any (check : Std.U32) (h1 : (unpack check.val).1 < 65521)
    (h2 : (unpack check.val).2 < 65521) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = pack ((nats bytes.val).foldl adlerStep (unpack check.val)) ⦄ := by
  unfold adler32.adler32 arch.adler32
  have hk0 := adler32_kernel check bytes h1 h2
  step with hk0
  have hr1 := fold_reduced (nats (bytes.val.take done1.val)) (unpack check.val) h1 h2
  have hu : unpack check1.val = (nats (bytes.val.take done1.val)).foldl adlerStep (unpack check.val) := by
    rw [done1_post1, unpack_pack _ (by omega)]
  simp only [Slice.len, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have hd' : done1 ≤ Usize.ofNatCore bytes.val.length (by scalar_tac) := by scalar_tac
  simp only [hd', massert, if_true, bind_ok, done1_post, core.option.Option.unwrap_or_default, ite_true]
  have hl : check1.val % 65536 < 65521 := by
    have : (unpack check1.val).1 < 65521 := by rw [hu]; exact hr1.1
    exact this
  have hh : check1.val / 65536 < 65521 := by
    have : (unpack check1.val).2 < 65521 := by rw [hu]; exact hr1.2
    exact this
  apply WP.spec_mono (portable_spec check1 (bytes.drop done1) hl hh)
  intro r hr
  rw [hr]
  have hu' : (check1.val % 65536, check1.val / 65536) = unpack check1.val := rfl
  rw [hu', hu, ← fold_append, ← nats_append]
  congr 3
  simp only [Slice.drop, Slice.from_val, List.take_append_drop]

theorem pack_unpack (c : Nat) : pack (unpack c) = c := by
  unfold pack unpack; omega

/-- The zlib checksum of no bytes from a reduced check is the check. -/
theorem sum_out_zlib_nil (σ : inflate.Inflate) (hw : σ.wrapper = .Zlib)
    (h1 : (unpack σ.check.val).1 < 65521) (h2 : (unpack σ.check.val).2 < 65521)
    (out : output.Output) (fr : Std.Usize) (h : fr.val = out.at.val) (hb : out.at.val ≤ out.bytes.length) :
    σ.sum_out out fr ⦃ r => r = σ ⦄ := by
  unfold inflate.Inflate.sum_out inflate.Inflate.sum
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get, alloc.vec.Vec.deref]
  have hc1 : fr ≤ out.at ∧ out.at ≤ (Slice.from out.bytes.val out.bytes.property).length := by
    refine ⟨by scalar_tac, ?_⟩
    simp only [Slice.length, Slice.from_val]; exact hb
  simp only [hc1, and_self, if_true, bind_ok, core.option.Option.unwrap_or_default, hw]
  apply WP.spec_bind (adler32_any σ.check h1 h2 _)
  intro r hr
  simp only [Slice.from_val, h, List.slice, Nat.sub_self, List.take_zero, nats, List.map_nil,
    List.foldl_nil, pack_unpack] at hr
  have : r = σ.check := UScalar.eq_of_val_eq hr
  subst this
  rw [← hw]
  exact (WP.spec_ok _).mpr rfl

/-! ## Masks -/

theorem and_mul_pow (x k n : Nat) : x &&& (k * 2 ^ n) = (x / 2 ^ n &&& k) * 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h : n ≤ i
  · simp [h, Nat.sub_add_cancel h]
  · simp [h]

theorem and_one_mod (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1

theorem and_seven_mod (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3

/-! ## Little-endian bytes -/

theorem le4 (b : BitVec 32) (j : Nat) (hj : j < 4) : ((b.toLEBytes)[j]!).toNat = b.toNat / 256 ^ j % 256 := by
  have e : b.toLEBytes = [b.setWidth 8, (b >>> 8).setWidth 8, (b >>> 16).setWidth 8, (b >>> 24).setWidth 8] := by
    rw [BitVec.toLEBytes]; simp only [gt_iff_lt, Nat.ofNat_pos, ↓reduceIte, List.cons.injEq, true_and]
    rw [BitVec.toLEBytes]; simp only [Nat.reduceSub, Nat.ofNat_pos, ↓reduceIte, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rw [BitVec.toLEBytes]; simp only [Nat.reduceSub, Nat.ofNat_pos, ↓reduceIte, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.toLEBytes]; simp only [Nat.reduceSub, Nat.ofNat_pos, ↓reduceIte, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.toLEBytes]; simp
  rw [e]
  rcases j with _ | _ | _ | _ | j
  all_goals try omega
  all_goals simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem le_bytes_val (v : Std.U32) (j : Nat) (hj : j < 4) :
    ((core.num.U32.to_le_bytes v).val[j]!).val = v.val / 256 ^ j % 256 := by
  simp only [core.num.U32.to_le_bytes, Array.from_val]
  have hv : v.val = v.bv.toNat := rfl
  rw [hv, ← le4 v.bv j hj]
  have hl : j < (v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).length := by simp; omega
  rw [getElem!_pos _ j hl, getElem!_pos _ j (by simpa using hl)]
  simp [UScalar.val]

theorem bitsAt_32 (I : ByteArray) (c : Nat) :
    bitsAt I (8 * c) 32 = (I.get! c).toNat + 256 * (I.get! (c + 1)).toNat +
      65536 * (I.get! (c + 2)).toNat + 16777216 * (I.get! (c + 3)).toNat := by
  rw [show (32 : Nat) = 8 + 8 + 8 + 8 by rfl, bitsAt_add, bitsAt_add, bitsAt_add, bitsAt_byte,
    show 8 * c + 8 = 8 * (c + 1) by ring, bitsAt_byte, show 8 * c + (8 + 8) = 8 * (c + 2) by ring,
    bitsAt_byte, show 8 * c + (8 + 8 + 8) = 8 * (c + 3) by ring, bitsAt_byte]
  norm_num

theorem bitsAt_16 (I : ByteArray) (c : Nat) :
    bitsAt I (8 * c) 16 = (I.get! c).toNat + 256 * (I.get! (c + 1)).toNat := by
  rw [show (16 : Nat) = 8 + 8 by rfl, bitsAt_add, bitsAt_byte,
    show 8 * c + 8 = 8 * (c + 1) by ring, bitsAt_byte]
  norm_num

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The relation over the whole member -/

theorem invS_ext {I : ByteArray} {ocap : Option Nat} {B : Nat} {E : Nat × Nat} {Kd : inflate.Inflate}
    {T : EStateM.Result Fault St Unit} {C : Nat} {σ : inflate.Inflate} {inp : Slice Std.U8}
    {out : output.Output} {s : St} (h : InvS I ocap B E Kd T C σ inp out s) : Ext s.out (outOf T) := by
  have hm := h.mode
  unfold ModeInv at hm
  have hA : ∀ n, ∀ (u : Unit), Mono (Aft σ n u) := fun n _ => mono_afterBlock _ _
  have hS : ∀ l d m n, ∀ (u : Unit), Mono (Sym σ l d m n u) := fun l d m n _ =>
    mono_bind (mono_codesK _ _ _) (hA n)
  split at hm
  · obtain ⟨n, _, hT⟩ := hm; rw [hT]; exact mono_afterBlock _ _ _ _
  · obtain ⟨n, _, hT⟩ := hm; rw [hT]; exact mono_bind mono_stored (hA n) _ _
  · obtain ⟨n, _, _, hT⟩ := hm; rw [hT]; exact mono_bind (mono_storedCopy _) (hA n) _ _
  · obtain ⟨n, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind mono_dynamicCodes (fun p => mono_bind (mono_codes _ _) (hA n)) _ _
  · obtain ⟨n, cl, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind (mono_dynFrom _ _ _ _ _) (fun p => mono_bind (mono_codes _ _) (hA n)) _ _
  · obtain ⟨n, code, m, L, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind (mono_lensK _ _ _ _ _) (fun p => mono_bind (mono_codes _ _) (hA n)) _ _
  · obtain ⟨n, l, d, m, _, _, _, hT⟩ := hm; rw [hT]; exact mono_bind (mono_codesK _ _ _) (hA n) _ _
  · obtain ⟨n, l, d, m, _, _, _, hT⟩ := hm; rw [hT]; exact mono_bind (mono_put _) (hS l d m n) _ _
  · obtain ⟨n, l, d, m, _, _, _, _, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind (mono_field _) (fun x => mono_bind (mono_cmDist _ _) (hS l d m n)) _ _
  · obtain ⟨n, l, d, m, _, _, _, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind (mono_cmDist _ _) (hS l d m n) _ _
  · obtain ⟨n, l, d, m, _, _, _, _, _, _, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind (mono_field _) (fun x => mono_bind (mono_cmCopy _ _) (hS l d m n)) _ _
  · obtain ⟨n, l, d, m, _, _, _, _, _, _, _, hT⟩ := hm; rw [hT]
    exact mono_bind (mono_cmCopy _ _) (hS l d m n) _ _
  · exact hm.elim

def wOf : inflate_decoder.Wrapper → Inflate.Spec.Wrapper
  | .Zlib => .zlib
  | .Gzip => .gzip

/-- The trailer after its align. -/
def trailerA (w : Inflate.Spec.Wrapper) : M Unit := do
  let out := (← get).out
  match w with
  | .zlib => if (← bigEndian 4) != adler32 out then throw .dataCheck
  | .gzip => do
    let check ← field 32
    if check != crc32 out then throw .dataCheck
    if (← field 32) != out.size % 2 ^ 32 then throw .lengthCheck

theorem trailer_eq (w : Inflate.Spec.Wrapper) : trailer w = (align >>= fun _ => trailerA w) := by
  cases w <;> rfl

/-- The gzip length check. -/
def lenK (O : ByteArray) : M Unit := do
  if (← field 32) != O.size % 2 ^ 32 then throw .lengthCheck

def gzSysK (flg : Nat) (H : ByteArray) : M Unit := do
  let h ← hbytes 2 H
  gzExtraK flg h

theorem gzTimeK_eq (flg : Nat) (H : ByteArray) : gzTimeK flg H = (hbytes 4 H >>= gzSysK flg) := by
  unfold gzTimeK gzSysK
  rw [show (6 : Nat) = 4 + 2 from rfl, hbytes_add, bind_assoc]

/-- The decoder's phases: the header 2, the blocks 1, the trailer 0. -/
def phase : inflate.Mode → Nat
  | .Header | .DictionaryId | .Flags | .Time | .System | .ExtraLength | .Extra | .Name | .Comment
  | .HeaderCrc => 2
  | .Check | .Length | .Done => 0
  | _ => 1

/-- Steps in the header that read nothing go down this. -/
def hrank : inflate.Mode → Nat
  | .ExtraLength => 4
  | .Extra => 3
  | .Name => 2
  | .Comment => 1
  | _ => 0

/-- The gzip method and flags as the decoder keeps them: method 8, and no reserved flag. -/
def FlagsOK (σ : inflate.Inflate) (flg : Nat) : Prop :=
  flg < 256 ∧ σ.flags.val = 8 + 256 * flg ∧ flg &&& 224 = 0

/-- The header's check: a CRC-32 of some bytes, of the header so far when the header has a CRC. -/
def HCk (σ : inflate.Inflate) (flg : Nat) (L : List Std.U8) : Prop :=
  (∃ L', σ.check.val = crc32 (bytesOf L')) ∧ ((flg &&& 2 != 0) = true → σ.check.val = crc32 (bytesOf L))

abbrev TmT := EStateM.Result Fault St (ByteArray × Nat)

/-- Enough rounds left in a zero-terminated field. -/
abbrev ZFuel (I : ByteArray) (n : Nat) (s : St) : Prop := 8 * I.size < 8 * n + s.bits

/-- What the spec has left of the header, mode by mode. -/
def HdrM (I : ByteArray) (ocap : Option Nat) (Tm : TmT) (σ : inflate.Inflate) (s : St) : Prop :=
  match σ.wrapper, σ.mode with
  | .Zlib, .Header => σ.bits.val < 16 ∧ (unpack σ.check.val).1 < 65521 ∧ (unpack σ.check.val).2 < 65521 ∧
      Tm = (zlibHeader >>= fun _ => blkK .zlib) (envOf I ocap) s
  | .Zlib, .DictionaryId => σ.bits.val < 32 ∧ (unpack σ.check.val).1 < 65521 ∧
      (unpack σ.check.val).2 < 65521 ∧
      Tm = (bigEndian 4 >>= fun _ => (throw .dictionary : M (ByteArray × Nat))) (envOf I ocap) s
  | .Gzip, .Header => σ.bits.val < 16 ∧ σ.check.val = crc32 (bytesOf []) ∧
      Tm = (gzipHeader >>= fun _ => blkK .gzip) (envOf I ocap) s
  | .Gzip, .Flags => ∃ L, σ.bits.val < 16 ∧ σ.check.val = crc32 (bytesOf L) ∧
      Tm = (gzFlagsK (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s
  | .Gzip, .Time => ∃ L flg, σ.bits.val < 32 ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      Tm = (gzTimeK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s
  | .Gzip, .System => ∃ L flg, σ.bits.val < 16 ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      Tm = (gzSysK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s
  | .Gzip, .ExtraLength => ∃ L flg, σ.bits.val < 16 ∧ ((flg &&& 4 != 0) = false → σ.bits.val = 0) ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      Tm = (gzExtraK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s
  | .Gzip, .Extra => ∃ L flg, σ.bits.val = 0 ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      Tm = ((if (flg &&& 4 != 0) = true then hbytes σ.length.val (bytesOf L) else pure (bytesOf L)) >>=
        fun h => gzNameK flg h >>= fun _ => blkK .gzip) (envOf I ocap) s
  | .Gzip, .Name => ∃ L flg, σ.bits.val = 0 ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      ((flg &&& 8 != 0) = true → ∃ n, ZFuel I n s ∧
        Tm = (ztK n (bytesOf L) >>= fun h => gzCommentK flg h >>= fun _ => blkK .gzip) (envOf I ocap) s) ∧
      ((flg &&& 8 != 0) = false → Tm = (gzCommentK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s)
  | .Gzip, .Comment => ∃ L flg, σ.bits.val = 0 ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      ((flg &&& 16 != 0) = true → ∃ n, ZFuel I n s ∧
        Tm = (ztK n (bytesOf L) >>= fun h => gzCrcK flg h >>= fun _ => blkK .gzip) (envOf I ocap) s) ∧
      ((flg &&& 16 != 0) = false → Tm = (gzCrcK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s)
  | .Gzip, .HeaderCrc => ∃ L flg, σ.bits.val < 16 ∧ ((flg &&& 2 != 0) = false → σ.bits.val = 0) ∧ FlagsOK σ flg ∧ HCk σ flg L ∧
      Tm = (gzCrcK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s
  | _, _ => False

structure HdrPh (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Tm : TmT) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) : Prop where
  len : inp.length ≤ C
  fits : C ≤ I.size
  rd : Rd I s.bits (C - inp.length) σ.hold σ.bits inp
  b8 : σ.bits.val % 8 = 0
  out : OutRel ocap B E out σ.produced s.out
  emp : s.out = ByteArray.empty
  last : σ.last = false
  fixed : σ.fixed = false
  m : HdrM I ocap Tm σ s

/-- What the spec has left of the trailer, mode by mode. -/
def TrlM (I : ByteArray) (ocap : Option Nat) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (σ : inflate.Inflate) (s : St) : Prop :=
  match σ.mode with
  | .Check => Tm = (trailerA (wOf w) >>= fun _ => finK) (envOf I ocap) s
  | .Length => w = .Gzip ∧ Tm = (lenK s.out >>= fun _ => finK) (envOf I ocap) s
  | .Done => σ.bits.val = 0 ∧ Tm = finK (envOf I ocap) s
  | _ => False

structure TrlPh (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) : Prop where
  len : inp.length ≤ C
  fits : C ≤ I.size
  rd : Rd I s.bits (C - inp.length) σ.hold σ.bits inp
  b8 : σ.bits.val % 8 = 0
  s8 : s.bits % 8 = 0
  bits : σ.bits.val < 32
  out : OutRel ocap B E out σ.produced s.out
  m : TrlM I ocap w Tm σ s

/-- The decoder against the spec's member: in the header, the blocks or the trailer. -/
structure Ph (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (w : inflate_decoder.Wrapper) (Tm : TmT)
    (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (s : St) : Prop where
  wr : σ.wrapper = w
  hdr : phase σ.mode = 2 → HdrPh I ocap B E Tm C σ inp out s
  blk : phase σ.mode = 1 → ∃ T Kd, InvS I ocap B E Kd T C σ inp out s ∧
    Tm = bindR T (fun _ s' => trlK (wOf w) (envOf I ocap) s')
  trl : phase σ.mode = 0 → TrlPh I ocap B E w Tm C σ inp out s

/-- `F` starts with the bytes of `L`. -/
def PreOf (L : List Std.U8) (F : ByteArray) : Prop :=
  L.length ≤ F.size ∧ ∀ i < L.length, (L[i]!).val = (F.get! i).toNat

/-- The check covers the output up to `summed` in the buffer: the bytes the member's output starts
with. -/
def ChkRel (w : inflate_decoder.Wrapper) (σ : inflate.Inflate) (B summed : Nat) (F : ByteArray) : Prop :=
  ∃ L : List Std.U8, σ.check.val = cksOf w (bytesOf L) ∧ L.length = summed + B ∧ PreOf L F

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The header's steps -/

/-- What one step in the header does to the relation. -/
def HA (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Tm : TmT) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output)
    (r : core.result.Result inflate.Step Error) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  σ'.wrapper = σ.wrapper ∧
  match r with
  | .Err e => ∃ s', Tm = .error (errF e) s'
  | .Ok .Wait => ∃ s', HdrPh I ocap B E Tm C σ' inp' out s' ∧ σ'.mode = σ.mode ∧ inp'.length = 0 ∧
      (C = I.size → ∃ s'', Tm = .error .truncated s'')
  | .Ok (.Next m) =>
      (phase m = 2 ∧ ∃ s', HdrPh I ocap B E Tm C { σ' with mode := m } inp' out s' ∧
        3 * (8 * inp'.length + σ'.bits.val) + hrank m < 3 * (8 * inp.length + σ.bits.val) + hrank σ.mode) ∨
      (m = .Block ∧ σ'.check.val = cksOf σ.wrapper (bytesOf []) ∧ ∃ T s',
        InvS I ocap B E { σ' with mode := .Block } T C { σ' with mode := .Block } inp' out s' ∧
        Tm = bindR T (fun _ s'' => trlK (wOf σ.wrapper) (envOf I ocap) s''))

theorem arr2 (a b c d : Nat) : (#[a, b] != #[c, d]) = true ↔ ¬(a = c ∧ b = d) := by
  simp [bne_iff_ne, ne_eq]

theorem crc_nil : crc32 (bytesOf []) = 0 := by decide

theorem throw_bind_run {α β : Type} (f : Fault) (k : α → M β) (env : Env) (s : St) :
    (throw f >>= k) env s = .error f s := rfl

theorem starveF_empty (env : Env) : starveF env ByteArray.empty = .truncated := by
  unfold starveF; cases env.cap <;> simp

theorem hb_short {α : Type} (I : ByteArray) (H : ByteArray) (f : Nat × ByteArray → M α) (s : St)
    (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + 8) :
    ∃ s', (headerByte H >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  rw [bind_run, headerByte_run H _ s hs, if_neg (by show ¬ (s.bits + 8 ≤ 8 * I.size); omega)]
  exact ⟨_, rfl⟩

theorem hb_ok {α : Type} (I : ByteArray) (H : ByteArray) (f : Nat × ByteArray → M α) (s : St)
    (h : s.bits + 8 ≤ 8 * I.size) :
    (headerByte H >>= f) (envOf I ocap) s =
      f (bitsAt I s.bits 8, H.push (bitsAt I s.bits 8).toUInt8) (envOf I ocap) { s with bits := s.bits + 8 } := by
  rw [bind_run, headerByte_run H _ s (by show s.bits ≤ 8 * I.size; omega),
    if_pos (by show s.bits + 8 ≤ 8 * I.size; omega)]

/-- Two header bytes that the input does not have. -/
theorem hb2_short {α : Type} (I : ByteArray) (H : ByteArray) (f : Nat × ByteArray → M α)
    (hf : ∀ x, ∃ g : Nat × ByteArray → M α, f x = headerByte x.2 >>= g)
    (s : St) (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + 16) :
    ∃ s', (headerByte H >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  by_cases h8 : s.bits + 8 ≤ 8 * I.size
  · rw [hb_ok I H _ s h8]
    obtain ⟨g, hg⟩ := hf (bitsAt I s.bits 8, H.push (bitsAt I s.bits 8).toUInt8)
    rw [hg]
    exact hb_short I _ _ _ (by show s.bits + 8 ≤ 8 * I.size; omega) (by show 8 * I.size < s.bits + 8 + 8; omega)
  · exact hb_short I H _ s hs (by omega)

/-- `need` of whole bytes from a whole number of bytes held. -/
theorem need_bytes (bits bits' k n : Nat) (h8 : bits % 8 = 0) (hn : n % 8 = 0) (hlt : bits < n)
    (hb : bits' = bits + 8 * k) (hle : n ≤ bits') (hlt' : bits < n → bits' < n + 8) : bits' = n := by
  have := hlt' hlt; omega

theorem gzip_bytes : (ByteArray.empty.push (31 : Nat).toUInt8).push (139 : Nat).toUInt8 =
    bytesOf [31#u8, 139#u8] := rfl

theorem hdrph_wait (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Tm : TmT) (C : Nat)
    (σ : inflate.Inflate) (inp inp1 : Slice Std.U8) (out : output.Output) (s : St) (k : Nat)
    (h1 : Std.U64) (b1 : Std.U32) (h : HdrPh I ocap B E Tm C σ inp out s) (hk : k ≤ inp.length)
    (hil : inp1.length = inp.length - k) (hb : b1.val = σ.bits.val + 8 * k)
    (hrd : Rd I s.bits (C - inp.length + k) h1 b1 inp1)
    (hm : HdrM I ocap Tm { σ with hold := h1, bits := b1 } s) :
    HdrPh I ocap B E Tm C { σ with hold := h1, bits := b1 } inp1 out s :=
  ⟨by have := h.len; omega, h.fits, rd_shift I _ _ _ k _ _ _ (by have := h.len; omega) hrd,
    by have := h.b8; dsimp only; omega, h.out, h.emp, h.last, h.fixed, hm⟩

set_option maxHeartbeats 1000000 in
/-- The gzip magic. -/
theorem gz_header_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Header)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨hb16, hck, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; have := h.len; omega
  unfold inflate.Inflate.header
  apply WP.spec_bind (need_spec I s.bits (C - inp.length) σ inp 16#u32 (by decide) hrd)
  rintro ⟨b, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt, hge⟩
  dsimp only at hk hinp1 hσ1 hb1 hrd1 hbt hbf hlt hge
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  dsimp only at hb1 hrd1 hbt hbf hlt
  have hil1 := inp_len_drop inp inp1 k hinp1
  have h8 := h.b8
  have h16 : (16#u32 : Std.U32).val = 16 := rfl
  have hlenC := h.len
  cases b with
  | false =>
    have hz := hbf rfl
    have hb1' : b1.val < 16 := by
      have := hbt.not.mp (by simp); simp at this; exact this
    refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
      (by simp only [HdrM, hw, hm]; exact ⟨hb1', hck, hT⟩), rfl, hz, fun hC => ?_⟩
    rw [hT, gzipHeader_eq, bind_assoc, ← starveF_empty (envOf I ocap), ← h.emp]
    apply hb2_short I _ _ _ s hsI (by have := hrd1.at_; have := hrd1.fits; omega)
    intro x; obtain ⟨b0, h0⟩ := x; exact ⟨_, bind_assoc _ _ _⟩
  | true =>
    have hb16' : b1.val = 16 := need_bytes σ.bits.val b1.val k 16 h8 (by decide) hb16 hb1 (hbt.mp rfl) hlt
    have hsI16 : s.bits + 16 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    have hhold : h1.val = bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 := by
      rw [hrd1.held, hb16', show (16 : Nat) = 8 + 8 from rfl, bitsAt_add]; rfl
    have hl0 := bitsAt_lt I s.bits 8
    have hl1 := bitsAt_lt I (s.bits + 8) 8
    rw [gzipHeader_eq, bind_assoc, hb_ok I _ _ s (by omega)] at hT
    dsimp only at hT
    rw [bind_assoc, hb_ok I _ _ _ (by dsimp only; omega)] at hT
    dsimp only at hT
    simp only [Wrapper.Insts.CoreCmpPartialEqWrapper.eq, hw, bind_ok, if_true, uncurry_eta', decide_true]
    by_cases hg : h1.val = 35615
    · have hne : (h1 != inflate.GZIP_MAGIC) = false := by
        simp only [bne_eq_false_iff_eq, inflate.GZIP_MAGIC]; exact UScalar.eq_of_val_eq hg
      have hc : (#[bitsAt I s.bits 8, bitsAt I (s.bits + 8) 8] != #[31, 139]) = false := by
        have : ¬ ((#[bitsAt I s.bits 8, bitsAt I (s.bits + 8) 8] != #[31, 139]) = true) := by
          rw [arr2]; omega
        simpa using this
      rw [hc] at hT
      simp only [hne, Bool.false_eq_true, if_false]
      step as ⟨sl, hsl⟩
      have hsl' : sl.val = [31#u8, 139#u8] := by rw [hsl]; rfl
      apply WP.spec_bind (crc32_rfc1952 [] 0#u32 (by rw [crc_nil]; rfl) sl)
      intro i hi
      rw [hsl', List.nil_append] at hi
      apply WP.spec_bind (drop_spec I s.bits (C - inp.length + k) _ inp1 16#u32 (by dsimp only; omega)
        (by decide) hrd1)
      rintro σ2 ⟨hσ2, hb2, hrd2⟩
      dsimp only at hσ2 hb2 hrd2
      refine (WP.spec_ok _).mpr ⟨by rw [hσ2]; exact hw.symm, Or.inl ⟨rfl, { s with bits := s.bits + 8 + 8 }, ?_, ?_⟩⟩
      · refine ⟨by dsimp only; omega, h.fits,
          rd_shift I _ (C - inp.length) _ k _ _ _ (by dsimp only; omega) (by rw [show s.bits + 8 + 8 = s.bits + 16 by omega]; exact hrd2),
          by rw [hσ2]; dsimp only; omega, by rw [hσ2]; exact h.out, h.emp, by rw [hσ2]; exact h.last,
          by rw [hσ2]; exact h.fixed, ?_⟩
        rw [hσ2]
        simp only [HdrM, hw]
        refine ⟨[31#u8, 139#u8], by omega, hi, ?_⟩
        rw [hT, ← gzip_bytes]
        have h0 : bitsAt I s.bits 8 = 31 := by omega
        have h1' : bitsAt I (s.bits + 8) 8 = 139 := by omega
        rw [h0, h1']
        simp only [Bool.false_eq_true, if_false]
      · rw [hσ2]; dsimp only; simp only [hrank]; omega
    · have hne : (h1 != inflate.GZIP_MAGIC) = true := by
        simp only [bne_iff_ne, ne_eq, inflate.GZIP_MAGIC]; intro e; apply hg; rw [e]; rfl
      have hc : (#[bitsAt I s.bits 8, bitsAt I (s.bits + 8) 8] != #[31, 139]) = true := by
        rw [arr2]; omega
      rw [hc] at hT
      simp only [hne, if_true]
      refine (WP.spec_ok _).mpr ⟨by exact hw.symm, ?_⟩
      rw [hT, if_pos rfl, bind_assoc, throw_bind_run]
      exact ⟨_, rfl⟩

theorem throw_bind' {α β : Type} (f : Fault) (g : α → M β) : ((throw f : M α) >>= g) = throw f := by
  funext env s; rfl

theorem adler_nil : Inflate.Spec.adler32 (bytesOf []) = 1 := by decide

/-- The relation at the first block, from the header's end. -/
theorem to_block (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (C : Nat) (σ' : inflate.Inflate) (inp' : Slice Std.U8)
    (out : output.Output) (s' : St) (Tm : TmT) (w : Inflate.Spec.Wrapper)
    (hlen : inp'.length ≤ C) (hfits : C ≤ I.size) (hrd : Rd I s'.bits (C - inp'.length) σ'.hold σ'.bits inp')
    (hb : σ'.bits.val < 8) (hout : OutRel ocap B E out σ'.produced s'.out) (hfix : σ'.fixed = false)
    (hlast : σ'.last = false) (hT : Tm = blkK w (envOf I ocap) s') :
    ∃ T s'', InvS I ocap B E { σ' with mode := .Block } T C { σ' with mode := .Block } inp' out s'' ∧
      Tm = bindR T (fun _ s'' => trlK w (envOf I ocap) s'') := by
  refine ⟨blocks (envOf I ocap) s', s', ⟨hlen, hfits, hrd, by show σ'.bits.val < 32; omega, hout, fun h => by simp [hfix] at h, ?_,
    Or.inl hb, rfl, rfl⟩, ?_⟩
  · unfold ModeInv
    refine ⟨8 * I.size + 1, by unfold Fuel; omega, ?_⟩
    simp only [hlast, afterBlock, Bool.false_eq_true, if_false]
    rw [blocks_eq, bind_run, read_run]
  · rw [hT, blkK, bind_bindR]

theorem byte2_short {α : Type} (I : ByteArray) (f : Nat → M α)
    (hf : ∀ x, ∃ g : Nat → M α, f x = byte >>= g)
    (s : St) (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + 16) :
    ∃ s', (byte >>= f) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  by_cases h8 : s.bits + 8 ≤ 8 * I.size
  · rw [show (byte : M Nat) = field 8 from rfl, field_bind_ok I 8 _ s h8]
    obtain ⟨g, hg⟩ := hf (bitsAt I s.bits 8)
    rw [hg]
    exact field_bind_short I 8 _ _ (by show s.bits + 8 ≤ 8 * I.size; omega) (by show 8 * I.size < s.bits + 8 + 8; omega)
  · exact field_bind_short I 8 _ s hs (by omega)

set_option maxHeartbeats 2000000 in
/-- The zlib header. -/
theorem zl_header_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Header)
    (hw : σ.wrapper = .Zlib) :
    inflate.Inflate.header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨hb16, hck1, hck2, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; have := h.len; omega
  unfold inflate.Inflate.header
  obtain ⟨⟨b, σ1, inp1⟩, hneq, k, hk, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt, hge⟩ :=
    ok_of_spec (need_spec I s.bits (C - inp.length) σ inp 16#u32 (by decide) hrd)
  rw [hneq, bind_ok]
  dsimp only at hk hinp1 hσ1 hb1 hrd1 hbt hbf hlt hge
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  dsimp only at hb1 hrd1 hbt hbf hlt
  have hil1 := inp_len_drop inp inp1 k hinp1
  have h8 := h.b8
  have h16 : (16#u32 : Std.U32).val = 16 := rfl
  have hlenC := h.len
  cases b with
  | false =>
    have hz := hbf rfl
    have hb1' : b1.val < 16 := by
      have := hbt.not.mp (by simp); simp at this; exact this
    refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
      (by simp only [HdrM, hw, hm]; exact ⟨hb1', hck1, hck2, hT⟩), rfl, hz, fun hC => ?_⟩
    rw [hT]
    unfold zlibHeader
    rw [bind_assoc, ← starveF_empty (envOf I ocap), ← h.emp]
    apply byte2_short I _ _ s hsI (by have := hrd1.at_; have := hrd1.fits; omega)
    intro x; exact ⟨_, bind_assoc _ _ _⟩
  | true =>
    have hb16' : b1.val = 16 := need_bytes σ.bits.val b1.val k 16 h8 (by decide) hb16 hb1 (hbt.mp rfl) hlt
    have hsI16 : s.bits + 16 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    have hhold : h1.val = bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 := by
      rw [hrd1.held, hb16', show (16 : Nat) = 8 + 8 from rfl, bitsAt_add]; rfl
    have hl0 := bitsAt_lt I s.bits 8
    have hl1 := bitsAt_lt I (s.bits + 8) 8
    unfold zlibHeader at hT
    rw [bind_assoc, show (byte : M Nat) = field 8 from rfl, field_bind_ok I 8 _ s (by omega)] at hT
    rw [bind_assoc, field_bind_ok I 8 _ _ (by dsimp only; omega)] at hT
    dsimp only at hT
    simp only [Wrapper.Insts.CoreCmpPartialEqWrapper.eq, hw, bind_ok, if_true, decide_true, uncurry_eta']
    rw [if_neg (by simp [Wrapper.read_discriminant])]
    set m := bitsAt I s.bits 8 with hmdef
    set f := bitsAt I (s.bits + 8) 8 with hfdef
    apply WP.spec_bind (peek_spec _ 8#u32 (by decide)); intro i hi
    have ei : i.val = m := by rw [hi]; dsimp only; rw [hhold]; simp; omega
    step as ⟨i1, hi1⟩
    have ei1 : i1.val = m * 256 := by
      rw [hi1, ei, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega
    apply WP.spec_bind (peek_spec _ 16#u32 (by decide)); intro i2 hi2
    have ei2 : i2.val = m + 256 * f := by rw [hi2]; dsimp only; rw [hhold]; simp; omega
    step as ⟨i3, hi3⟩
    have ei3 : i3.val = f := by rw [hi3, ei2]; omega
    step as ⟨i4, hi4⟩
    have ei4 : i4.val = m * 256 + f := by rw [hi4, ei1, ei3]
    simp only [core.num.U32.is_multiple_of, UScalar.is_multiple_of, bind_ok]
    have h31 : (31#u32 : Std.U32).val = 31 := rfl
    rw [ei4, h31]
    by_cases P1 : (m * 256 + f) % 31 = 0
    · rw [if_pos (by simp [P1])]
      have c1 : (((m * 256 + f) % 31 != 0) = true) = False := by simp [P1]
      apply WP.spec_bind (peek_spec _ 4#u32 (by decide)); intro i5 hi5
      have ei5 : i5.val = m % 16 := by rw [hi5]; dsimp only; rw [hhold]; simp; omega
      obtain ⟨y1, hy1, hy1e⟩ := u16_try_u32 i5 (by omega)
      rw [hy1e]
      simp only [bind_ok, lift, core.result.Result.unwrap_or]
      have hDM : inflate.DEFLATE_METHOD.val = 8 := by unfold inflate.DEFLATE_METHOD; rfl
      by_cases P2 : m % 16 = 8
      · have c2 : ((m % 16 != 8) = true) = False := by simp [P2]
        rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hy1, ei5, hDM, P2])]
        step as ⟨i7, hi7⟩
        have ei8 : (i7 &&& 15#u64).val = m / 16 := by
          rw [UScalar.val_and, show (15#u64 : Std.U64).val = 2 ^ 4 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, hi7, Nat.shiftRight_eq_div_pow, hhold]; omega
        have hWM : inflate.WINDOW_BITS_MAX.val = 7 := by unfold inflate.WINDOW_BITS_MAX; rfl
        by_cases P3 : m / 16 ≤ 7
        · have c3 : (m / 16 + 8 > 15) = False := by simp; omega
          rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, ei8, hWM]; omega)]
          have ei9 : (h1 &&& inflate.PRESET_DICTIONARY).val = (f / 32 % 2) * 8192 := by
            rw [UScalar.val_and, show (inflate.PRESET_DICTIONARY : Std.U64).val = 1 * 2 ^ 13 by
              unfold inflate.PRESET_DICTIONARY; rfl, and_mul_pow, and_one_mod, hhold]
            have e1 : (m + 256 * f) / 2 ^ 13 = f / 32 := by
              rw [show (2 : Nat) ^ 13 = 256 * 32 from rfl, ← Nat.div_div_eq_div_mul]
              congr 1; omega
            rw [e1]; rfl
          apply WP.spec_bind (drop_spec I s.bits (C - inp.length + k) _ inp1 16#u32 (by dsimp only; omega)
            (by decide) hrd1)
          rintro σ2 ⟨hσ2, hb2, hrd2⟩
          dsimp only at hσ2 hb2 hrd2
          have hf32 : (f &&& 32) = (f / 32 % 2) * 32 := by
            have := and_mul_pow f 1 5; rw [and_one_mod] at this; simpa using this
          simp only [c1, c2, c3, if_false, if_true, Bool.false_eq_true] at hT
          by_cases P4 : f / 32 % 2 = 0
          · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [ei9, P4]; rfl)]
            have c4 : ((f &&& 32 != 0) = true) = False := by simp [hf32, P4]
            simp only [c4, if_false, Bool.false_eq_true, pure_bind] at hT
            refine (WP.spec_ok _).mpr ⟨by rw [hσ2]; exact hw.symm, Or.inr ⟨rfl, ?_, ?_⟩⟩
            · rw [hw]; simp only [cksOf, adler_nil]; rfl
            · rw [hw]
              apply to_block I ocap B E C _ inp1 out { s with bits := s.bits + 8 + 8 } Tm _ (by om) h.fits
                (rd_shift I _ (C - inp.length) _ k _ _ _ (by om)
                  (by rw [show s.bits + 8 + 8 = s.bits + 16 by omega]; rw [hσ2]; exact hrd2))
                (by rw [hσ2]; dsimp only; omega) (by rw [hσ2]; exact h.out) (by rw [hσ2]; exact h.fixed)
                (by rw [hσ2]; exact h.last)
              rw [hT]; rfl
          · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [ei9] at this; simp at this; omega)]
            have c4 : ((f &&& 32 != 0) = true) = True := by simp [hf32]; omega
            simp only [c4, if_true] at hT
            refine (WP.spec_ok _).mpr ⟨by rw [hσ2]; exact hw.symm, Or.inl ⟨rfl, { s with bits := s.bits + 8 + 8 }, ?_, ?_⟩⟩
            · refine ⟨by om, h.fits,
                rd_shift I _ (C - inp.length) _ k _ _ _ (by om)
                  (by rw [show s.bits + 8 + 8 = s.bits + 16 by omega]; rw [hσ2]; exact hrd2),
                by rw [hσ2]; dsimp only; omega, by rw [hσ2]; exact h.out, h.emp, by rw [hσ2]; exact h.last,
                by rw [hσ2]; exact h.fixed, ?_⟩
              rw [hσ2]
              simp only [HdrM, hw]
              refine ⟨by om, by decide, by decide, ?_⟩
              rw [hT, bind_assoc]
              congr 1
            · rw [hσ2]; simp only [hrank]; om
        · have c3 : (m / 16 + 8 > 15) = True := by simp; omega
          rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, ei8, hWM]; omega)]
          simp only [c1, c2, c3, if_false, if_true, Bool.false_eq_true] at hT
          refine (WP.spec_ok _).mpr ⟨by exact hw.symm, ?_⟩
          rw [hT, bind_assoc, throw_bind_run]; exact ⟨_, rfl⟩
      · have c2 : ((m % 16 != 8) = true) = True := by simp [P2]
        rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [hy1, ei5, hDM] at this; exact P2 this)]
        simp only [c1, c2, if_false, if_true, Bool.false_eq_true] at hT
        refine (WP.spec_ok _).mpr ⟨by exact hw.symm, ?_⟩
        rw [hT, bind_assoc, throw_bind_run]; exact ⟨_, rfl⟩
    · rw [if_neg (by simp [P1])]
      have c1 : (((m * 256 + f) % 31 != 0) = true) = True := by simp [P1]
      simp only [c1, if_true] at hT
      refine (WP.spec_ok _).mpr ⟨by exact hw.symm, ?_⟩
      rw [hT, bind_assoc, throw_bind_run]; exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Header bits and flags -/

theorem flag_iff (σ : inflate.Inflate) (flg : Nat) (hF : FlagsOK σ flg) (F : Std.U16) (j : Nat)
    (hFv : F.val = 2 ^ j * 2 ^ 8) :
    ((σ.flags &&& F) != 0#u16) = ((flg &&& 2 ^ j) != 0) := by
  obtain ⟨hl, hv, -⟩ := hF
  have e : (σ.flags &&& F).val = (flg &&& 2 ^ j) * 2 ^ 8 := by
    rw [UScalar.val_and, hFv, and_mul_pow, hv]
    congr 2; omega
  have hz : ((σ.flags &&& F) != 0#u16) = true ↔ ((flg &&& 2 ^ j) != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h1 h2; apply h1; apply UScalar.eq_of_val_eq; rw [e, h2]; rfl
    · intro h1 h2; apply h1; have := congrArg UScalar.val h2; rw [e] at this; simp at this; exact this
  cases h1 : ((σ.flags &&& F) != 0#u16) <;> cases h2 : ((flg &&& 2 ^ j) != 0) <;> simp_all

theorem hcrc_iff (σ : inflate.Inflate) (flg : Nat) (hF : FlagsOK σ flg) :
    ((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = ((flg &&& 2) != 0) :=
  flag_iff σ flg hF _ 1 (by unfold inflate.HEADER_CRC; rfl)

theorem extra_iff (σ : inflate.Inflate) (flg : Nat) (hF : FlagsOK σ flg) :
    ((σ.flags &&& inflate.EXTRA) != 0#u16) = ((flg &&& 4) != 0) :=
  flag_iff σ flg hF _ 2 (by unfold inflate.EXTRA; rfl)

theorem name_iff (σ : inflate.Inflate) (flg : Nat) (hF : FlagsOK σ flg) :
    ((σ.flags &&& inflate.NAME) != 0#u16) = ((flg &&& 8) != 0) :=
  flag_iff σ flg hF _ 3 (by unfold inflate.NAME; rfl)

theorem comment_iff (σ : inflate.Inflate) (flg : Nat) (hF : FlagsOK σ flg) :
    ((σ.flags &&& inflate.COMMENT) != 0#u16) = ((flg &&& 16) != 0) :=
  flag_iff σ flg hF _ 4 (by unfold inflate.COMMENT; rfl)

/-- Byte `a / 8` of a field read from a byte boundary. -/
theorem bitsAt_byte_of (I : ByteArray) (p a b : Nat) :
    bitsAt I p (a + 8 + b) / 2 ^ a % 256 = bitsAt I (p + a) 8 := by
  rw [bitsAt_add, bitsAt_add]
  have h1 := bitsAt_lt I p a
  have h2 := bitsAt_lt I (p + a) 8
  have hp := Nat.two_pow_pos a
  rw [show bitsAt I p a + 2 ^ a * bitsAt I (p + a) 8 + 2 ^ (a + 8) * bitsAt I (p + (a + 8)) b =
    bitsAt I p a + (bitsAt I (p + a) 8 + 2 ^ 8 * bitsAt I (p + (a + 8)) b) * 2 ^ a by rw [Nat.pow_add]; ring,
    Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]
  omega

/-- What `header_bits` leaves. -/
def HBPost (I : ByteArray) (pos c n : Nat) (L : List Std.U8) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (o : Option Std.U32) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  ∃ k, k ≤ inp.length ∧ inp'.val = inp.val.drop k ∧
  match o with
  | none => σ' = { σ with hold := σ'.hold, bits := σ'.bits } ∧ inp'.length = 0 ∧
      σ'.bits.val = σ.bits.val + 8 * k ∧ σ'.bits.val < 8 * n ∧ Rd I pos (c + k) σ'.hold σ'.bits inp'
  | some v => v.val = bitsAt I pos (8 * n) ∧
      σ' = { σ with hold := σ'.hold, bits := σ'.bits, check := σ'.check } ∧ σ'.bits.val = 0 ∧
      Rd I (pos + 8 * n) (c + k) σ'.hold σ'.bits inp' ∧
      ∃ ib : List Std.U8, ib.length = n ∧ (∀ j < n, (ib[j]!).val = (I.get! (pos / 8 + j)).toNat) ∧
        (((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true → σ'.check.val = crc32 (bytesOf (L ++ ib))) ∧
        (((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = false → σ'.check = σ.check)

theorem header_bits_spec (I : ByteArray) (pos c n : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (count : Std.U32) (hn : count.val = 8 * n) (hn4 : n ≤ 4) (hrd : Rd I pos c σ.hold σ.bits inp)
    (h8 : σ.bits.val % 8 = 0) (hp8 : pos % 8 = 0) (hlt : σ.bits.val ≤ count.val) (L : List Std.U8)
    (hck : ((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true → σ.check.val = crc32 (bytesOf L)) :
    σ.header_bits inp count ⦃ r => HBPost I pos c n L σ inp r.1 r.2.1 r.2.2 ⦄ := by
  unfold inflate.Inflate.header_bits
  apply WP.spec_bind (take_spec I pos c σ inp count (by omega) hrd)
  rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp, hσ1, hlt1, hge, hm⟩
  dsimp only at hk hinp hσ1 hlt1 hge hm
  cases o with
  | none =>
    simp only [uncurry_eta', core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    obtain ⟨hz, hb, hbl, hrd1⟩ := hm
    refine (WP.spec_ok _).mpr ?_
    unfold HBPost
    exact ⟨k, hk, hinp, hσ1, hz, hb, by rw [← hn]; exact hbl, hrd1⟩
  | some v =>
    simp only [uncurry_eta', core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift]
    obtain ⟨hv, hb, hrd1⟩ := hm
    have hb0 : σ1.bits.val = 0 := by
      by_cases hl : σ.bits.val < count.val
      · have := hlt1 hl; omega
      · have := hge (by omega); omega
    have hfl : σ1.flags = σ.flags := by rw [hσ1]
    have hc1 : σ1.check = σ.check := by rw [hσ1]
    rw [hn] at hv hrd1
    have hib : ∀ j < n, ((core.num.U32.to_le_bytes v).val[j]!).val = (I.get! (pos / 8 + j)).toNat := by
      intro j hj
      rw [le_bytes_val v j (by omega), hv]
      have := bitsAt_byte_of I pos (8 * j) (8 * n - 8 * j - 8)
      rw [show 8 * j + 8 + (8 * n - 8 * j - 8) = 8 * n by omega, Nat.pow_mul] at this
      rw [show (256 : Nat) ^ j = (2 ^ 8) ^ j by norm_num, this,
        show pos + 8 * j = 8 * (pos / 8 + j) by omega, bitsAt_byte]
    have hlen : (core.num.U32.to_le_bytes v).val.length = 4 := by simp [core.num.U32.to_le_bytes]
    by_cases hh : ((σ1.flags &&& inflate.HEADER_CRC) != 0#u16) = true
    · rw [if_pos hh]
      step as ⟨i1, hi1⟩
      apply WP.spec_bind (index_spec i1); intro i2 hi2
      have hi2n : i2.val = n := by rw [hi2, hi1, hn]; simp
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.get]
      rw [if_pos (by simp [Array.to_slice, hlen]; omega), bind_ok]
      simp only [core.option.Option.unwrap_or_default, bind_ok]
      apply WP.spec_bind (crc32_rfc1952 L σ1.check (by rw [hc1]; exact hck (by rw [← hfl]; exact hh)) _)
      intro i3 hi3
      refine (WP.spec_ok _).mpr ?_
      unfold HBPost
      refine ⟨k, hk, hinp, hv, ?_, hb0, hrd1,
        (core.num.U32.to_le_bytes v).val.take n, by simp [hlen]; omega, fun j hj => ?_, fun _ => ?_, ?_⟩
      · rw [hσ1]
      · rw [getElem!_pos _ j (by simp [hlen]; omega), List.getElem_take,
          ← getElem!_pos _ j (by omega)]; exact hib j hj
      · rw [hi3]; congr 3
        simp [Slice.from_val, Array.to_slice, List.slice, hi2n]
      · intro h; rw [hfl] at hh; rw [hh] at h; exact absurd h (by simp)
    · rw [if_neg hh]
      refine (WP.spec_ok _).mpr ?_
      unfold HBPost
      refine ⟨k, hk, hinp, hv, ?_, hb0, hrd1,
        (core.num.U32.to_le_bytes v).val.take n, by simp [hlen]; omega, fun j hj => ?_, ?_, fun _ => hc1⟩
      · rw [hσ1]
      · rw [getElem!_pos _ j (by simp [hlen]; omega), List.getElem_take,
          ← getElem!_pos _ j (by omega)]; exact hib j hj
      · intro h; rw [hfl] at hh; exact absurd h hh

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The gzip header's fixed fields -/

theorem hbytes_of (I : ByteArray) (ocap : Option Nat) (n : Nat) (L ib : List Std.U8) (s : St)
    (hs8 : s.bits % 8 = 0) (hk : s.bits + 8 * n ≤ 8 * I.size) (hl : ib.length = n)
    (hib : ∀ j < n, (ib[j]!).val = (I.get! (s.bits / 8 + j)).toNat) :
    hbytes n (bytesOf L) (envOf I ocap) s = .ok (bytesOf (L ++ ib)) { s with bits := s.bits + 8 * n } :=
  hbytes_ok I ocap n (s.bits / 8) L ib s (by omega) (by omega) hl hib

theorem hbytes_starve {α : Type} (I : ByteArray) (ocap : Option Nat) (n : Nat) (H : ByteArray)
    (K : ByteArray → M α) (s : St) (hs8 : s.bits % 8 = 0) (hs : s.bits ≤ 8 * I.size)
    (hk : 8 * I.size < s.bits + 8 * n) :
    ∃ s', (hbytes n H >>= K) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  have hc : s.bits = 8 * (s.bits / 8) := by omega
  have h1 : s.bits / 8 ≤ I.size := by omega
  have h2 : I.size < s.bits / 8 + n := by omega
  obtain ⟨s', hs'⟩ := hbytes_short I ocap n (s.bits / 8) H s hc h1 h2
  exact ⟨s', by rw [bind_run, hs']⟩

theorem hck_after (σ σ' : inflate.Inflate) (flg : Nat) (L ib : List Std.U8) (hF : FlagsOK σ flg)
    (hH : HCk σ flg L)
    (h1 : ((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true → σ'.check.val = crc32 (bytesOf (L ++ ib)))
    (h2 : ((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = false → σ'.check = σ.check) :
    HCk σ' flg (L ++ ib) := by
  rw [hcrc_iff σ flg hF] at h1 h2
  refine ⟨?_, h1⟩
  cases hc : ((flg &&& 2) != 0)
  · rw [h2 hc]; exact hH.1
  · exact ⟨_, h1 hc⟩

set_option maxHeartbeats 1000000 in
theorem time_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Time)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb, hF, hH, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have h8 := h.b8
  have hlenC := h.len
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.gzip_header
  rw [hm]
  apply WP.spec_bind (header_bits_spec I s.bits (C - inp.length) 4 σ inp 32#u32 rfl (by omega) hrd h8
    (by omega) (by show σ.bits.val ≤ 32; omega) L (fun hh => hH.2 (by rw [← hcrc_iff σ flg hF]; exact hh)))
  rintro ⟨o, σ1, inp1⟩ hpost
  unfold HBPost at hpost
  obtain ⟨k, hk, hinp, hpost⟩ := hpost
  dsimp only at hinp hpost
  have hil1 := inp_len_drop inp inp1 k hinp
  have hT0 := hT
  rw [gzTimeK_eq, bind_assoc] at hT
  cases o with
  | none =>
    obtain ⟨hσ1, hz, hb1, hbl, hrd1⟩ := hpost
    obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
    simp only [uncurry_eta', core.option.Option.map, core.option.Option.map_or, bind_ok]
    refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
      ?_, rfl, hz, fun hC => ?_⟩
    · simp only [HdrM, hw, hm]
      exact ⟨L, flg, hbl, hF, hH, hT0⟩
    · rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
      have := hrd1.at_
      dsimp only at hb1 hbl this
      exact hbytes_starve I ocap 4 _ _ s (by omega) hsI (by omega)
  | some v =>
    obtain ⟨hv, hσ1, hb1, hrd1, ib, hib, hibv, hc1, hc2⟩ := hpost
    obtain ⟨h1, b1, c1, rfl⟩ : ∃ h1 b1 c1, σ1 = { σ with hold := h1, bits := b1, check := c1 } :=
      ⟨_, _, _, hσ1⟩
    dsimp only at hb1 hrd1 hc1 hc2
    simp only [uncurry_eta', core.option.Option.map, core.option.Option.map_or, bind_ok,
      inflate.Inflate.gzip_header.closure.Insts.CoreOpsFunctionFnOnceTupleU32Mode.call_once,
      P.Insts.CoreOpsFunctionFnOnceTupleModeStep, P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
      inflate.Step.Next.constructor, bind_tc_ok]
    have hs4 : s.bits + 8 * 4 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    rw [bind_run, hbytes_of I ocap 4 L ib s (by omega) hs4 hib hibv] at hT
    refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨rfl, { s with bits := s.bits + 8 * 4 }, ?_, ?_⟩⟩
    · refine ⟨by om, h.fits, rd_shift I _ (C - inp.length) _ k _ _ _ (by om) hrd1,
        by om, h.out, h.emp, h.last, h.fixed, ?_⟩
      simp only [HdrM, hw]
      exact ⟨L ++ ib, flg, by om, hF,
        hck_after σ { σ with hold := h1, bits := b1, check := c1 } flg L ib hF hH hc1 hc2, hT⟩
    · have := hrd1.at_
      simp only [hrank, hm]; om

set_option maxHeartbeats 1000000 in
theorem system_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .System)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb, hF, hH, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have h8 := h.b8
  have hlenC := h.len
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.gzip_header
  rw [hm]
  apply WP.spec_bind (header_bits_spec I s.bits (C - inp.length) 2 σ inp 16#u32 rfl (by omega) hrd h8
    (by omega) (by show σ.bits.val ≤ 16; omega) L (fun hh => hH.2 (by rw [← hcrc_iff σ flg hF]; exact hh)))
  rintro ⟨o, σ1, inp1⟩ hpost
  unfold HBPost at hpost
  obtain ⟨k, hk, hinp, hpost⟩ := hpost
  dsimp only at hinp hpost
  have hil1 := inp_len_drop inp inp1 k hinp
  have hT0 := hT
  unfold gzSysK at hT
  rw [bind_assoc] at hT
  cases o with
  | none =>
    obtain ⟨hσ1, hz, hb1, hbl, hrd1⟩ := hpost
    obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
    simp only [uncurry_eta', core.option.Option.map, core.option.Option.map_or, bind_ok]
    refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
      ?_, rfl, hz, fun hC => ?_⟩
    · simp only [HdrM, hw, hm]
      exact ⟨L, flg, hbl, hF, hH, hT0⟩
    · rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
      have := hrd1.at_
      dsimp only at hb1 hbl this
      exact hbytes_starve I ocap 2 _ _ s (by omega) hsI (by omega)
  | some v =>
    obtain ⟨hv, hσ1, hb1, hrd1, ib, hib, hibv, hc1, hc2⟩ := hpost
    obtain ⟨h1, b1, c1, rfl⟩ : ∃ h1 b1 c1, σ1 = { σ with hold := h1, bits := b1, check := c1 } :=
      ⟨_, _, _, hσ1⟩
    dsimp only at hb1 hrd1 hc1 hc2
    simp only [uncurry_eta', core.option.Option.map, core.option.Option.map_or, bind_ok,
      inflate.Inflate.gzip_header.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Mode.call_once,
      P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
      inflate.Step.Next.constructor, bind_tc_ok]
    have hs4 : s.bits + 8 * 2 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    rw [bind_run, hbytes_of I ocap 2 L ib s (by omega) hs4 hib hibv] at hT
    refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨rfl, { s with bits := s.bits + 8 * 2 }, ?_, ?_⟩⟩
    · refine ⟨by om, h.fits, rd_shift I _ (C - inp.length) _ k _ _ _ (by om) hrd1,
        by om, h.out, h.emp, h.last, h.fixed, ?_⟩
      simp only [HdrM, hw]
      exact ⟨L ++ ib, flg, by om, fun _ => by om, hF,
        hck_after σ { σ with hold := h1, bits := b1, check := c1 } flg L ib hF hH hc1 hc2, hT⟩
    · have := hrd1.at_
      simp only [hrank, hm]; om

theorem push2_eq (I : ByteArray) (L ib : List Std.U8) (p : Nat) (hs8 : p % 8 = 0) (hl : ib.length = 2)
    (hib : ∀ j < 2, (ib[j]!).val = (I.get! (p / 8 + j)).toNat) :
    ((bytesOf L).push (bitsAt I p 8).toUInt8).push (bitsAt I (p + 8) 8).toUInt8 = bytesOf (L ++ ib) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, ib = [a, b] := by
    match ib, hl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have ha := hib 0 (by omega)
  have hb := hib 1 (by omega)
  simp only [Nat.add_zero] at ha hb
  rw [show p = 8 * (p / 8) by omega, byte_of_input I _ a (by simpa using ha),
    show 8 * (p / 8) + 8 = 8 * (p / 8 + 1) by omega, byte_of_input I _ b (by simpa using hb),
    ← bytesOf_push, ← bytesOf_push, List.append_assoc]
  rfl

theorem hb2_ok' {α : Type} (I : ByteArray) (ocap : Option Nat) (H : ByteArray) (s : St)
    (K : Nat → Nat → ByteArray → M α) (hk : s.bits + 16 ≤ 8 * I.size) :
    (headerByte H >>= fun x => headerByte x.2 >>= fun y => K x.1 y.1 y.2) (envOf I ocap) s =
      K (bitsAt I s.bits 8) (bitsAt I (s.bits + 8) 8)
        ((H.push (bitsAt I s.bits 8).toUInt8).push (bitsAt I (s.bits + 8) 8).toUInt8) (envOf I ocap)
        { s with bits := s.bits + 16 } := by
  rw [hb_ok I _ _ s (by omega)]
  dsimp only
  rw [hb_ok I _ _ _ (by dsimp only; omega)]

/-- Two header bytes read and kept. -/
theorem hb2_ok {α : Type} (I : ByteArray) (ocap : Option Nat) (L ib : List Std.U8) (s : St)
    (K : Nat → Nat → ByteArray → M α)
    (hs8 : s.bits % 8 = 0) (hk : s.bits + 16 ≤ 8 * I.size) (hl : ib.length = 2)
    (hib : ∀ j < 2, (ib[j]!).val = (I.get! (s.bits / 8 + j)).toNat) :
    (headerByte (bytesOf L) >>= fun x => headerByte x.2 >>= fun y => K x.1 y.1 y.2) (envOf I ocap) s =
      K (bitsAt I s.bits 8) (bitsAt I (s.bits + 8) 8) (bytesOf (L ++ ib)) (envOf I ocap)
        { s with bits := s.bits + 16 } := by
  rw [hb_ok I _ _ s (by omega)]
  dsimp only
  rw [hb_ok I _ _ _ (by dsimp only; omega)]
  dsimp only
  obtain ⟨a, b, rfl⟩ : ∃ a b, ib = [a, b] := by
    match ib, hl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have ha := hib 0 (by omega)
  have hb := hib 1 (by omega)
  simp only [Nat.add_zero] at ha hb
  rw [show s.bits = 8 * (s.bits / 8) by omega, byte_of_input I _ a (by simpa using ha),
    show 8 * (s.bits / 8) + 8 = 8 * (s.bits / 8 + 1) by omega, byte_of_input I _ b (by simpa using hb),
    ← bytesOf_push, ← bytesOf_push, List.append_assoc]
  rw [show 8 * (s.bits / 8 + 1) = 8 * (s.bits / 8) + 8 by omega, ← show s.bits = 8 * (s.bits / 8) by omega]
  rfl

set_option maxHeartbeats 1000000 in
theorem extraLength_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .ExtraLength)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb, hb0, hF, hH, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have h8 := h.b8
  have hlenC := h.len
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.gzip_header inflate.Inflate.extra_length
  rw [hm]
  simp only [lift, bind_tc_ok, bind_ok]
  rw [extra_iff σ flg hF]
  by_cases hE : ((flg &&& 4) != 0) = true
  · rw [if_pos hE]
    simp only [Std.bind_assoc]
    have hT0 := hT
    let K : Nat → Nat → ByteArray → M (ByteArray × Nat) := fun a b H =>
      hbytes (a + 256 * b) H >>= fun h => gzNameK flg h >>= fun _ => blkK .gzip
    have e : (gzExtraK flg (bytesOf L) >>= fun _ => blkK .gzip) =
        (headerByte (bytesOf L) >>= fun x => headerByte x.2 >>= fun y => K x.1 y.1 y.2) := by
      unfold gzExtraK; rw [if_pos hE]; simp only [bind_assoc]; rfl
    rw [e] at hT
    apply WP.spec_bind (header_bits_spec I s.bits (C - inp.length) 2 σ inp 16#u32 rfl (by omega) hrd h8
      (by omega) (by show σ.bits.val ≤ 16; omega) L (fun hh => hH.2 (by rw [← hcrc_iff σ flg hF]; exact hh)))
    rintro ⟨o, σ1, inp1⟩ hpost
    unfold HBPost at hpost
    obtain ⟨k, hk, hinp, hpost⟩ := hpost
    dsimp only at hinp hpost
    have hil1 := inp_len_drop inp inp1 k hinp
    cases o with
    | none =>
      obtain ⟨hσ1, hz, hb1, hbl, hrd1⟩ := hpost
      obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
      simp only [uncurry_eta', core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.map_or]
      refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
        ?_, rfl, hz, fun hC => ?_⟩
      · simp only [HdrM, hw, hm]
        exact ⟨L, flg, hbl, fun hh => absurd hE (by rw [hh]; simp), hF, hH, hT0⟩
      · rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
        have := hrd1.at_
        dsimp only at hb1 hbl this
        exact hb2_short I _ _ (fun x => ⟨_, rfl⟩) s hsI (by omega)
    | some v =>
      obtain ⟨hv, hσ1, hb1, hrd1, ib, hib, hibv, hc1, hc2⟩ := hpost
      obtain ⟨h1, b1, c1, rfl⟩ : ∃ h1 b1 c1, σ1 = { σ with hold := h1, bits := b1, check := c1 } :=
        ⟨_, _, _, hσ1⟩
      dsimp only at hb1 hrd1 hc1 hc2
      simp only [uncurry_eta', core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, bind_ok,
        core.option.Option.map_or, P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
        inflate.Step.Next.constructor]
      have hs4 : s.bits + 16 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
      rw [hb2_ok I ocap L ib s K (by omega) hs4 hib hibv] at hT
      have hvv : v.val = bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 := by
        rw [hv, show 8 * 2 = 8 + 8 from rfl, bitsAt_add]; rfl
      refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨rfl, { s with bits := s.bits + 16 }, ?_, ?_⟩⟩
      · refine ⟨by om, h.fits, rd_shift I _ (C - inp.length) _ k _ _ _ (by om)
          (by rw [show s.bits + 16 = s.bits + 8 * 2 from rfl]; exact hrd1),
          by om, h.out, h.emp, h.last, h.fixed, ?_⟩
        simp only [HdrM, hw]
        refine ⟨L ++ ib, flg, by om, hF,
          hck_after σ { σ with hold := h1, bits := b1, check := c1 } flg L ib hF hH hc1 hc2, ?_⟩
        rw [if_pos hE, hT, hvv]
      · have := hrd1.at_
        simp only [hrank, hm]; om
  · rw [if_neg hE]
    simp only [uncurry_eta', bind_ok, bind_tc_ok, core.option.Option.map_or, P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
      inflate.Step.Next.constructor, bind_tc_ok]
    have hE' : ((flg &&& 4) != 0) = false := by simpa using hE
    have hbz := hb0 hE'
    refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨rfl, s, ?_, ?_⟩⟩
    · refine ⟨h.len, h.fits, h.rd, h.b8, h.out, h.emp, h.last, h.fixed, ?_⟩
      simp only [HdrM, hw]
      refine ⟨L, flg, hbz, hF, hH, ?_⟩
      rw [if_neg hE, hT, pure_bind]
      unfold gzExtraK; rw [if_neg hE]
    · simp only [hrank, hm]; om

set_option maxHeartbeats 2000000 in
theorem flags_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Flags)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, hb16, hck, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have h8 := h.b8
  have hlenC := h.len
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  let K : Nat → Nat → ByteArray → M (ByteArray × Nat) := fun a b H =>
    (do
      if (a != 8) = true then throw Fault.method
      if (b &&& 224 != 0) = true then throw Fault.headerFlags
      gzTimeK b H) >>= fun _ => blkK .gzip
  have e : (gzFlagsK (bytesOf L) >>= fun _ => blkK .gzip) =
      (headerByte (bytesOf L) >>= fun x => headerByte x.2 >>= fun y => K x.1 y.1 y.2) := by
    unfold gzFlagsK; simp only [bind_assoc]; rfl
  have hT0 := hT
  rw [e] at hT
  unfold inflate.Inflate.gzip_header inflate.Inflate.gzip_flags
  rw [hm]
  apply WP.spec_bind (need_spec I s.bits (C - inp.length) σ inp 16#u32 (by decide) hrd)
  rintro ⟨b, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt, hge⟩
  dsimp only at hk hinp1 hσ1 hb1 hrd1 hbt hbf hlt hge
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  dsimp only at hb1 hrd1 hbt hbf hlt
  have hil1 := inp_len_drop inp inp1 k hinp1
  have h16 : (16#u32 : Std.U32).val = 16 := rfl
  cases b with
  | false =>
    have hz := hbf rfl
    have hb1' : b1.val < 16 := by
      have := hbt.not.mp (by simp); simp at this; exact this
    simp only [uncurry_eta', bind_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
      (by simp only [HdrM, hw, hm]; exact ⟨L, hb1', hck, hT0⟩), rfl, hz, fun hC => ?_⟩
    rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
    have := hrd1.at_
    exact hb2_short I _ _ (fun x => ⟨_, rfl⟩) s hsI (by omega)
  | true =>
    have hb16' : b1.val = 16 := need_bytes σ.bits.val b1.val k 16 h8 (by decide) hb16 hb1 (hbt.mp rfl) hlt
    have hsI16 : s.bits + 16 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    have hhold : h1.val = bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 := by
      rw [hrd1.held, hb16', show (16 : Nat) = 8 + 8 from rfl, bitsAt_add]; rfl
    set m := bitsAt I s.bits 8 with hmdef
    set f := bitsAt I (s.bits + 8) 8 with hfdef
    have hl0 : m < 256 := bitsAt_lt I s.bits 8
    have hl1 : f < 256 := bitsAt_lt I (s.bits + 8) 8
    simp only [uncurry_eta', bind_ok, bind_tc_ok, if_true]
    apply WP.spec_bind (peek_spec _ 16#u32 (by decide)); intro i hi
    have ei : i.val = m + 256 * f := by rw [hi]; dsimp only; rw [hhold, h16]; omega
    obtain ⟨y, hy, hye⟩ := u16_try_u32 i (by omega)
    rw [hye]
    simp only [bind_ok, lift, core.result.Result.unwrap_or, bind_tc_ok]
    have hDM : inflate.DEFLATE_METHOD.val = 8 := by unfold inflate.DEFLATE_METHOD; rfl
    have hy255 : (y &&& 255#u16).val = m := by
      rw [UScalar.val_and, show (255#u16 : Std.U16).val = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hy, ei]; omega
    -- the spec's verdicts
    rw [hb2_ok' I ocap _ s K hsI16] at hT
    simp only [K] at hT
    rw [← hmdef, ← hfdef] at hT
    by_cases P1 : m = 8
    · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hy255, hDM, P1])]
      have hres : (y &&& inflate.RESERVED_FLAGS).val = (f &&& 224) * 256 := by
        rw [UScalar.val_and, show (inflate.RESERVED_FLAGS : Std.U16).val = 224 * 2 ^ 8 by
          unfold inflate.RESERVED_FLAGS; rfl, and_mul_pow, hy, ei]
        congr 2; omega
      by_cases P2 : f &&& 224 = 0
      · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hres, P2]; rfl)]
        have hFl : FlagsOK { σ with hold := h1, bits := b1, flags := y } f :=
          ⟨hl1, by dsimp only; rw [hy, ei, P1], P2⟩
        apply WP.spec_bind (header_bits_spec I s.bits (C - inp.length + k) 2 _ inp1 16#u32 rfl (by omega) hrd1
          (by dsimp only; omega) (by omega) (by dsimp only; omega) L (fun _ => by dsimp only; exact hck))
        rintro ⟨o, σ2, inp2⟩ hpost
        unfold HBPost at hpost
        obtain ⟨k2, hk2, hinp2, hpost⟩ := hpost
        dsimp only at hinp2 hpost
        have hil2 := inp_len_drop inp1 inp2 k2 hinp2
        cases o with
        | none =>
          obtain ⟨-, -, hb2, hbl, -⟩ := hpost
          omega
        | some v =>
          obtain ⟨hv, hσ2, hb2, hrd2, ib, hib, hibv, hc1, hc2⟩ := hpost
          obtain ⟨h2, b2, c2, rfl⟩ : ∃ h2 b2 c2,
              σ2 = { { σ with hold := h1, bits := b1, flags := y } with hold := h2, bits := b2, check := c2 } :=
            ⟨_, _, _, hσ2⟩
          dsimp only at hb2 hrd2 hc1 hc2
          refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨rfl, { s with bits := s.bits + 16 }, ?_, ?_⟩⟩
          · refine ⟨by om, h.fits, rd_shift I _ (C - inp.length + k) _ k2 _ _ _ (by om)
              (by rw [show s.bits + 16 = s.bits + 8 * 2 from rfl]; exact hrd2),
              by om, h.out, h.emp, h.last, h.fixed, ?_⟩
            simp only [HdrM, hw]
            have hH : HCk { σ with hold := h1, bits := b1, flags := y } f L :=
              ⟨⟨L, hck⟩, fun _ => hck⟩
            refine ⟨L ++ ib, f, by om, hFl,
              hck_after _ { σ with hold := h2, bits := b2, flags := y, check := c2 } f L ib hFl hH hc1 hc2, ?_⟩
            rw [hT, push2_eq I L ib s.bits (by omega) hib hibv]
            have c1 : ((m != 8) = true) = False := by simp [P1]
            have c2 : ((f &&& 224 != 0) = true) = False := by simp [P2]
            simp only [c1, c2, if_false, pure_bind]
          · have := hrd2.at_
            have := hrd1.at_
            simp only [hrank, hm]; om
      · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [hres] at this; simp at this; omega)]
        have c1 : ((m != 8) = true) = False := by simp [P1]
        have c2 : ((f &&& 224 != 0) = true) = True := by simp [P2]
        simp only [c1, c2, if_false, if_true] at hT
        refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
        rw [hT, bind_assoc, throw_bind_run]; exact ⟨_, rfl⟩
    · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [hy255, hDM] at this; exact P1 this)]
      have c1 : ((m != 8) = true) = True := by simp [P1]
      simp only [c1, if_true] at hT
      refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
      rw [hT, bind_assoc, throw_bind_run]; exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Big-endian fields, the dictionary id and the header CRC -/

def beOf (I : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, v => v
  | p, n + 1, v => beOf I (p + 8) n (v * 256 + bitsAt I p 8)

theorem be_rep (I : ByteArray) (ocap : Option Nat) (n v : Nat) (s : St) (hs : s.bits + 8 * n ≤ 8 * I.size) :
    rep n v (fun value => do let b ← field 8; pure (ForInStep.yield (value * 256 + b))) (envOf I ocap) s =
      .ok (beOf I s.bits n v) { s with bits := s.bits + 8 * n } := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, bind_assoc, field_bind_ok I 8 _ s (by omega)]
    simp only [pure_bind]
    rw [ih _ { s with bits := s.bits + 8 } (by show s.bits + 8 + 8 * n ≤ _; omega)]
    simp only [beOf]
    congr 2; omega

theorem be_rep_short {α : Type} (I : ByteArray) (ocap : Option Nat) (n v : Nat) (s : St) (K : Nat → M α)
    (hs : s.bits ≤ 8 * I.size) (h : 8 * I.size < s.bits + 8 * n) :
    ∃ s', (rep n v (fun value => do let b ← field 8; pure (ForInStep.yield (value * 256 + b))) >>= K)
      (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  induction n generalizing v s with
  | zero => omega
  | succ n ih =>
    rw [rep_succ, bind_assoc, bind_assoc]
    by_cases h8 : s.bits + 8 ≤ 8 * I.size
    · rw [field_bind_ok I 8 _ s h8]
      simp only [pure_bind]
      exact ih _ _ (by dsimp only; omega) (by dsimp only; omega)
    · exact field_bind_short I 8 _ s hs (by omega)

theorem bigEndian_eq (n : Nat) :
    bigEndian n = rep n 0 (fun value => do let b ← field 8; pure (ForInStep.yield (value * 256 + b))) := by
  unfold bigEndian byte; simp only [forIn_range_rep, bind_pure]

/-- The step in the header: what `header`, `gzip_header` and the dictionary id do. -/
def HStep (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (Tm : TmT) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output)
    (r : (core.result.Result inflate.Step Error) × inflate.Inflate × Slice Std.U8 × output.Output ×
      (output.Output → output.Output)) : Prop :=
  HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2.1 ∧ r.2.2.2.1 = out ∧
    r.2.2.2.2 = fun o => { out with bytes := o.bytes }

set_option maxHeartbeats 1000000 in
theorem dict_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .DictionaryId)
    (hw : σ.wrapper = .Zlib) :
    inflate.Inflate.step σ inp out ⦃ r => HStep I ocap B E Tm C σ inp out r ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨hb, hc1, hc2, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have h8 := h.b8
  have hlenC := h.len
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.step
  rw [hm]
  apply WP.spec_bind (take_spec I s.bits (C - inp.length) σ inp 32#u32 (by decide) hrd)
  rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hlt1, hge, hmt⟩
  dsimp only at hk hinp1 hσ1 hlt1 hge hmt
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  rw [bigEndian_eq] at hT
  cases o with
  | none =>
    obtain ⟨hz, hb1, hbl, hrd1⟩ := hmt
    dsimp only at hb1 hbl hrd1
    simp only [uncurry_eta', bind_ok, bind_tc_ok]
    refine (WP.spec_ok _).mpr ⟨⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
      ?_, rfl, hz, fun hC => ?_⟩, rfl, rfl⟩
    · simp only [HdrM, hw, hm]; exact ⟨hbl, hc1, hc2, by rw [hT, bigEndian_eq]⟩
    · rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
      have := hrd1.at_
      have h32 : (32#u32 : Std.U32).val = 32 := rfl
      rw [h32] at hbl
      exact be_rep_short I ocap 4 0 s _ hsI (by omega)
  | some v =>
    obtain ⟨hv, hb1, hrd1⟩ := hmt
    dsimp only at hv hb1 hrd1
    simp only [uncurry_eta', bind_ok, bind_tc_ok]
    have h32 : (32#u32 : Std.U32).val = 32 := rfl
    rw [h32] at hrd1
    have hs4 : s.bits + 8 * 4 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    refine (WP.spec_ok _).mpr ⟨⟨rfl, ?_⟩, rfl, rfl⟩
    rw [hT, bind_run, be_rep I ocap 4 0 s hs4]
    exact ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
theorem headerCrc_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .HeaderCrc)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb, hb0, hF, hH, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have h8 := h.b8
  have hlenC := h.len
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  unfold inflate.Inflate.gzip_header inflate.Inflate.header_crc
  rw [hm]
  simp only [lift, bind_tc_ok, bind_ok]
  rw [hcrc_iff σ flg hF]
  have hT0 := hT
  unfold gzCrcK at hT
  by_cases hE : ((flg &&& 2) != 0) = true
  · rw [if_pos hE]
    rw [if_pos hE, bind_assoc, show (byte : M Nat) = field 8 from rfl] at hT
    apply WP.spec_bind (need_spec I s.bits (C - inp.length) σ inp 16#u32 (by decide) hrd)
    rintro ⟨b, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hb1, hrd1, hbt, hbf, hlt, hge⟩
    dsimp only at hk hinp1 hσ1 hb1 hrd1 hbt hbf hlt hge
    obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
    dsimp only at hb1 hrd1 hbt hbf hlt
    have hil1 := inp_len_drop inp inp1 k hinp1
    have h16 : (16#u32 : Std.U32).val = 16 := rfl
    cases b with
    | false =>
      have hz := hbf rfl
      have hb1' : b1.val < 16 := by
        have := hbt.not.mp (by simp); simp at this; exact this
      simp only [uncurry_eta', bind_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      refine (WP.spec_ok _).mpr ⟨rfl, s, hdrph_wait I ocap B E Tm C σ inp inp1 out s k h1 b1 h hk hil1 hb1 hrd1
        ?_, rfl, hz, fun hC => ?_⟩
      · simp only [HdrM, hw, hm]
        exact ⟨L, flg, hb1', fun hh => absurd hE (by rw [hh]; simp), hF, hH, hT0⟩
      · rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
        have := hrd1.at_
        rw [show (field 8 : M Nat) = byte from rfl]
        exact byte2_short I _ (fun x => ⟨_, bind_assoc _ _ _⟩) s hsI (by omega)
    | true =>
      have hb16' : b1.val = 16 := need_bytes σ.bits.val b1.val k 16 h8 (by decide) hb (hb1) (hbt.mp rfl) hlt
      have hsI16 : s.bits + 16 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
      have hhold : h1.val = bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 := by
        rw [hrd1.held, hb16', show (16 : Nat) = 8 + 8 from rfl, bitsAt_add]; rfl
      rw [field_bind_ok I 8 _ s (by omega)] at hT
      rw [bind_assoc, field_bind_ok I 8 _ _ (by dsimp only; omega)] at hT
      dsimp only at hT
      simp only [uncurry_eta', bind_ok, bind_tc_ok, if_true]
      apply WP.spec_bind (peek_spec _ 16#u32 (by decide)); intro i hi
      have ei : i.val = bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 := by
        rw [hi]; dsimp only; rw [hhold, h16]
        have := bitsAt_lt I s.bits 8; have := bitsAt_lt I (s.bits + 8) 8; omega
      have hck := hH.2 hE
      have ec : (σ.check &&& 65535#u32).val = crc32 (bytesOf L) % 65536 := by
        rw [UScalar.val_and, show (65535#u32 : Std.U32).val = 2 ^ 16 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hck]
      by_cases P : bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 = crc32 (bytesOf L) % 65536
      · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [ei, ec, P])]
        apply WP.spec_bind (drop_spec I s.bits (C - inp.length + k) _ inp1 16#u32 (by dsimp only; omega)
          (by decide) hrd1)
        rintro σ2 ⟨hσ2, hb2, hrd2⟩
        dsimp only at hσ2 hb2 hrd2
        have c1 : ((bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 != crc32 (bytesOf L) % 65536) = true)
          = False := by simp [P]
        simp only [c1, if_false, pure_bind] at hT
        refine (WP.spec_ok _).mpr ⟨by rw [hσ2], Or.inr ⟨rfl, by rw [hw]; rfl, ?_⟩⟩
        obtain ⟨T, s'', hI, hTm⟩ := to_block I ocap B E C { σ2 with check := 0#u32 } inp1 out
          { s with bits := s.bits + 8 + 8 } Tm .gzip (by om) h.fits
          (rd_shift I _ (C - inp.length) _ k _ _ _ (by om)
            (by rw [show s.bits + 8 + 8 = s.bits + 16 by omega]; exact hrd2))
          (by om) (by rw [hσ2]; exact h.out) (by rw [hσ2]; exact h.fixed) (by rw [hσ2]; exact h.last) hT
        exact ⟨T, s'', hI, by rw [hTm, hw]; rfl⟩
      · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [ei, ec] at this; exact P this)]
        have c1 : ((bitsAt I s.bits 8 + 256 * bitsAt I (s.bits + 8) 8 != crc32 (bytesOf L) % 65536) = true)
          = True := by simp [P]
        simp only [c1, if_true] at hT
        refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
        dsimp only
        rw [hT, throw_bind_run]; exact ⟨_, rfl⟩
  · rw [if_neg hE]
    have hE' : ((flg &&& 2) != 0) = false := by simpa using hE
    rw [if_neg hE, pure_bind] at hT
    refine (WP.spec_ok _).mpr ⟨rfl, Or.inr ⟨rfl, by rw [hw]; rfl, ?_⟩⟩
    obtain ⟨T, s'', hI, hTm⟩ := to_block I ocap B E C { σ with check := 0#u32 } inp out s Tm .gzip h.len h.fits
      h.rd (by have := hb0 hE'; dsimp only; omega) h.out h.fixed h.last hT
    exact ⟨T, s'', hI, by rw [hTm, hw]; rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Zero-terminated fields -/

theorem zt_prefix (I : ByteArray) (ocap : Option Nat) (ib : List Std.U8) (n c0 : Nat) (L : List Std.U8)
    (s : St) (hs : s.bits = 8 * c0) (hk : c0 + ib.length ≤ I.size)
    (hib : ∀ j < ib.length, (ib[j]!).val = (I.get! (c0 + j)).toNat)
    (hnz : ∀ j < ib.length, (ib[j]!).val ≠ 0) (hn : ib.length ≤ n) :
    ztK n (bytesOf L) (envOf I ocap) s =
      ztK (n - ib.length) (bytesOf (L ++ ib)) (envOf I ocap) { s with bits := s.bits + 8 * ib.length } := by
  induction ib generalizing n c0 L s with
  | nil => simp only [List.length_nil, Nat.sub_zero, List.append_nil, Nat.mul_zero, Nat.add_zero]
  | cons b ib ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hb0 : b.val = (I.get! c0).toNat := by have := hib 0 (by simp); simpa using this
    have hbn : b.val ≠ 0 := by have := hnz 0 (by simp); simpa using this
    simp only [ztK]
    rw [bind_run, headerByte_run _ _ _ (by simp only [envOf]; simp at hk; omega),
      if_pos (by simp only [envOf]; simp at hk; omega)]
    have e1 : bitsAt (envOf I ocap).input s.bits 8 = b.val := by
      simp only [envOf]; rw [hs, bitsAt_byte, hb0]
    simp only [e1]
    rw [if_neg (by simpa using hbn)]
    have e2 : (bytesOf L).push (UInt8.ofNat b.val) = bytesOf (L ++ [b]) := (bytesOf_push L b).symm
    rw [show (b.val).toUInt8 = UInt8.ofNat b.val from rfl, e2]
    rw [ih m (c0 + 1) (L ++ [b]) _ (by simp only; omega) (by simp at hk; omega)
      (fun j hj => by have := hib (j + 1) (by simp; omega); simpa [show c0 + (j + 1) = c0 + 1 + j by omega] using this)
      (fun j hj => by have := hnz (j + 1) (by simp; omega); simpa using this) (by simp at hn; omega)]
    have e3 : m + 1 - (ib.length + 1) = m - ib.length := by omega
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons, e3]
    rw [show s.bits + 8 + 8 * ib.length = s.bits + 8 * (ib.length + 1) by ring]

theorem zt_zero (I : ByteArray) (ocap : Option Nat) (b : Std.U8) (m c0 : Nat) (L : List Std.U8) (s : St)
    (hs : s.bits = 8 * c0) (hk : c0 + 1 ≤ I.size) (hb : b.val = (I.get! c0).toNat) (hz : b.val = 0) :
    ztK (m + 1) (bytesOf L) (envOf I ocap) s = .ok (bytesOf (L ++ [b])) { s with bits := s.bits + 8 } := by
  simp only [ztK]
  rw [bind_run, headerByte_run _ _ _ (by simp only [envOf]; omega), if_pos (by simp only [envOf]; omega)]
  have e1 : bitsAt (envOf I ocap).input s.bits 8 = b.val := by
    simp only [envOf]; rw [hs, bitsAt_byte, hb]
  simp only [e1, hz, beq_self_eq_true, if_true, pure_run]
  rw [show ((0 : Nat)).toUInt8 = UInt8.ofNat b.val by rw [hz], ← bytesOf_push]

theorem zt_end {α : Type} (I : ByteArray) (ocap : Option Nat) (n : Nat) (H : ByteArray) (K : ByteArray → M α)
    (s : St) (hs : s.bits = 8 * I.size) :
    ∃ s', (ztK n H >>= K) (envOf I ocap) s = .error (starveF (envOf I ocap) s.out) s' := by
  cases n with
  | zero => exact ⟨_, by simp only [ztK]; rw [bind_run, starved_run]⟩
  | succ n =>
    simp only [ztK]
    rw [bind_run, bind_run, headerByte_run _ _ _ (by simp only [envOf]; omega),
      if_neg (by simp only [envOf]; omega)]
    exact ⟨_, rfl⟩

/-! ## The decoder's scan for the zero -/

def TfPost (input : Slice Std.U8) (r : Std.Usize × Bool) : Prop :=
  r.1.val ≤ input.length ∧
  (r.2 = true → 1 ≤ r.1.val ∧ (input.val[r.1.val - 1]!).val = 0 ∧
    ∀ j < r.1.val - 1, (input.val[j]!).val ≠ 0) ∧
  (r.2 = false → r.1.val = input.length ∧ ∀ j < input.length, (input.val[j]!).val ≠ 0)

theorem tf_loop_spec (input : Slice Std.U8) (hlen : input.length + 16 ≤ Usize.max) :
    inflate.Inflate.text_field_loop 0#usize input ⦃ r => TfPost input r ⦄ := by
  unfold inflate.Inflate.text_field_loop
  refine loop_run _ (fun t : Std.Usize => input.length - t.val)
    (fun t => t.val ≤ input.length ∧ ∀ j < t.val, (input.val[j]!).val ≠ 0)
    (fun _ r => TfPost input r) ?_ 0#usize ⟨by simp, fun j hj => by simp at hj⟩
  rintro t ⟨ht, hnz⟩
  unfold inflate.Inflate.text_field_loop.body
  by_cases hlt : t.val < input.length
  · rw [slice_get_lt input t hlt, bind_ok]
    simp only
    have : t.val + 1 ≤ Usize.max := by omega
    step as ⟨t1, ht1⟩
    by_cases hz : input.val[t.val]! = 0#u8
    · rw [if_pos hz]
      simp only [WP.spec_ok, Steps, TfPost]
      refine ⟨by omega, fun _ => ⟨by omega, ?_, ?_⟩, fun h => by simp at h⟩
      · rw [show t1.val - 1 = t.val by omega, hz]; rfl
      · intro j hj; exact hnz j (by omega)
    · rw [if_neg hz]
      simp only [WP.spec_ok, Steps]
      refine ⟨⟨by omega, fun j hj => ?_⟩, by omega, fun y hy => hy⟩
      by_cases hj' : j < t.val
      · exact hnz j hj'
      · rw [show j = t.val by omega]; intro e; apply hz; exact UScalar.eq_of_val_eq e
  · rw [slice_get_ge input t (by omega), bind_ok]
    simp only [WP.spec_ok, Steps, TfPost]
    refine ⟨by omega, fun h => by simp at h, fun _ => ⟨by omega, fun j hj => hnz j (by omega)⟩⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The gzip header's variable fields -/

theorem rd_drop (I : ByteArray) (pos c : Nat) (hold : Std.U64) (bits : Std.U32) (inp inp' : Slice Std.U8)
    (t : Nat) (hrd : Rd I pos c hold bits inp) (hb : bits.val = 0) (ht : t ≤ inp.length)
    (h' : inp'.val = inp.val.drop t) : Rd I (pos + 8 * t) (c + t) hold bits inp' := by
  have hl : inp'.length = inp.length - t := inp_len_drop inp inp' t h'
  refine ⟨by have := hrd.at_; omega, by rw [hrd.held, hb]; rfl, by have := hrd.fits; omega, fun j hj => ?_⟩
  have := hrd.bytes (t + j) (by omega)
  rw [show c + t + j = c + (t + j) by omega, ← this, h', List.getElem!_drop]

/-- What `text_field` does once its flag is set. -/
def TfOut (L : List Std.U8) (σ : inflate.Inflate) (inp : Slice Std.U8) (next : inflate.Mode)
    (r : Option inflate.Mode × inflate.Inflate × Slice Std.U8) : Prop :=
  ∃ t : Nat, t ≤ inp.length ∧ r.2.2.val = inp.val.drop t ∧ r.2.1 = { σ with check := r.2.1.check } ∧
    (((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true →
      r.2.1.check.val = crc32 (bytesOf (L ++ inp.val.take t))) ∧
    (((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = false → r.2.1.check = σ.check) ∧
    ((r.1 = some next ∧ 1 ≤ t ∧ (inp.val[t - 1]!).val = 0 ∧ ∀ j < t - 1, (inp.val[j]!).val ≠ 0) ∨
     (r.1 = none ∧ t = inp.length ∧ ∀ j < inp.length, (inp.val[j]!).val ≠ 0))

theorem tf_spec (σ : inflate.Inflate) (inp : Slice Std.U8) (flag : Std.U16) (next : inflate.Mode)
    (hf : ((σ.flags &&& flag) = 0#u16) = False) (hlen : inp.length + 16 ≤ Usize.max) (L : List Std.U8)
    (hck : ((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true → σ.check.val = crc32 (bytesOf L)) :
    σ.text_field inp flag next ⦃ r => TfOut L σ inp next r ⦄ := by
  unfold inflate.Inflate.text_field
  simp only [lift, bind_tc_ok, bind_ok, hf, if_false]
  apply WP.spec_bind (tf_loop_spec inp hlen)
  rintro ⟨t, e⟩ ⟨ht, he, hne⟩
  apply WP.spec_bind (core.slice.Slice.split_at.spec inp t ht)
  rintro ⟨fld, rest⟩ ⟨hl0, hl1, hv0, hv1⟩
  simp only [uncurry_eta']
  by_cases hh : ((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true
  · rw [if_pos hh]
    apply WP.spec_bind (crc32_rfc1952 L σ.check (hck hh) fld)
    intro c hc
    rw [hv0] at hc
    cases e with
    | true =>
      obtain ⟨h1, h2, h3⟩ := he rfl
      exact (WP.spec_ok _).mpr ⟨t.val, ht, hv1, rfl, fun _ => hc, fun h => by rw [hh] at h; simp at h,
        Or.inl ⟨rfl, h1, h2, h3⟩⟩
    | false =>
      obtain ⟨h1, h2⟩ := hne rfl
      exact (WP.spec_ok _).mpr ⟨t.val, ht, hv1, rfl, fun _ => hc, fun h => by rw [hh] at h; simp at h,
        Or.inr ⟨rfl, h1, h2⟩⟩
  · rw [if_neg hh]
    simp only [bind_ok]
    cases e with
    | true =>
      obtain ⟨h1, h2, h3⟩ := he rfl
      exact (WP.spec_ok _).mpr ⟨t.val, ht, hv1, rfl, fun h => absurd h hh, fun _ => rfl,
        Or.inl ⟨rfl, h1, h2, h3⟩⟩
    | false =>
      obtain ⟨h1, h2⟩ := hne rfl
      exact (WP.spec_ok _).mpr ⟨t.val, ht, hv1, rfl, fun h => absurd h hh, fun _ => rfl,
        Or.inr ⟨rfl, h1, h2⟩⟩

theorem zt_entry (I : ByteArray) (ocap : Option Nat) (K : ByteArray → M Unit) (L : List Std.U8) (s : St)
    (Tm : TmT) (h : Tm = ((zeroTerminated (bytesOf L) >>= K) >>= fun _ => blkK .gzip) (envOf I ocap) s) :
    ∃ n, ZFuel I n s ∧ Tm = (ztK n (bytesOf L) >>= fun h => K h >>= fun _ => blkK .gzip) (envOf I ocap) s := by
  refine ⟨I.size + 1, by unfold ZFuel; omega, ?_⟩
  rw [h, zeroTerminated_eq, bind_assoc, bind_assoc, bind_run, read_run]

theorem take_get8 (l : List Std.U8) (j k : Nat) (hj : j < k) (hk : k ≤ l.length) :
    (l.take k)[j]! = l[j]! := by
  rw [getElem!_pos _ j (by simp; omega), List.getElem_take, ← getElem!_pos _ j (by omega)]

theorem tfield_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s)
    (md md' : inflate.Mode) (F : Std.U16) (fb flg : Nat) (K : ByteArray → M Unit) (L : List Std.U8)
    (hm : σ.mode = md) (hb0 : σ.bits.val = 0) (hF : FlagsOK σ flg) (hH : HCk σ flg L)
    (hFl : ((σ.flags &&& F) != 0#u16) = ((flg &&& fb) != 0))
    (hon : ((flg &&& fb) != 0) = true → ∃ n, ZFuel I n s ∧
      Tm = (ztK n (bytesOf L) >>= fun h => K h >>= fun _ => blkK .gzip) (envOf I ocap) s)
    (hoff : ((flg &&& fb) != 0) = false → Tm = (K (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s)
    (hstay : ∀ (L' : List Std.U8) (σ' : inflate.Inflate) (s' : St), ((flg &&& fb) != 0) = true →
      σ'.bits.val = 0 → FlagsOK σ' flg →
      HCk σ' flg L' → σ'.mode = md → σ'.wrapper = σ.wrapper → (∃ n, ZFuel I n s' ∧
        Tm = (ztK n (bytesOf L') >>= fun h => K h >>= fun _ => blkK .gzip) (envOf I ocap) s') →
      HdrM I ocap Tm σ' s')
    (hnext : ∀ (L' : List Std.U8) (σ' : inflate.Inflate) (s' : St), σ'.bits.val = 0 → FlagsOK σ' flg →
      HCk σ' flg L' → σ'.mode = md' → σ'.wrapper = σ.wrapper →
      Tm = (K (bytesOf L') >>= fun _ => blkK .gzip) (envOf I ocap) s' → HdrM I ocap Tm σ' s')
    (hph : phase md' = 2) (hrk : hrank md' < hrank md) (hmax : inp.length + 16 ≤ Usize.max) :
    σ.text_field inp F md' ⦃ r => HA I ocap B E Tm C σ inp out
      (.Ok (match r.1 with | some m => .Next m | none => .Wait)) r.2.1 r.2.2 ⦄ := by
  have hrd := h.rd
  have hpos := hrd.at_
  have hlenC := h.len
  have hfits := h.fits
  have hhold : σ.hold.val = 0 := by rw [hrd.held, hb0]; rfl
  have hs8 : s.bits = 8 * (C - inp.length) := by omega
  have hLv : inp.length = inp.val.length := rfl
  by_cases hE : ((flg &&& fb) != 0) = true
  · have hz : ((σ.flags &&& F) = 0#u16) = False := by
      rw [← hFl] at hE; simp only [bne_iff_ne, ne_eq] at hE; simp [hE]
    obtain ⟨n, hn, hT⟩ := hon hE
    apply WP.spec_mono (tf_spec σ inp F md' hz hmax L (fun hh => hH.2 (by rw [← hcrc_iff σ flg hF]; exact hh)))
    rintro ⟨o, σ1, inp1⟩ ⟨t, ht, hinp1, hσ1, hc1, hc2, hcase⟩
    dsimp only at hinp1 hσ1 hc1 hc2 hcase
    obtain ⟨c1, rfl⟩ : ∃ c1, σ1 = { σ with check := c1 } := ⟨_, hσ1⟩
    dsimp only at hc1 hc2
    have hil1 := inp_len_drop inp inp1 t hinp1
    have hrd1 : Rd I (s.bits + 8 * t) (C - inp1.length) σ.hold σ.bits inp1 :=
      rd_shift I _ _ _ t _ _ _ (by omega) (rd_drop I _ _ _ _ inp inp1 t hrd hb0 ht hinp1)
    have hib : ∀ j < t, ((inp.val.take t)[j]!).val = (I.get! (C - inp.length + j)).toNat := by
      intro j hj
      rw [getElem!_pos _ j (by simp [Slice.length] at ht ⊢; omega), List.getElem_take,
        ← getElem!_pos _ j (by simp [Slice.length] at ht ⊢; omega)]
      exact hrd.bytes j (by omega)
    have hH1 := hck_after σ { σ with check := c1 } flg L (inp.val.take t) hF hH hc1 hc2
    rcases hcase with ⟨rfl, ht1, hzero, hnz⟩ | ⟨rfl, htl, hnz⟩
    · -- the terminating zero
      obtain ⟨m, hm'⟩ : ∃ m, n - (t - 1) = m + 1 := ⟨n - t, by unfold ZFuel at hn; omega⟩
      have htk : inp.val.take t = inp.val.take (t - 1) ++ [inp.val[t - 1]!] := by
        rw [show t = (t - 1) + 1 by omega, List.take_add_one, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by simp [Slice.length] at ht; omega),
          getElem!_pos _ _ (by simp [Slice.length] at ht; omega)]
        rfl
      have e1 := zt_prefix I ocap (inp.val.take (t - 1)) n (C - inp.length) L s hs8
        (by simp; omega)
        (fun j hj => by
          simp at hj; rw [take_get8 _ j (t - 1) (by omega) (by simp [Slice.length] at ht; omega)]
          exact hrd.bytes j (by omega))
        (fun j hj => by
          simp at hj; rw [take_get8 _ j (t - 1) (by omega) (by simp [Slice.length] at ht; omega)]
          exact hnz j (by omega))
        (by simp; unfold ZFuel at hn; omega)
      have hlt : (inp.val.take (t - 1)).length = t - 1 := by simp [Slice.length] at ht ⊢; omega
      rw [hlt, hm'] at e1
      have e2 := zt_zero I ocap (inp.val[t - 1]!) m (C - inp.length + (t - 1)) (L ++ inp.val.take (t - 1))
        { s with bits := s.bits + 8 * (t - 1) } (by show s.bits + 8 * (t - 1) = _; omega) (by omega)
        (by have := hrd.bytes (t - 1) (by omega); rw [this]) hzero
      rw [e2, List.append_assoc, ← htk] at e1
      rw [bind_run, e1] at hT
      dsimp only
      refine ⟨rfl, Or.inl ⟨hph, { s with bits := s.bits + 8 * t }, ⟨by omega, hfits, hrd1, by simp [hb0],
        h.out, h.emp, h.last, h.fixed, ?_⟩, ?_⟩⟩
      · refine hnext (L ++ inp.val.take t) { σ with check := c1, mode := md' } _ hb0 hF hH1 rfl rfl ?_
        rw [hT]; dsimp only; rw [show s.bits + 8 * (t - 1) + 8 = s.bits + 8 * t by omega]
      · simp only [hm]; om
    · -- no zero yet
      have e1 := zt_prefix I ocap inp.val n (C - inp.length) L s hs8 (by simp [Slice.length] at hlenC ⊢; omega)
        (fun j hj => hrd.bytes j hj) (fun j hj => hnz j hj) (by unfold ZFuel at hn; simp [Slice.length] at ht ⊢; omega)
      have htk : inp.val.take t = inp.val := by rw [htl]; exact List.take_length
      rw [htk] at hH1
      dsimp only
      refine ⟨rfl, { s with bits := s.bits + 8 * t }, ⟨by omega, hfits, hrd1, by simp [hb0], h.out, h.emp, h.last,
        h.fixed, ?_⟩, rfl, by omega, fun hC => ?_⟩
      · refine hstay (L ++ inp.val) { σ with check := c1 } _ hE hb0 hF hH1 hm rfl ?_
        refine ⟨n - inp.val.length, by unfold ZFuel at hn ⊢; simp [Slice.length] at ht ⊢; omega, ?_⟩
        rw [hT, bind_run, e1, ← bind_run]
        simp only [htl, Slice.length]
      · rw [hT, bind_run, e1, ← bind_run, ← starveF_empty (envOf I ocap), ← h.emp]
        exact zt_end I ocap _ _ _ _ (by simp only [Slice.length] at htl ⊢; omega)
  · have hE' : ((flg &&& fb) != 0) = false := by simpa using hE
    have hz : (σ.flags &&& F) = 0#u16 := by
      rw [hE'] at hFl; simpa using hFl
    unfold inflate.Inflate.text_field
    simp only [lift, bind_tc_ok, bind_ok, hz, if_true]
    refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨hph, s, ⟨h.len, h.fits, h.rd, h.b8, h.out, h.emp, h.last, h.fixed,
      hnext L { σ with mode := md' } s hb0 hF hH rfl rfl (hoff hE')⟩, ?_⟩⟩
    simp only [hm]; om

theorem name_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Name)
    (hw : σ.wrapper = .Gzip) (hmax : inp.length + 16 ≤ Usize.max) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb0, hF, hH, hon, hoff⟩ := hM
  unfold inflate.Inflate.gzip_header
  rw [hm]
  apply WP.spec_bind (tfield_sim I Tm C σ inp out s h .Name .Comment inflate.NAME 8 flg (gzCommentK flg) L
    hm hb0 hF hH (name_iff σ flg hF) hon hoff ?_ ?_ rfl (by decide) hmax)
  · rintro ⟨o, σ1, inp1⟩ hpost
    cases o <;> simp only [uncurry_eta', core.option.Option.map_or,
      P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
      inflate.Step.Next.constructor, bind_tc_ok, bind_ok] <;> exact (WP.spec_ok _).mpr hpost
  · intro L' σ' s' hE hb hF' hH' hm' hw' hT'
    simp only [HdrM, hw', hw, hm']
    exact ⟨L', flg, hb, hF', hH', fun _ => hT', fun h => by rw [hE] at h; simp at h⟩
  · intro L' σ' s' hb hF' hH' hm' hw' hT'
    simp only [HdrM, hw', hw, hm']
    refine ⟨L', flg, hb, hF', hH', fun hc => ?_, fun hc => ?_⟩
    · apply zt_entry; rw [hT']; unfold gzCommentK; rw [if_pos hc]
    · rw [hT']; unfold gzCommentK; rw [if_neg (by simp [hc])]

theorem comment_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Comment)
    (hw : σ.wrapper = .Gzip) (hmax : inp.length + 16 ≤ Usize.max) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb0, hF, hH, hon, hoff⟩ := hM
  unfold inflate.Inflate.gzip_header
  rw [hm]
  apply WP.spec_bind (tfield_sim I Tm C σ inp out s h .Comment .HeaderCrc inflate.COMMENT 16 flg (gzCrcK flg) L
    hm hb0 hF hH (comment_iff σ flg hF) hon hoff ?_ ?_ rfl (by decide) hmax)
  · rintro ⟨o, σ1, inp1⟩ hpost
    cases o <;> simp only [uncurry_eta', core.option.Option.map_or,
      P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once,
      inflate.Step.Next.constructor, bind_tc_ok, bind_ok] <;> exact (WP.spec_ok _).mpr hpost
  · intro L' σ' s' hE hb hF' hH' hm' hw' hT'
    simp only [HdrM, hw', hw, hm']
    exact ⟨L', flg, hb, hF', hH', fun _ => hT', fun h => by rw [hE] at h; simp at h⟩
  · intro L' σ' s' hb hF' hH' hm' hw' hT'
    simp only [HdrM, hw', hw, hm']
    exact ⟨L', flg, by omega, fun _ => hb, hF', hH', hT'⟩

theorem u32_try_usize' (x : Std.Usize) (h : x.val ≤ U32.max) :
    ∃ y : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok y) ∧
      y.val = x.val := by
  obtain ⟨r, hr, h1, -⟩ := ok_of_spec (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
  obtain ⟨y, rfl, hy⟩ := h1 h
  exact ⟨y, hr, hy⟩

theorem name_of (I : ByteArray) (ocap : Option Nat) (Tm : TmT) (σ : inflate.Inflate) (s : St)
    (L : List Std.U8) (flg : Nat) (hw : σ.wrapper = .Gzip) (hm : σ.mode = .Name) (hb : σ.bits.val = 0)
    (hF : FlagsOK σ flg) (hH : HCk σ flg L)
    (hT : Tm = (gzNameK flg (bytesOf L) >>= fun _ => blkK .gzip) (envOf I ocap) s) : HdrM I ocap Tm σ s := by
  simp only [HdrM, hw, hm]
  refine ⟨L, flg, hb, hF, hH, fun hc => ?_, fun hc => ?_⟩
  · apply zt_entry; rw [hT]; unfold gzNameK; rw [if_pos hc]
  · rw [hT]; unfold gzNameK; rw [if_neg (by simp [hc])]

set_option maxHeartbeats 2000000 in
theorem extra_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hm : σ.mode = .Extra)
    (hw : σ.wrapper = .Gzip) :
    inflate.Inflate.gzip_header σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hM := h.m
  simp only [HdrM, hw, hm] at hM
  obtain ⟨L, flg, hb0, hF, hH, hT⟩ := hM
  have hrd := h.rd
  have hpos := hrd.at_
  have hlenC := h.len
  have hfits := h.fits
  have hLv : inp.length = inp.val.length := rfl
  have hs8 : s.bits = 8 * (C - inp.length) := by omega
  unfold inflate.Inflate.gzip_header inflate.Inflate.extra_field
  rw [hm]
  simp only [lift, bind_tc_ok, bind_ok]
  rw [extra_iff σ flg hF]
  by_cases hE : ((flg &&& 4) != 0) = true
  · rw [if_pos hE]
    rw [if_pos hE] at hT
    simp only [Std.bind_assoc]
    apply WP.spec_bind (index_spec σ.length); intro i1 hi1
    simp only [core.cmp.impls.OrdUsize.min, Slice.len, bind_tc_ok, bind_ok]
    generalize htk : (if Usize.ofNatCore inp.val.length _ < i1 then Usize.ofNatCore inp.val.length _ else i1) = tk
    have htv : tk.val = min σ.length.val inp.length := by
      rw [← htk]; split <;> simp [Slice.length] at * <;> omega
    apply WP.spec_bind (core.slice.Slice.split_at.spec inp tk (by rw [htv]; omega))
    rintro ⟨fld, rest⟩ ⟨hl0, hl1, hv0, hv1⟩
    have hlen2 : tk.val ≤ σ.length.val := by omega
    have hib : ∀ j < tk.val, (fld.val[j]!).val = (I.get! (s.bits / 8 + j)).toNat := by
      intro j hj
      rw [hv0, take_get8 _ j tk.val hj (by rw [htv]; omega), show s.bits / 8 = C - inp.length by omega]
      exact hrd.bytes j (by omega)
    have hsplit : hbytes σ.length.val (bytesOf L) =
        (hbytes tk.val (bytesOf L) >>= fun h' => hbytes (σ.length.val - tk.val) h') := by
      rw [← hbytes_add, Nat.add_sub_cancel' hlen2]
    have hk8 : s.bits + 8 * tk.val ≤ 8 * I.size := by rw [hs8, htv]; omega
    rw [hsplit, bind_assoc, bind_run, hbytes_of I ocap tk.val L fld.val s (by omega) hk8
      (by rw [← hl0]) hib] at hT
    dsimp only at hT
    have hlb : σ.length.val ≤ U32.max := by scalar_tac
    obtain ⟨y, hy, hye⟩ := u32_try_usize' tk (by omega)
    simp only [uncurry_eta', hy, core.result.Result.unwrap_or]
    simp only [Std.bind_assoc, bind_tc_ok, bind_ok]
    have hi4 : (if (σ.flags &&& inflate.HEADER_CRC != 0#u16) = true then crc32.crc32 σ.check fld
        else ok σ.check) ⦃ c => (((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = true →
          c.val = crc32 (bytesOf (L ++ fld.val))) ∧
          (((σ.flags &&& inflate.HEADER_CRC) != 0#u16) = false → c = σ.check) ⦄ := by
      split
      · rename_i hh
        apply WP.spec_mono (crc32_rfc1952 L σ.check (hH.2 (by rw [← hcrc_iff σ flg hF]; exact hh)) fld)
        intro c hc; exact ⟨fun _ => hc, fun h => by rw [hh] at h; simp at h⟩
      · rename_i hh; exact (WP.spec_ok _).mpr ⟨fun h => absurd h hh, fun _ => rfl⟩
    apply WP.spec_bind hi4
    rintro c1 ⟨hc1, hc2⟩
    step as ⟨i6, hi6⟩
    have hH1 := hck_after σ { σ with check := c1 } flg L fld.val hF hH hc1 hc2
    have hil1 : rest.length = inp.length - tk.val := hl1
    have hrd1 : Rd I (s.bits + 8 * tk.val) (C - rest.length) σ.hold σ.bits rest :=
      rd_shift I _ _ _ tk.val _ _ _ (by omega) (rd_drop I _ _ _ _ inp rest tk.val hrd hb0 (by omega) hv1)
    by_cases hz : i6.val = 0
    · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hz]; rfl))]
      simp only [uncurry_eta', bind_tc_ok, bind_ok, core.option.Option.map_or,
        P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once, inflate.Step.Next.constructor]
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      refine ⟨rfl, Or.inl ⟨rfl, { s with bits := s.bits + 8 * tk.val },
        ⟨by omega, hfits, hrd1, by simp [hb0], h.out, h.emp, h.last, h.fixed,
        name_of I ocap Tm _ _ (L ++ fld.val) flg hw rfl hb0 hF hH1 ?_⟩, ?_⟩⟩
      · rw [hT, show σ.length.val - tk.val = 0 by omega]
        simp only [hbytes, rep_zero, pure_bind]
      · simp only [hm, hrank]; om
    · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; apply hz; rw [e]; rfl)]
      simp only [uncurry_eta', bind_tc_ok, bind_ok, core.option.Option.map_or]
      have hall : tk.val = inp.length := by omega
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      refine ⟨rfl, { s with bits := s.bits + 8 * tk.val },
        ⟨by omega, hfits, hrd1, by simp [hb0], h.out, h.emp, h.last, h.fixed, ?_⟩, hm.symm, by omega, fun hC => ?_⟩
      · simp only [HdrM, hw]
        refine ⟨L ++ fld.val, flg, hb0, hF, hH1, ?_⟩
        rw [if_pos hE, hT, hi6, hye]
      · rw [hT, ← starveF_empty (envOf I ocap), ← h.emp]
        exact hbytes_starve I ocap _ _ _ _ (by simp only; omega) (by simp only; omega) (by simp only; omega)
  · rw [if_neg hE]
    have hE' : ((flg &&& 4) != 0) = false := by simpa using hE
    simp only [uncurry_eta', bind_tc_ok, bind_ok, core.option.Option.map_or,
      P.Insts.CoreOpsFunctionFnOnceTupleModeStep.call_once, inflate.Step.Next.constructor]
    refine (WP.spec_ok _).mpr ⟨rfl, Or.inl ⟨rfl, s, ⟨h.len, h.fits, h.rd, h.b8, h.out, h.emp, h.last, h.fixed,
      name_of I ocap Tm _ s L flg hw rfl hb0 hF hH ?_⟩, ?_⟩⟩
    · rw [hT, if_neg hE, pure_bind]
    · simp only [hm, hrank]; om

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## One step in the header -/

theorem hstep_of {σ : inflate.Inflate} {inp : Slice Std.U8} {out : output.Output} {Tm : TmT} {C : Nat}
    (f : inflate.Inflate → Slice Std.U8 →
      Result ((core.result.Result inflate.Step Error) × inflate.Inflate × Slice Std.U8))
    (hf : f σ inp ⦃ r => HA I ocap B E Tm C σ inp out r.1 r.2.1 r.2.2 ⦄) :
    (do
      let (r, self1, input1) ← f σ inp
      ok (r, self1, input1, out, fun (out1 : output.Output) => { out with bytes := out1.bytes }))
      ⦃ r => HStep I ocap B E Tm C σ inp out r ⦄ := by
  apply WP.spec_bind hf
  rintro ⟨r, σ1, inp1⟩ hA
  exact (WP.spec_ok _).mpr ⟨hA, rfl, rfl⟩

theorem hdr_step (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (h : HdrPh I ocap B E Tm C σ inp out s) (hmax : inp.length + 16 ≤ Usize.max) :
    inflate.Inflate.step σ inp out ⦃ r => HStep I ocap B E Tm C σ inp out r ⦄ := by
  have hM := h.m
  cases hmd : σ.mode <;> cases hw : σ.wrapper <;> simp only [HdrM, hmd, hw] at hM
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (zl_header_sim I Tm C σ inp out s h hmd hw)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (gz_header_sim I Tm C σ inp out s h hmd hw)
  · exact dict_sim I Tm C σ inp out s h hmd hw
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (flags_sim I Tm C σ inp out s h hmd hw)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (time_sim I Tm C σ inp out s h hmd hw)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (system_sim I Tm C σ inp out s h hmd hw)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (extraLength_sim I Tm C σ inp out s h hmd hw)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (extra_sim I Tm C σ inp out s h hmd hw)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (name_sim I Tm C σ inp out s h hmd hw hmax)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (comment_sim I Tm C σ inp out s h hmd hw hmax)
  · unfold inflate.Inflate.step; rw [hmd]
    exact hstep_of _ (headerCrc_sim I Tm C σ inp out s h hmd hw)

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The trailer -/

/-- What one step in the trailer does to the relation. -/
def TA (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output)
    (r : core.result.Result inflate.Step Error) (σ' : inflate.Inflate) (inp' : Slice Std.U8) : Prop :=
  σ'.wrapper = σ.wrapper ∧ σ'.check = σ.check ∧
  match r with
  | .Err e => ∃ s', Tm = .error (errF e) s'
  | .Ok .Wait => ∃ s', TrlPh I ocap B E w Tm C σ' inp' out s' ∧ σ'.mode = σ.mode ∧ inp'.length = 0 ∧
      (C = I.size → ∃ s'', Tm = .error (starveF (envOf I ocap) s'.out) s'')
  | .Ok (.Next m) => (m = .Length ∨ m = .Done) ∧
      ∃ s', TrlPh I ocap B E w Tm C { σ' with mode := m } inp' out s' ∧
        (m = .Length → σ.mode = .Check ∧ 8 * inp'.length + σ'.bits.val < 8 * inp.length + σ.bits.val)

theorem swap_le (I : ByteArray) (p : Nat) :
    swapBytes (bitsAt I p 32) = beOf I p 4 0 := by
  have e : bitsAt I p 32 = bitsAt I p 8 + 256 * bitsAt I (p + 8) 8 + 65536 * bitsAt I (p + 16) 8 +
      16777216 * bitsAt I (p + 24) 8 := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bitsAt_add, bitsAt_add, bitsAt_add,
      show p + 8 + 8 = p + 16 by omega, show p + 16 + 8 = p + 24 by omega]
    norm_num; ring
  simp only [beOf, swapBytes]
  rw [e, show p + 8 + 8 = p + 16 by omega, show p + 16 + 8 = p + 24 by omega]
  have h0 := bitsAt_lt I p 8
  have h1 := bitsAt_lt I (p + 8) 8
  have h2 := bitsAt_lt I (p + 16) 8
  have h3 := bitsAt_lt I (p + 24) 8
  generalize bitsAt I p 8 = a at *
  generalize bitsAt I (p + 8) 8 = b at *
  generalize bitsAt I (p + 16) 8 = c at *
  generalize bitsAt I (p + 24) 8 = d at *
  norm_num at h0 h1 h2 h3 ⊢
  have q0 : (a + 256 * b + 65536 * c + 16777216 * d) % 256 = a := by omega
  have q1 : (a + 256 * b + 65536 * c + 16777216 * d) / 256 % 256 = b := by omega
  have q2 : (a + 256 * b + 65536 * c + 16777216 * d) / 65536 % 256 = c := by omega
  have q3 : (a + 256 * b + 65536 * c + 16777216 * d) / 16777216 % 256 = d := by omega
  rw [q0, q1, q2, q3]; ring

theorem field_ok' {α : Type} (I : ByteArray) (n : Nat) (f : Nat → M α) (s : St)
    (h : s.bits + n ≤ 8 * I.size) :
    (field n >>= f) (envOf I ocap) s = f (bitsAt I s.bits n) (envOf I ocap) { s with bits := s.bits + n } :=
  field_bind_ok I n f s h

set_option maxHeartbeats 2000000 in
theorem trailer_sim (I : ByteArray) (Tm : TmT) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (out : output.Output) (s : St) (w : inflate_decoder.Wrapper)
    (h : TrlPh I ocap B E w Tm C σ inp out s) (hw : σ.wrapper = w)
    (hm : σ.mode = .Check ∨ σ.mode = .Length)
    (hck : σ.mode = .Check → σ.check.val = cksOf σ.wrapper s.out) :
    inflate.Inflate.trailer σ inp ⦃ r => TA I ocap B E w Tm C σ inp out r.1 r.2.1 r.2.2 ⦄ := by
  have hrd := h.rd
  have hpos := hrd.at_
  have hlenC := h.len
  have hfits := h.fits
  have hb := h.bits
  have h8 := h.b8
  have hs8 := h.s8
  have hsI : s.bits ≤ 8 * I.size := by have := hrd.fits; omega
  have hM := h.m
  unfold inflate.Inflate.trailer
  apply WP.spec_bind (take_spec I s.bits (C - inp.length) σ inp 32#u32 (by decide) hrd)
  rintro ⟨o, σ1, inp1⟩ ⟨k, hk, hinp1, hσ1, hlt1, hge, hmt⟩
  dsimp only at hk hinp1 hσ1 hlt1 hge hmt
  obtain ⟨h1, b1, rfl⟩ : ∃ h1 b1, σ1 = { σ with hold := h1, bits := b1 } := ⟨_, _, hσ1⟩
  have hil1 := inp_len_drop inp inp1 k hinp1
  have h32 : (32#u32 : Std.U32).val = 32 := rfl
  cases o with
  | none =>
    obtain ⟨hz, hb1, hbl, hrd1⟩ := hmt
    dsimp only at hb1 hbl hrd1
    rw [h32] at hbl
    simp only [uncurry_eta', bind_ok, bind_tc_ok]
    refine (WP.spec_ok _).mpr ⟨by first | rfl | (dsimp only; rw [hw]) | (dsimp only; exact hw.symm), rfl, s, ⟨by om, hfits, rd_shift I _ _ _ k _ _ _ (by om) hrd1,
      by om, hs8, hbl, h.out, ?_⟩, rfl, hz, fun hC => ?_⟩
    · rcases hm with hm | hm <;> simp only [TrlM, hm] at hM ⊢ <;> exact hM
    · have := hrd1.at_
      have hshort : 8 * I.size < s.bits + 32 := by omega
      rcases hm with hm | hm
      · simp only [TrlM, hm] at hM
        rw [hM]
        cases w
        · simp only [trailerA, wOf, bind_assoc]
          rw [bind_run, get_run]
          simp only [bigEndian_eq, bind_assoc]
          exact be_rep_short I ocap 4 0 s _ hsI (by omega)
        · simp only [trailerA, wOf, bind_assoc]
          rw [bind_run, get_run]
          exact field_bind_short I 32 _ s hsI hshort
      · simp only [TrlM, hm] at hM
        rw [hM.2]
        simp only [lenK, bind_assoc]
        exact field_bind_short I 32 _ s hsI hshort
  | some v =>
    obtain ⟨hv, hb1, hrd1⟩ := hmt
    dsimp only at hv hb1 hrd1
    rw [h32] at hv hb1 hrd1
    have hs4 : s.bits + 32 ≤ 8 * I.size := by have := hrd1.at_; have := hrd1.fits; omega
    have hb0 : b1.val = 0 := by
      by_cases hl : σ.bits.val < 32
      · have := hlt1 (by rw [h32]; exact hl); omega
      · omega
    simp only [uncurry_eta', bind_ok, bind_tc_ok]
    have hTrl : ∀ m' wr, TrlM I ocap w Tm { σ with wrapper := wr, hold := h1, bits := b1, mode := m' }
        { s with bits := s.bits + 32 } →
        TrlPh I ocap B E w Tm C { σ with wrapper := wr, hold := h1, bits := b1, mode := m' } inp1 out
          { s with bits := s.bits + 32 } :=
      fun m' wr hm' => ⟨by om, hfits, rd_shift I _ _ _ k _ _ _ (by om) hrd1, by om, by dsimp only; omega,
        by om, h.out, hm'⟩
    rcases hm with hm | hm
    · simp only [TrlM, hm] at hM
      have hc := hck hm
      rw [hm]
      cases w with
      | Zlib =>
        rw [hw]
        simp only [core.num.U32.swap_bytes, bind_tc_ok, bind_ok, uncurry_eta']
        simp only [trailerA, wOf, bind_assoc] at hM
        rw [bind_run, get_run] at hM
        dsimp only at hM
        rw [bigEndian_eq, bind_run, be_rep I ocap 4 0 s hs4] at hM
        dsimp only at hM
        have hbe : (BitVec.ofNat UScalarTy.U32.numBits (swapBytes v.val)).toNat = beOf I s.bits 4 0 := by
          have : swapBytes v.val < 2 ^ 32 := by unfold swapBytes; omega
          rw [BitVec.toNat_ofNat, show UScalarTy.U32.numBits = 32 from rfl, Nat.mod_eq_of_lt this, hv, swap_le]
        rw [hw, cksOf] at hc
        by_cases P : beOf I s.bits 4 0 = adler32 s.out
        · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; show (BitVec.ofNat _ (swapBytes v.val)).toNat = σ.check.val; rw [hbe, hc, P])]
          simp only [Wrapper.Insts.CoreCmpPartialEqWrapper.eq, bind_ok, if_true, decide_true]
          have hP : ((beOf I s.bits 4 0 != adler32 s.out) = true) = False := by simp [P]
          simp only [hP, if_false, pure_bind] at hM
          refine (WP.spec_ok _).mpr ?_
          dsimp only
          refine ⟨by first | rfl | rw [hw] | exact hw.symm, rfl, Or.inr rfl, _, hTrl .Done _ ?_, fun h => by simp at h⟩
          simp only [TrlM]; exact ⟨hb0, hM⟩
        · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; change (BitVec.ofNat _ (swapBytes v.val)).toNat = σ.check.val at this; rw [hbe, hc] at this; exact P this)]
          have hP : ((beOf I s.bits 4 0 != adler32 s.out) = true) = True := by simp [P]
          simp only [hP, if_true] at hM
          refine (WP.spec_ok _).mpr ⟨by first | rfl | (dsimp only; rw [hw]) | (dsimp only; exact hw.symm), rfl, ?_⟩
          rw [hM, throw_bind_run]; exact ⟨_, rfl⟩
      | Gzip =>
        rw [hw]
        simp only [bind_tc_ok, bind_ok, uncurry_eta']
        simp only [trailerA, wOf, bind_assoc] at hM
        rw [bind_run, get_run] at hM
        try dsimp only at hM
        rw [field_ok' I 32 _ s hs4] at hM
        try dsimp only at hM
        rw [hw, cksOf] at hc
        by_cases P : bitsAt I s.bits 32 = crc32 s.out
        · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hv, hc, P])]
          simp only [Wrapper.Insts.CoreCmpPartialEqWrapper.eq, bind_ok]
          rw [if_neg (by simp [Wrapper.read_discriminant])]
          have hP : ((bitsAt I s.bits 32 != crc32 s.out) = true) = False := by simp [P]
          simp only [hP, if_false, pure_bind] at hM
          refine (WP.spec_ok _).mpr ?_
          dsimp only
          refine ⟨by first | rfl | rw [hw] | exact hw.symm, rfl, Or.inl rfl, _, hTrl .Length _ ?_, fun _ => ⟨hm, ?_⟩⟩
          · simp only [TrlM]; exact ⟨trivial, by rw [hM]; rfl⟩
          · have := hrd1.at_; om
        · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [hv, hc] at this; exact P this)]
          have hP : ((bitsAt I s.bits 32 != crc32 s.out) = true) = True := by simp [P]
          simp only [hP, if_true] at hM
          refine (WP.spec_ok _).mpr ⟨by first | rfl | (dsimp only; rw [hw]) | (dsimp only; exact hw.symm), rfl, ?_⟩
          rw [hM, bind_assoc, throw_bind_run]; exact ⟨_, rfl⟩
    · simp only [TrlM, hm] at hM
      obtain ⟨hwg, hM⟩ := hM
      rw [hm]
      simp only [lenK, bind_assoc] at hM
      rw [field_ok' I 32 _ s hs4] at hM
      simp only [lift, bind_tc_ok, bind_ok]
      have hprod := h.out.prod
      have hU : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by
        rw [core.convert.num.FromU64U32.from_val_eq]; rfl
      have hpm : (σ.produced &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = s.out.size % 2 ^ 32 := by
        rw [UScalar.val_and, hU, Nat.and_two_pow_sub_one_eq_mod, hprod]
      by_cases P : bitsAt I s.bits 32 = s.out.size % 2 ^ 32
      · rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hpm, core.convert.num.FromU64U32.from_val_eq, hv, P])]
        have hP : ((bitsAt I s.bits 32 != s.out.size % 2 ^ 32) = true) = False := by
          simp only [bne_iff_ne, ne_eq, P, not_true_eq_false]
        simp only [hP, if_false, pure_bind] at hM
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        refine ⟨by first | rfl | rw [hw] | exact hw.symm, rfl, Or.inr rfl, _, hTrl .Done _ ?_, fun h => by simp at h⟩
        simp only [TrlM]; exact ⟨hb0, hM⟩
      · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; rw [hpm, core.convert.num.FromU64U32.from_val_eq, hv] at this; exact P (by omega))]
        have hP : ((bitsAt I s.bits 32 != s.out.size % 2 ^ 32) = true) = True := by
          simp only [bne_iff_ne, ne_eq, P, not_false_eq_true]
        simp only [hP, if_true] at hM
        refine (WP.spec_ok _).mpr ⟨by first | rfl | (dsimp only; rw [hw]) | (dsimp only; exact hw.symm), rfl, ?_⟩
        rw [hM, throw_bind_run]; exact ⟨_, rfl⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The checks the run loop keeps -/

theorem ba_ext (a b : ByteArray) (hs : a.size = b.size) (h : ∀ i < a.size, a.get! i = b.get! i) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  congr 1
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  simp only [ByteArray.get!] at this
  simpa [getElem!_pos, h1, h2] using this

theorem bytesOf_size (L : List Std.U8) : (bytesOf L).size = L.length := by
  simp [bytesOf, ByteArray.size]

theorem bytesOf_get (L : List Std.U8) (i : Nat) (h : i < L.length) : ((bytesOf L).get! i).toNat = (L[i]!).val := by
  have hb := (L[i]!).hBounds
  rw [getElem!_pos L i h] at hb ⊢
  simp only [bytesOf, ByteArray.get!]
  rw [getElem!_pos _ _ (by simpa using h)]
  simp only [List.getElem_toArray, List.getElem_map, UInt8.toNat_ofNat]
  exact Nat.mod_eq_of_lt hb

/-- The check's bytes are the output when they are as many. -/
theorem bytesOf_of_pre (L : List Std.U8) (O F : ByteArray) (hp : PreOf L F) (he : Ext O F)
    (hl : L.length = O.size) : bytesOf L = O := by
  apply ba_ext _ _ (by rw [bytesOf_size, hl])
  intro i hi
  rw [bytesOf_size] at hi
  have h1 := hp.2 i hi
  have h2 := he.2 i (by omega)
  apply UInt8.toNat_inj.mp
  rw [bytesOf_get L i hi, h1, h2]

/-- Summing the output from `sm` to `at` extends the check to all the output so far. -/
theorem chk_sum (σ : inflate.Inflate) (w : inflate_decoder.Wrapper) (hw : σ.wrapper = w) (out : output.Output)
    (sm : Std.Usize) (p : Std.U64) (O F : ByteArray) (hc : ChkRel w σ B sm.val F)
    (ho : OutRel ocap B E out p O) (he : Ext O F) (hsm : sm.val ≤ out.at.val) :
    σ.sum_out out sm ⦃ r => r = { σ with check := r.check } ∧ ChkRel w r B out.at.val F ∧
      r.check.val = cksOf w O ⦄ := by
  obtain ⟨L, hcL, hlen, hpre⟩ := hc
  have hal := ho.al
  have hab := ho.ab
  apply WP.spec_mono (sum_out_spec σ L (by rw [hw]; exact hcL) out sm hsm hal)
  rintro r ⟨hr, hrc⟩
  have hbl : out.bytes.length = out.bytes.val.length := rfl
  have hsl : (out.bytes.val.slice sm.val out.at.val).length = out.at.val - sm.val := by
    rw [List.slice_length]; omega
  have hlen' : (L ++ out.bytes.val.slice sm.val out.at.val).length = out.at.val + B := by
    rw [List.length_append, hsl]; omega
  have hpre' : PreOf (L ++ out.bytes.val.slice sm.val out.at.val) F := by
    refine ⟨by rw [hlen']; have := he.1; omega, fun i hi => ?_⟩
    rw [getElem!_pos _ i hi]
    by_cases hiL : i < L.length
    · rw [List.getElem_append_left hiL, ← getElem!_pos L i hiL]; exact hpre.2 i hiL
    · rw [List.getElem_append_right (by omega)]
      simp only [List.slice]
      rw [List.getElem_take, List.getElem_drop]
      have hx := ho.suf (sm.val + (i - L.length)) (by rw [hlen'] at hi; omega) (by omega)
      rw [getElem!_pos _ _ (by rw [hlen'] at hi; omega)] at hx
      rw [hx, show sm.val + (i - L.length) + O.size - out.at.val = i by omega]
      rw [he.2 i (by rw [hlen'] at hi; omega)]
  have hO : bytesOf (L ++ out.bytes.val.slice sm.val out.at.val) = O :=
    bytesOf_of_pre _ O F hpre' he (by rw [hlen']; omega)
  refine ⟨hr, ⟨_, by rw [hrc, hw], hlen', hpre'⟩, by rw [hrc, hO, hw]⟩

/-- In the header the check is reduced, or a CRC-32 of some bytes. -/
theorem hdr_ck (h : HdrM I ocap Tm σ s) :
    (σ.wrapper = .Zlib → (unpack σ.check.val).1 < 65521 ∧ (unpack σ.check.val).2 < 65521) ∧
    (σ.wrapper = .Gzip → ∃ L, σ.check.val = crc32 (bytesOf L)) := by
  cases hw : σ.wrapper <;> cases hm : σ.mode <;> simp only [HdrM, hw, hm] at h <;>
    simp only [reduceCtorEq, false_implies, and_true, true_and, forall_const, IsEmpty.forall_iff]
  · exact ⟨h.2.1, h.2.2.1⟩
  · exact ⟨h.2.1, h.2.2.1⟩
  · exact ⟨[], h.2.1⟩
  · obtain ⟨L, _, hc, _⟩ := h; exact ⟨L, hc⟩
  all_goals first
    | (obtain ⟨L, flg, _, _, ⟨hc, _⟩, _⟩ := h; exact hc)
    | (obtain ⟨L, flg, _, _, _, ⟨hc, _⟩, _⟩ := h; exact hc)
    | (obtain ⟨L, flg, _, _, ⟨hc, _⟩, _, _⟩ := h; exact hc)

theorem slice_self (l : List Std.U8) (n : Nat) : l.slice n n = [] := by simp [List.slice]

/-- In the header the output is empty, and summing none of it leaves the check. -/
theorem sum_hdr (σ : inflate.Inflate) (h : HdrM I ocap Tm σ s) (out : output.Output) (fr : Std.Usize)
    (hf : fr.val = out.at.val) (hb : out.at.val ≤ out.bytes.length) :
    σ.sum_out out fr ⦃ r => r = σ ⦄ := by
  obtain ⟨hz, hg⟩ := hdr_ck h
  cases hw : σ.wrapper with
  | Zlib => exact sum_out_zlib_nil σ hw (hz hw).1 (hz hw).2 out fr hf hb
  | Gzip =>
    obtain ⟨L, hc⟩ := hg hw
    apply WP.spec_mono (sum_out_spec σ L (by rw [hw]; exact hc) out fr (by omega) hb)
    rintro r ⟨hr, hrc⟩
    rw [hf, slice_self, List.append_nil, hw, cksOf, ← hc] at hrc
    rw [hr, show r.check = σ.check from UScalar.eq_of_val_eq hrc]

theorem mono_over : Mono over := by unfold over; mono
theorem mono_finK : Mono finK := by
  unfold finK; apply mono_bind mono_over; intro b; simp only []; repeat mono_step
theorem mono_bigEndian (n : Nat) : Mono (bigEndian n) := by unfold bigEndian; mono
theorem mono_trailerA (w : Inflate.Spec.Wrapper) : Mono (trailerA w) := by
  unfold trailerA; cases w <;> repeat (first | with_reducible exact mono_bigEndian _ | mono_step)
theorem mono_lenK (O : ByteArray) : Mono (lenK O) := by unfold lenK; mono
theorem mono_trlK (w : Inflate.Spec.Wrapper) : Mono (trlK w) := by
  unfold trlK; rw [trailer_eq]
  exact mono_bind (mono_bind mono_align (fun _ => mono_trailerA w)) (fun _ => mono_finK)

theorem ext_empty (F : ByteArray) : Ext ByteArray.empty F := ⟨by simp, fun i h => by simp at h⟩

theorem ext_bindR (T : EStateM.Result Fault St Unit) (k : M (ByteArray × Nat)) (hk : Mono k) (env : Env) :
    Ext (outOf T) (outOf (bindR T (fun _ s' => k env s'))) := by
  cases T with
  | ok a s' => exact hk env s'
  | error e s' => exact ext_refl _

/-- The spec's output so far starts the member's output. -/
theorem ph_ext (h : Ph I ocap B E w Tm C σ inp out s) : Ext s.out (outOf Tm) := by
  rcases hp : phase σ.mode with _ | _ | _ | n
  · have ht := (h.trl hp).m
    unfold TrlM at ht
    split at ht
    · rw [ht]; exact mono_bind (mono_trailerA _) (fun _ => mono_finK) _ _
    · rw [ht.2]; exact mono_bind (mono_lenK _) (fun _ => mono_finK) _ _
    · rw [ht.2]; exact mono_finK _ _
    · exact ht.elim
  · obtain ⟨T, Kd, hi, hT⟩ := h.blk hp
    rw [hT]; exact ext_trans (invS_ext hi) (ext_bindR T _ (mono_trlK _) _)
  · rw [(h.hdr hp).emp]; exact ext_empty _
  · exfalso; revert hp; unfold phase; split <;> simp

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The run loop: pieces -/

theorem step_trl (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output)
    (hm : σ.mode = .Check ∨ σ.mode = .Length) :
    inflate.Inflate.step σ inp out = (do
      let x ← inflate.Inflate.trailer σ inp
      ok (x.1, x.2.1, x.2.2, out, fun o => { out with bytes := o.bytes })) := by
  unfold inflate.Inflate.step
  rcases hm with hm | hm <;> simp only [hm] <;> rfl

theorem step_done (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (hm : σ.mode = .Done) :
    inflate.Inflate.step σ inp out =
      ok (.Ok (.Next .Done), σ, inp, out, fun o => { out with bytes := o.bytes }) := by
  unfold inflate.Inflate.step
  simp only [hm]

theorem modeInv_phase (h : ModeInv I ocap T σ s) : phase σ.mode = 1 := by
  unfold ModeInv at h
  split at h <;> first | exact h.elim | (rename_i hm; rw [hm]; rfl)

theorem ph_of_hdr (hw : σ.wrapper = w) (hp : phase σ.mode = 2) (h : HdrPh I ocap B E Tm C σ inp out s) :
    Ph I ocap B E w Tm C σ inp out s :=
  ⟨hw, fun _ => h, fun h1 => by omega, fun h1 => by omega⟩

theorem ph_of_blk (hw : σ.wrapper = w) (h : InvS I ocap B E Kd T C σ inp out s)
    (hT : Tm = bindR T (fun _ s' => trlK (wOf w) (envOf I ocap) s')) :
    Ph I ocap B E w Tm C σ inp out s :=
  have hp := modeInv_phase h.mode
  ⟨hw, fun h1 => by omega, fun _ => ⟨T, Kd, h, hT⟩, fun h1 => by omega⟩

theorem ph_of_trl (hw : σ.wrapper = w) (hp : phase σ.mode = 0) (h : TrlPh I ocap B E w Tm C σ inp out s) :
    Ph I ocap B E w Tm C σ inp out s :=
  ⟨hw, fun h1 => by omega, fun h1 => by omega, fun _ => h⟩

theorem invS_check (h : InvS I ocap B E Kd T C σ inp out s) (c : Std.U32) :
    InvS I ocap B E { σ with check := c } T C { σ with check := c } inp out s :=
  ⟨h.len, h.fits, h.rd, h.bits, h.out, h.fixed, h.mode, h.lo, ⟨rfl, rfl⟩⟩

theorem trlPh_check (h : TrlPh I ocap B E w Tm C σ inp out s) (c : Std.U32) :
    TrlPh I ocap B E w Tm C { σ with check := c } inp out s :=
  ⟨h.len, h.fits, h.rd, h.b8, h.s8, h.bits, h.out, h.m⟩

theorem with_mode_self (σ : inflate.Inflate) (m : inflate.Mode) (h : σ.mode = m) : { σ with mode := m } = σ := by
  cases σ; cases h; rfl

/-- What a pass of the run loop has left: the header, then the blocks, then the trailer, each
measured as the step theorems measure it. -/
def inner (I : ByteArray) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) : Nat :=
  match phase σ.mode with
  | 2 => 3 * (8 * inp.length + σ.bits.val) + hrank σ.mode
  | 1 => 3 * (8 * I.size + σ.bits.val - 8 * (C - inp.length)) + 3 * (out.end.val - out.at.val) + rank σ.mode
  | _ => 8 * inp.length + σ.bits.val

def bigK (I : ByteArray) : Nat := 24 * I.size + 2 ^ 80

def ms (I : ByteArray) (C : Nat) (x : RunTup) : Nat :=
  phase x.2.1.mode * bigK I + inner I C x.2.1 x.2.2.1 x.2.2.2.1

theorem rank_le (m : inflate.Mode) : rank m ≤ 2 := by unfold rank; split <;> omega
theorem hrank_le (m : inflate.Mode) : hrank m ≤ 4 := by unfold hrank; split <;> omega
theorem phase_le (m : inflate.Mode) : phase m ≤ 2 := by unfold phase; split <;> omega

theorem inner_lt (I : ByteArray) (C : Nat) (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output)
    (h : inp.length ≤ I.size) : inner I C σ inp out < bigK I := by
  have hb := σ.bits.hBounds
  have he := out.end.hBounds
  have h32 : (2 : Nat) ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
  have h64 : (2 : Nat) ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have := rank_le σ.mode
  have := hrank_le σ.mode
  unfold inner bigK
  split <;> simp only [UScalar.val] at * <;> omega

/-- The block measure is the step theorems' `μ`. -/
theorem inner_blk (h : InvS I ocap B E Kd T C σ inp out s) : inner I C σ inp out = μ I σ out s := by
  have hp := modeInv_phase h.mode
  have hr := h.rd.at_
  have := h.fits
  have := h.len
  unfold inner μ; simp only [hp]; omega

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The run loop: the invariant and the result -/

/-- The run loop's state against the spec: the relation, the check over the output below
`summed`, and `summed` at the room's start, or at `at` once the trailer has summed. -/
structure RunInv (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (w : inflate_decoder.Wrapper)
    (Tm : TmT) (C : Nat) (x : RunTup) : Prop where
  bk : ∀ o, x.1 o = o.bytes
  ph : ∃ s, Ph I ocap B E w Tm C x.2.1 x.2.2.1 x.2.2.2.1 s
  ck : phase x.2.1.mode ≠ 2 → ChkRel w x.2.1 B x.2.2.2.2.val (outOf Tm)
  sm1 : (phase x.2.1.mode ≠ 0 ∨ x.2.1.mode = .Check) → x.2.2.2.2.val = E.1
  sm0 : (phase x.2.1.mode = 0 ∧ x.2.1.mode ≠ .Check) → x.2.2.2.2.val = x.2.2.2.1.at.val

/-- What a run hands back: the stream's end where the spec's member ends, the spec's fault, or a
wait with the relation kept, for input or for room. -/
def RunR (I : ByteArray) (ocap : Option Nat) (B : Nat) (E : Nat × Nat) (w : inflate_decoder.Wrapper)
    (Tm : TmT) (C : Nat) (y : RunRes) : Prop :=
  BackOK y.2.2.2.2 ∧ y.2.2.2.1.end.val = E.2 ∧ y.2.2.2.1.at.val ≤ E.2 ∧
  match y.1 with
  | .Ok .StreamEnd => ∃ s', Tm = finK (envOf I ocap) s' ∧ s'.bits = 8 * (C - y.2.2.1.length) ∧
      y.2.2.1.length ≤ C ∧ OutRel ocap B E y.2.2.2.1 y.2.1.produced s'.out
  | .Ok .Pending => ∃ s', Ph I ocap B E w Tm C y.2.1 y.2.2.1 y.2.2.2.1 s' ∧
      (phase y.2.1.mode ≠ 2 → ChkRel w y.2.1 B y.2.2.2.1.at.val (outOf Tm)) ∧
      ((y.2.2.1.length = 0 ∧ (C = I.size → ∃ s'', Tm = .error (starveF (envOf I ocap) s'.out) s'')) ∨
       (y.2.2.2.1.at = y.2.2.2.1.end ∧ ∀ k, ocap = some k → k < s'.out.size → ∃ s'', Tm = .error .outputCap s''))
  | .Err e => ∃ s', Tm = .error (errF e) s'

theorem ph_out (h : Ph I ocap B E w Tm C σ inp out s) : OutRel ocap B E out σ.produced s.out ∧ inp.length ≤ I.size := by
  rcases hp : phase σ.mode with _ | _ | _ | n
  · have h' := h.trl hp; exact ⟨h'.out, by have := h'.len; have := h'.fits; omega⟩
  · obtain ⟨T, Kd, h', -⟩ := h.blk hp; exact ⟨h'.out, by have := h'.len; have := h'.fits; omega⟩
  · have h' := h.hdr hp; exact ⟨h'.out, by have := h'.len; have := h'.fits; omega⟩
  · have := phase_le σ.mode; omega

theorem chk_congr (hc : σ'.check = σ.check) (h : ChkRel w σ B sm F) : ChkRel w σ' B sm F := by
  obtain ⟨L, h1, h2, h3⟩ := h; exact ⟨L, by rw [hc]; exact h1, h2, h3⟩

theorem trlK_run (w : Inflate.Spec.Wrapper) (env : Env) (s : St) :
    trlK w env s = (trailerA w >>= fun _ => finK) env { s with bits := (s.bits + 7) / 8 * 8 } := by
  unfold trlK; rw [trailer_eq, bind_assoc]; rfl

theorem bodyK_next (out : output.Output) (back : output.Output → alloc.vec.Vec Std.U8) (sm : Std.Usize)
    (o1 : output.Output) (m : inflate.Mode) (σ' : inflate.Inflate) (i' : Slice Std.U8) (o2 : output.Output)
    (sb : output.Output → output.Output) (hd : m ≠ .Done) :
    bodyK out back sm o1 (.Ok (.Next m), σ', i', o2, sb) =
      ok (ControlFlow.cont (fun o => back { o1 with bytes := (sb o).bytes }, { σ' with mode := m }, i', o2, sm)) := by
  cases m <;> first | exact absurd rfl hd | rfl

theorem back_done (out o1 o2 : output.Output) (back : output.Output → alloc.vec.Vec Std.U8)
    (sb : output.Output → output.Output) (hb : ∀ o, back o = o.bytes) (hs : BackOK sb) :
    BackOK (fun out3 => { out with bytes := back { o1 with bytes := (sb { o2 with bytes := out3.bytes }).bytes } }) := by
  intro o; simp only [hb, hs]

theorem back_wait (out o1 o2 : output.Output) (back : output.Output → alloc.vec.Vec Std.U8)
    (sb : output.Output → output.Output) (hb : ∀ o, back o = o.bytes) (hs : BackOK sb) :
    BackOK (fun out3 =>
          let ⟨ v, _, _, _ ⟩ := { o2 with bytes := out3.bytes }
          let v1 := back { o1 with bytes := (sb { o2 with bytes := v }).bytes }
          ({ out with bytes := v1 } : output.Output)) := by
  intro o; simp only [hb, hs]

theorem back_cont (o1 : output.Output) (back : output.Output → alloc.vec.Vec Std.U8)
    (sb : output.Output → output.Output) (hb : ∀ o, back o = o.bytes) (hs : BackOK sb) :
    ∀ o, (fun o => back { o1 with bytes := (sb o).bytes }) o = o.bytes := by
  intro o; simp only [hb, hs]

theorem chk_nil (w : inflate_decoder.Wrapper) (σ : inflate.Inflate) (F : ByteArray) (sm : Nat)
    (hc : σ.check.val = cksOf w (bytesOf [])) (h0 : sm + B = 0) : ChkRel w σ B sm F :=
  ⟨[], hc, by simp; omega, ⟨by simp, fun i hi => by simp at hi⟩⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The run loop: a pass in the header -/

set_option maxHeartbeats 2000000 in
theorem hdr_body (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat) (out : output.Output)
    (back : output.Output → alloc.vec.Vec Std.U8) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (o1 : output.Output) (sm : Std.Usize) (hmax : I.size + 16 ≤ Usize.max)
    (hx : RunInv I ocap B E w Tm C (back, σ, inp, o1, sm)) (hp : phase σ.mode = 2) :
    (do let y ← inflate.Inflate.step σ inp o1; bodyK out back sm o1 y) ⦃ c =>
      Steps (RunInv I ocap B E w Tm C) (ms I C) (fun _ y => RunR I ocap B E w Tm C y) (back, σ, inp, o1, sm) c ⦄ := by
  obtain ⟨hbk, ⟨s, hph⟩, -, hsm1, -⟩ := hx
  dsimp only at hbk hph hsm1
  have hH := hph.hdr hp
  have hw := hph.wr
  have ho := hH.out
  have hab := ho.ab
  have hsa := ho.sa
  have hst := ho.st
  have hemp := hH.emp
  have hO0 : s.out.size = 0 := by rw [hemp]; rfl
  have hsm : sm.val = E.1 := hsm1 (Or.inl (by omega))
  have hat0 : o1.at.val = 0 := by omega
  have hB0 : B = 0 := by omega
  have hsmat : sm.val = o1.at.val := by omega
  have hlen := hH.len
  have hfits := hH.fits
  apply WP.spec_bind (hdr_step I Tm C σ inp o1 s hH (by omega))
  rintro ⟨r, σ', inp', o2, sb⟩ ⟨hA, ho2, hsb⟩
  dsimp only at hA ho2 hsb
  subst o2 sb
  obtain ⟨hw', hA⟩ := hA
  have hsbk : BackOK (fun o : output.Output => ({ o1 with bytes := o.bytes } : output.Output)) := fun o => rfl
  have hend : o1.end.val = E.2 ∧ o1.at.val ≤ E.2 := ⟨ho.en, by have := ho.ae; have := ho.en; omega⟩
  rcases r with ((m | _) | e)
  · simp only at hA
    rcases hA with ⟨hpm, s', hH', hlt⟩ | ⟨rfl, hck0, T, s', hI, hT⟩
    · have hd : m ≠ .Done := by intro h; rw [h] at hpm; simp [phase] at hpm
      rw [bodyK_next _ _ _ _ _ _ _ _ _ hd]
      apply (WP.spec_ok _).mpr
      have hl' := hH'.len
      refine ⟨⟨back_cont _ _ _ hbk hsbk, ⟨s', ph_of_hdr (by rw [← hw]; exact hw') hpm hH'⟩,
        fun h => absurd hpm h, fun _ => hsm, fun h => by dsimp only at h; omega⟩, ?_, fun _ h => h⟩
      unfold ms inner; dsimp only; simp only [hpm, hp]; omega
    · rw [bodyK_next _ _ _ _ _ _ _ _ _ (by intro h; cases h)]
      apply (WP.spec_ok _).mpr
      have hl' := hI.len
      have hw2 : ({ σ' with mode := .Block } : inflate.Inflate).wrapper = w := by
        show σ'.wrapper = w; rw [hw', hw]
      refine ⟨⟨back_cont _ _ _ hbk hsbk, ⟨s', ph_of_blk hw2 hI (by rw [hT, hw])⟩,
        fun _ => chk_nil w _ _ _ (by show σ'.check.val = _; rw [hck0, hw]) (by show sm.val + B = 0; omega),
        fun _ => hsm, fun h => by simp [phase] at h⟩, ?_, fun _ h => h⟩
      have := inner_lt I C ({ σ' with mode := .Block }) inp' o1 (by have := hI.fits; omega)
      unfold ms; dsimp only; simp only [hp]
      simp only [phase] at this ⊢; omega
  · simp only at hA
    obtain ⟨s', hH', hmd, hz, hC⟩ := hA
    simp only [bodyK]
    apply WP.spec_bind (sum_hdr σ' hH'.m o1 sm hsmat hH'.out.al)
    rintro r rfl
    apply (WP.spec_ok _).mpr
    have hp' : phase r.mode = 2 := by rw [hmd]; exact hp
    refine ⟨back_wait out o1 o1 back _ hbk hsbk, hend.1, hend.2, s', ph_of_hdr (by rw [← hw]; exact hw') hp' hH',
      fun h => absurd hp' h, Or.inl ⟨hz, fun h => ?_⟩⟩
    rw [hH'.emp, starveF_empty]; exact hC h
  · simp only at hA
    simp only [bodyK]
    apply (WP.spec_ok _).mpr
    exact ⟨back_done out o1 o1 back _ hbk hsbk, hend.1, hend.2, hA⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The run loop: a pass in the blocks -/

theorem bindR_err {α β : Type} (e : Fault) (s : St) (k : α → St → EStateM.Result Fault St β) :
    bindR (.error e s) k = .error e s := rfl

set_option maxHeartbeats 4000000 in
theorem blk_body (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat) (out : output.Output)
    (back : output.Output → alloc.vec.Vec Std.U8) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (o1 : output.Output) (sm : Std.Usize) (hmax : I.size + 16 ≤ Usize.max)
    (hx : RunInv I ocap B E w Tm C (back, σ, inp, o1, sm)) (hp : phase σ.mode = 1) :
    (do let y ← inflate.Inflate.step σ inp o1; bodyK out back sm o1 y) ⦃ c =>
      Steps (RunInv I ocap B E w Tm C) (ms I C) (fun _ y => RunR I ocap B E w Tm C y) (back, σ, inp, o1, sm) c ⦄ := by
  obtain ⟨hbk, ⟨s, hph⟩, hck, hsm1, -⟩ := hx
  dsimp only at hbk hph hck hsm1
  obtain ⟨T, Kd, hI, hT⟩ := hph.blk hp
  have hw := hph.wr
  have hck1 := hck (by omega)
  have hsm : sm.val = E.1 := hsm1 (Or.inl (by omega))
  have ho := hI.out
  have hlen := hI.len
  have hfits := hI.fits
  have hCk := hI.ck
  have hend : o1.end.val = E.2 := ho.en
  apply WP.spec_bind (step_spec I T C σ inp o1 s hI (by omega))
  rintro ⟨r, σ', inp', o2, sb⟩ ⟨hA, hB, hEO⟩
  dsimp only at hA hB hEO
  rcases r with ((m | _) | e)
  · by_cases hmc : m = .Check
    · subst hmc
      simp only [After] at hA
      obtain ⟨s', hTs, hsI, hrd', hb0, hlen', hout', hck'⟩ := hA
      rw [bodyK_next _ _ _ _ _ _ _ _ _ (by intro h; cases h)]
      apply (WP.spec_ok _).mpr
      have hw' : σ'.wrapper = w := by rw [hck'.2, ← hCk.2, hw]
      have hc' : σ'.check = σ.check := by rw [hck'.1, ← hCk.1]
      have hTr : TrlPh I ocap B E w Tm C { σ' with mode := .Check } inp' o2
          { s' with bits := (s'.bits + 7) / 8 * 8 } := by
        refine ⟨hlen', hfits, hrd', by show σ'.bits.val % 8 = 0; omega, by dsimp only; omega,
          by show σ'.bits.val < 32; omega, hout', ?_⟩
        show Tm = _
        rw [hT, hTs]; exact trlK_run _ _ _
      refine ⟨⟨back_cont _ _ _ hbk hB, ⟨_, ph_of_trl hw' rfl hTr⟩, fun _ => chk_congr hc' hck1,
        fun _ => hsm, fun h => absurd rfl h.2⟩, ?_, fun _ h => h⟩
      have := inner_lt I C σ inp o1 (by omega)
      have := inner_lt I C ({ σ' with mode := .Check }) inp' o2 (by omega)
      unfold ms; dsimp only; simp only [hp]
      simp only [phase] at this ⊢; omega
    · have hA' : ∃ s', InvS I ocap B E Kd T C { σ' with mode := m } inp' o2 s' ∧
          μ I { σ' with mode := m } o2 s' < μ I σ o1 s := by
        cases m <;> first | exact absurd rfl hmc | exact hA
      obtain ⟨s', hI', hlt⟩ := hA'
      have hp' : phase m = 1 := modeInv_phase hI'.mode
      have hd : m ≠ .Done := by intro h; rw [h] at hp'; simp [phase] at hp'
      rw [bodyK_next _ _ _ _ _ _ _ _ _ hd]
      apply (WP.spec_ok _).mpr
      have hw' : σ'.wrapper = w := by rw [show σ'.wrapper = Kd.wrapper from hI'.ck.2, ← hCk.2, hw]
      have hc' : σ'.check = σ.check := by rw [show σ'.check = Kd.check from hI'.ck.1, ← hCk.1]
      refine ⟨⟨back_cont _ _ _ hbk hB, ⟨s', ph_of_blk hw' hI' hT⟩, fun _ => chk_congr hc' hck1,
        fun _ => hsm, fun h => by dsimp only at h; omega⟩, ?_, fun _ h => h⟩
      have e1 := inner_blk hI
      have e2 := inner_blk hI'
      unfold ms; dsimp only
      rw [e1, e2]; simp only [hp, hp']; omega
  · simp only [After] at hA
    obtain ⟨s', hI', hmd, hcase⟩ := hA
    simp only [bodyK]
    have hw' : σ'.wrapper = w := by rw [show σ'.wrapper = Kd.wrapper from hI'.ck.2, ← hCk.2, hw]
    have hc' : σ'.check = σ.check := by rw [show σ'.check = Kd.check from hI'.ck.1, ← hCk.1]
    have hph' : Ph I ocap B E w Tm C σ' inp' o2 s' := ph_of_blk hw' hI' hT
    have ho' := hI'.out
    apply WP.spec_bind (chk_sum σ' w hw' o2 sm σ'.produced s'.out (outOf Tm) (chk_congr hc' hck1) ho'
      (ph_ext hph') (by have := ho'.sa; have := ho'.st; omega))
    rintro r ⟨hr, hcr, -⟩
    apply (WP.spec_ok _).mpr
    have hI2 := invS_check hI' r.check
    rw [← hr] at hI2
    have hwr : r.wrapper = w := by rw [hr]; exact hw'
    refine ⟨back_wait out o1 o2 back _ hbk hB, ho'.en, by show o2.at.val ≤ E.2; have := ho'.ae; have := ho'.en; omega,
      s', ph_of_blk hwr hI2 hT, fun _ => hcr, ?_⟩
    rcases hcase with ⟨hz, hC⟩ | ⟨hae, hcap⟩
    · refine Or.inl ⟨hz, fun h => ?_⟩
      obtain ⟨s'', h''⟩ := hC h
      exact ⟨s'', by rw [hT, h'', bindR_err]⟩
    · refine Or.inr ⟨hae, fun k hk hlt => ?_⟩
      obtain ⟨s'', h''⟩ := hcap k hk hlt
      exact ⟨s'', by rw [hT, h'', bindR_err]⟩
  · simp only [After] at hA
    simp only [bodyK]
    apply (WP.spec_ok _).mpr
    obtain ⟨he1, he2⟩ := hEO e rfl
    dsimp only at he1 he2
    obtain ⟨s'', h''⟩ := hA
    exact ⟨back_done out o1 o2 back _ hbk hB, by show o2.end.val = E.2; rw [he1]; exact hend,
      by show o2.at.val ≤ E.2; omega, s'', by rw [hT, h'', bindR_err]⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The run loop: a pass in the trailer -/

theorem trl_done_r (h : TrlPh I ocap B E w Tm C σ inp out s) (hm : σ.mode = .Done) :
    ∃ s', Tm = finK (envOf I ocap) s' ∧ s'.bits = 8 * (C - inp.length) ∧ inp.length ≤ C ∧
      OutRel ocap B E out σ.produced s'.out := by
  have hM := h.m
  simp only [TrlM, hm] at hM
  have := h.rd.at_
  exact ⟨s, hM.2, by omega, h.len, h.out⟩

set_option maxHeartbeats 4000000 in
theorem trl_after (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat) (out : output.Output)
    (back : output.Output → alloc.vec.Vec Std.U8) (σ σ1 : inflate.Inflate) (inp : Slice Std.U8)
    (o1 : output.Output) (sm sm' : Std.Usize) (s : St)
    (hbk : ∀ o, back o = o.bytes) (hT : TrlPh I ocap B E w Tm C σ1 inp o1 s) (hw : σ1.wrapper = w)
    (hm : σ1.mode = .Check ∨ σ1.mode = .Length)
    (hcks : σ1.mode = .Check → σ1.check.val = cksOf σ1.wrapper s.out)
    (hck : ChkRel w σ1 B o1.at.val (outOf Tm)) (hsm' : sm'.val = o1.at.val)
    (hmode : σ1.mode = σ.mode) (hbits : σ1.bits = σ.bits) :
    (do let y ← inflate.Inflate.step σ1 inp o1; bodyK out back sm' o1 y) ⦃ c =>
      Steps (RunInv I ocap B E w Tm C) (ms I C) (fun _ y => RunR I ocap B E w Tm C y) (back, σ, inp, o1, sm) c ⦄ := by
  have hp : phase σ.mode = 0 := by rw [← hmode]; rcases hm with h | h <;> rw [h] <;> rfl
  have ho := hT.out
  have hend : o1.end.val = E.2 ∧ o1.at.val ≤ E.2 := ⟨ho.en, by have := ho.ae; have := ho.en; omega⟩
  have hsbk : BackOK (fun o : output.Output => ({ o1 with bytes := o.bytes } : output.Output)) := fun o => rfl
  rw [step_trl σ1 inp o1 hm, Std.bind_assoc]
  apply WP.spec_bind (trailer_sim I Tm C σ1 inp o1 s w hT hw hm hcks)
  rintro ⟨r, σ', inp'⟩ ⟨hw', hc', hA⟩
  simp only [bind_ok]
  dsimp only at hw' hc' hA
  rcases r with ((m | _) | e)
  · simp only at hA
    obtain ⟨hm', s', hT', hlt⟩ := hA
    have hw2 : ({ σ' with mode := m } : inflate.Inflate).wrapper = w := by show σ'.wrapper = w; rw [hw', hw]
    rcases hm' with rfl | rfl
    · rw [bodyK_next _ _ _ _ _ _ _ _ _ (by intro h; cases h)]
      apply (WP.spec_ok _).mpr
      obtain ⟨-, hlt⟩ := hlt rfl
      refine ⟨⟨back_cont _ _ _ hbk hsbk, ⟨s', ph_of_trl hw2 rfl hT'⟩,
        fun _ => by rw [hsm']; exact chk_congr hc' hck, fun h => by simp [phase] at h,
        fun _ => hsm'⟩, ?_, fun _ h => h⟩
      unfold ms inner; dsimp only; rw [hp]; simp only [phase]; rw [← hbits]; omega
    · simp only [bodyK]
      apply (WP.spec_ok _).mpr
      exact ⟨back_done out o1 o1 back _ hbk hsbk, hend.1, hend.2, trl_done_r hT' rfl⟩
  · simp only at hA
    obtain ⟨s', hT', hmd, hz, hC⟩ := hA
    simp only [bodyK]
    have hph' : Ph I ocap B E w Tm C σ' inp' o1 s' :=
      ph_of_trl (by rw [hw', hw]) (by rw [hmd, hmode]; exact hp) hT'
    apply WP.spec_bind (chk_sum σ' w (by rw [hw', hw]) o1 sm' σ'.produced s'.out (outOf Tm)
      (by rw [hsm']; exact chk_congr hc' hck) hT'.out (ph_ext hph') (by omega))
    rintro r ⟨hr, hcr, -⟩
    apply (WP.spec_ok _).mpr
    have hT2 := trlPh_check hT' r.check
    rw [← hr] at hT2
    refine ⟨back_wait out o1 o1 back _ hbk hsbk, hend.1, hend.2, s',
      ph_of_trl (by rw [hr]; show σ'.wrapper = w; rw [hw', hw])
        (by rw [hr]; show phase σ'.mode = 0; rw [hmd, hmode]; exact hp) hT2,
      fun _ => hcr, Or.inl ⟨hz, hC⟩⟩
  · simp only at hA
    simp only [bodyK]
    apply (WP.spec_ok _).mpr
    exact ⟨back_done out o1 o1 back _ hbk hsbk, hend.1, hend.2, hA⟩

set_option maxHeartbeats 4000000 in
theorem trl_body (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat) (out : output.Output)
    (back : output.Output → alloc.vec.Vec Std.U8) (σ : inflate.Inflate) (inp : Slice Std.U8)
    (o1 : output.Output) (sm : Std.Usize)
    (hx : RunInv I ocap B E w Tm C (back, σ, inp, o1, sm)) :
    (σ.mode = .Check → (do
        let σ1 ← inflate.Inflate.sum_out σ o1 sm
        let y ← inflate.Inflate.step σ1 inp o1
        bodyK out back o1.at o1 y) ⦃ c =>
      Steps (RunInv I ocap B E w Tm C) (ms I C) (fun _ y => RunR I ocap B E w Tm C y) (back, σ, inp, o1, sm) c ⦄) ∧
    ((σ.mode = .Length ∨ σ.mode = .Done) → (do
        let y ← inflate.Inflate.step σ inp o1
        bodyK out back sm o1 y) ⦃ c =>
      Steps (RunInv I ocap B E w Tm C) (ms I C) (fun _ y => RunR I ocap B E w Tm C y) (back, σ, inp, o1, sm) c ⦄) := by
  obtain ⟨hbk, ⟨s, hph⟩, hck, hsm1, hsm0⟩ := hx
  dsimp only at hbk hph hck hsm1 hsm0
  have hw := hph.wr
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have hp : phase σ.mode = 0 := by rw [hm]; rfl
    have hT := hph.trl hp
    have ho := hT.out
    have hsm : sm.val = E.1 := hsm1 (Or.inr hm)
    apply WP.spec_bind (chk_sum σ w hw o1 sm σ.produced s.out (outOf Tm) (hck (by omega)) ho (ph_ext hph)
      (by have := ho.sa; have := ho.st; omega))
    rintro σ1 ⟨hr, hc1, hcv⟩
    have hT1 := trlPh_check hT σ1.check
    rw [← hr] at hT1
    have hw1 : σ1.wrapper = w := by rw [hr]; exact hw
    have hm1 : σ1.mode = σ.mode := by rw [hr]
    exact trl_after I w Tm C out back σ σ1 inp o1 sm o1.at s hbk hT1 hw1 (Or.inl (by rw [hm1, hm]))
      (fun _ => by rw [hw1]; exact hcv) hc1 rfl hm1 (by rw [hr])
  · have hp : phase σ.mode = 0 := by rcases hm with h | h <;> rw [h] <;> rfl
    have hT := hph.trl hp
    have ho := hT.out
    rcases hm with hm | hm
    · have hsm : sm.val = o1.at.val := hsm0 ⟨hp, by rw [hm]; intro h; cases h⟩
      exact trl_after I w Tm C out back σ σ inp o1 sm sm s hbk hT hw (Or.inr hm)
        (fun h => by rw [hm] at h; cases h) (by rw [← hsm]; exact hck (by omega)) hsm rfl rfl
    · rw [step_done σ inp o1 hm, bind_ok]
      simp only [bodyK]
      apply (WP.spec_ok _).mpr
      have hsbk : BackOK (fun o : output.Output => ({ o1 with bytes := o.bytes } : output.Output)) := fun o => rfl
      rw [with_mode_self σ .Done hm]
      exact ⟨back_done out o1 o1 back _ hbk hsbk, ho.en,
        by show o1.at.val ≤ E.2; have := ho.ae; have := ho.en; omega, trl_done_r hT hm⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## The run loop -/

theorem body_check (out : output.Output) (back : output.Output → alloc.vec.Vec Std.U8)
    (self : inflate.Inflate) (input : Slice Std.U8) (out1 : output.Output) (summed : Std.Usize)
    (h : self.mode = .Check) :
    inflate.Inflate.run_loop.body out back self input out1 summed = (do
      let self1 ← inflate.Inflate.sum_out self out1 summed
      let x ← inflate.Inflate.step self1 input out1
      bodyK out back out1.at out1 x) := by
  rw [body_eq]; split
  · rfl
  · rename_i h'; exact absurd h h'

theorem body_ne (out : output.Output) (back : output.Output → alloc.vec.Vec Std.U8)
    (self : inflate.Inflate) (input : Slice Std.U8) (out1 : output.Output) (summed : Std.Usize)
    (h : self.mode ≠ .Check) :
    inflate.Inflate.run_loop.body out back self input out1 summed = (do
      let x ← inflate.Inflate.step self input out1
      bodyK out back summed out1 x) := by
  rw [body_eq]; split
  · rename_i h'; exact absurd h' h
  · rfl

theorem phase0 (m : inflate.Mode) (h : phase m = 0) : m = .Check ∨ m = .Length ∨ m = .Done := by
  cases m <;> simp [phase] at h ⊢

/-- The run loop from a fresh room: it ends where the spec's member ends, or stops with the spec's
fault, or waits with the relation kept, the input used up or the room full. -/
theorem stream_run_spec (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat)
    (σ : inflate.Inflate) (inp : Slice Std.U8) (out : output.Output) (summed : Std.Usize) (s : St)
    (hmax : I.size + 16 ≤ Usize.max) (hph : Ph I ocap B E w Tm C σ inp out s)
    (hck : phase σ.mode ≠ 2 → ChkRel w σ B summed.val (outOf Tm))
    (hsm : summed.val = out.at.val) (hst : out.start.val = out.at.val) :
    inflate.Inflate.run σ inp out summed ⦃ y => RunR I ocap B E w Tm C y ⦄ := by
  have hE1 : out.start.val = E.1 := (ph_out hph).1.st
  have hx : RunInv I ocap B E w Tm C ((fun o => let ⟨ v, _, _, _ ⟩ := o; v), σ, inp, out, summed) :=
    ⟨fun o => rfl, ⟨s, hph⟩, hck, fun _ => by dsimp only; omega, fun _ => hsm⟩
  unfold inflate.Inflate.run inflate.Inflate.run_loop
  have hb : (fun (x : RunTup) => match x with
      | (back1, self1, input1, out2, summed1) => inflate.Inflate.run_loop.body out back1 self1 input1 out2 summed1) =
      fun x => inflate.Inflate.run_loop.body out x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    funext ⟨a, b, c, d, e⟩; rfl
  rw [hb]
  apply loop_run _ (ms I C) (RunInv I ocap B E w Tm C) (fun _ y => RunR I ocap B E w Tm C y) _ _ hx
  rintro ⟨back, σ1, inp1, o1, sm⟩ hx1
  dsimp only
  by_cases hmc : σ1.mode = .Check
  · rw [body_check _ _ _ _ _ _ hmc]
    exact (trl_body I w Tm C out back σ1 inp1 o1 sm hx1).1 hmc
  · rw [body_ne _ _ _ _ _ _ hmc]
    have := phase_le σ1.mode
    rcases (show phase σ1.mode = 0 ∨ phase σ1.mode = 1 ∨ phase σ1.mode = 2 by omega) with hp | hp | hp
    · rcases phase0 _ hp with h | h | h
      · exact absurd h hmc
      · exact (trl_body I w Tm C out back σ1 inp1 o1 sm hx1).2 (Or.inl h)
      · exact (trl_body I w Tm C out back σ1 inp1 o1 sm hx1).2 (Or.inr h)
    · exact blk_body I w Tm C out back σ1 inp1 o1 sm hmax hx1 hp
    · exact hdr_body I w Tm C out back σ1 inp1 o1 sm hmax hx1 hp

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## Between calls -/

theorem isize_le : Isize.max + 8192 ≤ (Usize.max : Int) ∧ Isize.max < 2 ^ 63 := by
  rw [Isize.max_def, Usize.max_def, Isize.numBits_def, Usize.numBits_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [IScalarTy.numBits, UScalarTy.numBits, h]

theorem rd_move (h : Rd I pos c hold bits inp) (inp' : Slice Std.U8) (hf : c + inp'.length ≤ I.size)
    (hb : ∀ j < inp'.length, (inp'.val[j]!).val = (I.get! (c + j)).toNat) : Rd I pos c hold bits inp' :=
  ⟨h.at_, h.held, hf, hb⟩

/-- The relation carries to another room and another slice that holds the same input from the same
point. -/
theorem ph_move (h : Ph I ocap B E w Tm C σ inp out s) (B' : Nat) (E' : Nat × Nat) (out' : output.Output)
    (ho : OutRel ocap B' E' out' σ.produced s.out) (C' : Nat) (inp' : Slice Std.U8)
    (hc : C - inp.length = C' - inp'.length) (hlen : inp'.length ≤ C') (hfits : C' ≤ I.size)
    (hb : ∀ j < inp'.length, (inp'.val[j]!).val = (I.get! (C' - inp'.length + j)).toNat) :
    Ph I ocap B' E' w Tm C' σ inp' out' s := by
  have hf : C' - inp'.length + inp'.length ≤ I.size := by omega
  refine ⟨h.wr, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · have h' := h.hdr hp
    exact ⟨hlen, hfits, by rw [← hc] at hf hb ⊢; exact rd_move h'.rd inp' hf hb, h'.b8, ho, h'.emp, h'.last,
      h'.fixed, h'.m⟩
  · obtain ⟨T, Kd, h', hT⟩ := h.blk hp
    exact ⟨T, Kd, ⟨hlen, hfits, by rw [← hc] at hf hb ⊢; exact rd_move h'.rd inp' hf hb, h'.bits, ho,
      h'.fixed, h'.mode, h'.lo, h'.ck⟩, hT⟩
  · have h' := h.trl hp
    exact ⟨hlen, hfits, by rw [← hc] at hf hb ⊢; exact rd_move h'.rd inp' hf hb, h'.b8, h'.s8, h'.bits, ho,
      h'.m⟩

/-- A room of no bytes at the end of `v`. -/
def mkOut (v : alloc.vec.Vec Std.U8) : output.Output :=
  { bytes := v, start := alloc.vec.Vec.len v, «at» := alloc.vec.Vec.len v, «end» := alloc.vec.Vec.len v }

def emptyS : Slice Std.U8 := Slice.from [] (by simp)

/-- When the buffer holds the whole output, its bytes below `at` are the output. -/
theorem out_bytes (h : OutRel ocap 0 E out p O) : bytesOf (out.bytes.val.take out.at.val) = O := by
  have hab := h.ab
  have hal := h.al
  have hal' : out.at.val ≤ out.bytes.val.length := hal
  apply ba_ext _ _ (by rw [bytesOf_size, List.length_take]; omega)
  intro i hi
  rw [bytesOf_size, List.length_take] at hi
  apply UInt8.toNat_inj.mp
  rw [bytesOf_get _ i (by rw [List.length_take]; omega)]
  have := h.suf i (by omega) (by omega)
  rw [show i + O.size - out.at.val = i by omega] at this
  rw [← this, getElem!_pos _ i (by rw [List.length_take]; omega), getElem!_pos _ i (by omega),
    List.getElem_take]

theorem app_get_l (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b).get! i = a.get! i := by
  have h' : i < a.data.size := h
  simp [ByteArray.get!, getElem!_pos (a.data ++ b.data) i (by simp; omega),
    Array.getElem_append_left h', getElem!_pos a.data i h']

theorem app_get_r (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  have h' : a.data.size ≤ i := h
  have h2' : i - a.size < b.data.size := by simp only [ByteArray.size] at h2 ⊢; omega
  simp [ByteArray.get!, getElem!_pos (a.data ++ b.data) i (by simp; omega),
    Array.getElem_append_right h', getElem!_pos b.data (i - a.size) h2']

theorem ext_of_pre {a b F : ByteArray} (ha : Ext a F) (hb : Ext b F) (hs : a.size ≤ b.size) : Ext a b :=
  ⟨hs, fun i hi => by rw [← hb.2 i (by omega), ha.2 i hi]⟩

/-- A call's output: the buffer keeps the bytes it had, and the output so far grows by the bytes
the call appended. -/
theorem out_grow {B : Nat} {E0 E1 : Nat × Nat} {p p' : Std.U64} {O O' : ByteArray} {v : alloc.vec.Vec Std.U8}
    {out1 : output.Output} (h0 : OutRel ocap B E0 (mkOut v) p O) (h1 : OutRel ocap B E1 out1 p' O')
    (hx : Ext O O') (hv : v.length ≤ out1.at.val) (v' : alloc.vec.Vec Std.U8)
    (hv' : v'.val = out1.bytes.val.take out1.at.val) :
    O' = O ++ bytesOf (v'.val.drop v.length) ∧ v'.val.take v.length = v.val ∧ v'.length = out1.at.val := by
  have hab0 := h0.ab
  have hab1 := h1.ab
  have hal1 : out1.at.val ≤ out1.bytes.val.length := h1.al
  have hat0 : (mkOut v).at.val = v.length := rfl
  have hl : v'.val.length = out1.at.val := by rw [hv', List.length_take]; omega
  have hvl : v.val.length = v.length := rfl
  have hv'l : v'.val.length = v'.length := rfl
  refine ⟨?_, ?_, by omega⟩
  · apply ba_ext _ _ (by rw [ByteArray.size_append, bytesOf_size, List.length_drop]; omega)
    intro i hi
    by_cases hlt : i < O.size
    · rw [app_get_l _ _ i hlt, hx.2 i hlt]
    · rw [app_get_r _ _ i (by omega) (by rw [bytesOf_size, List.length_drop]; omega)]
      apply UInt8.toNat_inj.mp
      rw [bytesOf_get _ _ (by rw [List.length_drop]; omega)]
      have := h1.suf (v.length + (i - O.size)) (by omega) (by omega)
      rw [show v.length + (i - O.size) + O'.size - out1.at.val = i by omega] at this
      rw [← this, getElem!_pos (v'.val.drop v.length) (i - O.size) (by rw [List.length_drop]; omega),
        getElem!_pos out1.bytes.val (v.length + (i - O.size)) (by omega)]
      simp only [List.getElem_drop, hv', List.getElem_take]
  · apply List.ext_getElem (by rw [List.length_take]; omega)
    intro x h1x h2x
    rw [List.getElem_take]
    apply UScalar.eq_of_val_eq
    have e1 := h1.suf x (by omega) (by omega)
    have e0 := h0.suf x (by show x < v.length; omega) (by show v.length ≤ x + O.size; omega)
    rw [getElem!_pos _ x (by omega)] at e1
    rw [getElem!_pos _ x (by show x < v.val.length; omega)] at e0
    rw [show x + O'.size - out1.at.val = x + B by omega] at e1
    rw [show x + O.size - (mkOut v).at.val = x + B by omega, ← hx.2 (x + B) (by omega)] at e0
    have e1' : (v'.val[x]'(by omega)).val = (O'.get! (x + B)).toNat := by
      simp only [hv', List.getElem_take]; exact e1
    rw [e1']; exact e0.symm

/-- The decoder between calls, `P` bytes of the stream `I` taken, `O` the whole output so far and
`v` the caller's buffer: `v` ends with `O`, at least its last window, the relation holds for a room
of no bytes at `v`'s end, and the check covers all of `O` once past the header. -/
def Live (I : ByteArray) (ocap : Option Nat) (w : inflate_decoder.Wrapper) (Tm : TmT) (σ : inflate.Inflate)
    (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8) : Prop :=
  ∃ s B, Ph I ocap B (v.length, v.length) w Tm P σ emptyS (mkOut v) s ∧
    (phase σ.mode ≠ 2 → ChkRel w σ B v.length (outOf Tm)) ∧ s.out = O

theorem ph_fits (h : Ph I ocap B E w Tm C σ inp out s) : C ≤ I.size := by
  rcases hp : phase σ.mode with _ | _ | _ | n
  · exact (h.trl hp).fits
  · obtain ⟨T, Kd, h', -⟩ := h.blk hp; exact h'.fits
  · exact (h.hdr hp).fits
  · have := phase_le σ.mode; omega

/-- The caller may drop bytes from the front of its buffer, keeping the output's last window. -/
theorem live_drop (h : Live I ocap w Tm σ P O v) (d : Nat) (v2 : alloc.vec.Vec Std.U8)
    (hv : v2.val = v.val.drop d) (hwin : min O.size 32768 ≤ v2.length) : Live I ocap w Tm σ P O v2 := by
  obtain ⟨s, B, hph, hck, rfl⟩ := h
  have ho := (ph_out hph).1
  have hab := ho.ab
  have hat : (mkOut v).at.val = v.length := rfl
  have hvl : v.val.length = v.length := rfl
  have hl2 : v2.length = v.length - d := by
    show v2.val.length = _; rw [hv, List.length_drop]
  have hlm := ho.lm
  have hpr := ho.pr
  have hisz := isize_le
  have hv2l : (alloc.vec.Vec.len v2).val = v2.length := rfl
  have hme : (mkOut v).end.val = v.length := rfl
  have hmb : (mkOut v).bytes.length = v.length := rfl
  have hem := ho.em
  have hm2 : (mkOut v2).at.val = v2.length := rfl
  have ho2 : OutRel ocap (B + (v.length - v2.length)) (v2.length, v2.length) (mkOut v2) σ.produced s.out := by
    refine ⟨le_refl _, le_refl _, by show (alloc.vec.Vec.len v2).val ≤ v2.length; omega,
      by show (alloc.vec.Vec.len v2).val + 8192 ≤ Usize.max; have := ho.em; omega,
      by show v2.length + 16 ≤ Usize.max; omega, ho.prod, by show _ ≤ (alloc.vec.Vec.len v2).val; omega,
      by show s.out.size + ((alloc.vec.Vec.len v2).val - (alloc.vec.Vec.len v2).val) < 2 ^ 63; omega,
      fun k hk => by have := ho.cp k hk; show s.out.size + ((alloc.vec.Vec.len v2).val - (alloc.vec.Vec.len v2).val) ≤ k + 1; omega,
      fun x hx hx2 => ?_, by show (alloc.vec.Vec.len v2).val + (B + (v.length - v2.length)) = s.out.size; omega, rfl, rfl⟩
    have hx' : x < v2.length := by rw [← hm2]; exact hx
    show v2.val[x]!.val = (s.out.get! (x + s.out.size - (alloc.vec.Vec.len v2).val)).toNat
    have := ho.suf (x + d) (by show x + d < v.length; have := hx'; omega) (by show v.length ≤ x + d + s.out.size; omega)
    rw [show x + d + s.out.size - (mkOut v).at.val = x + s.out.size - (alloc.vec.Vec.len v2).val by
      rw [hat, hv2l]; omega] at this
    have hxd : x + d < v.val.length := by have := hx'; omega
    rw [← this, hv, getElem!_pos _ x (by rw [List.length_drop]; omega), getElem!_pos _ (x + d) hxd,
      List.getElem_drop]
    simp only [Nat.add_comm d x]; rfl
  refine ⟨s, B + (v.length - v2.length), ph_move hph _ _ _ ho2 P emptyS rfl (by simp [emptyS, Slice.length])
    (ph_fits hph) (fun j hj => by simp [emptyS, Slice.length] at hj), fun hp => ?_, rfl⟩
  obtain ⟨L, h1, h2, h3⟩ := hck hp
  exact ⟨L, h1, by omega, h3⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## One call of `inflate` -/

/-- The slice left holds the stream's bytes up to `C`. -/
theorem ph_rd (h : Ph I ocap B E w Tm C σ inp out s) :
    inp.length ≤ C ∧ ∀ j < inp.length, (inp.val[j]!).val = (I.get! (C - inp.length + j)).toNat := by
  rcases hp : phase σ.mode with _ | _ | _ | n
  · have h' := h.trl hp; exact ⟨h'.len, h'.rd.bytes⟩
  · obtain ⟨T, Kd, h', -⟩ := h.blk hp; exact ⟨h'.len, h'.rd.bytes⟩
  · have h' := h.hdr hp; exact ⟨h'.len, h'.rd.bytes⟩
  · have := phase_le σ.mode; omega

theorem over_run (I : ByteArray) (ocap : Option Nat) (s : St) :
    over (envOf I ocap) s = .ok (match ocap with | some k => decide (k < s.out.size) | none => false) s := by
  cases ocap <;> rfl

theorem finK_out (I : ByteArray) (ocap : Option Nat) (s' : St) : outOf (finK (envOf I ocap) s') = s'.out := by
  unfold finK
  rw [bind_run, over_run]
  cases ocap with
  | none => rfl
  | some k => by_cases h : k < s'.out.size <;> simp [h] <;> rfl

/-- The whole output after a call: the output `O` before it and the bytes it appended to `v`. -/
abbrev grown (O : ByteArray) (v v' : alloc.vec.Vec Std.U8) : ByteArray := O ++ bytesOf (v'.val.drop v.length)

/-- What a call of `inflate` hands back, against the spec's member `Tm` over the stream `I`, after a
slice that ends at byte `C` of the stream, with `O` the whole output before the call and `v` the
buffer: the buffer keeps its bytes and gains the new ones. -/
def InfR (I : ByteArray) (ocap : Option Nat) (w : inflate_decoder.Wrapper) (Tm : TmT) (C : Nat)
    (O : ByteArray) (v : alloc.vec.Vec Std.U8) (room : Std.Usize)
    (r : core.result.Result Status Error × inflate.Inflate × Slice Std.U8 × alloc.vec.Vec Std.U8) : Prop :=
  r.2.2.2.length ≤ v.length + room.val ∧
  match r.1 with
  | .Ok .StreamEnd => ∃ s', Tm = finK (envOf I ocap) s' ∧ s'.bits = 8 * (C - r.2.2.1.length) ∧
      r.2.2.1.length ≤ C ∧ s'.out = grown O v r.2.2.2 ∧ r.2.2.2.val.take v.length = v.val
  | .Ok .Pending => Live I ocap w Tm r.2.1 (C - r.2.2.1.length) (grown O v r.2.2.2) r.2.2.2 ∧
      r.2.2.2.val.take v.length = v.val ∧ r.2.2.1.length ≤ C ∧
      (∀ j < r.2.2.1.length, (r.2.2.1.val[j]!).val = (I.get! (C - r.2.2.1.length + j)).toNat) ∧
      ((r.2.2.1.length = 0 ∧ (C = I.size → ∃ s'', Tm = .error (starveF (envOf I ocap) (grown O v r.2.2.2)) s'')) ∨
       (r.2.2.2.length = v.length + room.val ∧
        ∀ k, ocap = some k → k < (grown O v r.2.2.2).size → ∃ s'', Tm = .error .outputCap s''))
  | .Err e => ∃ s', Tm = .error (errF e) s'

/-- The output cut at `at` is a room of no bytes for the next call. -/
theorem outRel_mk (h : OutRel ocap B E out p O) (v' : alloc.vec.Vec Std.U8)
    (hv : v'.val = out.bytes.val.take out.at.val) (hem : (out.end.val : Int) ≤ Isize.max) :
    OutRel ocap B (v'.length, v'.length) (mkOut v') p O ∧ v'.length = out.at.val := by
  have hal : out.at.val ≤ out.bytes.val.length := h.al
  have hl : v'.length = out.at.val := by
    show v'.val.length = _; rw [hv, List.length_take]; omega
  have hisz := isize_le
  have hae := h.ae
  have hpr := h.pr
  have hab := h.ab
  have hvl : (alloc.vec.Vec.len v').val = v'.length := rfl
  refine ⟨⟨le_refl _, le_refl _, by show (alloc.vec.Vec.len v').val ≤ v'.length; omega,
    by show (alloc.vec.Vec.len v').val + 8192 ≤ Usize.max; omega,
    by show v'.length + 16 ≤ Usize.max; omega, h.prod, by show _ ≤ (alloc.vec.Vec.len v').val; have := h.win; omega,
    by show O.size + ((alloc.vec.Vec.len v').val - (alloc.vec.Vec.len v').val) < 2 ^ 63; omega,
    fun k hk => by have := h.cp k hk; show O.size + ((alloc.vec.Vec.len v').val - (alloc.vec.Vec.len v').val) ≤ k + 1; omega,
    fun x hx hx2 => ?_, by show (alloc.vec.Vec.len v').val + B = O.size; omega, rfl, rfl⟩, hl⟩
  change x < (alloc.vec.Vec.len v').val at hx
  change (alloc.vec.Vec.len v').val ≤ x + O.size at hx2
  show v'.val[x]!.val = (O.get! (x + O.size - (alloc.vec.Vec.len v').val)).toNat
  have := h.suf x (by omega) (by omega)
  rw [hvl, hl, ← this, hv, getElem!_pos _ x (by rw [List.length_take]; omega), getElem!_pos _ x (by omega),
    List.getElem_take]

set_option maxHeartbeats 4000000 in
theorem inflate_live (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (σ : inflate.Inflate) (P : Nat)
    (O : ByteArray) (v : alloc.vec.Vec Std.U8) (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8) (C : Nat)
    (room : Std.Usize) (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hmax : I.size + 16 ≤ Usize.max) (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    inflate.Inflate.inflate σ inp v room ⦃ r => InfR I ocap w Tm C O v room r ⦄ := by
  obtain ⟨s, B, hph, hck, rfl⟩ := hL
  have ho := (ph_out hph).1
  have hprod := ho.prod
  have hab := ho.ab
  have hat : (mkOut v).at.val = v.length := rfl
  have hO : s.out.size = v.length + B := by omega
  have hX := ph_ext hph
  have hisz := isize_le
  unfold inflate.Inflate.inflate
  dsimp only
  apply WP.spec_bind (u64_try_from_spec v.len)
  rintro r ⟨x, rfl, hx⟩
  simp only [lift, core.result.Result.unwrap_or, bind_ok]
  unfold WINDOW_BYTES
  step as ⟨i, hi⟩
  case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hvl : v.len.val = v.length := rfl
  have hiv : i.val = 32768 := by
    rw [hi]; simp only [Usize.size, Usize.numBits_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hci : (UScalar.cast UScalarTy.U64 i).val = 32768 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hiv]; simp [UScalarTy.numBits])]; exact hiv
  have hwin0 := ho.win
  rw [show massert (x ≥ core.cmp.impls.OrdU64.min σ.produced (UScalar.cast UScalarTy.U64 i)) = ok () from
    (massert_ok _).mpr (by
      simp only [core.cmp.impls.OrdU64.min, ge_iff_le]
      split <;> (rename_i hn; simp only [UScalar.lt_equiv, UScalar.le_equiv, not_lt] at hn ⊢; omega)), bind_ok]
  rw [alloc.vec.Vec.reserve_exact, if_pos (by exact hres), bind_ok]
  have hsum : v.length + room.val ≤ Usize.max := by omega
  step as ⟨i3, hi3⟩
  have hlm := ho.lm
  have hsuf := ho.suf
  have hwin := ho.win
  have hbl : (mkOut v).bytes = v := rfl
  have hO' : OutRel ocap B (v.length, i3.val) { bytes := v, start := v.len, «at» := v.len, «end» := i3 }
      σ.produced s.out := by
    refine ⟨le_refl _, by show v.len.val ≤ i3.val; omega, by show v.len.val ≤ v.length; omega,
      by show i3.val + 8192 ≤ Usize.max; omega, hlm, hprod, hwin, by show s.out.size + (i3.val - v.len.val) < 2 ^ 63; omega,
      fun k hk => by have := hcp k hk; show s.out.size + (i3.val - v.len.val) ≤ k + 1; omega,
      hsuf, by show v.len.val + B = s.out.size; omega, rfl, rfl⟩
  have hph' := ph_move hph B (v.length, i3.val) _ hO' C inp
    (by show P - 0 = C - inp.length; omega) (by omega) hCI
    (fun j hj => by rw [show C - inp.length + j = P + j by omega]; exact hb j hj)
  apply WP.spec_bind (stream_run_spec I w Tm C σ inp _ v.len s hmax hph' hck rfl rfl)
  rintro ⟨res, σ', inp', room', bk⟩ ⟨hBk, hen, hle, hR⟩
  dsimp only at hBk hen hle hR
  simp only [uncurry_eta']
  rw [show massert (room'.at ≤ i3) = ok () from (massert_ok _).mpr (by rw [UScalar.le_equiv]; omega), bind_ok]
  simp only [alloc.vec.Vec.truncate, bind_ok]
  apply (WP.spec_ok _).mpr
  have hbb : (bk room').bytes = room'.bytes := hBk room'
  generalize hv' : (alloc.vec.Vec.from ((bk room').bytes.val.take room'.at.val) _ : alloc.vec.Vec Std.U8) = v'
  have hvv : v'.val = room'.bytes.val.take room'.at.val := by rw [← hv', ← hbb]; simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
  have hem : (room'.end.val : Int) ≤ Isize.max := by omega
  have hmo : OutRel ocap B (v.length, v.length) (mkOut v) σ.produced s.out := ho
  rcases res with (_ | _) | e
  · obtain ⟨s', hTm, hbits, hlC, hOR⟩ := hR
    have hX' : Ext s.out s'.out := by have := hX; rwa [hTm, finK_out] at this
    have hsa := hOR.sa
    have hst := hOR.st
    have hg := out_grow hmo hOR hX' (by dsimp only at hst; omega) v' hvv
    exact ⟨by show v'.length ≤ _; omega, s', hTm, hbits, hlC, hg.1, hg.2.1⟩
  · obtain ⟨s', hph2, hck2, hcase⟩ := hR
    have hOR := (ph_out hph2).1
    have hsa := hOR.sa
    have hst := hOR.st
    have hab2 := hOR.ab
    have hX' : Ext s.out s'.out := ext_of_pre hX (ph_ext hph2) (by dsimp only at hst; omega)
    have hg := out_grow hmo hOR hX' (by dsimp only at hst; omega) v' hvv
    have hmk := outRel_mk hOR v' hvv hem
    obtain ⟨hlen2, hrb⟩ := ph_rd hph2
    refine ⟨by show v'.length ≤ _; omega, ⟨s', B, ph_move hph2 B _ _ hmk.1 (C - inp'.length) emptyS
      (by show _ = _ - 0; omega) (by show 0 ≤ _; omega) (by omega) (fun j hj => by
        simp [emptyS, Slice.length] at hj), fun h => by rw [hmk.2]; exact hck2 h, hg.1⟩, hg.2.1, hlen2, hrb, ?_⟩
    rcases hcase with ⟨hz, hC⟩ | ⟨hae, hcap⟩
    · exact Or.inl ⟨hz, by dsimp only [grown]; rw [← hg.1]; exact hC⟩
    · refine Or.inr ⟨?_, fun k hk hlt => hcap k hk (by dsimp only [grown] at hlt; rw [hg.1]; exact hlt)⟩
      rw [hmk.2, hae]; omega
  · exact ⟨by show v'.length ≤ _; rw [show v'.length = (v'.val.length) from rfl, hvv, List.length_take]; omega, hR⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## A fresh decoder -/

/-- The spec's member over the whole stream `I`, from its first bit with no output. -/
def Tm0 (I : ByteArray) (ocap : Option Nat) (w : inflate_decoder.Wrapper) : TmT :=
  member (wOf w) (envOf I ocap) { bits := 0, out := ByteArray.empty }

theorem decompress_tm0 (I : ByteArray) (ocap : Option Nat) (w : inflate_decoder.Wrapper) :
    Inflate.Spec.decompress (wOf w) I ocap =
      match Tm0 I ocap w with
      | .ok v _ => .ok v
      | .error f _ => .error f := rfl

/-- `Inflate::new` meets the relation at the stream's start: no input taken, no output. -/
theorem new_live (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) :
    inflate.Inflate.new w ⦃ σ =>
      Live I ocap w (Tm0 I ocap w) σ 0 ByteArray.empty (alloc.vec.Vec.new Std.U8) ∧ σ.produced.val = 0 ⦄ := by
  unfold inflate.Inflate.new inflate.Counts.Insts.CoreDefaultDefault.default huffman.Pairs.EMPTY
    huffman.PAIR_MISS
  simp only [bind_ok]
  step as ⟨i, hi⟩
  have hv0 : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
  have hum : 2 ^ 32 - 1 ≤ Usize.max := by
    rw [Usize.max_def, Usize.numBits_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  refine ⟨⟨{ bits := 0, out := ByteArray.empty }, 0, ph_of_hdr rfl rfl ⟨by simp [emptyS, Slice.length], by omega,
    ⟨rfl, by simp [bitsAt], by simp [emptyS, Slice.length], fun j hj => by simp [emptyS, Slice.length] at hj⟩,
    rfl, ⟨le_refl _, le_refl _, by simp [mkOut], by simp [mkOut]; omega, by simp [mkOut]; omega, rfl,
      by simp [mkOut], by simp [mkOut], fun k _ => by simp [mkOut], fun x hx => by simp [mkOut] at hx,
      rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩, fun h => absurd rfl h, rfl⟩, rfl⟩
  cases w
  · simp only [HdrM]
    refine ⟨by decide, by simp [unpack], by simp [unpack], ?_⟩
    simp only [Tm0, member_eq, hdrOf, wOf]
  · simp only [HdrM]
    refine ⟨by decide, by rw [crc_nil]; rfl, ?_⟩
    simp only [Tm0, member_eq, hdrOf, wOf]

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## `inflate` in pieces -/

/-- A decoder that `Inflate::new` made and its caller fed: `P` is how much of the stream `I` it has
taken, `O` the whole output so far, a value of the proof alone, and `v` the caller's buffer, which
ends with `O`. A call gets the next bytes of `I` after what the last call left, room within the
reservation, the 2^63 bytes the output counter allows and the cap `ocap`, and returns `Pending`.
Between calls the caller may drop bytes from the front of `v` down to the output's last window,
`min O.size WINDOW_BYTES` bytes, as `inflate` requires. -/
inductive Fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) :
    inflate.Inflate → Nat → ByteArray → alloc.vec.Vec Std.U8 → Prop
  | start (σ : inflate.Inflate) : inflate.Inflate.new w = ok σ →
      Fed w I ocap σ 0 ByteArray.empty (alloc.vec.Vec.new Std.U8)
  | more (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8) (inp : Slice Std.U8) (C : Nat)
      (room : Std.Usize) (σ' : inflate.Inflate) (rest : Slice Std.U8) (v' : alloc.vec.Vec Std.U8) :
      Fed w I ocap σ P O v → P + inp.length = C → C ≤ I.size →
      (∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat) →
      (v.length : Int) + room.val ≤ Isize.max →
      (∀ k, ocap = some k → O.size + room.val ≤ k + 1) → O.size + room.val < 2 ^ 63 →
      inflate.Inflate.inflate σ inp v room = ok (.Ok .Pending, σ', rest, v') →
      Fed w I ocap σ' (C - rest.length) (grown O v v') v'
  | drop (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8) (d : Nat)
      (v2 : alloc.vec.Vec Std.U8) :
      Fed w I ocap σ P O v → v2.val = v.val.drop d → min O.size 32768 ≤ v2.length →
      Fed w I ocap σ P O v2

theorem fed_live (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) (hmax : I.size + 16 ≤ Usize.max)
    (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8) (h : Fed w I ocap σ P O v) :
    Live I ocap w (Tm0 I ocap w) σ P O v := by
  induction h with
  | start σ hn =>
    obtain ⟨x, hx, hp⟩ := ok_of_spec (new_live (ocap := ocap) w I)
    rw [hn] at hx; simp only [Result.ok.injEq] at hx; subst hx; exact hp.1
  | more σ P O v inp C room σ' rest v' _ hC hCI hb hres hcp hpr heq ih =>
    have hs := inflate_live I w _ σ P O v ih inp C room hC hCI hb hmax hres hcp hpr
    rw [heq] at hs
    exact ((WP.spec_ok _).mp hs).2.1
  | drop σ P O v d v2 _ hv hwin ih => exact live_drop ih d v2 hv hwin

/-- The spec's verdict when the member ends at `s'`: the cap, or the output and the bytes after the
member. -/
theorem finK_eq (I : ByteArray) (ocap : Option Nat) (s' : St) :
    finK (envOf I ocap) s' =
      if (∃ k, ocap = some k ∧ k < s'.out.size) then .error .outputCap s'
      else .ok (s'.out, I.size - s'.bits / 8) s' := by
  unfold finK
  rw [bind_run, over_run]
  cases ocap with
  | none => simp only [reduceCtorEq, false_and, exists_false, if_false, Bool.false_eq_true]; rfl
  | some k =>
    by_cases h : k < s'.out.size
    · simp only [h, decide_true, if_true, Option.some.injEq, exists_eq_left']; rfl
    · simp only [h, decide_false, Bool.false_eq_true, if_false, Option.some.injEq, exists_eq_left']; rfl

/-- What the caller of `inflate` sees, against the spec over the whole stream `I`, for a call
given a slice that ends at byte `C` of `I`, with `O` the whole output before the call, `v` the
buffer and `room` more bytes of room. The buffer keeps its bytes and gains at most `room`, and
`grown O v v'` is `O` and the bytes the call appended. `StreamEnd` is the spec's output and the
bytes after the member, or the cap passed; `Pending` with room to spare took the whole slice, and
with the whole stream given is the spec's `Truncated`, or the cap passed; `Pending` with the whole
stream given and the cap passed is the spec's `OutputCap`; an error is the spec's. -/
def Agrees (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat) (C : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (room : Std.Usize)
    (r : core.result.Result Status Error × inflate.Inflate × Slice Std.U8 × alloc.vec.Vec Std.U8) : Prop :=
  r.2.2.2.length ≤ v.length + room.val ∧
  match r.1 with
  | .Ok .StreamEnd => r.2.2.2.val.take v.length = v.val ∧
      Inflate.Spec.decompress (wOf w) I ocap =
        if (∃ k, ocap = some k ∧ k < (grown O v r.2.2.2).size) then .error .outputCap
        else .ok (grown O v r.2.2.2, I.size - C + r.2.2.1.length)
  | .Ok .Pending => r.2.2.2.val.take v.length = v.val ∧
      (r.2.2.2.length < v.length + room.val → r.2.2.1.length = 0 ∧
        (C = I.size → Inflate.Spec.decompress (wOf w) I ocap =
          .error (if (∃ k, ocap = some k ∧ k < (grown O v r.2.2.2).size) then .outputCap else .truncated))) ∧
      (C = I.size → (∃ k, ocap = some k ∧ k < (grown O v r.2.2.2).size) →
        Inflate.Spec.decompress (wOf w) I ocap = .error .outputCap)
  | .Err e => Inflate.Spec.decompress (wOf w) I ocap = .error (errF e)

/-- One call of `inflate` from any state that meets `Live` agrees with the spec. -/
theorem inflate_agrees (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hmax : I.size + 16 ≤ Usize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hL : Live I ocap w (Tm0 I ocap w) σ P O v) (inp : Slice Std.U8) (C : Nat) (room : Std.Usize)
    (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    inflate.Inflate.inflate σ inp v room ⦃ r => Agrees w I ocap C O v room r ⦄ := by
  apply WP.spec_mono (inflate_live I w _ σ P O v hL inp C room hC hCI hb hmax hres hcp hpr)
  rintro ⟨res, σ', rest, v'⟩ ⟨hlen, hR⟩
  refine ⟨hlen, ?_⟩
  dsimp only at hR ⊢
  rw [decompress_tm0]
  rcases res with (_ | _) | e
  · obtain ⟨s', hTm, hbits, hlC, hout, htk⟩ := hR
    refine ⟨htk, ?_⟩
    rw [hTm, finK_eq, hout]
    by_cases hk : ∃ k, ocap = some k ∧ k < (grown O v v').size
    · rw [if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk]
      show Except.ok _ = Except.ok _
      rw [hbits]; congr 2; omega
  · have hcase := hR.2.2.2.2
    have htk := hR.2.1
    have hst : ∀ s'', Tm0 I ocap w = .error (starveF (envOf I ocap) (grown O v v')) s'' →
        (match Tm0 I ocap w with
          | .ok v _ => (.ok v : Except Fault (ByteArray × Nat))
          | .error f _ => .error f) =
          .error (if (∃ k, ocap = some k ∧ k < (grown O v v').size) then .outputCap else .truncated) := by
      intro s'' h''
      rw [h'']
      simp only [starveF]
      cases ocap with
      | none => simp
      | some c => by_cases hc : c < (grown O v v').size <;> simp_all
    refine ⟨htk, fun hlt => ?_, fun hCe hk => ?_⟩
    · rcases hcase with ⟨hz, hCs⟩ | ⟨hfull, -⟩
      · exact ⟨hz, fun hCe => by obtain ⟨s'', h''⟩ := hCs hCe; exact hst s'' h''⟩
      · omega
    · rcases hcase with ⟨hz, hCs⟩ | ⟨-, hcap⟩
      · obtain ⟨s'', h''⟩ := hCs hCe
        have h3 := hst s'' h''; rw [if_pos hk] at h3; exact h3
      · obtain ⟨k, hk1, hk2⟩ := hk
        obtain ⟨s'', h''⟩ := hcap k hk1 hk2
        rw [h'']
  · obtain ⟨s', h'⟩ := hR
    rw [h']

/-- One call of `inflate` on a decoder that `Inflate::new` made and its caller fed, as the caller
sees it: whatever the split of the stream `I` into slices, the room given to each call and the
bytes dropped from the buffer between calls, each call agrees with the spec over the whole of `I`,
so the calls end where one call over `I` does. A caller that keeps its whole buffer is the case
with no `Fed.drop`. The room within the cap is the caller's choice; with `ocap = none` there is
no cap. `I.size ≤ isize::MAX`, as for any slice that holds the stream, gives the bounds the
proofs need. -/
theorem inflate_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (C : Nat) (room : Std.Usize)
    (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    inflate.Inflate.inflate σ inp v room ⦃ r => Agrees w I ocap C O v room r ⦄ := by
  have hmax : I.size + 16 ≤ Usize.max := by have := isize_le; omega
  exact inflate_agrees w I ocap hmax σ P O v (fed_live w I ocap hmax σ P O v hF) inp C room hC hCI hb
    hres hcp hpr

/-- Under that contract `inflate` returns: it never panics. -/
theorem inflate_fed_ok (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (C : Nat) (room : Std.Usize)
    (hC : P + inp.length = C) (hCI : C ≤ I.size)
    (hb : ∀ j < inp.length, (inp.val[j]!).val = (I.get! (P + j)).toNat)
    (hres : (v.length : Int) + room.val ≤ Isize.max)
    (hcp : ∀ k, ocap = some k → O.size + room.val ≤ k + 1) (hpr : O.size + room.val < 2 ^ 63) :
    ∃ r, inflate.Inflate.inflate σ inp v room = ok r :=
  let ⟨r, hr, _⟩ := ok_of_spec (inflate_fed w I ocap hI σ P O v hF inp C room hC hCI hb hres hcp hpr)
  ⟨r, hr⟩

end inflate_decoder

open Aeneas Aeneas.Std Result

namespace inflate_decoder
open Inflate.Spec

/-! ## `decompress` -/

theorem live_prod (h : Live I ocap w Tm σ P O v) : σ.produced.val = O.size ∧ min O.size 32768 ≤ v.length := by
  obtain ⟨s, B, hph, -, rfl⟩ := h
  have ho := (ph_out hph).1
  exact ⟨ho.prod, ho.win⟩

/-- A buffer that kept its bytes and holds the whole output. -/
theorem grown_self (v v' : alloc.vec.Vec Std.U8) (h : v'.val.take v.length = v.val) :
    grown (bytesOf v.val) v v' = bytesOf v'.val := by
  have hvl : v.val.length = v.length := rfl
  have hle : v.length ≤ v'.val.length := by
    have := congrArg List.length h; rw [List.length_take] at this; omega
  apply ba_ext _ _ (by rw [ByteArray.size_append, bytesOf_size, bytesOf_size, bytesOf_size, List.length_drop]; omega)
  intro i hi
  rw [ByteArray.size_append, bytesOf_size, bytesOf_size, List.length_drop] at hi
  apply UInt8.toNat_inj.mp
  by_cases hlt : i < v.length
  · rw [app_get_l _ _ i (by rw [bytesOf_size]; omega), bytesOf_get _ _ (by omega), bytesOf_get _ _ (by omega),
      ← h, getElem!_pos _ i (by rw [List.length_take]; omega), getElem!_pos _ i (by omega), List.getElem_take]
  · rw [app_get_r _ _ i (by rw [bytesOf_size]; omega) (by rw [bytesOf_size, bytesOf_size, List.length_drop]; omega),
      bytesOf_get _ _ (by rw [bytesOf_size, List.length_drop]; omega), bytesOf_get _ _ (by omega), bytesOf_size,
      getElem!_pos _ _ (by rw [List.length_drop]; omega), getElem!_pos _ i (by omega), List.getElem_drop]
    congr 2; omega

/-- A call of `inflate` whose room would take the buffer past `isize::MAX` bytes panics in
`reserve_exact`, as Rust's `Vec::reserve_exact` does on a capacity overflow, before it reads a
byte. -/
theorem inflate_panic (I : ByteArray) (w : inflate_decoder.Wrapper) (Tm : TmT) (σ : inflate.Inflate) (P : Nat)
    (O : ByteArray) (v : alloc.vec.Vec Std.U8) (hL : Live I ocap w Tm σ P O v) (inp : Slice Std.U8)
    (room : Std.Usize) (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  obtain ⟨hprod, hwin⟩ := live_prod hL
  obtain ⟨r, hr, x, rfl, hx⟩ := ok_of_spec (u64_try_from_spec (alloc.vec.Vec.len v))
  have hvl : (alloc.vec.Vec.len v).val = v.length := rfl
  unfold inflate.Inflate.inflate
  dsimp only
  rw [hr, bind_ok]
  simp only [lift, core.result.Result.unwrap_or, bind_ok]
  unfold WINDOW_BYTES
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (show (32#usize <<< 10#i32 : Result Std.Usize) ⦃ i => i.val = 32768 ⦄ by
    step as ⟨i, hi⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
    rw [hi]; simp only [Usize.size, Usize.numBits_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  rw [hi, bind_ok]
  have hci : (UScalar.cast UScalarTy.U64 i).val = 32768 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hiv]; simp [UScalarTy.numBits])]; exact hiv
  rw [show massert (x ≥ core.cmp.impls.OrdU64.min σ.produced (UScalar.cast UScalarTy.U64 i)) = ok () from
    (massert_ok _).mpr (by
      simp only [core.cmp.impls.OrdU64.min, ge_iff_le]
      split <;> (rename_i hn; simp only [UScalar.lt_equiv, UScalar.le_equiv, not_lt] at hn ⊢; omega)), bind_ok]
  rw [alloc.vec.Vec.reserve_exact, if_neg (by exact hres), bind_fail]

/-- The same for a decoder that `Inflate::new` made and earlier calls fed. -/
theorem inflate_fed_panic (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray) (v : alloc.vec.Vec Std.U8)
    (hF : Fed w I ocap σ P O v) (inp : Slice Std.U8) (room : Std.Usize)
    (hres : ¬ (v.length : Int) + room.val ≤ Isize.max) :
    inflate.Inflate.inflate σ inp v room = fail .panic := by
  have hmax : I.size + 16 ≤ Usize.max := by have := isize_le; omega
  exact inflate_panic I w _ σ P O v (fed_live w I ocap hmax σ P O v hF) inp room hres

/-- What `decompress` returns, against the spec over the stream `I` with the cap `cap`. -/
def DecR (w : inflate_decoder.Wrapper) (I : ByteArray) (cap : Nat)
    (y : core.result.Result (alloc.vec.Vec Std.U8 × Slice Std.U8) Error) : Prop :=
  match y with
  | .Ok (v, rest) => Inflate.Spec.decompress (wOf w) I (some cap) = .ok (bytesOf v.val, rest.length)
  | .Err e => Inflate.Spec.decompress (wOf w) I (some cap) = .error (errF e)

abbrev DTup := inflate.Inflate × Slice Std.U8 × alloc.vec.Vec Std.U8

def DInv (w : inflate_decoder.Wrapper) (I : ByteArray) (cap : Nat) (x : DTup) : Prop :=
  ∃ P, Live I (some cap) w (Tm0 I (some cap) w) x.1 P (bytesOf x.2.2.val) x.2.2 ∧ P + x.2.1.length = I.size ∧
    (∀ j < x.2.1.length, (x.2.1.val[j]!).val = (I.get! (P + j)).toNat) ∧ x.2.2.length ≤ cap

theorem grow_spec (cap : Std.Usize) (v : alloc.vec.Vec Std.U8) (hv : v.length ≤ cap.val) :
    (if alloc.vec.Vec.len v = cap then ok 1#usize
      else do
        let i2 ← GROW_MIN_BYTES
        let grow ← lift (core.cmp.impls.OrdUsize.max (alloc.vec.Vec.len v) i2)
        let i4 ← cap - alloc.vec.Vec.len v
        ok (core.cmp.impls.OrdUsize.min i4 grow)) ⦃ room =>
      1 ≤ room.val ∧ v.length + room.val ≤ cap.val + 1 ∧ (v.length = cap.val → room.val = 1) ⦄ := by
  have hvl : (alloc.vec.Vec.len v).val = v.length := rfl
  split
  · rename_i h
    apply (WP.spec_ok _).mpr
    have : v.length = cap.val := by rw [← hvl, h]
    simp; omega
  · rename_i h
    have hne : v.length ≠ cap.val := fun he => h (by apply UScalar.eq_of_val_eq; omega)
    unfold GROW_MIN_BYTES
    step as ⟨i2, hi2⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
    simp only [lift, bind_ok]
    step as ⟨i4, hi4⟩
    have hm : (core.cmp.impls.OrdUsize.max (alloc.vec.Vec.len v) i2).val ≥ 1 := by
      simp only [core.cmp.impls.OrdUsize.max]
      have : i2.val = 4096 := by
        rw [hi2]; simp only [Usize.size, Usize.numBits_def]
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      split <;> (rename_i hn; simp only [UScalar.lt_equiv, not_lt] at hn; omega)
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> (rename_i hn; simp only [UScalar.lt_equiv, not_lt] at hn; omega)

theorem from_res_dec (e : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec Std.U8 × Slice Std.U8) (core.convert.FromSame Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

set_option maxHeartbeats 4000000 in
theorem dec_body (w : inflate_decoder.Wrapper) (I : ByteArray) (cap : Std.Usize) (hcap : (cap.val : Int) < Isize.max)
    (hmax : I.size + 16 ≤ Usize.max) (x : DTup) (hx : DInv w I cap.val x) :
    decompress_loop.body cap x.1 x.2.1 x.2.2 ⦃ c =>
      Steps (DInv w I cap.val) (fun x => cap.val + 1 - x.2.2.length) (fun _ y => DecR w I cap.val y) x c ⦄ := by
  obtain ⟨σ, rest, v⟩ := x
  obtain ⟨P, hL, hP, hb, hvc⟩ := hx
  dsimp only at hL hP hb hvc ⊢
  unfold decompress_loop.body
  apply WP.spec_bind (grow_spec cap v hvc)
  rintro room ⟨hr1, hr2, hr3⟩
  have hOs : (bytesOf v.val).size = v.length := bytesOf_size _
  have hres : (v.length : Int) + room.val ≤ Isize.max := by omega
  have hcp : ∀ k, some cap.val = some k → (bytesOf v.val).size + room.val ≤ k + 1 := by
    intro k hk; cases hk; omega
  have hpr : (bytesOf v.val).size + room.val < 2 ^ 63 := by have := isize_le; omega
  obtain ⟨r, hr, hA⟩ := ok_of_spec (inflate_agrees w I (some cap.val) hmax σ P _ v hL rest I.size room hP
    (le_refl _) hb hres hcp hpr)
  obtain ⟨r', hr', hI⟩ := ok_of_spec (inflate_live I w _ σ P _ v hL rest I.size room hP (le_refl _) hb hmax hres
    hcp hpr)
  rw [hr] at hr'; simp only [Result.ok.injEq] at hr'; subst hr'
  rw [hr, bind_ok]
  obtain ⟨res, σ', rest', v'⟩ := r
  dsimp only
  have hvl' : (alloc.vec.Vec.len v').val = v'.length := rfl
  have hvl : (alloc.vec.Vec.len v).val = v.length := rfl
  obtain ⟨hlen, hAm⟩ := hA
  have hIm := hI.2
  dsimp only at hAm hIm hlen
  rcases res with (_ | _) | e
  · dsimp only at hAm hIm
    have hg := grown_self v v' hAm.1
    have hAm := hAm.2
    rw [hg] at hAm
    have hv's : (bytesOf v'.val).size = v'.length := bytesOf_size _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_eta']
    split
    · rename_i hgt; simp only [GT.gt, UScalar.lt_equiv] at hgt
      apply (WP.spec_ok _).mpr
      show Inflate.Spec.decompress _ _ _ = .error (errF .OutputCap)
      rw [hAm, if_pos ⟨cap.val, rfl, by omega⟩]; rfl
    · rename_i hgt; simp only [GT.gt, UScalar.lt_equiv, not_lt] at hgt
      simp only [Status.Insts.CoreCmpPartialEqStatus.eq, bind_ok, decide_true, if_true]
      apply (WP.spec_ok _).mpr
      show Inflate.Spec.decompress _ _ _ = _
      rw [hAm, if_neg (by rintro ⟨k, hk, hlt⟩; cases hk; omega), Nat.sub_self, Nat.zero_add]
  · dsimp only at hAm hIm
    have hg := grown_self v v' hAm.1
    have hAm := hAm.2
    rw [hg] at hAm hIm
    have hv's : (bytesOf v'.val).size = v'.length := bytesOf_size _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_eta']
    split
    · rename_i hgt; simp only [GT.gt, UScalar.lt_equiv] at hgt
      apply (WP.spec_ok _).mpr
      show Inflate.Spec.decompress _ _ _ = .error (errF .OutputCap)
      exact hAm.2 rfl ⟨cap.val, rfl, by omega⟩
    · rename_i hgt; simp only [GT.gt, UScalar.lt_equiv, not_lt] at hgt
      simp only [Status.Insts.CoreCmpPartialEqStatus.eq, bind_ok]
      rw [if_neg (by simp [Status.read_discriminant])]
      have hsum : v.length + room.val ≤ Usize.max := by have := isize_le; omega
      step as ⟨i3, hi3⟩
      rw [show massert ((decide (v'.len < i3) || decide (v'.len ≤ cap)) = true) = ok () from
        (massert_ok _).mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.le_equiv]; right; omega),
        bind_ok]
      split
      · rename_i hlt; rw [UScalar.lt_equiv] at hlt
        have hz := (hAm.1 (by omega)).1
        have hT := (hAm.1 (by omega)).2 rfl
        simp only [core.slice.Slice.is_empty, bind_ok]
        rw [show massert (decide (rest'.length = 0) = true) = ok () from (massert_ok _).mpr (by simp [hz]), bind_ok]
        apply (WP.spec_ok _).mpr
        show Inflate.Spec.decompress _ _ _ = .error (errF .Truncated)
        rw [hT, if_neg (by rintro ⟨k, hk, hlt⟩; cases hk; omega)]; rfl
      · rename_i hlt; rw [UScalar.lt_equiv, not_lt] at hlt
        apply (WP.spec_ok _).mpr
        have hlC := hIm.2.2.1
        refine ⟨⟨I.size - rest'.length, hIm.1, ?_, hIm.2.2.2.1, ?_⟩, ?_, fun _ h => h⟩
        · show I.size - rest'.length + rest'.length = I.size; omega
        · show v'.length ≤ cap.val; omega
        · show cap.val + 1 - v'.length < cap.val + 1 - v.length; omega
  · dsimp only at hAm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_eta', from_res_dec, bind_ok]
    apply (WP.spec_ok _).mpr
    exact hAm

/-- `decompress` from `Inflate::new` returns what the spec's `decompress` does over the same
bytes with the same cap: the output and the count of bytes after the member, or the same fault
(`errF` names each `Error` by its fault). `input.length ≤ isize::MAX` holds for every Rust slice.
`cap_bytes < isize::MAX` keeps each reservation within `isize::MAX` bytes: the output never
passes `cap_bytes + 1`. With a larger cap, `reserve_exact` panics on a capacity overflow once
the output nears `isize::MAX` bytes; that panic is the one other outcome. -/
theorem decompress_spec (w : inflate_decoder.Wrapper) (input : Slice Std.U8) (cap : Std.Usize)
    (hin : (input.length : Int) ≤ Isize.max) (hcap : (cap.val : Int) < Isize.max) :
    decompress w input cap ⦃ y => DecR w (bytesOf input.val) cap.val y ⦄ := by
  have hsz : (bytesOf input.val).size = input.length := bytesOf_size _
  have hmax : (bytesOf input.val).size + 16 ≤ Usize.max := by rw [hsz]; have := isize_le; omega
  unfold decompress
  apply WP.spec_bind (new_live w (bytesOf input.val) (some cap.val))
  rintro σ0 ⟨hL0, -⟩
  unfold decompress_loop
  have hb : (fun (x : DTup) => match x with
      | (d, r, o) => decompress_loop.body cap d r o) =
      fun x => decompress_loop.body cap x.1 x.2.1 x.2.2 := by
    funext ⟨a, b, c⟩; rfl
  rw [hb]
  apply loop_run _ (fun x => cap.val + 1 - x.2.2.length) (DInv w (bytesOf input.val) cap.val)
    (fun _ y => DecR w (bytesOf input.val) cap.val y) _ _
    ⟨0, by rw [show bytesOf (alloc.vec.Vec.new Std.U8).val = ByteArray.empty from rfl]; exact hL0, by show 0 + input.length = _; omega, fun j hj => by
      show _ = ((bytesOf input.val).get! (0 + j)).toNat
      rw [Nat.zero_add, bytesOf_get _ j hj], by show 0 ≤ cap.val; omega⟩
  intro x hx
  exact dec_body w _ cap hcap hmax x hx

/-- `produced_bytes` on a decoder that `Inflate::new` made and earlier calls fed counts the bytes
the stream has produced so far: the size of the spec's output `O`. -/
theorem produced_bytes_fed (w : inflate_decoder.Wrapper) (I : ByteArray) (ocap : Option Nat)
    (hI : (I.size : Int) ≤ Isize.max) (σ : inflate.Inflate) (P : Nat) (O : ByteArray)
    (v : alloc.vec.Vec Std.U8) (hF : Fed w I ocap σ P O v) :
    inflate.Inflate.produced_bytes σ ⦃ n => n.val = O.size ⦄ := by
  have hmax : I.size + 16 ≤ Usize.max := by have := isize_le; omega
  unfold inflate.Inflate.produced_bytes
  rw [WP.spec_ok]
  exact (live_prod (fed_live w I ocap hmax σ P O v hF)).1

end inflate_decoder
