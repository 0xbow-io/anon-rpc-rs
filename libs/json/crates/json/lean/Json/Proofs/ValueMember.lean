/-
`next_member`, forward: it reads an object's close, or a member's name and colon.
-/
module
public import Json.Proofs.ValueFwd
public import Json.Proofs.StringComplete
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- Before space and `}`, `next_member` answers that the object ends. -/
theorem next_member_close {p : Parser} {w r : Text} {first skipped : Bool} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = w ++ 0x7D#u8 :: r) (hw : Ws w) :
    ∃ j, value.decode.next_member p first .None skipped =
        ok (.Ok none, { p with pos := j }, first, skipped) ∧
      Span p.src p.pos w j ∧ scan.rest p.src j = 0x7D#u8 :: r := by
  obtain ⟨j, hk, hs, hr⟩ := next_key_close (first := first) fits h hw
  refine ⟨j, ?_, hs, hr⟩
  unfold value.decode.next_member value.decode.next_member_loop
  rw [loop_unfold]
  unfold value.decode.next_member_loop.body
  simp only [hk, bind_ok, uncurry_apply_pair, branch_ok]

/-- Before a member's separator, name and colon, `next_member` answers the name. -/
theorem next_member_key {p : Parser} {first skipped : Bool} {sep cs u r : Text} {s : String}
    (fits : Fits p.src) (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (h : scan.rest p.src p.pos = (sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ r))
    (hsep : KeySep first sep) (hc : Chars cs) (hu : Unescapes cs (utf8 s)) (hwu : Ws u)
    (hl : (utf8 s).length ≤ Usize.max) :
    ∃ cow q t, value.decode.next_member p first .None skipped =
        ok (.Ok (some cow), q, false, skipped) ∧
      q = { p with pos := q.pos, store := q.store } ∧ q.Plain ∧ q.poolsOf = p.poolsOf ∧
      Span p.src p.pos ((sep ++ quoted cs) ++ (u ++ [0x3A#u8])) q.pos ∧ scan.rest p.src q.pos = r ∧
      alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString cow = ok t ∧
      t.val = utf8 s ∧
      alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString cow = ok s := by
  -- The separator, up to the name's quotation mark.
  have hsplit : ∃ j, Span p.src p.pos sep j ∧
      scan.rest p.src j = 0x22#u8 :: (cs ++ 0x22#u8 :: (u ++ 0x3A#u8 :: r)) ∧ ∀ cow q,
      Parser.text_string { p with pos := j } = ok (.Ok cow, q) →
      Parser.text_next_key p first = ok (.Ok (some cow), q, false) := by
    have h' : scan.rest p.src p.pos = sep ++ 0x22#u8 :: (cs ++ 0x22#u8 :: (u ++ 0x3A#u8 :: r)) := by
      rw [h]; simp
    rcases hsep with ⟨rfl, hs⟩ | ⟨rfl, w0, u0, rfl, hw0, hu0⟩
    · exact next_key_first fits h' hs
    · exact next_key_more fits (by rw [h'] <;> simp) hw0 hu0
  obtain ⟨j, hsj, hrj, hkey⟩ := hsplit
  obtain ⟨cow, q1, t, hts, hq1, hpl1, hpo1, hsp1, -, hder, htv, hown⟩ :=
    str_key_complete (p := { p with pos := j }) fits hv (plain_at hp j) hrj hc hu hl
  have hq1src : q1.src = p.src := by rw [hq1]
  have hr1 : scan.rest q1.src q1.pos = u ++ 0x3A#u8 :: r := by
    have := hsp1.1
    simp only at this
    rw [hrj] at this
    rw [hq1src]
    simpa using this.symm
  obtain ⟨k, hcol, hsk, hrk⟩ := colon_ok (p := q1) (hq1src ▸ fits) hr1 hwu
  refine ⟨cow, { q1 with pos := k }, t, ?_, ?_, hpl1, ?_, ?_, ?_, hder, htv, hown⟩
  · unfold value.decode.next_member value.decode.next_member_loop
    rw [loop_unfold]
    unfold value.decode.next_member_loop.body
    simp only [hkey cow q1 hts, bind_ok, uncurry_apply_pair, branch_ok, read.SkipKey.is_none,
      ite_true, hcol]
  · rw [hq1]
  · simpa [Parser.poolsOf] using hpo1
  · have := hsj.trans (hsp1.trans (hq1src ▸ hsk))
    simpa using this
  · rw [← hq1src]; exact hrk

end json.read
