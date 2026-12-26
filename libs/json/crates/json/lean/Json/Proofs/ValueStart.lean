/-
The start of a value: `start` reads every scalar the decoder takes, and opens every array or
object while the parser has depth to spare.
-/
module
public import Json.Proofs.ValueFwd
public import Json.Proofs.StringComplete
public import Json.Proofs.NumberComplete
public import Json.Proofs.MapComplete
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- A value that is no container. -/
def Scalar : JVal → Prop
  | .arr _ => False
  | .obj _ => False
  | _ => True


/-- Closes the default branch of `start`'s octet match when the octet is one of its literals. -/
macro "st_dflt" : tactic => `(tactic| (exfalso; (rename_i h1 h2 h3 h4 h5 h6 h7); (first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl | exact h6 rfl | exact h7 rfl)))

theorem st_num_head {t : Text} (ht : Number t) :
    ∃ d t', t = d :: t' ∧ (d = 0x2D#u8 ∨ isDigit d) := by
  rcases ht with hu | ⟨u, rfl, -⟩
  · obtain ⟨i, f, e, rfl, hi, -, -⟩ := hu
    rcases hi with rfl | ⟨d, ds, rfl, h1, h9, -⟩
    · exact ⟨_, _, rfl, .inr (by decide)⟩
    · exact ⟨d, _, rfl, .inr ⟨by omega, h9⟩⟩
  · exact ⟨_, _, rfl, .inl rfl⟩

theorem st_follow_stop {R : Text} (h : Follow R) : Stopped continues R := by
  intro b hb hc
  have h1 := h b hb
  have e1 : b = 0x2E#u8 → b.val = 0x2E := fun e => by subst e; rfl
  have e2 : b = 0x65#u8 → b.val = 0x65 := fun e => by subst e; rfl
  have e3 : b = 0x45#u8 → b.val = 0x45 := fun e => by subst e; rfl
  unfold continues isMark isDigit at hc
  unfold isWs at h1
  rcases hc with hc | hc | hc | hc
  · omega
  · have := e1 hc; omega
  · have := e2 hc; omega
  · have := e3 hc; omega

theorem st_lit {p : Parser} {b : Std.U8} {R : Text} {sl : Slice Std.U8} {x : value.Value}
    {fl0 : Slice (Std.Usize × F64)} {j : Std.Usize} (fits : Fits p.src)
    (hr : scan.rest p.src j = b :: (sl.val ++ R)) :
    ∃ k, (do
      let parser2 ← Parser.text_eat { p with pos := j }
      let s ← lift sl
      let (r, parser3) ← parser2.text_ident s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (value.decode.Start.Scalar x), parser3, fl0)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          value.decode.Start (core.convert.FromSame error.Error) residual
        ok (r1, parser3, fl0)) = ok (.Ok (.Scalar x), { p with pos := k }, fl0) ∧
      Span p.src j (b :: sl.val) k := by
  obtain ⟨k1, hk1, hs1, hr1⟩ := advance_one fits hr
  obtain ⟨k, hk, hsp, -⟩ := literal_complete (src := p.src) (i := k1) sl fits rfl hr1
  refine ⟨k, ?_, hs1.trans hsp⟩
  unfold Parser.text_eat
  rw [hk1, bind_ok]
  simp only [lift, bind_ok]
  unfold Parser.text_ident
  rw [as_bytes_bind]
  simp only
  rw [hk, bind_ok]
  unfold Parser.scanned
  simp only
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  rw [branch_ok, bind_ok]

-- H1
theorem start_scalar_complete {p : Parser} {fl0 : Slice (Std.Usize × F64)} (hfl : fl0.val = [])
    (hr : Ready p) {w v R : Text} {j : JVal}
    (h : rest p.src p.pos = w ++ (v ++ R)) (hw : Ws w) (hv : Den v j) (hR : Follow R)
    (hs : Scalar j) (hd : Decodable j) :
    ∃ x q, value.decode.start p fl0 = ok (.Ok (.Scalar x), q, fl0) ∧
      q.src = p.src ∧ q.Plain ∧ q.poolsOf = p.poolsOf ∧ q.remaining_depth = p.remaining_depth ∧
      Span p.src p.pos (w ++ v) q.pos ∧ Denotes j x := by
  obtain ⟨fits, hvalid, hi, hp⟩ := hr
  cases hv with
  | null =>
    obtain ⟨j0, hpk, hs0, hr0⟩ := peek_at (x := 0x6E#u8) fits h hw (by decide)
    obtain ⟨k, hrun, hsp⟩ := st_lit (p := p) (j := j0) (x := value.Value.Null) (fl0 := fl0)
      (sl := Array.to_slice (Array.make 3#usize [117#u8, 108#u8, 108#u8])) fits hr0
    refine ⟨.Null, { p with pos := k }, ?_, rfl, hp, rfl, rfl, hs0.trans hsp, .null⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    split <;> first | lit_case | st_dflt | exact hrun
  | tru =>
    obtain ⟨j0, hpk, hs0, hr0⟩ := peek_at (x := 0x74#u8) fits h hw (by decide)
    obtain ⟨k, hrun, hsp⟩ := st_lit (p := p) (j := j0) (x := value.Value.Bool true) (fl0 := fl0)
      (sl := Array.to_slice (Array.make 3#usize [114#u8, 117#u8, 101#u8])) fits hr0
    refine ⟨.Bool true, { p with pos := k }, ?_, rfl, hp, rfl, rfl, hs0.trans hsp, .tru⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    split <;> first | lit_case | st_dflt | exact hrun
  | fls =>
    obtain ⟨j0, hpk, hs0, hr0⟩ := peek_at (x := 0x66#u8) fits h hw (by decide)
    obtain ⟨k, hrun, hsp⟩ := st_lit (p := p) (j := j0) (x := value.Value.Bool false) (fl0 := fl0)
      (sl := Array.to_slice (Array.make 4#usize [97#u8, 108#u8, 115#u8, 101#u8])) fits hr0
    refine ⟨.Bool false, { p with pos := k }, ?_, rfl, hp, rfl, rfl, hs0.trans hsp, .fls⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    split <;> first | lit_case | st_dflt | exact hrun
  | @string cs hc =>
    cases hd with
    | str hex =>
    obtain ⟨s, hu⟩ := hex
    have h' : scan.rest p.src p.pos = w ++ 0x22#u8 :: (cs ++ 0x22#u8 :: R) := by
      rw [h]; simp
    obtain ⟨j0, hpk, hs0, hr0⟩ := peek_at fits h' hw (by decide)
    obtain ⟨cow, q, hts, hqeq, hqp, hpools, hsp, -, hown⟩ :=
      text_string_complete (p := { p with pos := j0 }) fits hvalid hp hr0 hc hu
    refine ⟨.String s, q, ?_, by rw [hqeq], hqp, hpools, by rw [hqeq], hs0.trans hsp, .str hu⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    split <;> first | lit_case | st_dflt | skip
    rw [hts, bind_ok]
    simp only [uncurry_apply_pair]
    rw [branch_ok, bind_ok]
    simp only
    rw [hown, bind_ok]
  | number ht =>
    cases hd with
    | num hacc =>
    obtain ⟨m0, n0, hm0, hn0⟩ := hacc
    obtain ⟨d, t', rfl, hdh⟩ := st_num_head ht
    have hnw : ¬ isWs d := by
      rcases hdh with rfl | hdig
      · decide
      · unfold isWs; unfold isDigit at hdig; omega
    have h' : scan.rest p.src p.pos = w ++ d :: (t' ++ R) := by rw [h]; simp
    obtain ⟨j0, hpk, hs0, hr0⟩ := peek_at fits h' hw hnw
    obtain ⟨m, j1, hnum, hsp, n, hval, hden⟩ :=
      text_number_complete (p := { p with pos := j0 }) (r := R) fits hr0 ht (st_follow_stop hR) hm0 hn0
    refine ⟨.Number n, { p with pos := j1 }, ?_, rfl, hp, rfl, rfl, hs0.trans hsp, hden⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    rcases hdh with rfl | hdig
    · split <;> first | lit_case | st_dflt | skip
      simp only [read.Parser.position, bind_ok]
      rw [hnum, bind_ok]
      simp only [uncurry_apply_pair]
      rw [branch_ok, bind_ok]
      simp only [core.slice.Slice.first, hfl, List.head?_nil, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hval, bind_ok]
    · split <;> first | (exact absurd hdig (by decide)) | skip
      rw [ite_eq_left (digit_iff.mp hdig).1, ite_eq_left (digit_iff.mp hdig).2]
      simp only [read.Parser.position, bind_ok]
      rw [hnum, bind_ok]
      simp only [uncurry_apply_pair]
      rw [branch_ok, bind_ok]
      simp only [core.slice.Slice.first, hfl, List.head?_nil, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hval, bind_ok]
  | noElements _ => exact hs.elim
  | array _ => exact hs.elim
  | noMembers _ => exact hs.elim
  | object _ => exact hs.elim

theorem start_open_complete {p : Parser} {fl0 : Slice (Std.Usize × F64)} (hfl : fl0.val = [])
    (hr : Ready p) {w R : Text} {b : Std.U8}
    (h : rest p.src p.pos = w ++ b :: R) (hw : Ws w) (hb : b = 0x5B#u8 ∨ b = 0x7B#u8)
    (hdepth : 2 ≤ p.remaining_depth.val) {sc P} (hst : p.store = .Text sc P) :
    ∃ fr q, value.decode.start p fl0 = ok (.Ok (.Open fr), q, fl0) ∧
      q = { p with pos := q.pos, remaining_depth := q.remaining_depth } ∧
      q.remaining_depth.val + 1 = p.remaining_depth.val ∧ Span p.src p.pos (w ++ [b]) q.pos ∧
      ((b = 0x5B#u8 ∧ fr = .Array true (alloc.vec.Vec.len P.values)) ∨
       (b = 0x7B#u8 ∧ fr = .Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none)) := by
  obtain ⟨fits, hvalid, hi, hp⟩ := hr
  have hnw : ¬ isWs b := by rcases hb with rfl | rfl <;> decide
  obtain ⟨j0, hpk, hs0, hr0⟩ := peek_at fits h hw hnw
  obtain ⟨j1, rd, hent, hrd, hsp, -⟩ := enter_ok (p := { p with pos := j0 }) fits hr0 hdepth
  rcases hb with rfl | rfl
  · refine ⟨.Array true (alloc.vec.Vec.len P.values), { p with pos := j1, remaining_depth := rd },
      ?_, rfl, hrd, hs0.trans hsp, .inl ⟨rfl, rfl⟩⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    split <;> first | lit_case | st_dflt | skip
    rw [hent, bind_ok]
    simp only [uncurry_apply_pair]
    rw [branch_ok, bind_ok]
    simp only
    rw [pool_lens_spec (p := { p with pos := j1, remaining_depth := rd }) (sc := sc) (P := P) hst, bind_ok]
    simp only [uncurry_apply_pair]
    rw [branch_ok, bind_ok]
    rfl
  · refine ⟨.Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none,
      { p with pos := j1, remaining_depth := rd }, ?_, rfl, hrd, hs0.trans hsp, .inr ⟨rfl, rfl⟩⟩
    unfold value.decode.start
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    split <;> first | lit_case | st_dflt | skip
    rw [hent, bind_ok]
    simp only [uncurry_apply_pair]
    rw [branch_ok, bind_ok]
    simp only [read.Parser.take_skip, core.mem.replace, bind_ok]
    have hsk : p.skip_key = .None := hp.2.2.2
    simp only [hsk, uncurry_apply_pair, bind_ok, read.SkipKey.is_none]
    rw [pool_lens_spec (p := { p with pos := j1, remaining_depth := rd, skip_key := .None }) (sc := sc)
      (P := P) hst, bind_ok]
    simp only [uncurry_apply_pair]
    rw [branch_ok, bind_ok]
    rfl

end json.read
