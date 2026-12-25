/-
One pass of the build loop, computed forward: each branch of `build_loop.body` for an element, a
member and a close.
-/
module
public import Json.Proofs.LoopFacts
public import Json.Proofs.ValueStart
public import Json.Proofs.ValuePools
public import Json.Proofs.ValueMember
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem fb_massert {p : Prop} [Decidable p] (h : p) : massert p = ok () := if_pos h

theorem fb_depth_pos {top : FL → Prop} {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {fl : FL}
    {rest : List FL} (hI : LoopInv top p0 V0 E0 p fr (fl :: rest)) : fr.depth > 0#u16 := by
  have := loop_depth hI
  show (0#u16).val < fr.depth.val
  simp only [List.length_cons] at this
  simp; omega

/-- `text_next_element` before the separator of an element. -/
theorem fb_next_element {p : Parser} {f : Bool} {sep v R : Text} {j : JVal} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = sep ++ (v ++ R)) (hsep : KeySep f sep) (hv : Den v j) :
    ∃ j1, Parser.text_next_element p f = ok (.Ok true, { p with pos := j1 }, false) ∧
      Span p.src p.pos sep j1 ∧ scan.rest p.src j1 = v ++ R := by
  obtain ⟨b, x, rfl, hb, hb'⟩ := den_head hv
  rcases hsep with ⟨rfl, hs⟩ | ⟨rfl, w0, u0, rfl, hw0, hu0⟩
  · exact next_element_first fits (by rw [h]; simp) hs hb hb'
  · exact next_element_more fits (by rw [h]; simp) hw0 hu0 hb hb'

/-- The frames a pass writes the innermost frame back into. -/
theorem fb_last {fr : Frames} {fl : FL} {rest : List FL} (hinv : stack.Inv fr)
    (hl : stack.toList fr = ((fl :: rest).map Prod.fst).reverse) :
    ∃ back, stack.Stack.last_mut fr = ok (some fl.1, back) ∧ ∀ y, stack.Inv (back (some y)) ∧
      stack.toList (back (some y)) = (((y, fl.2) :: rest).map Prod.fst).reverse ∧
      (back (some y)).depth = fr.depth := by
  obtain ⟨⟨o, back⟩, hlm, ho, hback⟩ := stack.spec_exists (stack.last_mut_spec fr hinv)
  rw [toList_cons hl, List.getLast?_append_of_ne_nil _ (by simp)] at ho
  simp only [List.getLast?_singleton] at ho
  subst ho
  refine ⟨back, hlm, fun y => ?_⟩
  obtain ⟨i1, i2, i3⟩ := hback y
  refine ⟨i1, ?_, i3⟩
  rw [i2, toList_cons hl]; simp

theorem fb_rl : stack.RECURSION_LIMIT = 128#u16 := by unfold stack.RECURSION_LIMIT; rfl

/-- The check that the frames match the parser's depth, where they do. -/
theorem fb_level {q : Parser} {d base : Std.U16} (h : base.val + d.val + q.remaining_depth.val = 128)
    {α : Type} (k : Result α) :
    (do
      let left_val ← base + d
      let right_val ← read.Parser.open_depth q
      massert (left_val = right_val)
      k) = k := by
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (U16.add_spec (x := base) (y := d) (by scalar_tac))
  have hrl : q.remaining_depth.val ≤ stack.RECURSION_LIMIT.val := by rw [fb_rl]; simp; omega
  obtain ⟨t, ht, htv⟩ := ok_of_spec (U16.sub_spec (x := stack.RECURSION_LIMIT) (y := q.remaining_depth)
    hrl)
  have hst : s = t := by
    apply UScalar.eq_of_val_eq
    rw [hsv, htv.1, fb_rl]; simp; omega
  subst hst
  unfold read.Parser.open_depth
  rw [hs, bind_ok, ht, bind_ok, fb_massert rfl, bind_ok]

theorem fb_gt {q : Parser} {before : Std.Usize} (h : before.val < q.pos.val) {α : Type} (k : Result α) :
    (do
      let i4 ← read.Parser.position q
      massert (i4 > before)
      k) = k := by
  simp only [read.Parser.position, bind_ok]
  rw [fb_massert (show before < q.pos from h), bind_ok]

/-- What `attach` needs of the pools `P` to put a value in the frame `F`. -/
def AttachOK (P : value.decode.Pools) : value.decode.Building → Prop
  | .Array _ _ => P.values.val.length + 1 ≤ Usize.max
  | .Object _ _ _ key slot start large => ∃ k, key = some k ∧ (utf8 k).length ≤ Usize.max ∧
      start.val ≤ P.entries.val.length ∧ P.entries.val.length + 1 ≤ Usize.max ∧
      (large = none → Sorted (P.entries.val.drop start.val) ∧ Fit (P.entries.val.drop start.val) ∧
        Absent (utf8 k) (P.entries.val.drop start.val) ∧
        slot.val = ((P.entries.val.drop start.val).takeWhile (ltB (utf8 k))).length) ∧
      (∀ m, large = some m → Absent (utf8 k) (mapEntries m) ∧ Fit (mapEntries m))

theorem fb_attach {frames : Frames} {p : Parser} {sc P} (hst : p.store = .Text sc P)
    (hinv : stack.Inv frames) {F : value.decode.Building}
    (hlast : (stack.toList frames).getLast? = some F) (item : value.Value) (hF : AttachOK P F) :
    ∃ frames' P', value.decode.attach frames p item = ok (.Ok (), frames', { p with store := .Text sc P' }) ∧
      stack.Inv frames' ∧ frames'.depth = frames.depth :=
  attach_complete hst hinv hlast item (by cases F <;> exact hF)

/-- The value after a separator or a colon, a scalar: the frame waiting for it takes it. -/
theorem fb_start_scalar {q : Parser} {back : Option value.decode.Building → Frames}
    {F : value.decode.Building} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {before : Std.Usize} {base : Std.U16} {w v R : Text} {j : JVal}
    (hr : Ready q) (h : scan.rest q.src q.pos = w ++ (v ++ R)) (hw : Ws w) (hv : Den v j)
    (hR : Follow R) (hs : Scalar j) (hd : Decodable j)
    (hinv : stack.Inv (back (some F))) (hlast : (stack.toList (back (some F))).getLast? = some F)
    {sc P} (hst : q.store = .Text sc P) (hF : AttachOK P F) (hbefore : before.val ≤ q.pos.val)
    (hlv : base.val + (back (some F)).depth.val + q.remaining_depth.val = 128) :
    ∃ q2 fr2, (do
      let (r1, parser1, floats1) ← value.decode.start q floats
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | value.decode.Start.Scalar item =>
          let frames1 := back (some F)
          let (r2, frames2, parser2) ← value.decode.attach frames1 parser1 item
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i4 ← read.Parser.position parser2
            massert (i4 > before)
            let i5 ← stack.Stack.impl.depth frames2
            let left_val ← base + i5
            let right_val ← read.Parser.open_depth parser2
            massert (left_val = right_val)
            ok (cont (parser2.src, parser2.pos, parser2.remaining_depth,
              parser2.content, parser2.skip_key, parser2.strict,
              parser2.store, parser2.ignored, frames2, floats1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r3, parser2, frames2, floats1))
        | value.decode.Start.Open frame =>
          let frames1 := back (some F)
          let frames2 ← stack.Stack.push frames1 frame
          let i4 ← read.Parser.position parser1
          massert (i4 > before)
          let i5 ← stack.Stack.impl.depth frames2
          let left_val ← base + i5
          let right_val ← read.Parser.open_depth parser1
          massert (left_val = right_val)
          ok (cont (parser1.src, parser1.pos, parser1.remaining_depth,
            parser1.content, parser1.skip_key, parser1.strict,
            parser1.store, parser1.ignored, frames2, floats1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            value.Value (core.convert.FromSame error.Error) residual
        let frames1 := back (some F)
        ok (done (r2, parser1, frames1, floats1))) = ok (contOf q2 fr2 floats) ∧
      Span q.src q.pos (w ++ v) q2.pos ∧ q2.remaining_depth = q.remaining_depth ∧
      fr2.depth = (back (some F)).depth ∧ q2.src = q.src := by
  obtain ⟨x, q1, hstart, hsrc1, hpl1, hpo1, hrd1, hsp1, -⟩ := start_scalar_complete hfl hr h hw hv hR hs hd
  have hpo1' : q1.poolsOf = some P := by rw [hpo1]; simp [Parser.poolsOf, hst]
  obtain ⟨sc1, hst1⟩ := store_of_pools hpo1'
  obtain ⟨fr2, P', hatt, -, hdep⟩ := fb_attach hst1 hinv hlast x hF
  have hlt : before.val < q1.pos.val := by
    have := hsp1.2
    have := List.length_pos_iff.mpr hv.ne_nil
    simp only [List.length_append] at *
    omega
  refine ⟨{ q1 with store := .Text sc1 P' }, fr2, ?_, hsp1, hrd1, hdep, hsrc1⟩
  rw [hstart, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok]
  rw [hatt, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok]
  rw [fb_gt (q := { q1 with store := .Text sc1 P' }) hlt, stack.depth_getter, bind_ok]
  rw [fb_level (q := { q1 with store := .Text sc1 P' }) (by rw [hdep]; simpa [hrd1] using hlv)]

/-- The value after a separator or a colon, a container: its frame goes on the stack. -/
theorem fb_start_open {q : Parser} {back : Option value.decode.Building → Frames}
    {F : value.decode.Building} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {before : Std.Usize} {base : Std.U16} {w R : Text} {b : Std.U8}
    (hr : Ready q) (h : scan.rest q.src q.pos = w ++ b :: R) (hw : Ws w)
    (hb : b = 0x5B#u8 ∨ b = 0x7B#u8) (hdepth : 2 ≤ q.remaining_depth.val)
    (hinv : stack.Inv (back (some F))) {sc P} (hst : q.store = .Text sc P)
    (hbefore : before.val ≤ q.pos.val)
    (hlv : base.val + (back (some F)).depth.val + q.remaining_depth.val = 128) :
    ∃ q2 fr2 nf, (do
      let (r1, parser1, floats1) ← value.decode.start q floats
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | value.decode.Start.Scalar item =>
          let frames1 := back (some F)
          let (r2, frames2, parser2) ← value.decode.attach frames1 parser1 item
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i4 ← read.Parser.position parser2
            massert (i4 > before)
            let i5 ← stack.Stack.impl.depth frames2
            let left_val ← base + i5
            let right_val ← read.Parser.open_depth parser2
            massert (left_val = right_val)
            ok (cont (parser2.src, parser2.pos, parser2.remaining_depth,
              parser2.content, parser2.skip_key, parser2.strict,
              parser2.store, parser2.ignored, frames2, floats1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r3, parser2, frames2, floats1))
        | value.decode.Start.Open frame =>
          let frames1 := back (some F)
          let frames2 ← stack.Stack.push frames1 frame
          let i4 ← read.Parser.position parser1
          massert (i4 > before)
          let i5 ← stack.Stack.impl.depth frames2
          let left_val ← base + i5
          let right_val ← read.Parser.open_depth parser1
          massert (left_val = right_val)
          ok (cont (parser1.src, parser1.pos, parser1.remaining_depth,
            parser1.content, parser1.skip_key, parser1.strict,
            parser1.store, parser1.ignored, frames2, floats1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            value.Value (core.convert.FromSame error.Error) residual
        let frames1 := back (some F)
        ok (done (r2, parser1, frames1, floats1))) = ok (contOf q2 fr2 floats) ∧
      Span q.src q.pos (w ++ [b]) q2.pos ∧ q2.remaining_depth.val + 1 = q.remaining_depth.val ∧
      q2 = { q with pos := q2.pos, remaining_depth := q2.remaining_depth } ∧
      stack.Inv fr2 ∧ stack.toList fr2 = stack.toList (back (some F)) ++ [nf] ∧
      fr2.depth.val = (back (some F)).depth.val + 1 ∧
      ((b = 0x5B#u8 ∧ nf = .Array true (alloc.vec.Vec.len P.values)) ∨
       (b = 0x7B#u8 ∧ nf = .Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none)) := by
  obtain ⟨nf, q1, hstart, hq1, hrd1, hsp1, hcase⟩ := start_open_complete hfl hr h hw hb hdepth hst
  have hd : (back (some F)).depth.val < 127 := by omega
  obtain ⟨fr2, hpush, i1, i2, i3⟩ := stack.spec_exists (stack.push_spec _ nf hinv hd)
  have hlt : before.val < q1.pos.val := by
    have := hsp1.2
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine ⟨q1, fr2, nf, ?_, hsp1, hrd1, hq1, i1, i2, i3, hcase⟩
  rw [hstart, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok]
  rw [hpush, bind_ok]
  rw [fb_gt hlt, stack.depth_getter, bind_ok]
  rw [fb_level (q := q1) (by omega)]

/-- What a pass does once the innermost container closed with the value `val1`. -/
def tailE (base : Std.U16) (before : Std.Usize) (floats : Slice (Std.Usize × F64)) (q : Parser)
    (frames2 : Frames) (val1 : value.Value) : Result (ControlFlow LoopSt LoopOut) :=
  (if frames2.depth = 0#u16
      then do
        let right_val ← read.Parser.open_depth q
        massert (base = right_val)
        ok (done (core.result.Result.Ok val1, q, frames2, floats))
      else do
        let (r3, frames3, parser3) ← value.decode.attach frames2 q val1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 ← read.Parser.position parser3
          massert (i5 > before)
          let i6 ← stack.Stack.impl.depth frames3
          let left_val ← base + i6
          let right_val ← read.Parser.open_depth parser3
          massert (left_val = right_val)
          ok (cont (parser3.src, parser3.pos,
            parser3.remaining_depth, parser3.content,
            parser3.skip_key, parser3.strict, parser3.store,
            parser3.ignored, frames3, floats))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              value.Value (core.convert.FromSame error.Error) residual
          ok (done (r4, parser3, frames3, floats)))

/-- The octet that closes a frame's container. -/
def closerOf : value.decode.Building → Std.U8
  | .Array .. => 0x5D#u8
  | .Object .. => 0x7D#u8

/-- Closing the innermost container: its bracket, then its value from the pools. -/
theorem fb_close_head {q : Parser} {back : Option value.decode.Building → Frames}
    {G : value.decode.Building} {L : Lay} {floats : Slice (Std.Usize × F64)}
    {before : Std.Usize} {base : Std.U16} {w R : Text} {X : List value.decode.Building}
    (fits : Fits q.src) (h : scan.rest q.src q.pos = w ++ closerOf G :: R) (hw : Ws w)
    (hrd : q.remaining_depth.val < 128)
    (hinv : stack.Inv (back (some G))) (hl : stack.toList (back (some G)) = X ++ [G])
    {sc P} (hst : q.store = .Text sc P) {V' : List value.Value} {E' : List Entry}
    (hc : Core V'.length E'.length (G, L)) (hV : P.values.val = V' ++ vals (G, L))
    (hE : P.entries.val = E' ++ ents (G, L)) :
    ∃ q2 val1 frames2 P2, (do
      let (frame, frames2) ← stack.Stack.pop (back (some G))
      let i4 ← stack.Stack.impl.depth frames2
      match frame with
      | none =>
        let e ←
          error.Error.custom (Shared0T.Insts.CoreFmtDisplay
            Str.Insts.CoreFmtDisplay) (toStr
            "a value walk ran out of frames")
        ok (done (core.result.Result.Err e, q, frames2, floats))
      | some b3 =>
        match b3 with
        | value.decode.Building.Array _ start =>
          let (r1, parser1) ← read.Parser.text_end_array q
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2, parser2) ←
              value.decode.close_array parser1 start (i4 = 0#u16)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if i4 = 0#u16
              then
                let right_val ← read.Parser.open_depth parser2
                massert (base = right_val)
                ok (done (core.result.Result.Ok val1, parser2, frames2,
                  floats))
              else
                let (r3, frames3, parser3) ←
                  value.decode.attach frames2 parser2 val1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 ← read.Parser.position parser3
                  massert (i5 > before)
                  let i6 ← stack.Stack.impl.depth frames3
                  let left_val ← base + i6
                  let right_val ← read.Parser.open_depth parser3
                  massert (left_val = right_val)
                  ok (cont (parser3.src, parser3.pos,
                    parser3.remaining_depth, parser3.content,
                    parser3.skip_key, parser3.strict, parser3.store,
                    parser3.ignored, frames3, floats))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      value.Value (core.convert.FromSame error.Error)
                      residual
                  ok (done (r4, parser3, frames3, floats))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  value.Value (core.convert.FromSame error.Error) residual
              ok (done (r3, parser2, frames2, floats))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r2, parser1, frames2, floats))
        | value.decode.Building.Object _ _ _ _ _ start large =>
          let (r1, parser1) ← read.Parser.text_end_object q
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2, parser2) ←
              value.decode.close_object parser1 start large (i4 = 0#u16)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if i4 = 0#u16
              then
                let right_val ← read.Parser.open_depth parser2
                massert (base = right_val)
                ok (done (core.result.Result.Ok val1, parser2, frames2,
                  floats))
              else
                let (r3, frames3, parser3) ←
                  value.decode.attach frames2 parser2 val1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 ← read.Parser.position parser3
                  massert (i5 > before)
                  let i6 ← stack.Stack.impl.depth frames3
                  let left_val ← base + i6
                  let right_val ← read.Parser.open_depth parser3
                  massert (left_val = right_val)
                  ok (cont (parser3.src, parser3.pos,
                    parser3.remaining_depth, parser3.content,
                    parser3.skip_key, parser3.strict, parser3.store,
                    parser3.ignored, frames3, floats))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      value.Value (core.convert.FromSame error.Error)
                      residual
                  ok (done (r4, parser3, frames3, floats))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  value.Value (core.convert.FromSame error.Error) residual
              ok (done (r3, parser2, frames2, floats))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r2, parser1, frames2, floats))) = tailE base before floats q2 frames2 val1 ∧
      q2 = { q with pos := q2.pos, remaining_depth := q2.remaining_depth, store := .Text sc P2 } ∧
      P2.values.val = V' ∧ P2.entries.val = E' ∧ Span q.src q.pos (w ++ [closerOf G]) q2.pos ∧
      q2.remaining_depth.val = q.remaining_depth.val + 1 ∧ stack.Inv frames2 ∧
      stack.toList frames2 = X ∧ frames2.depth.val = (back (some G)).depth.val - 1 := by
  obtain ⟨⟨o, frames2⟩, hpop, i1, ho, i2, i3⟩ := stack.spec_exists (stack.pop_spec _ hinv)
  rw [hl] at ho i2
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat] at ho i2
  subst ho
  rw [hpop, bind_ok]
  simp only [uncurry_apply_pair]
  rw [stack.depth_getter, bind_ok]
  cases G with
  | Array f start =>
    cases L with
    | obj => exact absurd hc id
    | arr pre T js xs =>
      obtain ⟨-, hstart, -⟩ := hc
      obtain ⟨j1, rd, hea, hrd1, hsp1, -⟩ := end_array_ok fits hrd h hw
      simp only
      rw [hea, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      have hst1 : ({ q with pos := j1, remaining_depth := rd } : Parser).store = .Text sc P := hst
      have hle : start.val ≤ P.values.val.length := by rw [hV, hstart]; simp
      obtain ⟨v, P', hca⟩ := close_array_complete hst1 (outer := decide (frames2.depth = 0#u16)) hle
      obtain ⟨P'', hcin, hq⟩ := close_array_eq hst1 hca
      obtain ⟨hpe, hpv, -⟩ := close_array_sound hV hstart hcin
      rw [hca, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      refine ⟨_, v, frames2, P', rfl, rfl, ?_, ?_, hsp1, hrd1, i1, i2, i3⟩
      · have : P' = P'' := by
          have := congrArg read.Parser.store hq
          simp only [read.Store.Text.injEq] at this
          exact this.2
        rw [this, hpv]
      · have : P' = P'' := by
          have := congrArg read.Parser.store hq
          simp only [read.Store.Text.injEq] at this
          exact this.2
        rw [this, hpe, hE]; simp [ents]
  | Object b1 b2 b3 key slot start large =>
    cases L with
    | arr => exact absurd hc id
    | obj pre T ms C =>
      obtain ⟨-, hstart, -, hs, hf, -, hlarge⟩ := hc
      obtain ⟨j1, rd, hea, hrd1, hsp1, -⟩ := end_object_ok fits hrd h hw
      simp only
      rw [hea, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      have hst1 : ({ q with pos := j1, remaining_depth := rd } : Parser).store = .Text sc P := hst
      have hn : large = none → start.val ≤ P.entries.val.length ∧
          Sorted (P.entries.val.drop start.val) ∧ Fit (P.entries.val.drop start.val) := by
        intro hn; subst hn
        have : P.entries.val.drop start.val = C := by rw [hE, hstart]; simp [ents]
        rw [this]; exact ⟨by rw [hE, hstart]; simp, hs, hf⟩
      obtain ⟨v, P', hca⟩ := close_object_complete hst1 (outer := decide (frames2.depth = 0#u16)) hn
      obtain ⟨P'', hcin, hq⟩ := close_object_eq hst1 hca
      have hPP : P' = P'' := by
        have := congrArg read.Parser.store hq
        simp only [read.Store.Text.injEq] at this
        exact this.2
      subst hPP
      rw [hca, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      refine ⟨_, v, frames2, P', rfl, rfl, ?_, ?_, hsp1, hrd1, i1, i2, i3⟩ <;>
      cases large with
      | none =>
        have he : P.entries.val = E' ++ C := by rw [hE]; rfl
        obtain ⟨hpv, hpe, -⟩ := close_object_small he hstart hf hcin
        first | (rw [hpv, hV]; simp [vals]) | (rw [hpe])
      | some m0 =>
        obtain ⟨rfl, -⟩ := close_object_large hcin
        first | (rw [hV]; simp [vals]) | (rw [hE]; simp [ents])

theorem fb_tail_outer {base : Std.U16} {before : Std.Usize} {floats : Slice (Std.Usize × F64)}
    {q : Parser} {frames2 : Frames} {val1 : value.Value} (h0 : frames2.depth = 0#u16)
    (hlv : base.val + q.remaining_depth.val = 128) :
    tailE base before floats q frames2 val1 = ok (done (.Ok val1, q, frames2, floats)) := by
  unfold tailE
  rw [if_pos h0]
  have hrl : q.remaining_depth.val ≤ stack.RECURSION_LIMIT.val := by rw [fb_rl]; simp; omega
  obtain ⟨t, ht, htv⟩ := ok_of_spec (U16.sub_spec (x := stack.RECURSION_LIMIT) (y := q.remaining_depth)
    hrl)
  have hbt : base = t := by
    apply UScalar.eq_of_val_eq
    rw [htv.1, fb_rl]; simp; omega
  subst hbt
  unfold read.Parser.open_depth
  rw [ht, bind_ok, fb_massert rfl, bind_ok]

theorem fb_tail_inner {base : Std.U16} {before : Std.Usize} {floats : Slice (Std.Usize × F64)}
    {q : Parser} {frames2 : Frames} {val1 : value.Value} (h0 : frames2.depth ≠ 0#u16)
    (hinv : stack.Inv frames2) {F2 : value.decode.Building}
    (hlast : (stack.toList frames2).getLast? = some F2) {sc P} (hst : q.store = .Text sc P)
    (hF : AttachOK P F2) (hbefore : before.val < q.pos.val)
    (hlv : base.val + frames2.depth.val + q.remaining_depth.val = 128) :
    ∃ P3 fr3, tailE base before floats q frames2 val1 =
      ok (contOf { q with store := .Text sc P3 } fr3 floats) ∧ stack.Inv fr3 ∧
      fr3.depth = frames2.depth := by
  obtain ⟨fr3, P3, hatt, i3, hdep⟩ := fb_attach hst hinv hlast val1 hF
  refine ⟨P3, fr3, ?_, i3, hdep⟩
  unfold tailE
  rw [if_neg h0, hatt, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok]
  rw [fb_gt (q := { q with store := .Text sc P3 }) hbefore, stack.depth_getter, bind_ok]
  rw [fb_level (q := { q with store := .Text sc P3 }) (by rw [hdep]; simpa using hlv)]

/-- What a pass does past the separator or the colon: the value's start. -/
def startE (base : Std.U16) (before : Std.Usize) (floats : Slice (Std.Usize × F64)) (q : Parser)
    (back : Option value.decode.Building → Frames) (F : value.decode.Building) :
    Result (ControlFlow LoopSt LoopOut) :=
  (do
      let (r1, parser1, floats1) ← value.decode.start q floats
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | value.decode.Start.Scalar item =>
          let frames1 := back (some F)
          let (r2, frames2, parser2) ← value.decode.attach frames1 parser1 item
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i4 ← read.Parser.position parser2
            massert (i4 > before)
            let i5 ← stack.Stack.impl.depth frames2
            let left_val ← base + i5
            let right_val ← read.Parser.open_depth parser2
            massert (left_val = right_val)
            ok (cont (parser2.src, parser2.pos, parser2.remaining_depth,
              parser2.content, parser2.skip_key, parser2.strict,
              parser2.store, parser2.ignored, frames2, floats1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r3, parser2, frames2, floats1))
        | value.decode.Start.Open frame =>
          let frames1 := back (some F)
          let frames2 ← stack.Stack.push frames1 frame
          let i4 ← read.Parser.position parser1
          massert (i4 > before)
          let i5 ← stack.Stack.impl.depth frames2
          let left_val ← base + i5
          let right_val ← read.Parser.open_depth parser1
          massert (left_val = right_val)
          ok (cont (parser1.src, parser1.pos, parser1.remaining_depth,
            parser1.content, parser1.skip_key, parser1.strict,
            parser1.store, parser1.ignored, frames2, floats1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            value.Value (core.convert.FromSame error.Error) residual
        let frames1 := back (some F)
        ok (done (r2, parser1, frames1, floats1)))

/-- What a pass does past the last element or member: the close. -/
def closeE (base : Std.U16) (before : Std.Usize) (floats : Slice (Std.Usize × F64)) (q : Parser)
    (back : Option value.decode.Building → Frames) (G : value.decode.Building) :
    Result (ControlFlow LoopSt LoopOut) :=
  (do
      let (frame, frames2) ← stack.Stack.pop (back (some G))
      let i4 ← stack.Stack.impl.depth frames2
      match frame with
      | none =>
        let e ←
          error.Error.custom (Shared0T.Insts.CoreFmtDisplay
            Str.Insts.CoreFmtDisplay) (toStr
            "a value walk ran out of frames")
        ok (done (core.result.Result.Err e, q, frames2, floats))
      | some b3 =>
        match b3 with
        | value.decode.Building.Array _ start =>
          let (r1, parser1) ← read.Parser.text_end_array q
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2, parser2) ←
              value.decode.close_array parser1 start (i4 = 0#u16)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if i4 = 0#u16
              then
                let right_val ← read.Parser.open_depth parser2
                massert (base = right_val)
                ok (done (core.result.Result.Ok val1, parser2, frames2,
                  floats))
              else
                let (r3, frames3, parser3) ←
                  value.decode.attach frames2 parser2 val1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 ← read.Parser.position parser3
                  massert (i5 > before)
                  let i6 ← stack.Stack.impl.depth frames3
                  let left_val ← base + i6
                  let right_val ← read.Parser.open_depth parser3
                  massert (left_val = right_val)
                  ok (cont (parser3.src, parser3.pos,
                    parser3.remaining_depth, parser3.content,
                    parser3.skip_key, parser3.strict, parser3.store,
                    parser3.ignored, frames3, floats))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      value.Value (core.convert.FromSame error.Error)
                      residual
                  ok (done (r4, parser3, frames3, floats))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  value.Value (core.convert.FromSame error.Error) residual
              ok (done (r3, parser2, frames2, floats))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r2, parser1, frames2, floats))
        | value.decode.Building.Object _ _ _ _ _ start large =>
          let (r1, parser1) ← read.Parser.text_end_object q
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2, parser2) ←
              value.decode.close_object parser1 start large (i4 = 0#u16)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if i4 = 0#u16
              then
                let right_val ← read.Parser.open_depth parser2
                massert (base = right_val)
                ok (done (core.result.Result.Ok val1, parser2, frames2,
                  floats))
              else
                let (r3, frames3, parser3) ←
                  value.decode.attach frames2 parser2 val1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i5 ← read.Parser.position parser3
                  massert (i5 > before)
                  let i6 ← stack.Stack.impl.depth frames3
                  let left_val ← base + i6
                  let right_val ← read.Parser.open_depth parser3
                  massert (left_val = right_val)
                  ok (cont (parser3.src, parser3.pos,
                    parser3.remaining_depth, parser3.content,
                    parser3.skip_key, parser3.strict, parser3.store,
                    parser3.ignored, frames3, floats))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      value.Value (core.convert.FromSame error.Error)
                      residual
                  ok (done (r4, parser3, frames3, floats))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  value.Value (core.convert.FromSame error.Error) residual
              ok (done (r3, parser2, frames2, floats))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                value.Value (core.convert.FromSame error.Error) residual
            ok (done (r2, parser1, frames2, floats)))

/-- A pass on an array frame whose separator reads to `j1`. -/
theorem fb_body_arr_of {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize} {L : Lay}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    {j1 : Std.Usize} (hinv : stack.Inv fr)
    (hl : stack.toList fr = (((.Array f st, L) :: rest).map Prod.fst).reverse) (hpos : fr.depth > 0#u16)
    (hne : Parser.text_next_element p f = ok (.Ok true, { p with pos := j1 }, false)) :
    ∃ back, bodyL base skip floats p fr =
        startE base p.pos floats { p with pos := j1 } back (.Array false st) ∧ ∀ y, stack.Inv (back (some y)) ∧
        stack.toList (back (some y)) = (((y, L) :: rest).map Prod.fst).reverse ∧
        (back (some y)).depth = fr.depth := by
  obtain ⟨back, hlm, hback⟩ := fb_last hinv hl
  refine ⟨back, ?_, hback⟩
  unfold bodyL value.decode.build_loop.body
  rw [struct_eta]
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rw [fb_massert hpos, bind_ok, hlm, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hne, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok, ite_true]
  unfold startE
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rfl

/-- A pass on an array frame before an element. -/
theorem fb_body_arr_more {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize} {L : Lay}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    {sep v R : Text} {j : JVal} (fits : Fits p.src) (hinv : stack.Inv fr)
    (hl : stack.toList fr = (((.Array f st, L) :: rest).map Prod.fst).reverse) (hpos : fr.depth > 0#u16)
    (h : scan.rest p.src p.pos = sep ++ (v ++ R)) (hsep : KeySep f sep) (hv : Den v j) :
    ∃ j1 back, bodyL base skip floats p fr =
        startE base p.pos floats { p with pos := j1 } back (.Array false st) ∧
      Span p.src p.pos sep j1 ∧ scan.rest p.src j1 = v ++ R ∧ ∀ y, stack.Inv (back (some y)) ∧
        stack.toList (back (some y)) = (((y, L) :: rest).map Prod.fst).reverse ∧
        (back (some y)).depth = fr.depth := by
  obtain ⟨j1, hne, hsp, hr⟩ := fb_next_element (f := f) fits h hsep hv
  obtain ⟨back, hb, hback⟩ := fb_body_arr_of (base := base) (skip := skip) (floats := floats) hinv hl hpos hne
  exact ⟨j1, back, hb, hsp, hr, hback⟩

/-- A pass on an array frame before space and its `]`. -/
theorem fb_body_arr_close {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize} {L : Lay}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    {w R : Text} (fits : Fits p.src) (hinv : stack.Inv fr)
    (hl : stack.toList fr = (((.Array f st, L) :: rest).map Prod.fst).reverse) (hpos : fr.depth > 0#u16)
    (h : scan.rest p.src p.pos = w ++ 0x5D#u8 :: R) (hw : Ws w) :
    ∃ j1 back, bodyL base skip floats p fr =
        closeE base p.pos floats { p with pos := j1 } back (.Array f st) ∧
      Span p.src p.pos w j1 ∧ scan.rest p.src j1 = 0x5D#u8 :: R ∧ ∀ y, stack.Inv (back (some y)) ∧
        stack.toList (back (some y)) = (((y, L) :: rest).map Prod.fst).reverse ∧
        (back (some y)).depth = fr.depth := by
  obtain ⟨back, hlm, hback⟩ := fb_last hinv hl
  obtain ⟨j1, hne, hsp, hr⟩ := next_element_close (first := f) fits h hw
  refine ⟨j1, back, ?_, hsp, hr, hback⟩
  unfold bodyL value.decode.build_loop.body
  rw [struct_eta]
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rw [fb_massert hpos, bind_ok, hlm, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hne, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok, Bool.false_eq_true, ite_false]
  unfold closeE
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rfl

theorem fb_as_deref (large : Option (map.Map String value.Value)) :
    core.option.Option.as_deref (core.ops.deref.DerefBoxInst (map.Map String value.Value)) large =
      ok large := by
  cases large
  · rfl
  · simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

/-- A pass on an object frame before space and its `}`. -/
theorem fb_body_obj_close {p : Parser} {fr : Frames} {f sk : Bool} {slot st : Std.Usize}
    {large : Option (map.Map String value.Value)} {L : Lay}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    {w R : Text} (fits : Fits p.src) (hinv : stack.Inv fr)
    (hl : stack.toList fr = (((.Object f false sk none slot st large, L) :: rest).map Prod.fst).reverse)
    (hpos : fr.depth > 0#u16) (h : scan.rest p.src p.pos = w ++ 0x7D#u8 :: R) (hw : Ws w) :
    ∃ j1 back, bodyL base skip floats p fr =
        closeE base p.pos floats { p with pos := j1 } back (.Object f false sk none slot st large) ∧
      Span p.src p.pos w j1 ∧ scan.rest p.src j1 = 0x7D#u8 :: R ∧ ∀ y, stack.Inv (back (some y)) ∧
        stack.toList (back (some y)) = (((y, L) :: rest).map Prod.fst).reverse ∧
        (back (some y)).depth = fr.depth := by
  obtain ⟨back, hlm, hback⟩ := fb_last hinv hl
  obtain ⟨j1, hne, hsp, hr⟩ := next_member_close (first := f) (skipped := sk) fits h hw
  refine ⟨j1, back, ?_, hsp, hr, hback⟩
  unfold bodyL value.decode.build_loop.body
  rw [struct_eta]
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rw [fb_massert hpos, bind_ok, hlm, bind_ok]
  simp only [uncurry_apply_pair]
  rw [fb_massert (show core.option.Option.is_none (none : Option String) = true from rfl), bind_ok]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rw [hne, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok, Bool.false_eq_true, ite_false]
  unfold closeE
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rfl

/-- A pass on an object frame before a member's separator, name and colon. -/
theorem fb_body_obj_more {p : Parser} {fr : Frames} {f sk : Bool} {slot st : Std.Usize}
    {large : Option (map.Map String value.Value)} {L : Lay}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    {sep cs u r : Text} {s : String} (fits : Fits p.src) (hvd : utf8.Valid p.src.val) (hp : p.Plain)
    (hinv : stack.Inv fr)
    (hl : stack.toList fr = (((.Object f false sk none slot st large, L) :: rest).map Prod.fst).reverse)
    (hpos : fr.depth > 0#u16)
    (h : scan.rest p.src p.pos = (sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ r))
    (hsep : KeySep f sep) (hc : Chars cs) (hu : Unescapes cs (utf8 s)) (hwu : Ws u)
    (hlen : (utf8 s).length ≤ Usize.max) {sc P} (hst : p.store = .Text sc P)
    (hn : large = none → st.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop st.val) ∧
      Fit (P.entries.val.drop st.val) ∧ Absent (utf8 s) (P.entries.val.drop st.val))
    (hm : ∀ m, large = some m → Absent (utf8 s) (mapEntries m) ∧ Fit (mapEntries m)) :
    ∃ q1 place back, bodyL base skip floats p fr =
        startE base p.pos floats q1 back (.Object false false sk (some s) place st large) ∧
      q1 = { p with pos := q1.pos, store := q1.store } ∧ q1.Plain ∧ q1.poolsOf = p.poolsOf ∧
      Span p.src p.pos ((sep ++ quoted cs) ++ (u ++ [0x3A#u8])) q1.pos ∧ scan.rest p.src q1.pos = r ∧
      (large = none → place.val = ((P.entries.val.drop st.val).takeWhile (ltB (utf8 s))).length) ∧
      ∀ y, stack.Inv (back (some y)) ∧
        stack.toList (back (some y)) = (((y, L) :: rest).map Prod.fst).reverse ∧
        (back (some y)).depth = fr.depth := by
  obtain ⟨back, hlm, hback⟩ := fb_last hinv hl
  obtain ⟨cow, q1, t, hnm, hq1, hpl1, hpo1, hsp1, hr1, hder, htv, hown⟩ :=
    next_member_key (first := f) (skipped := sk) fits hvd hp h hsep hc hu hwu hlen
  have hpo1' : q1.poolsOf = some P := by rw [hpo1]; simp [Parser.poolsOf, hst]
  obtain ⟨sc1, hst1⟩ := store_of_pools hpo1'
  obtain ⟨place, hso, hpl⟩ := slot_of_complete (key := t) hst1 (by rw [htv]; exact hn)
    (fun m hm' => by rw [htv]; exact (hm m hm').1) (fun m hm' => (hm m hm').2)
  refine ⟨q1, place, back, ?_, hq1, hpl1, hpo1, hsp1, hr1, by rw [← htv]; exact hpl, hback⟩
  unfold bodyL value.decode.build_loop.body
  rw [struct_eta]
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rw [fb_massert hpos, bind_ok, hlm, bind_ok]
  simp only [uncurry_apply_pair]
  rw [fb_massert (show core.option.Option.is_none (none : Option String) = true from rfl), bind_ok]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rw [hnm, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok]
  rw [fb_as_deref, bind_ok, hder, bind_ok, hso, bind_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_ok]
  rw [hown, bind_ok]
  simp only [core.option.Option.is_some, ite_true]
  unfold startE
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rfl

end json.read
