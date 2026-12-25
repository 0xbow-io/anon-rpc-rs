/-
Completeness of `decode_floats`: with no floats to replay it reads every value the text holds
that nests within the parser's depth.
-/
module
public import Json.Proofs.LoopSteps
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- `decode_floats` with no floats to replay reads every value the text holds, at a depth the parser
has room for. -/
theorem restore_ok {q : Parser} {sc P} (hst : q.store = .Text sc P) :
    value.decode.restore q (alloc.vec.Vec.len P.entries, alloc.vec.Vec.len P.values) true =
      ok (.Ok (), q) := by
  unfold value.decode.restore
  rw [pools_eq hst, bind_ok]
  simp only [uncurry_apply_pair]
  unfold value.decode.Pools.restore
  simp only [uncurry_apply_pair, ite_true, Pair.Insts.CoreCmpPartialEqPair.eq, bind_ok]
  simp only [liftFun2, core.cmp.impls.PartialEqUsize.eq, decide_true,
    ite_true, bind_ok, alloc.vec.Vec.truncate]
  simp only [len_val, List.take_length, alloc.vec.Vec.val_from]
  obtain ⟨⟩ := q
  simp only at hst
  subst hst
  rfl

theorem decode_floats_complete {p : Parser} {fl0 : Slice (Std.Usize × F64)} (hr : Ready p)
    (hfl : fl0.val = []) {w v R : Text} {j : JVal} (h : scan.rest p.src p.pos = w ++ (v ++ R))
    (hw : Ws w) (hv : Den v j) (hR : Follow R) (hW : Within (p.remaining_depth.val - 1) j)
    (hd : Decodable j) (hrd : p.remaining_depth.val ≤ 128)
    (hroom : ∀ sc P, p.store = .Text sc P →
      P.values.val.length + P.entries.val.length + p.src.val.length + 1 ≤ Usize.max) :
    ∃ x q fl, value.decode.decode_floats p fl0 = ok (.Ok x, q, fl) ∧ Span p.src p.pos (w ++ v) q.pos ∧
      q.src = p.src ∧ q.Text := by
  obtain ⟨sc, P, hst⟩ := hr.2.2.2.1
  have hroom' := hroom sc P hst
  unfold value.decode.decode_floats
  rw [tree_text ⟨sc, P, hst⟩, bind_ok]
  simp only [uncurry_apply_pair]
  rcases den_cases hv with hs | ⟨es, t, rfl, hvt, hfwd⟩ | ⟨ms, t, rfl, hvt, hfwd⟩
  · obtain ⟨x, q, hstart, hsrc, hpl, -, -, hsp, -⟩ := start_scalar_complete hfl hr h hw hv hR hs hd
    rw [hstart, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
    exact ⟨x, q, fl0, rfl, hsp, hsrc, hpl.1⟩
  all_goals
    have hpos := within_pos hW (by simp [Scalar])
    obtain ⟨b, hvb, hbb⟩ : ∃ b, v = b :: t ∧ (b = 0x5B#u8 ∨ b = 0x7B#u8) := ⟨_, hvt, by decide⟩
    obtain ⟨frame, q1, hstart, hq1, hrd1, hsp1, hcase⟩ :=
      start_open_complete hfl hr (R := t ++ R) (by rw [h, hvb]; simp) hw hbb (by omega) hst
    rw [hstart, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
    have hrl : q1.remaining_depth.val ≤ stack.RECURSION_LIMIT.val := by rw [fb_rl]; simp; omega
    obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (U16.sub_spec (x := stack.RECURSION_LIMIT)
      (y := q1.remaining_depth) hrl)
    have ht1v' : t1.val = 128 - q1.remaining_depth.val := by rw [ht1v.1, fb_rl]; simp
    obtain ⟨base, hb, hbv⟩ := ok_of_spec (U16.sub_spec (x := t1) (y := 1#u16) (by simp; omega))
    have hbv' : base.val = 127 - q1.remaining_depth.val := by rw [hbv.1, ht1v']; simp; omega
    unfold read.Parser.open_depth
    rw [ht1, bind_ok, hb, bind_ok]
    have hst1 : q1.store = .Text sc P := by rw [hq1]; exact hst
    rw [pool_lens_spec hst1, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
    obtain ⟨f0', hf0', i0, l0, d0⟩ := stack.spec_exists (stack.default_spec (T := value.decode.Building)
      (INLINE := 16#usize))
    rw [hf0', bind_ok]
    obtain ⟨f1', hpush', i1, l1, d1⟩ := stack.spec_exists (stack.push_spec _ frame i0 (by omega))
    rw [hpush', bind_ok]
    unfold value.decode.build
    simp only [uncurry_apply_pair]
    have hsrc1 : q1.src = p.src := by rw [hq1]
    have hpl1 : q1.Plain := by
      rw [hq1]; obtain ⟨⟨s0, q0, hs0⟩, h2, h3, h4⟩ := hr.2.2.2
      exact ⟨⟨s0, q0, hs0⟩, h2, h3, h4⟩
    have hr1 : Ready q1 := ready_of hr hsrc1 hpl1 hsp1
    have hspan1 : ∀ lay : Lay, lay.pre = w → lay.opener = b → lay.text = [] →
        Span p.src p.pos (textOf [(frame, lay)].reverse) q1.pos := by
      intro lay h1 h2 h3
      simpa [textOf, h1, h2, h3] using hsp1
    have hlv : base.val + ([] : List FL).length + 1 + q1.remaining_depth.val = 128 := by
      simp only [List.length_nil]; omega
    have hsteps := steps (p0 := p) (V0 := P.values.val) (E0 := P.entries.val) hfl (base := base)
      (skip := p.skip_key) (by simpa using hroom')
    have hrest1 : scan.rest q1.src q1.pos = t ++ R := by
      rw [hsrc1]; exact rest_of_span hsp1 (by rw [h, hvb]; simp)
    have hl1 : stack.toList f1' = [frame] := by rw [l1, l0]; rfl
    have hd1 : f1'.depth.val = 1 := by rw [d1, d0]
  · have hbe : b = 0x5B#u8 := by rw [hvb] at hvt; exact (List.cons.inj hvt).1
    rcases hcase with ⟨-, rfl⟩ | ⟨hb', -⟩
    swap; · exact absurd (hbe ▸ hb') (by decide)
    obtain ⟨m, hm, hWs⟩ := within_arr hW
    have hI0 : LoopInv TopOK p P.values.val P.entries.val q1 f1'
        [(.Array true (alloc.vec.Vec.len P.values), .arr w [] [] [])] :=
      ⟨hr1, hsrc1, ⟨sc, P, hst1, P.values.val, P.entries.val, ⟨rfl, rfl⟩, ⟨hw, by rw [len_val], .nil⟩,
        by simp [vals], by simp [ents], fun g hg => by cases hg⟩, i1, by rw [hl1]; rfl,
        ⟨_, _, rfl, by simp [TopOK, ElemAcc]⟩, hspan1 _ rfl hbe.symm rfl, ⟨.nil, trivial⟩⟩
    obtain ⟨q2, fr2, f2, st2, L2, X, w2, hrun2, hI2, hr2, hw2, hspX, htX, hrd2, -⟩ :=
      walk_arr (n := t.length + 1) (fun m _ => hsteps m) hfwd (Nat.lt_succ_self _) hI0 hlv hrest1
        (by rw [show q1.remaining_depth.val - 1 = m by omega]; exact hWs) (decodable_arr hd)
    obtain ⟨x, q, f, fl, hrun, hspC⟩ := step_close_outer hI2 (by rw [hrd2]; omega) (by rw [hI2.2.1, ← hI0.2.1]; exact hr2) hw2
    have hfin : runL base p.skip_key fl0 q1 f1' = ok (.Ok x, q, f, fl) := hrun2.trans hrun
    have hF := loop_sound hfl _ q1 f1' _ le_rfl hI0 hfin x rfl
    obtain ⟨hsrcq, -, ⟨sc4, P4, hst4, hv4, he4⟩, -⟩ := hF
    have hP : P4 = P := pools_ext he4 hv4
    subst hP
    simp only [runL] at hfin
    have hq2 : q2.src = p.src := hI2.2.1
    refine ⟨x, q, fl, ?_, ?_, hsrcq, ⟨_, _, hst4⟩⟩
    swap
    · have := hsp1.trans (hsrc1 ▸ hspX) |>.trans (hq2 ▸ hspC)
      rw [hvb, htX]; simpa [closerOf] using this
    rw [hfin, bind_ok]
    simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_ok]
    rw [restore_ok hst4, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
  · have hbe : b = 0x7B#u8 := by rw [hvb] at hvt; exact (List.cons.inj hvt).1
    rcases hcase with ⟨hb', -⟩ | ⟨-, rfl⟩
    · exact absurd (hbe ▸ hb') (by decide)
    obtain ⟨m, hm, hWs⟩ := within_obj hW
    obtain ⟨hn, hpw, hdm⟩ := decodable_obj hd
    have hc : Core P.values.val.length P.entries.val.length
        (.Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none, .obj w [] [] []) := by
      refine ⟨hw, by rw [len_val], rfl, List.Pairwise.nil, ?_, ⟨[], List.Perm.nil, .nil⟩, ?_⟩
      · intro e he; cases he
      · intro m hm; cases hm
    have hI0 : LoopInv TopOK p P.values.val P.entries.val q1 f1'
        [(.Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none, .obj w [] [] [])] :=
      ⟨hr1, hsrc1, ⟨sc, P, hst1, P.values.val, P.entries.val, ⟨rfl, rfl⟩, hc, by simp [vals],
        by simp [ents], fun g hg => by cases hg⟩, i1, by rw [hl1]; rfl,
        ⟨_, _, rfl, ⟨rfl, by simp [MemAcc]⟩⟩, hspan1 _ rfl hbe.symm rfl, ⟨.nil, trivial⟩⟩
    obtain ⟨q2, fr2, f2, sk2, slot2, st2, large2, L2, X, w2, hrun2, hI2, hr2, hw2, hspX, htX, hrd2, -⟩ :=
      walk_obj (n := t.length + 1) (fun m _ => hsteps m) hfwd (Nat.lt_succ_self _) hI0 hlv hrest1
        (by simpa using hpw) hn hdm (by rw [show q1.remaining_depth.val - 1 = m by omega]; exact hWs)
    obtain ⟨x, q, f, fl, hrun, hspC⟩ := step_close_outer hI2 (by rw [hrd2]; omega)
      (by rw [hI2.2.1, ← hI0.2.1]; exact hr2) hw2
    have hfin : runL base p.skip_key fl0 q1 f1' = ok (.Ok x, q, f, fl) := hrun2.trans hrun
    have hF := loop_sound hfl _ q1 f1' _ le_rfl hI0 hfin x rfl
    obtain ⟨hsrcq, -, ⟨sc4, P4, hst4, hv4, he4⟩, -⟩ := hF
    have hP : P4 = P := pools_ext he4 hv4
    subst hP
    simp only [runL] at hfin
    have hq2 : q2.src = p.src := hI2.2.1
    refine ⟨x, q, fl, ?_, ?_, hsrcq, ⟨_, _, hst4⟩⟩
    swap
    · have := hsp1.trans (hsrc1 ▸ hspX) |>.trans (hq2 ▸ hspC)
      rw [hvb, htX]; simpa [closerOf] using this
    rw [hfin, bind_ok]
    simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_ok]
    rw [restore_ok hst4, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok]

end json.read
