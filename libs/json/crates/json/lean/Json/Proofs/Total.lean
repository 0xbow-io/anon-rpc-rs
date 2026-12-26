/-
Totality of `from_slice::<Value>`: on any bytes that fit, the build loop, `unwind`,
`decode_floats` and `from_slice` answer, never a panic or a run that doesn't end; every input
the decoder doesn't accept is answered `Err`.
-/
module
public import Json.Proofs.TotalLoop
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- The build loop answers on any text, from a state `TI` holds of. -/
theorem build_total {src0 : Str} {base : Std.U16} {V0 : List value.Value} {E0 : List Entry}
    (hFF : FloatsFinite) {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    (hc0 : V0.length + E0.length + src0.val.length + 1 ≤ Usize.max) (skip : read.SkipKey)
    {p : Parser} {fr : Frames} (hI : TI src0 base V0 E0 p fr) :
    ∃ z, runL base skip floats p fr = ok z ∧ TQ src0 V0 E0 floats z := by
  have H := loop_total (α := LoopSt) (β := LoopOut)
    (fun x => value.decode.build_loop.body base skip x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2)
    (fun x => x.1.val.length - x.2.1.val)
    (fun x => ∃ p fr, x = toSt p fr floats ∧ TI src0 base V0 E0 p fr)
    (TQ src0 V0 E0 floats) ?_ (toSt p fr floats) ⟨p, fr, rfl, hI⟩
  · obtain ⟨z, hz, hq⟩ := H
    exact ⟨z, by unfold runL value.decode.build_loop; exact hz, hq⟩
  · rintro x ⟨p', fr', rfl, hI'⟩
    obtain ⟨r, hb, hc, hd⟩ := body_total hFF hfl hc0 skip hI'
    refine ⟨r, hb, fun y hy => ?_, hd⟩
    obtain ⟨p2, fr2, rfl, hI2, hlt⟩ := hc y hy
    refine ⟨⟨p2, fr2, rfl, hI2⟩, ?_⟩
    show p2.src.val.length - p2.pos.val < p'.src.val.length - p'.pos.val
    have h1 := hI2.2.1.2.2.1
    have h2 := hI'.2.1.2.2.1
    rw [hI2.1] at h1 ⊢
    rw [hI'.1] at h2 ⊢
    omega

/-! ## Unwinding the frames after a refusal -/

theorem text_peek_total {p : Parser} (fits : Fits p.src) :
    ∃ o q, Parser.text_peek p = ok (o, q) ∧ q.src = p.src ∧
      ∀ b, o = some b → q.pos.val < q.src.val.length ∧ q = { p with pos := q.pos } := by
  obtain ⟨w, j, hpk, -, -, -⟩ := text_peek_spec (p := p) fits
  exact ⟨_, _, hpk, rfl, fun b hb => ⟨lt_of_head hb, rfl⟩⟩

theorem fix_ok (p : Parser) (e : error.Error) : ∃ e', Parser.fix p e = ok e' := by
  unfold Parser.fix Parser.is_value
  cases p.store <;> simp only [bind_ok] <;> split <;> simp [error.Error.at]

theorem failed_in_array_total {p : Parser} (fits : Fits p.src) (e : error.Error) :
    ∃ e' q, Parser.failed_in_array p e = ok (e', q) ∧ q.src = p.src := by
  unfold Parser.failed_in_array
  cases hs : p.store with
  | Tree t =>
    simp only [Parser.is_value, hs, bind_ok, ite_true]
    exact ⟨_, _, rfl, rfl⟩
  | Text sc P =>
    simp only [Parser.is_value, hs, bind_ok, Bool.false_eq_true, ite_false, Parser.peek,
      Parser.tree_ref]
    obtain ⟨o, q, hpk, hqs, hq⟩ := text_peek_total fits
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    cases o with
    | none =>
      simp only [bind_ok]
      obtain ⟨e', he⟩ := fix_ok q e
      rw [he, bind_ok]
      exact ⟨_, _, rfl, hqs⟩
    | some b =>
      obtain ⟨hlt, hqe⟩ := hq b rfl
      have fq : Fits q.src := by rw [hqs]; exact fits
      obtain ⟨k, hk, -⟩ := succ_ok fq (a := q.pos) (by omega)
      simp only
      split
      · rw [hk, bind_ok]; simp only [bind_ok]
        obtain ⟨e', he⟩ := fix_ok { q with pos := k } e
        rw [he, bind_ok]
        exact ⟨_, _, rfl, hqs⟩
      · rw [hk, bind_ok]
        have hsq : q.store = .Text sc P := by rw [hqe]; exact hs
        simp only [Parser.peek, Parser.tree_ref, hsq, bind_ok]
        obtain ⟨o2, q2, hpk2, hqs2, -⟩ := text_peek_total (p := { q with pos := k, store := .Text sc P }) fq
        rw [hpk2, bind_ok]
        simp only [uncurry_apply_pair, bind_ok]
        obtain ⟨e', he⟩ := fix_ok q2 e
        rw [he, bind_ok]
        exact ⟨_, _, rfl, by rw [hqs2]; exact hqs⟩
      · simp only [bind_ok]
        obtain ⟨e', he⟩ := fix_ok q e
        rw [he, bind_ok]
        exact ⟨_, _, rfl, hqs⟩

theorem failed_in_object_total {p : Parser} (fits : Fits p.src) (e : error.Error) :
    ∃ e' q, Parser.failed_in_object p e = ok (e', q) ∧ q.src = p.src := by
  unfold Parser.failed_in_object
  cases hs : p.store with
  | Tree t =>
    simp only [Parser.is_value, hs, bind_ok, ite_true]
    exact ⟨_, _, rfl, rfl⟩
  | Text sc P =>
    simp only [Parser.is_value, hs, bind_ok, Bool.false_eq_true, ite_false, Parser.peek,
      Parser.tree_ref]
    obtain ⟨o, q, hpk, hqs, hq⟩ := text_peek_total fits
    rw [hpk, bind_ok]
    simp only [uncurry_apply_pair]
    have fq : Fits q.src := by rw [hqs]; exact fits
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok, Bool.false_eq_true,
        ite_false]
      obtain ⟨e', he⟩ := fix_ok q e
      rw [he, bind_ok]
      exact ⟨_, _, rfl, hqs⟩
    | some b =>
      obtain ⟨hlt, -⟩ := hq b rfl
      obtain ⟨k, hk, -⟩ := succ_ok fq (a := q.pos) (by omega)
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU8,
        core.cmp.impls.PartialEqU8.eq, liftFun2, bind_ok]
      split
      · rw [hk, bind_ok]; simp only [bind_ok]
        obtain ⟨e', he⟩ := fix_ok { q with pos := k } e
        rw [he, bind_ok]
        exact ⟨_, _, rfl, hqs⟩
      · simp only [bind_ok]
        obtain ⟨e', he⟩ := fix_ok q e
        rw [he, bind_ok]
        exact ⟨_, _, rfl, hqs⟩

/-- `unwind` answers from any sound frames, on the same source. -/
theorem unwind_total {p : Parser} (fits : Fits p.src) {fr : Frames} (hinv : stack.Inv fr)
    (e : error.Error) : ∃ r, value.decode.unwind p fr e = ok r ∧ r.2.1.src = p.src := by
  unfold value.decode.unwind value.decode.unwind_loop
  have H := loop_total
    (fun (x : Frames × Parser × error.Message × error.Category × Option Std.Usize × Std.Usize ×
        Std.Usize × Option Std.Usize × Option Str) =>
      value.decode.unwind_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)
    (fun x => x.1.depth.val)
    (fun x => x.2.1.src = p.src ∧ stack.Inv x.1)
    (fun z => z.1 = p.src) ?_
    (fr, p, e.inner.message, e.inner.category, e.inner.offset, e.inner.line, e.inner.column,
      e.inner.index, e.inner.repeated_key) ⟨rfl, hinv⟩
  · obtain ⟨z, hz, hq⟩ := H
    rw [show (loop (fun x => match x with
      | (frames1, parser1, m1, c1, o3, i2, i3, o4, o5) =>
        value.decode.unwind_loop.body frames1 parser1 m1 c1 o3 i2 i3 o4 o5)
      (fr, p, e.inner.message, e.inner.category, e.inner.offset, e.inner.line, e.inner.column,
        e.inner.index, e.inner.repeated_key)) = ok z from hz, bind_ok]
    exact ⟨_, rfl, hq⟩
  · rintro ⟨fr1, p1, m, c, o, i, i1, o1, o2⟩ ⟨hsrc, hinv1⟩
    simp only at hsrc hinv1
    obtain ⟨⟨f, fr2⟩, hpop, i1', hf, -, hd⟩ := stack.spec_exists (stack.pop_spec _ hinv1)
    simp only at i1' hf hd
    have fits1 : Fits p1.src := by rw [hsrc]; exact fits
    unfold value.decode.unwind_loop.body
    rw [hpop, bind_ok]
    simp only [uncurry_apply_pair]
    cases f with
    | none =>
      refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
      cases hz; exact hsrc
    | some g =>
      have hpos : 0 < fr1.depth.val := by
        have := stack.depth_spec _ hinv1
        cases hl : stack.toList fr1 with
        | nil => rw [hl] at hf; cases hf
        | cons a l => rw [hl] at this; simp at this; omega
      cases g with
      | Array _ _ =>
        obtain ⟨e', q, hfa, hqs⟩ := failed_in_array_total fits1 ⟨⟨m, c, o, i, i1, o1, o2⟩⟩
        simp only
        rw [hfa, bind_ok]
        refine ⟨_, rfl, fun y hy => ?_, fun z hz => by cases hz⟩
        cases hy
        exact ⟨⟨hqs.trans hsrc, i1'⟩, by simp only; omega⟩
      | Object _ _ _ _ _ _ _ =>
        obtain ⟨e', q, hfa, hqs⟩ := failed_in_object_total fits1 ⟨⟨m, c, o, i, i1, o1, o2⟩⟩
        simp only
        rw [hfa, bind_ok]
        refine ⟨_, rfl, fun y hy => ?_, fun z hz => by cases hz⟩
        cases hy
        exact ⟨⟨hqs.trans hsrc, i1'⟩, by simp only; omega⟩

/-! ## The decoder, on any text -/

theorem restore_open_total (q : Parser) (m : Std.Usize × Std.Usize) :
    ∃ r, value.decode.restore q m false = ok r ∧ r.2.src = q.src := by
  unfold value.decode.restore read.Parser.pools
  cases hs : q.store with
  | Text sc P =>
    simp only [bind_ok, uncurry_apply_pair]
    unfold value.decode.Pools.restore
    simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, bind_ok, alloc.vec.Vec.truncate]
    obtain ⟨e, v⟩ := m
    try simp only [uncurry_apply_pair, bind_ok]
    exact ⟨_, rfl, rfl⟩
  | Tree t =>
    simp only [error.Error.custom, bind_ok, uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rfl

theorem restore_closed_ok {q : Parser} {sc P} (hst : q.store = .Text sc P) :
    value.decode.restore q (alloc.vec.Vec.len P.entries, alloc.vec.Vec.len P.values) true =
      ok (.Ok (), q) := by
  unfold value.decode.restore
  rw [pools_eq hst, bind_ok]
  simp only [uncurry_apply_pair]
  unfold value.decode.Pools.restore
  simp only [uncurry_apply_pair, ite_true, Pair.Insts.CoreCmpPartialEqPair.eq, bind_ok]
  simp only [core.cmp.PartialEqUsize, liftFun2, core.cmp.impls.PartialEqUsize.eq, decide_true,
    ite_true, bind_ok, alloc.vec.Vec.truncate]
  simp only [len_val, List.take_length, alloc.vec.Vec.val_from]
  rw [with_store_self hst]

/-- `decode_floats` answers on any text, from a ready parser with room in its pools. -/
theorem decode_floats_total (hFF : FloatsFinite) {p : Parser} (hr : Ready p)
    (hrd : 0 < p.remaining_depth.val) (hrd' : p.remaining_depth.val ≤ 128)
    (hroom : ∀ sc P, p.store = .Text sc P →
      P.values.val.length + P.entries.val.length + p.src.val.length + 1 ≤ Usize.max)
    {fl0 : Slice (Std.Usize × F64)} (hfl : fl0.val = []) :
    ∃ x, value.decode.decode_floats p fl0 = ok x ∧ x.2.1.src = p.src := by
  obtain ⟨sc, P, hst⟩ := hr.2.2.2.1
  unfold value.decode.decode_floats
  rw [tree_text ⟨sc, P, hst⟩, bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨r, p1, fl1⟩, hs, hsrc1, hfl1, hrd1⟩ := start_total p hr fl0 hfl hFF hrd
  simp only at hsrc1 hfl1 hrd1
  rw [hs, bind_ok]
  simp only [uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [branch_err, bind_ok, residual_error]
    exact ⟨_, rfl, hsrc1⟩
  | Ok st =>
    simp only [branch_ok, bind_ok]
    obtain ⟨hsrc1', hpl1, hpools1, -, hout⟩ := start_sound hr hfl hs
    have hpools1' : p1.poolsOf = some P := by rw [hpools1]; simp [Parser.poolsOf, hst]
    obtain ⟨sc1, hst1⟩ := store_of_pools hpools1'
    have hrdS := hrd1 st rfl
    cases st with
    | Scalar item => exact ⟨_, rfl, hsrc1⟩
    | Open frame =>
      obtain ⟨w, b, hsp, -, sc', P', hst', hcase⟩ := hout
      have hPP : P = P' := by rw [hst] at hst'; cases hst'; rfl
      subst hPP
      obtain ⟨hrdA, hrdB⟩ := hrdS
      simp only
      have hrl : p1.remaining_depth.val ≤ stack.RECURSION_LIMIT.val := by rw [fb_rl]; simp; omega
      obtain ⟨t, ht, htv⟩ := ok_of_spec (U16.sub_spec (x := stack.RECURSION_LIMIT)
        (y := p1.remaining_depth) hrl)
      unfold read.Parser.open_depth
      rw [ht, bind_ok]
      have htv' : t.val = 128 - p1.remaining_depth.val := by rw [htv.1, fb_rl]; simp
      obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (U16.sub_spec (x := t) (y := 1#u16) (by simp; omega))
      rw [hb0, bind_ok]
      have hb0v' : b0.val = 127 - p1.remaining_depth.val := by rw [hb0v.1]; simp; omega
      rw [pool_lens_spec hst1, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      obtain ⟨f0, hf0, i0, l0, d0⟩ := stack.spec_exists (stack.default_spec (T := value.decode.Building)
        (INLINE := 16#usize))
      rw [hf0, bind_ok]
      obtain ⟨f1, hpush, i1, l1, d1⟩ := stack.spec_exists (stack.push_spec _ frame i0 (by omega))
      rw [hpush, bind_ok]
      have hle1 : p1.pos.val ≤ p1.src.val.length := by rw [hsrc1']; exact hsp.le hr.2.2.1
      have hr1 : Ready p1 := ⟨by rw [hsrc1']; exact hr.1, by rw [hsrc1']; exact hr.2.1, hle1, hpl1⟩
      have hI : TI p.src b0 P.values.val P.entries.val p1 f1 := by
        refine ⟨hsrc1', hr1, hrdB, by rw [d1, d0, hb0v']; omega, i1, frame, [], sc1, P, hst1,
          by rw [l1, l0]; rfl, ?_, ?_, by omega⟩
        · rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
        · refine ⟨P.values.val, P.entries.val, [], [], ⟨rfl, rfl⟩, by simp, by simp, ?_,
            fun g hg => by cases hg⟩
          rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact ⟨len_val _, rfl⟩
          · exact ⟨len_val _, rfl, rfl, List.Pairwise.nil, (fun _ h => by cases h),
              (fun m hm => by cases hm), fun k hk => by cases hk⟩
      have hc0 : P.values.val.length + P.entries.val.length + p.src.val.length + 1 ≤ Usize.max :=
        hroom sc P hst
      obtain ⟨⟨built, p4, f2, fl2⟩, hz, hq4, hinv4, hfl4, hok4⟩ :=
        build_total (floats := fl1) hFF (by rw [hfl1]; exact hfl) hc0 p.skip_key hI
      have hb : value.decode.build p1 f1 (b0, p.skip_key) fl1 = ok (built, p4, f2, fl2) := by
        unfold value.decode.build; exact hz
      rw [hb, bind_ok]
      simp only [uncurry_apply_pair]
      have fits4 : Fits p4.src := by rw [hq4]; exact hr.1
      cases built with
      | Ok v =>
        obtain ⟨sc4, P4, hst4, hv4, he4⟩ := hok4 v rfl
        have hP : P4 = P := pools_ext he4 hv4
        subst hP
        simp only [core.result.Result.is_ok, bind_ok]
        rw [restore_closed_ok hst4, bind_ok]
        simp only [uncurry_apply_pair, branch_ok, bind_ok]
        refine ⟨_, rfl, ?_⟩
        exact hq4
      | Err e =>
        simp only [core.result.Result.is_ok, bind_ok]
        obtain ⟨⟨r2, p5⟩, hres, hsrc5⟩ := restore_open_total p4
          (alloc.vec.Vec.len P.entries, alloc.vec.Vec.len P.values)
        simp only at hsrc5 hq4 hinv4
        rw [hres, bind_ok]
        simp only [uncurry_apply_pair]
        cases r2 with
        | Err e2 =>
          simp only [branch_err, bind_ok, residual_error]
          refine ⟨_, rfl, ?_⟩
          exact hsrc5.trans hq4
        | Ok u =>
          simp only [branch_ok, bind_ok]
          obtain ⟨⟨e1, p6, f3⟩, hun, hsrc6⟩ := unwind_total (p := p5) (by rw [hsrc5]; exact fits4) hinv4 e
          simp only at hsrc6
          rw [hun, bind_ok]
          simp only [uncurry_apply_pair]
          refine ⟨_, rfl, ?_⟩
          exact hsrc6.trans (hsrc5.trans hq4)

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- `finish` answers on any parser over a text that fits. -/
theorem finish_total {p : Parser} (fits : Fits p.src) : ∃ x, Parser.finish p = ok x := by
  unfold Parser.finish Parser.is_value
  cases hs : p.store with
  | Tree t => simp only [bind_ok, ite_true]; exact ⟨_, rfl⟩
  | Text sc P =>
    simp only [bind_ok, Bool.false_eq_true, ite_false]
    obtain ⟨o, q, hpk, hqs, hq⟩ := text_peek_total fits
    rw [hpk, bind_ok]
    cases o with
    | none => simp only [uncurry_apply_pair]; exact ⟨_, rfl⟩
    | some b =>
      obtain ⟨hlt, -⟩ := hq b rfl
      obtain ⟨e, he⟩ := peek_error_ok (p := q) (by rw [hqs]; exact fits) (by omega)
        .TrailingCharacters
      simp only [uncurry_apply_pair, he, bind_ok]
      exact ⟨_, rfl⟩

/-- **Totality of `from_slice::<Value>`.** On any bytes that fit, `from_slice::<Value>` answers:
it never panics and never runs on. -/
theorem value_from_slice_total (hFF : FloatsFinite) {bytes : Slice Std.U8} (fits : Fits bytes) :
    ∃ r, from_slice value.Value.Insts.JsonDeDecode bytes = ok r := by
  unfold from_slice core.str.converts.from_utf8
  split
  · rename_i hval
    have hv : utf8.Valid bytes.val := ByteArray.validateUTF8_eq_true_iff.mp hval
    rw [bind_ok]
    simp only
    unfold from_str
    rw [show value.Value.Insts.JsonDeDecode.decode_text_whole = fun _ => ok none from rfl, bind_ok]
    simp only
    unfold parse_str
    simp only [read.Parser.new, alloc.string.String.new, value.decode.Pools.new, bind_ok]
    generalize hp0 : ({ src := bytes, pos := 0#usize, remaining_depth := stack.RECURSION_LIMIT, content := false, skip_key := read.SkipKey.None, strict := false, store := read.Store.Text "" { entries := alloc.vec.Vec.new (String × value.Value), values := alloc.vec.Vec.new value.Value }, ignored := none } : Parser) = p0
    have hr0 : Ready p0 := by subst hp0; exact ⟨fits, hv, by simp, ⟨_, _, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨⟨r, q, fl⟩, hdf, hsrc⟩ := decode_floats_total hFF hr0 (by subst hp0; simp [fb_rl])
      (by subst hp0; simp [fb_rl])
      (fun sc P hst => by
        subst hp0
        simp only [read.Store.Text.injEq] at hst
        obtain ⟨-, rfl⟩ := hst
        have := fits; unfold Fits at this
        simp [alloc.vec.Vec.new]; omega)
      (fl0 := Array.to_slice (Std.Array.empty (Std.Usize × F64))) (by simp [Array.to_slice, Std.Array.empty])
    simp only at hsrc
    have hdec : value.Value.Insts.JsonDeDecode.decode p0 = ok (r, q) := by
      unfold value.Value.Insts.JsonDeDecode.decode value.decode.decode_value
      simp only [lift, bind_ok]
      rw [hdf, bind_ok]
      rfl
    unfold decode_whole
    simp only [hdec, bind_ok, uncurry_apply_pair]
    have fq : Fits q.src := by rw [hsrc, ← hp0]; exact fits
    cases r with
    | Ok x =>
      obtain ⟨⟨r1, q1⟩, hfin⟩ := finish_total fq
      simp only [branch_ok, bind_ok, hfin, uncurry_apply_pair, read.Parser.release]
      cases r1 with
      | Ok u => simp only [branch_ok, bind_ok]; exact ⟨_, rfl⟩
      | Err e =>
        simp only [branch_err, bind_ok, residual_error, error.Error.locate, core.str.Str.as_bytes]
        exact ⟨_, rfl⟩
    | Err e =>
      simp only [branch_err, bind_ok, residual_error, read.Parser.release, error.Error.locate,
        core.str.Str.as_bytes]
      exact ⟨_, rfl⟩
  · rw [bind_ok]
    simp only [core.str.error.Utf8Error.valid_up_to, bind_ok]
    have hle : validPrefix bytes.val ≤ bytes.val.length := by
      unfold validPrefix
      cases h : (List.range (bytes.val.length + 1)).reverse.find? _ with
      | none => simp
      | some k =>
        have := List.mem_of_find?_eq_some h
        simp only [List.mem_reverse, List.mem_range] at this
        simp only [Option.getD_some]; omega
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (Usize.add_spec (x := Usize.ofNatCore (validPrefix bytes.val) (by
      have := bytes.property
      have := Usize.cMax_bound
      scalar_tac)) (y := 1#usize) (by unfold Fits at fits; simp; omega))
    rw [hi1, bind_ok]
    obtain ⟨e, he⟩ := syntax_ok .InvalidUnicodeCodePoint i1
    rw [he, bind_ok]
    simp only [error.Error.locate, bind_ok]
    exact ⟨_, rfl⟩

end json.read

namespace json
open rfc8259

/-- **Refusals.** RFC 8259 §2, §4, §6, §8.1 and §9: on bytes that fit and that are not UTF-8, not a
JSON text, nest deeper than `DEPTH_MAX`, repeat a name in an object or hold a number the decoder
refuses, `from_slice::<Value>` answers `Err`: it never panics and never runs on. -/
theorem value_from_slice_refuses (hFF : read.FloatsFinite) {bytes : Slice Std.U8} (fits : scan.Fits bytes)
    (h : ¬ (utf8.Valid bytes.val ∧ ∃ j, read.Document bytes.val j ∧ Within 127 j ∧ Decodable j)) :
    ∃ e, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Err e) := by
  obtain ⟨r, hr⟩ := read.value_from_slice_total hFF fits
  cases r with
  | Ok x => exact absurd ((value_from_slice_iff fits).mp ⟨x, hr⟩) h
  | Err e => exact ⟨e, hr⟩

/-- **`from_slice::<Value>` on any bytes.** On bytes that fit, `from_slice::<Value>` answers
`Ok` with the text's value exactly on UTF-8 bytes that are a JSON text whose value nests within
`DEPTH_MAX`, repeats no name in an object and holds only numbers the decoder takes, and `Err` on
all other bytes. -/
theorem value_from_slice_answers (hFF : read.FloatsFinite) {bytes : Slice Std.U8} (fits : scan.Fits bytes) :
    ((∃ x, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x)) ∧
        utf8.Valid bytes.val ∧ ∃ j, read.Document bytes.val j ∧ Within 127 j ∧ Decodable j) ∨
      ((∃ e, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Err e)) ∧
        ¬ (utf8.Valid bytes.val ∧ ∃ j, read.Document bytes.val j ∧ Within 127 j ∧ Decodable j)) := by
  by_cases h : utf8.Valid bytes.val ∧ ∃ j, read.Document bytes.val j ∧ Within 127 j ∧ Decodable j
  · exact .inl ⟨(value_from_slice_iff fits).mpr h, h⟩
  · exact .inr ⟨value_from_slice_refuses hFF fits h, h⟩

end json
