/-
Totality of one pass of the `Value` build loop on any text: the invariant `TI` every pass
starts from, and what `TQ` says of the loop's answer.
-/
module
public import Json.Proofs.TotalPools
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- `text_next_key` answers on any text, on the same source. -/
theorem next_key_total {p : Parser} (fits : Fits p.src) (hv : utf8.Valid p.src.val)
    (hi : p.pos.val ≤ p.src.val.length) {sc P} (hst : p.store = .Text sc P) (first : Bool) :
    ∃ r q f', Parser.text_next_key p first = ok (r, q, f') ∧ q.src = p.src ∧
      q.remaining_depth = p.remaining_depth := by
  obtain ⟨j, hpk, hadv⟩ := peek_adv fits hi
  unfold Parser.text_next_key
  simp only [hpk, bind_ok, uncurry_apply_pair]
  have hstj : ({ p with pos := j } : Parser).store = .Text sc P := hst
  cases hh : (scan.rest p.src j).head? with
  | none =>
    obtain ⟨e, he⟩ := peek_err_at fits hadv .EofWhileParsingObject
    simp only [he, bind_ok]
    exact ⟨_, _, _, rfl, rfl, rfl⟩
  | some b =>
    have hlt := lt_of_head hh
    have hrj : scan.rest p.src j = b :: (scan.rest p.src j).tail := by
      cases h2 : scan.rest p.src j with
      | nil => rw [h2] at hh; cases hh
      | cons b' r' => rw [h2] at hh; simp at hh; subst hh; rfl
    try simp only [uncurry_apply_pair]
    split
    · exact ⟨_, _, _, rfl, rfl, rfl⟩
    · rw [fb_massert (by by_cases hb' : b = 34#u8 <;> simp [hb']), bind_ok]
      split
      · split
        · obtain ⟨e, he⟩ := peek_err_at fits hadv .KeyMustBeAString
          simp only [he, bind_ok]
          exact ⟨_, _, _, rfl, rfl, rfl⟩
        · rename_i hq
          have hq : b = 0x22#u8 := UScalar.eq_of_val_eq (by simpa using hq)
          subst hq
          obtain ⟨⟨r0, q⟩, hts, sc', hq⟩ := text_string_total { p with pos := j } fits hv hstj
            (r := (scan.rest p.src j).tail) (by exact hrj)
          simp only at hq
          rw [hts, bind_ok]
          try simp only [uncurry_apply_pair]
          cases r0 with
          | Err er =>
            rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
            exact ⟨_, _, _, rfl, by rw [hq], by rw [hq]⟩
          | Ok cow =>
            rw [branch_ok, bind_ok]
            exact ⟨_, _, _, rfl, by rw [hq], by rw [hq]⟩
      · split
        · obtain ⟨k, hk, hadv1⟩ := adv_one (p := { p with pos := j }) fits hh
          simp only [hk, bind_ok]
          obtain ⟨m, hpk2, hadv2⟩ := peek_adv (p := { p with pos := k }) fits hadv1.2.2
          simp only [hpk2, bind_ok, uncurry_apply_pair]
          simp only [with_pos_pos] at hadv2 ⊢
          have hA := hadv.trans (hadv1.trans hadv2)
          cases hh2 : (scan.rest p.src m).head? with
          | none =>
            obtain ⟨e, he⟩ := peek_err_at fits hA .EofWhileParsingValue
            simp only [he, bind_ok]
            exact ⟨_, _, _, rfl, rfl, rfl⟩
          | some c =>
            have hrm : scan.rest p.src m = c :: (scan.rest p.src m).tail := by
              cases h2 : scan.rest p.src m with
              | nil => rw [h2] at hh2; cases hh2
              | cons b' r' => rw [h2] at hh2; simp at hh2; subst hh2; rfl
            try simp only [uncurry_apply_pair]
            split
            · rw [fb_massert trivial, bind_ok]
              have hstm : ({ p with pos := m } : Parser).store = .Text sc P := hst
              obtain ⟨⟨r0, q⟩, hts, sc', hq⟩ := text_string_total { p with pos := m } fits hv hstm
                (r := (scan.rest p.src m).tail) (by exact hrm)
              simp only at hq
              rw [hts, bind_ok]
              try simp only [uncurry_apply_pair]
              cases r0 with
              | Err er =>
                rw [branch_err, bind_ok]; simp only [residual_error, bind_ok]
                exact ⟨_, _, _, rfl, by rw [hq], by rw [hq]⟩
              | Ok cow =>
                rw [branch_ok, bind_ok]
                exact ⟨_, _, _, rfl, by rw [hq], by rw [hq]⟩
            · obtain ⟨e, he⟩ := peek_err_at fits hA .TrailingComma
              simp only [he, bind_ok]
              exact ⟨_, _, _, rfl, rfl, rfl⟩
            · obtain ⟨e, he⟩ := peek_err_at fits hA .KeyMustBeAString
              simp only [he, bind_ok]
              exact ⟨_, _, _, rfl, rfl, rfl⟩
        · obtain ⟨e, he⟩ := peek_err_at fits hadv .ExpectedObjectCommaOrEnd
          simp only [he, bind_ok]
          exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- `next_member`, with no key to skip, answers on any text, on the same source. -/
theorem next_member_total {p : Parser} (hr : Ready p) {sc P} (hst : p.store = .Text sc P)
    (first skipped : Bool) :
    ∃ r q f' s', value.decode.next_member p first .None skipped = ok (r, q, f', s') ∧
      q.src = p.src ∧ q.remaining_depth = p.remaining_depth := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  unfold value.decode.next_member value.decode.next_member_loop
  rw [loop_unfold]
  unfold value.decode.next_member_loop.body
  dsimp only
  obtain ⟨r0, q, f', hk, hq, hqrd⟩ := next_key_total fits hv hi hst first
  rw [hk, bind_ok]
  try simp only [uncurry_apply_pair]
  cases r0 with
  | Err e =>
    simp only [branch_err, bind_ok, residual_error]
    exact ⟨_, _, _, _, rfl, hq, hqrd⟩
  | Ok key =>
    simp only [branch_ok, bind_ok]
    cases key with
    | none => simp only [bind_ok]; exact ⟨_, _, _, _, rfl, hq, hqrd⟩
    | some k =>
      obtain ⟨-, -, hcase, -, -⟩ := text_next_key_ok fits hv hp hk
      have hql : q.pos.val ≤ p.src.val.length := by
        rcases hcase with ⟨h, -⟩ | ⟨-, k', sep, cs, d, hk', -, -, -, hsp⟩
        · cases h
        · exact hsp.le hi
      simp only [read.SkipKey.is_none, ite_true, bind_ok]
      obtain ⟨r1, q2, hc, hadv⟩ := colon_total (p := q) (by rw [hq]; exact fits) (by rw [hq]; exact hql)
      rw [hc, bind_ok]
      try simp only [uncurry_apply_pair]
      cases r1 with
      | Ok u =>
        simp only [branch_ok, bind_ok]
        exact ⟨_, _, _, _, rfl, by rw [hadv.src, hq], by
          have e := congrArg Parser.remaining_depth hadv.1; simp only at e; rw [e, hqrd]⟩
      | Err e =>
        simp only [branch_err, bind_ok, residual_error]
        exact ⟨_, _, _, _, rfl, by rw [hadv.src, hq], by
          have e := congrArg Parser.remaining_depth hadv.1; simp only at e; rw [e, hqrd]⟩

/-! ## One pass, by the innermost frame and what the reader answered -/

/-- How `last_mut`'s write-back keeps the frames below the innermost. -/
def BackOK (back : Option value.decode.Building → Frames) (rest : List value.decode.Building)
    (d : Std.U16) : Prop :=
  ∀ y, stack.Inv (back (some y)) ∧ stack.toList (back (some y)) = (y :: rest).reverse ∧
    (back (some y)).depth = d

theorem last_total {fr : Frames} (hinv : stack.Inv fr) {F : value.decode.Building}
    {rest : List value.decode.Building} (hl : stack.toList fr = (F :: rest).reverse) :
    ∃ back, stack.Stack.last_mut fr = ok (some F, back) ∧ BackOK back rest fr.depth := by
  obtain ⟨⟨o, back⟩, hlm, ho, hback⟩ := stack.spec_exists (stack.last_mut_spec fr hinv)
  rw [toList_rev hl] at ho
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at ho
  subst ho
  refine ⟨back, hlm, fun y => ?_⟩
  obtain ⟨i1, i2, i3⟩ := hback y
  refine ⟨i1, ?_, i3⟩
  rw [i2, toList_rev hl]; simp

theorem tb_arr {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize}
    {rest : List value.decode.Building} {floats : Slice (Std.Usize × F64)} {base : Std.U16}
    {skip : read.SkipKey} (hinv : stack.Inv fr) (hl : stack.toList fr = (.Array f st :: rest).reverse)
    (hpos : fr.depth > 0#u16) {r q f'} (hne : Parser.text_next_element p f = ok (r, q, f')) :
    ∃ back, BackOK back rest fr.depth ∧ bodyL base skip floats p fr = (match r with
      | .Ok true => startE base p.pos floats q back (.Array f' st)
      | .Ok false => closeE base p.pos floats q back (.Array f' st)
      | .Err e => ok (done (.Err e, q, back (some (.Array f' st)), floats))) := by
  obtain ⟨back, hlm, hback⟩ := last_total hinv hl
  refine ⟨back, hback, ?_⟩
  unfold bodyL value.decode.build_loop.body
  rw [struct_eta]
  simp only [read.Parser.position, bind_ok, stack.depth_getter]
  rw [fb_massert hpos, bind_ok, hlm, bind_ok]
  simp only [uncurry_apply_pair]
  simp only [hne, bind_ok]
  cases r with
  | Err e =>
    simp only [uncurry_apply_pair, branch_err, bind_ok, residual_error]
  | Ok b =>
    cases b with
    | true =>
      simp only [uncurry_apply_pair, branch_ok, bind_ok, ite_true]
      unfold startE
      simp only [read.Parser.position, bind_ok, stack.depth_getter]
      rfl
    | false =>
      simp only [uncurry_apply_pair, branch_ok, bind_ok, Bool.false_eq_true, ite_false]
      unfold closeE
      simp only [read.Parser.position, bind_ok, stack.depth_getter]
      rfl

/-- The object frame's pass up to its reader's answer. -/
theorem tb_obj {p : Parser} {fr : Frames} {f sk : Bool} {slot st : Std.Usize}
    {large : Option (map.Map String value.Value)}
    {rest : List value.decode.Building} {floats : Slice (Std.Usize × F64)} {base : Std.U16}
    {skip : read.SkipKey} (hinv : stack.Inv fr)
    (hl : stack.toList fr = (.Object f false sk none slot st large :: rest).reverse)
    (hpos : fr.depth > 0#u16) {r q f' sk'}
    (hne : value.decode.next_member p f .None sk = ok (r, q, f', sk')) :
    ∃ back, BackOK back rest fr.depth ∧
      (∀ e, r = .Err e → bodyL base skip floats p fr =
        ok (done (.Err e, q, back (some (.Object f' false sk' none slot st large)), floats))) ∧
      (r = .Ok none → bodyL base skip floats p fr =
        closeE base p.pos floats q back (.Object f' false sk' none slot st large)) ∧
      (∀ named s2 o, r = .Ok (some named) →
        alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString named = ok s2 →
        value.decode.slot_of q st large s2 = ok (.Ok o, q) →
        (o = none → ∃ e, bodyL base skip floats p fr =
          ok (done (.Err e, q, back (some (.Object f' false sk' none slot st large)), floats))) ∧
        (∀ place s3, o = some place →
          alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString named = ok s3 →
          bodyL base skip floats p fr =
            startE base p.pos floats q back (.Object f' false sk' (some s3) place st large))) := by
  obtain ⟨back, hlm, hback⟩ := last_total hinv hl
  refine ⟨back, hback, ?_, ?_, ?_⟩
  · rintro e rfl
    unfold bodyL value.decode.build_loop.body
    rw [struct_eta]
    simp only [read.Parser.position, bind_ok, stack.depth_getter]
    rw [fb_massert hpos, bind_ok, hlm, bind_ok]
    simp only [uncurry_apply_pair]
    rw [fb_massert (show core.option.Option.is_none (none : Option String) = true from rfl), bind_ok]
    simp only [Bool.false_eq_true, ite_false, bind_ok]
    rw [hne, bind_ok]
    simp only [uncurry_apply_pair, branch_err, bind_ok, residual_error]
  · rintro rfl
    unfold bodyL value.decode.build_loop.body
    rw [struct_eta]
    simp only [read.Parser.position, bind_ok, stack.depth_getter]
    rw [fb_massert hpos, bind_ok, hlm, bind_ok]
    simp only [uncurry_apply_pair]
    rw [fb_massert (show core.option.Option.is_none (none : Option String) = true from rfl), bind_ok]
    simp only [Bool.false_eq_true, ite_false, bind_ok]
    rw [hne, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok, core.option.Option.is_some,
      Bool.false_eq_true, ite_false]
    unfold closeE
    simp only [read.Parser.position, bind_ok, stack.depth_getter]
    rfl
  · rintro named s2 o rfl hder hso
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨error.Error.blank .Data, ?_⟩
      unfold bodyL value.decode.build_loop.body
      rw [struct_eta]
      simp only [read.Parser.position, bind_ok, stack.depth_getter]
      rw [fb_massert hpos, bind_ok, hlm, bind_ok]
      simp only [uncurry_apply_pair]
      rw [fb_massert (show core.option.Option.is_none (none : Option String) = true from rfl), bind_ok]
      simp only [Bool.false_eq_true, ite_false, bind_ok]
      rw [hne, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      rw [fb_as_deref, bind_ok, hder, bind_ok, hso, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok, error.Error.duplicate_field]
    · rintro place s3 rfl hown
      unfold bodyL value.decode.build_loop.body
      rw [struct_eta]
      simp only [read.Parser.position, bind_ok, stack.depth_getter]
      rw [fb_massert hpos, bind_ok, hlm, bind_ok]
      simp only [uncurry_apply_pair]
      rw [fb_massert (show core.option.Option.is_none (none : Option String) = true from rfl), bind_ok]
      simp only [Bool.false_eq_true, ite_false, bind_ok]
      rw [hne, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      rw [fb_as_deref, bind_ok, hder, bind_ok, hso, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      rw [hown, bind_ok]
      simp only [core.option.Option.is_some, ite_true]
      unfold startE
      simp only [read.Parser.position, bind_ok, stack.depth_getter]
      rfl

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## The build loop's invariant on any text -/

/-- The loop's state, from a parser and its frames. -/
abbrev toSt (p : Parser) (fr : Frames) (floats : Slice (Std.Usize × F64)) : LoopSt :=
  (p.src, p.pos, p.remaining_depth, p.content, p.skip_key, p.strict, p.store, p.ignored, fr, floats)

/-- What every pass of the build loop starts from, on any text: a ready parser on `src0`, its
depth matching the frames above `base`, and the frames' values and entries in the pools above
`V0` and `E0`, never more of them than octets read. -/
def TI (src0 : Str) (base : Std.U16) (V0 : List value.Value) (E0 : List Entry) (p : Parser)
    (fr : Frames) : Prop :=
  p.src = src0 ∧ Ready p ∧ 0 < p.remaining_depth.val ∧
    base.val + fr.depth.val + p.remaining_depth.val = 128 ∧ stack.Inv fr ∧
    ∃ F rest sc P, p.store = .Text sc P ∧ stack.toList fr = (F :: rest).reverse ∧ keyOf F = none ∧
      TPile V0 E0 (F :: rest) P.values.val P.entries.val ∧
      P.values.val.length + P.entries.val.length ≤ V0.length + E0.length + p.pos.val

/-- What the build loop answers on any text: the parser on `src0`, sound frames, the floats it
was given, and on a value the pools back at `V0` and `E0`. -/
def TQ (src0 : Str) (V0 : List value.Value) (E0 : List Entry) (floats : Slice (Std.Usize × F64))
    (z : LoopOut) : Prop :=
  z.2.1.src = src0 ∧ stack.Inv z.2.2.1 ∧ z.2.2.2 = floats ∧
    ∀ v, z.1 = .Ok v → ∃ sc P, z.2.1.store = .Text sc P ∧ P.values.val = V0 ∧ P.entries.val = E0

/-- What a step of the loop answers: a pass on from a later position, or what `TQ` says. -/
def TStep (src0 : Str) (base : Std.U16) (V0 : List value.Value) (E0 : List Entry)
    (floats : Slice (Std.Usize × F64)) (before : Std.Usize) (r : ControlFlow LoopSt LoopOut) : Prop :=
  (∀ y, r = cont y → ∃ p fr, y = toSt p fr floats ∧ TI src0 base V0 E0 p fr ∧ before.val < p.pos.val) ∧
    (∀ z, r = done z → TQ src0 V0 E0 floats z)

theorem plain_store {p : Parser} (h : p.Plain) (sc : Scratch) (P : value.decode.Pools) :
    ({ p with store := .Text sc P } : Parser).Plain :=
  ⟨⟨sc, P, rfl⟩, h.2.1, h.2.2.1, h.2.2.2⟩

theorem vec_len_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

/-- The value after a separator or a colon, on any text. -/
theorem startE_total {src0 : Str} {base : Std.U16} {V0 : List value.Value} {E0 : List Entry}
    (hFF : FloatsFinite) {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {q : Parser} (hr : Ready q) (hsrc : q.src = src0) (hrd : 0 < q.remaining_depth.val)
    {sc P} (hst : q.store = .Text sc P) {back : Option value.decode.Building → Frames}
    {F : value.decode.Building} {rest : List value.decode.Building} {d : Std.U16}
    (hback : BackOK back rest d) (hw : TWait F)
    (hpile : TPile V0 E0 (F :: rest) P.values.val P.entries.val)
    (hlv : base.val + d.val + q.remaining_depth.val = 128) {before : Std.Usize}
    (hbq : before.val ≤ q.pos.val)
    (hcap : P.values.val.length + P.entries.val.length ≤ V0.length + E0.length + before.val)
    (hc0 : V0.length + E0.length + src0.val.length + 1 ≤ Usize.max) :
    ∃ r, startE base before floats q back F = ok r ∧ TStep src0 base V0 E0 floats before r := by
  obtain ⟨⟨r1, q1, fl1⟩, hs, hsrc1, hfl1, hrd1⟩ := start_total q hr floats hfl hFF hrd
  simp only at hsrc1 hfl1 hrd1
  subst hfl1
  obtain ⟨hi1, hi2, hi3⟩ := hback F
  unfold startE
  rw [hs, bind_ok]
  simp only [uncurry_apply_pair]
  cases r1 with
  | Err e =>
    simp only [branch_err, bind_ok, residual_error]
    refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
    cases hz
    exact ⟨hsrc1.trans hsrc, hi1, rfl, fun v hv => by cases hv⟩
  | Ok s =>
    obtain ⟨hsrc', hpl, hpools, -, hout⟩ := start_sound hr hfl hs
    have hrdS := hrd1 s rfl
    simp only [branch_ok, bind_ok]
    obtain ⟨sc1, hst1⟩ : ∃ sc1, q1.store = .Text sc1 P := by
      have : q1.poolsOf = some P := by rw [hpools]; simp [Parser.poolsOf, hst]
      exact store_of_pools this
    have fits := hr.1
    cases s with
    | Scalar item =>
      obtain ⟨w, v, j, hsp, -, hv, -, -⟩ := hout
      have hlt : before.val < q1.pos.val := by
        have := hsp.2
        have := List.length_pos_iff.mpr hv.ne_nil
        simp only [List.length_append] at *
        omega
      have hle1 : q1.pos.val ≤ q1.src.val.length := by
        rw [hsrc']; exact hsp.le hr.2.2.1
      obtain ⟨frames', P', F', ha, hinv', hdep, hl', hkey', hpile', hcap'⟩ :=
        attach_step_total hst1 hi1 hi2 hpile (by have := hr.2.2.1; rw [← hsrc] at hc0; omega) hw item
      dsimp only
      rw [ha, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      rw [fb_gt (q := { q1 with store := .Text sc1 P' }) hlt]
      simp only [stack.depth_getter, bind_ok]
      have hrdq : q1.remaining_depth = q.remaining_depth := hrdS
      rw [fb_level (q := { q1 with store := .Text sc1 P' }) (d := frames'.depth)
        (by simp only; rw [hdep, hi3, hrdq]; exact hlv)]
      refine ⟨_, rfl, fun y hy => ?_, fun z hz => by cases hz⟩
      cases hy
      refine ⟨{ q1 with store := .Text sc1 P' }, frames', rfl, ⟨by simp only; rw [hsrc', hsrc],
        ⟨by simp only; rw [hsrc']; exact fits, by simp only; rw [hsrc']; exact hr.2.1, hle1,
          plain_store hpl sc1 P'⟩, by simp only; rw [hrdq]; exact hrd,
        by simp only; rw [hdep, hi3, hrdq]; exact hlv, hinv', F', rest, sc1, P', rfl, hl', hkey',
        hpile', by simp only; omega⟩, hlt⟩
    | Open frame =>
      obtain ⟨w, b, hsp, -, sc2, P2, hst2, hcase⟩ := hout
      have hPP : P = P2 := by
        rw [hst] at hst2; cases hst2; rfl
      subst hPP
      have hlt : before.val < q1.pos.val := by
        have := hsp.2
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hle1 : q1.pos.val ≤ q1.src.val.length := by
        rw [hsrc']; exact hsp.le hr.2.2.1
      obtain ⟨hrdA, hrdB⟩ := hrdS
      have hdl : (back (some F)).depth.val < 127 := by
        have := hi1.1; rw [hi3]; omega
      obtain ⟨fr2, hpush, j1, j2, j3⟩ := stack.spec_exists (stack.push_spec _ frame hi1 hdl)
      dsimp only
      rw [hpush, bind_ok]
      rw [fb_gt hlt]
      simp only [stack.depth_getter, bind_ok]
      have hlv2 : base.val + fr2.depth.val + q1.remaining_depth.val = 128 := by
        rw [j3, hi3]; omega
      rw [fb_level (q := q1) (d := fr2.depth) hlv2]
      refine ⟨_, rfl, fun y hy => ?_, fun z hz => by cases hz⟩
      cases hy
      refine ⟨q1, fr2, rfl, ⟨hsrc'.trans hsrc, ⟨by rw [hsrc']; exact fits,
        by rw [hsrc']; exact hr.2.1, hle1, hpl⟩, hrdB, hlv2, j1, frame, F :: rest, sc1, P, hst1,
        by rw [j2, hi2]; simp, ?_, ?_, by omega⟩, hlt⟩
      · rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
      · refine ⟨P.values.val, P.entries.val, [], [], hpile, by simp, by simp, ?_, fun g hg => ?_⟩
        · rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact ⟨vec_len_val _, rfl⟩
          · refine ⟨vec_len_val _, rfl, rfl, List.Pairwise.nil, (fun _ h => by cases h),
              (fun m hm => by cases hm), fun k hk => by cases hk⟩
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg; exact hw

theorem ready_move {q : Parser} (hr : Ready q) {j : Std.Usize} (hj : j.val ≤ q.src.val.length)
    (rd : Std.U16) (sc : Scratch) (P : value.decode.Pools) :
    Ready { q with pos := j, remaining_depth := rd, store := .Text sc P } :=
  ⟨hr.1, hr.2.1, hj, ⟨sc, P, rfl⟩, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩

/-- A closed container's value goes to the frame below, or is the answer. -/
theorem tailE_total {src0 : Str} {base : Std.U16} {V0 : List value.Value} {E0 : List Entry}
    {floats : Slice (Std.Usize × F64)} {q : Parser} (hr : Ready q) (hsrc : q.src = src0)
    (hrd : 0 < q.remaining_depth.val) {sc P} (hst : q.store = .Text sc P) {fr2 : Frames}
    {rest : List value.decode.Building} (hinv : stack.Inv fr2) (hl : stack.toList fr2 = rest.reverse)
    (hpile : TPile V0 E0 rest P.values.val P.entries.val) (hw : ∀ g ∈ rest.head?, TWait g)
    (hlv : base.val + fr2.depth.val + q.remaining_depth.val = 128) {before : Std.Usize}
    (hbq : before.val < q.pos.val)
    (hcap : P.values.val.length + P.entries.val.length ≤ V0.length + E0.length + before.val)
    (hc0 : V0.length + E0.length + src0.val.length + 1 ≤ Usize.max) (v : value.Value) :
    ∃ r, tailE base before floats q fr2 v = ok r ∧ TStep src0 base V0 E0 floats before r := by
  have hdl := stack.depth_spec fr2 hinv
  rw [hl, List.length_reverse] at hdl
  cases rest with
  | nil =>
    have h0 : fr2.depth = 0#u16 := UScalar.eq_of_val_eq (by simp at hdl; simp [← hdl])
    rw [fb_tail_outer h0 (by rw [h0] at hlv; simpa using hlv)]
    refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
    cases hz
    obtain ⟨h1, h2⟩ := hpile
    exact ⟨hsrc, hinv, rfl, fun _ _ => ⟨sc, P, hst, h1, h2⟩⟩
  | cons F rest' =>
    have h0 : fr2.depth ≠ 0#u16 := by
      intro h; rw [h] at hdl; simp at hdl
    obtain ⟨frames', P', F', ha, hinv', hdep, hl', hkey', hpile', hcap'⟩ :=
      attach_step_total hst hinv hl hpile (by have := hr.2.2.1; rw [hsrc] at this; omega)
        (hw F rfl) v
    unfold tailE
    rw [if_neg h0, ha, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok]
    rw [fb_gt (q := { q with store := .Text sc P' }) hbq, stack.depth_getter, bind_ok]
    rw [fb_level (q := { q with store := .Text sc P' }) (by rw [hdep]; simpa using hlv)]
    refine ⟨_, rfl, fun y hy => ?_, fun z hz => by cases hz⟩
    cases hy
    refine ⟨{ q with store := .Text sc P' }, frames', rfl, ⟨hsrc, ⟨hr.1, hr.2.1, hr.2.2.1,
      plain_store hr.2.2.2 sc P'⟩, hrd, by rw [hdep]; exact hlv, hinv', F', rest', sc, P', rfl, hl',
      hkey', hpile', by simp only; omega⟩, hbq⟩

/-- The innermost container closes, on any text. -/
theorem closeE_total {src0 : Str} {base : Std.U16} {V0 : List value.Value} {E0 : List Entry}
    {floats : Slice (Std.Usize × F64)} {q : Parser} (hr : Ready q) (hsrc : q.src = src0)
    (hrd : q.remaining_depth.val < 128) {sc P} (hst : q.store = .Text sc P)
    {back : Option value.decode.Building → Frames} {G : value.decode.Building}
    {rest : List value.decode.Building} {d : Std.U16} (hback : BackOK back rest d)
    (hpile : TPile V0 E0 (G :: rest) P.values.val P.entries.val)
    (hlv : base.val + d.val + q.remaining_depth.val = 128) {before : Std.Usize}
    (hbq : before.val ≤ q.pos.val)
    (hcap : P.values.val.length + P.entries.val.length ≤ V0.length + E0.length + before.val)
    (hc0 : V0.length + E0.length + src0.val.length + 1 ≤ Usize.max) :
    ∃ r, closeE base before floats q back G = ok r ∧ TStep src0 base V0 E0 floats before r := by
  obtain ⟨hi1, hi2, hi3⟩ := hback G
  obtain ⟨⟨o, frames2⟩, hpop, i1, ho, i2, i3⟩ := stack.spec_exists (stack.pop_spec _ hi1)
  rw [toList_rev hi2] at ho i2
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.dropLast_concat] at ho i2
  simp only at ho i2 i3
  subst ho
  have hd1 := stack.depth_spec _ hi1
  rw [hi2, List.length_reverse, List.length_cons, hi3] at hd1
  rw [hi3] at i3
  have fits := hr.1
  have hw : ∀ g ∈ rest.head?, TWait g := by
    obtain ⟨_, _, _, _, _, _, _, _, hw⟩ := hpile; exact hw
  unfold closeE
  rw [hpop, bind_ok]
  simp only [uncurry_apply_pair]
  rw [stack.depth_getter, bind_ok]
  try dsimp only
  cases G with
  | Array f st =>
    obtain ⟨r1, q1, hea, hadv, hrd1, hstrict⟩ := end_array_total fits hr.2.2.1 hrd
    obtain ⟨j1, rd1, rfl⟩ : ∃ j rd, q1 = { q with pos := j, remaining_depth := rd } := ⟨_, _, hadv.1⟩
    simp only at hrd1 hstrict
    simp only [hea, bind_ok, uncurry_apply_pair]
    cases r1 with
    | Err e =>
      simp only [branch_err, bind_ok, residual_error]
      refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
      cases hz
      exact ⟨hsrc, i1, rfl, fun v hv => by cases hv⟩
    | Ok u =>
      simp only [branch_ok, bind_ok]
      have hj1 := hstrict rfl
      have hst1 : ({ q with pos := j1, remaining_depth := rd1 } : Parser).store = .Text sc P := hst
      obtain ⟨v, P', hca, hpile', hcap'⟩ := close_arr_total hst1 hpile (decide (frames2.depth = 0#u16))
      rw [hca, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      exact tailE_total (q := { q with pos := j1, remaining_depth := rd1, store := .Text sc P' })
        (ready_move hr hadv.2.2 rd1 sc P') hsrc (by simp only; omega) rfl i1 i2 hpile' hw
        (by simp only; omega) (by simp only; omega) (by omega) hc0 v
  | Object b1 skips b3 key slot st large =>
    obtain ⟨r1, q1, hea, hadv, hrd1, hstrict⟩ := end_object_total fits hr.2.2.1 hrd
    obtain ⟨j1, rd1, rfl⟩ : ∃ j rd, q1 = { q with pos := j, remaining_depth := rd } := ⟨_, _, hadv.1⟩
    simp only at hrd1 hstrict
    simp only [hea, bind_ok, uncurry_apply_pair]
    cases r1 with
    | Err e =>
      simp only [branch_err, bind_ok, residual_error]
      refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
      cases hz
      exact ⟨hsrc, i1, rfl, fun v hv => by cases hv⟩
    | Ok u =>
      simp only [branch_ok, bind_ok]
      have hj1 := hstrict rfl
      have hst1 : ({ q with pos := j1, remaining_depth := rd1 } : Parser).store = .Text sc P := hst
      obtain ⟨v, P', hca, hpile', hcap'⟩ := close_obj_total hst1 hpile (decide (frames2.depth = 0#u16))
      rw [hca, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      exact tailE_total (q := { q with pos := j1, remaining_depth := rd1, store := .Text sc P' })
        (ready_move hr hadv.2.2 rd1 sc P') hsrc (by simp only; omega) rfl i1 i2 hpile' hw
        (by simp only; omega) (by simp only; omega) (by omega) hc0 v

end json.read

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem pile_arr {V0 E0 f f' st rest V E} (h : TPile V0 E0 (.Array f st :: rest) V E) :
    TPile V0 E0 (.Array f' st :: rest) V E := by
  obtain ⟨V', E', Vf, Ef, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V', E', Vf, Ef, h1, h2, h3, h4, h5⟩

theorem pile_obj {V0 E0 b1 b1' sk b3 b3' key slot st large rest V E}
    (h : TPile V0 E0 (.Object b1 sk b3 key slot st large :: rest) V E) :
    TPile V0 E0 (.Object b1' sk b3' key slot st large :: rest) V E := by
  obtain ⟨V', E', Vf, Ef, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V', E', Vf, Ef, h1, h2, h3, h4, h5⟩

theorem ready_of_sound {p q : Parser} (hr : Ready p) (hsrc : q.src = p.src) (hp : q.Plain) {t : Text}
    (hs : Span p.src p.pos t q.pos) : Ready q :=
  ⟨by rw [hsrc]; exact hr.1, by rw [hsrc]; exact hr.2.1, by rw [hsrc]; exact hs.le hr.2.2.1, hp⟩

/-- One pass of the build loop, on any text, keeps `TI` or answers what `TQ` says. -/
theorem body_total {src0 : Str} {base : Std.U16} {V0 : List value.Value} {E0 : List Entry}
    (hFF : FloatsFinite) {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    (hc0 : V0.length + E0.length + src0.val.length + 1 ≤ Usize.max) (skip : read.SkipKey)
    {p : Parser} {fr : Frames} (hI : TI src0 base V0 E0 p fr) :
    ∃ r, bodyL base skip floats p fr = ok r ∧ TStep src0 base V0 E0 floats p.pos r := by
  obtain ⟨hsrc, hr, hrd, hlv, hinv, F, rest, sc, P, hst, hl, hkey, hpile, hcap⟩ := hI
  have hdl := stack.depth_spec fr hinv
  rw [hl, List.length_reverse, List.length_cons] at hdl
  have hpos : fr.depth > 0#u16 := by show (0#u16).val < fr.depth.val; simp; omega
  have fits := hr.1
  cases F with
  | Array f st =>
    obtain ⟨r, q, f', hne, hadv⟩ := next_element_total fits hr.2.2.1 f
    obtain ⟨back, hback, heq⟩ := tb_arr (base := base) (skip := skip) (floats := floats) hinv hl hpos hne
    rw [heq]
    obtain ⟨j, rfl⟩ : ∃ j, q = { p with pos := j } := ⟨_, hadv.1⟩
    have hrq : Ready { p with pos := j } := ⟨fits, hr.2.1, hadv.2.2, hr.2.2.2⟩
    cases r with
    | Err e =>
      refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
      cases hz
      exact ⟨hsrc, (hback _).1, rfl, fun v hv => by cases hv⟩
    | Ok b =>
      cases b with
      | true =>
        exact startE_total (F := .Array f' st) hFF hfl hrq hsrc hrd hst hback trivial (pile_arr hpile) hlv hadv.2.1 hcap hc0
      | false =>
        exact closeE_total hrq hsrc (by simp only; omega) hst hback (pile_arr hpile) hlv hadv.2.1 hcap hc0
  | Object f skips b3 key slot st large =>
    have hk : key = none := hkey
    subst hk
    have hsk : skips = false := by
      obtain ⟨_, _, _, _, _, _, _, ⟨_, h, _⟩, _⟩ := hpile; exact h
    subst hsk
    obtain ⟨r, q, f', sk', hne, hqsrc, hqrd⟩ := next_member_total hr hst f b3
    obtain ⟨back, hback, hErr, hNone, hSome⟩ :=
      tb_obj (base := base) (skip := skip) (floats := floats) hinv hl hpos hne
    cases r with
    | Err e =>
      rw [hErr e rfl]
      refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
      cases hz
      exact ⟨hqsrc.trans hsrc, (hback _).1, rfl, fun v hv => by cases hv⟩
    | Ok o =>
      obtain ⟨hs1, hpl, hpools, hcase⟩ := next_member_sound fits hr.2.1 hr.2.2.2 hne
      obtain ⟨sc1, hst1⟩ : ∃ sc1, q.store = .Text sc1 P := by
        have : q.poolsOf = some P := by rw [hpools]; simp [Parser.poolsOf, hst]
        exact store_of_pools this
      cases o with
      | none =>
        rw [hNone rfl]
        rcases hcase with ⟨-, -, w, -, hsp⟩ | ⟨-, k, _, _, _, _, hk, _⟩
        · have hrq := ready_of_sound hr hs1 hpl hsp
          exact closeE_total hrq (hs1.trans hsrc) (by rw [hqrd]; omega) hst1 hback (pile_obj hpile)
            (by rw [hqrd]; exact hlv) (by have := hsp.2; omega) hcap hc0
        · cases hk
      | some named =>
        rcases hcase with ⟨h, -⟩ | ⟨-, k, sep, cs, d, u, hk, -, hd, hcow, -, hsp, hval⟩
        · cases h
        cases hk
        have hrq := ready_of_sound hr hs1 hpl hsp
        have hdl : d.length ≤ Usize.max := by
          have h1 := hd.length_le
          have h2 := hsp.le hr.2.2.1
          have h3 := hsp.2
          simp only [List.length_append, List.length_cons, List.length_singleton] at h3
          have := hr.1
          unfold Fits at this
          omega
        obtain ⟨s2, hder, hs2v⟩ := key_deref hcow hdl
        obtain ⟨V', E', Vf, Ef, hrest, hV, hE, ⟨hst', -, hvf, hso, hfi, hlg, -⟩, hwait⟩ := hpile
        have hdrop : P.entries.val.drop st.val = Ef := by rw [hE, hst']; simp
        obtain ⟨o, hslot, hnew⟩ := slot_total P st large s2
          (fun _ => ⟨by rw [hE, hst']; simp, by rw [hdrop]; exact hso, by rw [hdrop]; exact hfi⟩)
          (fun m hm => ⟨(hlg m hm).2.1, (hlg m hm).2.2⟩)
        have hso' := slot_of_total hst1 st large s2 hslot
        obtain ⟨hn', hs'⟩ := hSome named s2 o rfl hder hso'
        cases o with
        | none =>
          obtain ⟨e, he⟩ := hn' rfl
          rw [he]
          refine ⟨_, rfl, (fun y hy => by cases hy), fun z hz => ?_⟩
          cases hz
          exact ⟨hs1.trans hsrc, (hback _).1, rfl, fun v hv => by cases hv⟩
        | some place =>
          obtain ⟨s3, hown⟩ := into_owned_ok hval
          have hs3 : utf8 s3 = d := (into_owned_eq hval hown).trans hcow
          rw [hs' place s3 rfl hown]
          obtain ⟨hnew1, hnew2⟩ := hnew place rfl
          refine startE_total (F := .Object f' false sk' (some s3) place st large) hFF hfl hrq (hs1.trans hsrc) (by rw [hqrd]; exact hrd) hst1 hback
            (show some s3 ≠ none from fun h => by cases h)
            ⟨V', E', Vf, Ef, hrest, hV, hE, ⟨hst', rfl, hvf, hso, hfi, hlg, fun k' hk' => ?_⟩, hwait⟩
            (by rw [hqrd]; exact hlv) (by have := hsp.2; omega) hcap hc0
          cases hk'
          refine ⟨by rw [hs3]; exact hdl, fun hn => ?_, fun m hm => ?_⟩
          · obtain ⟨a1, a2⟩ := hnew1 hn
            rw [hdrop, hs2v, ← hs3] at a1 a2
            exact ⟨a1, a2⟩
          · have := hnew2 m hm
            rw [hs2v, ← hs3] at this
            exact this

end json.read
