/-
The array decoders (`seq_read`, `read_tuple`, and through them `Vec<T>` and `[T; N]`), proved on the
extracted code: each answers `Ok` only after an array of the grammar, whose elements an `Elements`
read in order. `read_tuple` reads exactly `count` of them.
-/
module
public import Json.Proofs.Decode
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- An `Elements` that answers `Ok` read one value, and `S e i j e'` relates the slots before and
after the read of element `i`, which denotes `j`. -/
def ElementSound {E : Type} (EI : de.Elements E) (S : E → Nat → JVal → E → Prop) : Prop :=
  ∀ e p i q e', Ready p → EI.element e p i = ok (.Ok (), q, e') → ReadValue p q (fun j => S e i.val j e')

/-- `ElementSound` for the elements below `n`, which is all a reader of exactly `n` elements asks. -/
def ElementSoundBelow {E : Type} (EI : de.Elements E) (S : E → Nat → JVal → E → Prop) (n : Nat) :
    Prop :=
  ∀ e p i q e', i.val < n → Ready p → EI.element e p i = ok (.Ok (), q, e') →
    ReadValue p q (fun j => S e i.val j e')

theorem ElementSound.below {E : Type} {EI : de.Elements E} {S} (h : ElementSound EI S) (n : Nat) :
    ElementSoundBelow EI S n :=
  fun e p i q e' _ => h e p i q e'

/-- The slots after reading the elements `es` in order from `e0`. -/
inductive ElemFold {E : Type} (S : E → Nat → JVal → E → Prop) (e0 : E) : List JVal → E → Prop
  | nil : ElemFold S e0 [] e0
  | snoc {es e j e'} : ElemFold S e0 es e → S e es.length j e' → ElemFold S e0 (es ++ [j]) e'

/-- The text of an array read so far, past its bracket: nothing, or elements any space completes. -/
def ElemAcc (first : Bool) (T : Text) (es : List JVal) : Prop :=
  if first then T = [] ∧ es = [] else ∀ u, Ws u → DenElements (T ++ u) es

/-- The text of an array up to its closing bracket, past its opening one. -/
def ElemOut (T : Text) (es : List JVal) : Prop :=
  (es = [] ∧ Ws T) ∨ ∀ u, Ws u → DenElements (T ++ u) es

theorem ElemAcc.out {first T es} (h : ElemAcc first T es) : ElemOut T es := by
  unfold ElemAcc at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, by simp [Ws]⟩
  · exact .inr h

theorem ElemOut.space {T w es} (h : ElemOut T es) (hw : Ws w) : ElemOut (T ++ w) es := by
  rcases h with ⟨rfl, hT⟩ | h
  · exact .inl ⟨rfl, Ws.append hT hw⟩
  · exact .inr fun u hu => by rw [List.append_assoc]; exact h _ (Ws.append hw hu)

theorem ElemOut.den {T es} (h : ElemOut T es) :
    Den (0x5B#u8 :: (T ++ [0x5D#u8])) (.arr es) := by
  rcases h with ⟨rfl, hT⟩ | h
  · exact .noElements hT
  · have := h [] (by simp [Ws]); rw [List.append_nil] at this; exact .array this

theorem next_element_text {p : Parser} {first} (h : p.Text) :
    Parser.next_element p first = Parser.text_next_element p first := by
  simp [Parser.next_element, tree_text h]

theorem end_array_text {p : Parser} (h : p.Text) :
    Parser.end_array p = Parser.text_end_array p := by
  simp [Parser.end_array, tree_text h]

theorem enter_text {p : Parser} (h : p.Text) : Parser.enter p = Parser.text_enter p := by
  simp [Parser.enter, tree_text h]

theorem peek_text {p : Parser} (h : p.Text) : Parser.peek p = Parser.text_peek p := by
  obtain ⟨s, c, hs⟩ := h
  simp [Parser.peek, Parser.tree_ref, hs]

/-- One element: the space and comma before it, then its value. -/
theorem element_step {E : Type} {EI : de.Elements E} {S} {n : Nat} (hel : ElementSoundBelow EI S n)
    {p p1 p1' p2 p3 : Parser} {first first1 : Bool} {e e1 e0 : E} {T : Text} {es : List JVal}
    {start : Std.Usize} {idx : Std.Usize} (hn : idx.val < n)
    (hr : Ready p) (hT : Span p.src start T p.pos) (hacc : ElemAcc first T es)
    (hf : ElemFold S e0 es e) (hidx : idx.val = es.length)
    (h1 : Parser.text_next_element p first = ok (.Ok true, p1, first1))
    (h2 : Parser.enter_index p1 idx = ok p1') (h3 : EI.element e p1' idx = ok (.Ok (), p2, e1))
    (h4 : Parser.step_out p2 = ok p3) :
    Ready p3 ∧ p3.src = p.src ∧ p.pos.val < p3.pos.val ∧ first1 = false ∧
      ∃ T1 j, Span p.src start T1 p3.pos ∧ ElemAcc false T1 (es ++ [j]) ∧ ElemFold S e0 (es ++ [j]) e1 := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  obtain ⟨hq1, w, hw, hcase⟩ := text_next_element_ok fits h1
  have t2 := enter_index_tracks h2
  have t4 := step_out_tracks h4
  -- The element's value, read from where the separator left the parser.
  have hstep : ∀ {u : Text}, Span p.src p.pos u p1.pos → Ready p1' ∧ ReadValue p1' p3 (fun j => S e idx.val j e1) := by
    intro u hu
    have r1 : Ready p1 := by rw [hq1]; exact ⟨fits, hv, hu.le hi, hp⟩
    have r1' := t2.ready r1
    refine ⟨r1', ?_⟩
    have g := hel e p1' idx p2 e1 hn r1' h3
    rw [t4]; exact g
  rcases hcase with ⟨hm, -⟩ | ⟨-, hf1, hfirst, hs, -⟩ | ⟨-, hf1, hfirst, u, hu, hs, -⟩
  · cases hm
  · obtain ⟨r1', g⟩ := hstep hs
    have hT0 : T = [] ∧ es = [] := by rw [hfirst] at hacc; simpa [ElemAcc] using hacc
    obtain ⟨rfl, rfl⟩ := hT0
    obtain ⟨hsrc, hpl, w', v, j, hsp, hw', hv', hj⟩ := id g
    have hsrc1 : p1'.src = p.src := by rw [t2, hq1]
    have hpos1 : p1'.pos = p1.pos := by rw [t2]
    rw [hsrc1, hpos1] at hsp
    refine ⟨g.ready r1',
      hsrc.trans hsrc1, ?_, hf1, w ++ (w' ++ v), j, by simpa using hT.trans (hs.trans hsp), ?_,
      .snoc hf (by rw [← hidx]; exact hj)⟩
    · have := hs.2; have := hsp.2; have := List.length_pos_iff.mpr hv'.ne_nil
      simp only [List.length_append] at *; omega
    · simp only [ElemAcc, Bool.false_eq_true, ite_false, List.nil_append]
      intro u' hu'
      have := DenElements.one (Ws.append hw hw') hv' hu'
      simpa using this
  · obtain ⟨r1', g⟩ := hstep hs
    have hacc' : ∀ u, Ws u → DenElements (T ++ u) es := by
      rw [hfirst] at hacc; simpa [ElemAcc] using hacc
    obtain ⟨hsrc, hpl, w', v, j, hsp, hw', hv', hj⟩ := id g
    have hsrc1 : p1'.src = p.src := by rw [t2, hq1]
    have hpos1 : p1'.pos = p1.pos := by rw [t2]
    rw [hsrc1, hpos1] at hsp
    refine ⟨g.ready r1',
      hsrc.trans hsrc1, ?_, hf1, T ++ ((w ++ 0x2C#u8 :: u) ++ (w' ++ v)), j,
      hT.trans (hs.trans hsp), ?_, .snoc hf (by rw [← hidx]; exact hj)⟩
    · have := hs.2; have := hsp.2; have := List.length_pos_iff.mpr hv'.ne_nil
      simp only [List.length_append] at *; omega
    · simp only [ElemAcc, Bool.false_eq_true, ite_false]
      intro u' hu'
      have := DenElements.more (hacc' w hw) (Ws.append hu hw') hv' hu'
      simpa using this

theorem add_ok_val {x y z : Std.Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

/-- `seq_elements` reads elements up to the closing bracket, and stops before it. -/
theorem seq_loop_sound {E : Type} {EI : de.Elements E} {S} (hel : ElementSound EI S)
    {start : Std.Usize} {e0 : E} :
    ∀ (n : Nat) (p : Parser) (e : E) (first : Bool) (idx : Std.Usize) (T : Text) (es : List JVal) q e',
      p.src.val.length - p.pos.val = n → Ready p → Span p.src start T p.pos → ElemAcc first T es →
      ElemFold S e0 es e → idx.val = es.length →
      de.seq_elements_loop true EI p.src p.pos p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored e first idx = ok (.Ok (), q, e') →
      Ready q ∧ q.src = p.src ∧
        ∃ T' es', Span p.src start T' q.pos ∧ ElemOut T' es' ∧ ElemFold S e0 es' e' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p e first idx T es q e' hn hr hT hacc hf hidx h
  unfold de.seq_elements_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  unfold de.seq_elements_loop.body de.next_element_in at hb
  simp only [ite_true] at hb
  obtain ⟨⟨r0, p1, first1⟩, h1, hb⟩ := bind_eq_ok hb
  simp only [uncurry_apply_pair] at hb
  cases r0 with
  | Err er =>
    rw [branch_err, bind_ok] at hb
    simp only [residual_error, bind_ok, Result.ok.injEq] at hb
    subst hb; simp at h
  | Ok more =>
    rw [branch_ok, bind_ok] at hb
    obtain ⟨fits, hv, hi, hp⟩ := hr
    obtain ⟨hq1, w, hw, hcase⟩ := text_next_element_ok fits h1
    cases more with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at hb
      subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rcases hcase with ⟨-, -, hs, -⟩ | ⟨hm, -⟩ | ⟨hm, -⟩
      · refine ⟨by rw [hq1]; exact ⟨fits, hv, hs.le hi, hp⟩, by rw [hq1], T ++ w, es,
          hT.trans hs, hacc.out.space hw, hf⟩
      · cases hm
      · cases hm
    | true =>
      simp only [ite_true] at hb
      obtain ⟨p1', h2, hb⟩ := bind_eq_ok hb
      obtain ⟨⟨r1, p2, e1⟩, h3, hb⟩ := bind_eq_ok hb
      simp only [uncurry_apply_pair] at hb
      cases r1 with
      | Err er =>
        rw [branch_err, bind_ok] at hb
        simp only [residual_error, bind_ok, Result.ok.injEq] at hb
        subst hb; simp at h
      | Ok u =>
        rw [branch_ok, bind_ok] at hb
        obtain ⟨p3, h4, hb⟩ := bind_eq_ok hb
        obtain ⟨idx1, hidx1, hb⟩ := bind_eq_ok hb
        rw [Result.ok.injEq] at hb
        subst hb
        simp only at h
        obtain ⟨r3, hsrc3, hlt, rfl, T1, j, hT1, hacc1, hf1⟩ :=
          element_step (hel.below _) (Nat.lt_succ_self _) ⟨fits, hv, hi, hp⟩ hT hacc hf hidx h1 h2 h3 h4
        have hidx1' : idx1.val = (es ++ [j]).length := by
          rw [add_ok_val hidx1, hidx]; simp only [List.length_append, List.length_singleton]; rfl
        obtain ⟨rq, hsq, T', es', hT', hout, hf'⟩ := ih _ (by have := r3.2.2.1; rw [hsrc3] at this ⊢; omega) p3 e1 false
          idx1 T1 (es ++ [j]) q e' rfl r3 (by rw [hsrc3]; exact hT1) hacc1 hf1 hidx1' h
        exact ⟨rq, hsq.trans hsrc3, T', es', by rw [← hsrc3]; exact hT', hout, hf'⟩

/-- The array's text: the opening bracket, elements, the closing bracket. -/
theorem array_text {p q : Parser} {src : Str} {start : Std.Usize} {w0 T w : Text} {es}
    (h0 : Span src p.pos (w0 ++ [0x5B#u8]) start) (hT : Span src start T q.pos)
    (hout : ElemOut T es) (hw : Ws w) {k : Std.Usize} (hk : Span src q.pos (w ++ [0x5D#u8]) k) :
    Span src p.pos (w0 ++ 0x5B#u8 :: ((T ++ w) ++ [0x5D#u8])) k ∧
      Den (0x5B#u8 :: ((T ++ w) ++ [0x5D#u8])) (.arr es) := by
  refine ⟨?_, (hout.space hw).den⟩
  have := h0.trans (hT.trans hk)
  simpa using this

/-- `seq_read` reads an array, whose elements the `Elements` reads in order. -/
theorem seq_read_sound {E : Type} {EI : de.Elements E} {S} (hel : ElementSound EI S)
    {p q : Parser} {ex : Str} {e0 e' : E} (hr : Ready p)
    (h : de.seq_read true EI p ex e0 = ok (.Ok (), q, e')) :
    ReadValue p q (fun j => ∃ es, j = .arr es ∧ ElemFold S e0 es e') := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  unfold de.seq_read de.peek_in at h
  simp only [ite_true] at h
  obtain ⟨w0, j0, hpk, hs0, hw0, -⟩ := text_peek_spec (p := p) fits
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr0 : scan.rest p.src j0 with
  | nil => rw [hr0] at h; simp only [List.head?_nil] at h; obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
  | cons b r =>
    rw [hr0] at h
    simp only [List.head?_cons] at h
    split at h
    · unfold de.enter_in at h
      simp only [ite_true] at h
      obtain ⟨⟨r1, p2⟩, he, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r1 with
      | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hs1, -, hq2⟩ := text_enter_ok (p := { p with pos := j0 }) fits hr0 he
        obtain ⟨⟨r2, p3, e1⟩, hl, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        cases r2 with
        | Err er =>
          obtain ⟨⟨e2, p4⟩, -, h⟩ := bind_eq_ok h
          simp at h
        | Ok u2 =>
          unfold de.end_array_in at h
          simp only [ite_true] at h
          obtain ⟨⟨r3, p4⟩, hea, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have r2 : Ready p2 := by
            rw [hq2]; exact ⟨fits, hv, hs1.le (hs0.le hi), hp.1, hp.2⟩
          obtain ⟨r3', hsrc3, T, es, hT, hout, hf⟩ := seq_loop_sound hel _ p2 e0 true 0#usize [] []
            p3 e1 rfl r2 Span.nil (by simp [ElemAcc]) .nil rfl hl
          obtain ⟨hpl4, hsrc4, w, hw, hk⟩ := text_end_array_ok r3'.1 r3'.2.2.2 hea
          have hsrc2 : p2.src = p.src := by rw [hq2]
          rw [hsrc3, hsrc2] at hk
          rw [hsrc2] at hT
          obtain ⟨hspan, hden⟩ := array_text (p := p) (h0 := hs0.trans hs1) (hT := hT) hout hw hk
          exact ⟨hsrc4.trans (hsrc3.trans hsrc2), hpl4, w0, _, _, hspan, hw0, hden, es, rfl, hf⟩
    · obtain ⟨⟨e, p2⟩, -, h⟩ := bind_eq_ok h
      simp at h

theorem range_next (iter : core.ops.range.Range Std.Usize) :
    ∃ o iter1, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1) ∧
      iter1.end = iter.end ∧
      (if iter.start.val < iter.end.val then o = some iter.start ∧ iter1.start.val = iter.start.val + 1
        else o = none ∧ iter1.start = iter.start) := by
  obtain ⟨⟨o, iter1⟩, h, hp⟩ := ok_of_spec (core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) iter)
  exact ⟨o, iter1, h, hp.2, hp.1⟩

/-- `tuple_elements` reads exactly `count` elements, and stops after the last. -/
theorem tuple_loop_sound {E : Type} {EI : de.Elements E} {S} {count : Std.Usize}
    (hel : ElementSoundBelow EI S count.val) {ex : de.Expecting} {start : Std.Usize} {e0 : E} :
    ∀ (n : Nat) (iter : core.ops.range.Range Std.Usize) (p : Parser) (e : E) (first : Bool)
      (T : Text) (es : List JVal) q e',
      count.val - iter.start.val = n → iter.end = count → iter.start.val = es.length →
      es.length ≤ count.val → Ready p → Span p.src start T p.pos → ElemAcc first T es →
      ElemFold S e0 es e →
      de.tuple_elements_loop EI iter p.src p.pos p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored ex count e first = ok (.Ok (), q, e') →
      Ready q ∧ q.src = p.src ∧ ∃ T' es', Span p.src start T' q.pos ∧ ElemOut T' es' ∧
        ElemFold S e0 es' e' ∧ es'.length = count.val := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro iter p e first T es q e' hn hend hstart hle hr hT hacc hf h
  unfold de.tuple_elements_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  unfold de.tuple_elements_loop.body at hb
  obtain ⟨o, iter1, hnx, hend1, hcase⟩ := range_next iter
  dsimp only at hb
  rw [hnx, bind_ok] at hb
  simp only [uncurry_apply_pair] at hb
  obtain ⟨fits, hv, hi, hp⟩ := hr
  split at hcase
  · rename_i hlt
    obtain ⟨rfl, hs1⟩ := hcase
    simp only at hb
    rw [next_element_text hp.1] at hb
    obtain ⟨⟨r0, p1, first1⟩, h1, hb⟩ := bind_eq_ok hb
    simp only [uncurry_apply_pair] at hb
    cases r0 with
    | Err er =>
      rw [branch_err, bind_ok] at hb
      simp only [residual_error, bind_ok, Result.ok.injEq] at hb
      subst hb; simp at h
    | Ok more =>
      rw [branch_ok, bind_ok] at hb
      cases more with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hb
        obtain ⟨er, -, hb⟩ := bind_eq_ok hb
        rw [Result.ok.injEq] at hb; subst hb; simp at h
      | true =>
        simp only [ite_true] at hb
        obtain ⟨p1', h2, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨r1, p2, e1⟩, h3, hb⟩ := bind_eq_ok hb
        simp only [uncurry_apply_pair] at hb
        cases r1 with
        | Err er =>
          rw [branch_err, bind_ok] at hb
          simp only [residual_error, bind_ok, Result.ok.injEq] at hb
          subst hb; simp at h
        | Ok u =>
          rw [branch_ok, bind_ok] at hb
          obtain ⟨p3, h4, hb⟩ := bind_eq_ok hb
          rw [Result.ok.injEq] at hb
          subst hb
          simp only at h
          obtain ⟨r3, hsrc3, -, rfl, T1, j, hT1, hacc1, hf1⟩ :=
            element_step hel (by rw [← hend]; exact hlt) ⟨fits, hv, hi, hp⟩ hT hacc hf hstart h1 h2 h3 h4
          have hl1 : (es ++ [j]).length ≤ count.val := by
            simp only [List.length_append, List.length_singleton]; rw [← hend]; omega
          obtain ⟨rq, hsq, T', es', hT', hout, hf', hlen⟩ := ih _ (by have := hend ▸ hlt; omega) iter1 p3 e1 false T1
            (es ++ [j]) q e' rfl (hend1.trans hend) (by rw [hs1, hstart]; simp) hl1 r3
            (by rw [hsrc3]; exact hT1) hacc1 hf1 h
          exact ⟨rq, hsq.trans hsrc3, T', es', by rw [← hsrc3]; exact hT', hout, hf', hlen⟩
  · rename_i hge
    obtain ⟨rfl, -⟩ := hcase
    obtain ⟨sc, pl, hst⟩ := hp.1
    simp only [Parser.is_value, hst, bind_ok, Bool.false_eq_true, ite_false, hp.2.1] at hb
    rw [Result.ok.injEq] at hb; subst hb
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    refine ⟨⟨fits, hv, hi, ⟨_, _, rfl⟩, rfl, hp.2.2.1, hp.2.2.2⟩, rfl, T, es, hT, hacc.out, hf, ?_⟩
    rw [hend] at hge; omega

/-- `read_tuple` reads an array of exactly `count` elements, which the `Elements` reads in order. -/
theorem read_tuple_sound {E : Type} {EI : de.Elements E} {S} {count : Std.Usize}
    (hel : ElementSoundBelow EI S count.val) {p q : Parser} {ex : de.Expecting} {e0 e' : E}
    (hr : Ready p)
    (h : de.read_tuple EI p ex count e0 = ok (.Ok (), q, e')) :
    ReadValue p q (fun j => ∃ es, j = .arr es ∧ es.length = count.val ∧ ElemFold S e0 es e') := by
  obtain ⟨fits, hv, hi, hp⟩ := hr
  unfold de.read_tuple at h
  rw [peek_text hp.1] at h
  obtain ⟨w0, j0, hpk, hs0, hw0, -⟩ := text_peek_spec (p := p) fits
  simp only [hpk, bind_ok, uncurry_apply_pair] at h
  cases hr0 : scan.rest p.src j0 with
  | nil => rw [hr0] at h; simp only [List.head?_nil] at h; obtain ⟨e, -, h⟩ := bind_eq_ok h; simp at h
  | cons b r =>
    rw [hr0] at h
    simp only [List.head?_cons] at h
    split at h
    · rw [enter_text (p := { p with pos := j0 }) hp.1] at h
      obtain ⟨⟨r1, p2⟩, he, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r1 with
      | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
      | Ok u =>
        rw [branch_ok, bind_ok] at h
        obtain ⟨hs1, -, hq2⟩ := text_enter_ok (p := { p with pos := j0 }) fits hr0 he
        obtain ⟨⟨r2, p3, e1⟩, hl, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        cases r2 with
        | Err er =>
          obtain ⟨⟨e2, p4⟩, -, h⟩ := bind_eq_ok h
          simp at h
        | Ok u2 =>
          have r2 : Ready p2 := by
            rw [hq2]; exact ⟨fits, hv, hs1.le (hs0.le hi), hp.1, hp.2⟩
          obtain ⟨r3', hsrc3, T, es, hT, hout, hf, hlen⟩ := tuple_loop_sound hel _
            { start := 0#usize, «end» := count } p2 e0 true [] [] p3 e1 rfl rfl rfl (by simp) r2
            Span.nil (by simp [ElemAcc]) .nil hl
          rw [end_array_text r3'.2.2.2.1] at h
          obtain ⟨⟨r3, p4⟩, hea, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hpl4, hsrc4, w, hw, hk⟩ := text_end_array_ok r3'.1 r3'.2.2.2 hea
          have hsrc2 : p2.src = p.src := by rw [hq2]
          rw [hsrc3, hsrc2] at hk
          rw [hsrc2] at hT
          obtain ⟨hspan, hden⟩ := array_text (p := p) (h0 := hs0.trans hs1) (hT := hT) hout hw hk
          exact ⟨hsrc4.trans (hsrc3.trans hsrc2), hpl4, w0, _, _, hspan, hw0, hden, es, rfl, hlen, hf⟩
    · obtain ⟨⟨e, p2⟩, -, h⟩ := bind_eq_ok h
      simp at h

/-! ## `Vec<T>` and `[T; N]` -/

/-- An array whose elements the element type reads, in order. -/
def SeqR {α : Type} (R : JVal → α → Prop) (j : JVal) (xs : List α) : Prop :=
  ∃ es, j = .arr es ∧ List.Forall₂ R es xs

/-- Reading an element pushes what it denotes. -/
def PushS {T : Type} (R : JVal → T → Prop) (v : alloc.vec.Vec T) (_ : Nat) (j : JVal)
    (v' : alloc.vec.Vec T) : Prop :=
  ∃ x, R j x ∧ v'.val = v.val ++ [x]

theorem push_ok {T : Type} {v v' : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [Result.ok.injEq] at h; subst h; simp
  · simp at h

theorem pushed_sound {T : Type} (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) : ElementSound (impls.Pushed.Insts.JsonDeElements DI) (PushS R) := by
  intro v p i q v' hr h
  simp only [impls.Pushed.Insts.JsonDeElements, impls.Pushed.Insts.JsonDeElements.element] at h
  obtain ⟨⟨r0, p1⟩, hd, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err er => rw [branch_err, bind_ok] at h; simp [residual_error] at h
  | Ok x =>
    rw [branch_ok, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact (hT p x p1 hr hd).mono fun j hj => ⟨x, hj, push_ok hv1⟩

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} {a b}
    (h : List.Forall₂ R l m) (hab : R a b) : List.Forall₂ R (l ++ [a]) (m ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem fold_push {T : Type} {R : JVal → T → Prop} {v0 v : alloc.vec.Vec T} {es}
    (h : ElemFold (PushS R) v0 es v) : ∃ xs, v.val = v0.val ++ xs ∧ List.Forall₂ R es xs := by
  induction h with
  | nil => exact ⟨[], by simp, .nil⟩
  | snoc _ hs ih =>
    obtain ⟨x, hx, hv⟩ := hs
    obtain ⟨xs, hxs, hf⟩ := ih
    exact ⟨xs ++ [x], by rw [hv, hxs, List.append_assoc], forall₂_snoc hf hx⟩

theorem vec_up_to_ok {T : Type} {r m : Std.Usize} {v : alloc.vec.Vec T}
    (h : bounded.vec_up_to T r m = ok v) : v.val = [] := by
  simp only [bounded.vec_up_to, Result.ok.injEq] at h
  subst h; rfl

/-- **`Vec<T>`.** It reads an array, each element as the element type. -/
theorem vec_sound {T : Type} (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) :
    DecodeSound (alloc.vec.Vec.Insts.JsonDeDecode.decode DI) (fun j v => SeqR R j v.val) := by
  intro p x q hr h
  obtain ⟨s, c, hs⟩ := hr.2.2.2.1
  unfold alloc.vec.Vec.Insts.JsonDeDecode.decode at h
  simp only [Parser.tree_ref, hs, bind_ok] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, p1, out⟩, hd, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err er => simp at h
  | Ok u =>
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold de.decode_elements_into at hd
    rw [is_value_text hr.2.2.2.1, bind_ok] at hd
    simp only [Bool.false_eq_true, ite_false] at hd
    refine (seq_read_sound (pushed_sound DI hT) hr hd).mono fun j ⟨es, hj, hf⟩ => ?_
    obtain ⟨xs, hxs, hf2⟩ := fold_push hf
    rw [vec_up_to_ok hv, List.nil_append] at hxs
    exact ⟨es, hj, hxs ▸ hf2⟩

/-- **`[T; N]`.** It reads an array of exactly `N` elements, each as the element type. -/
theorem array_sound {T : Type} (N : Std.Usize) (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) :
    DecodeSound (Array.Insts.JsonDeDecode.decode N DI) (fun j a => SeqR R j a.val) := by
  intro p x q hr h
  unfold Array.Insts.JsonDeDecode.decode at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, p1, items⟩, hd, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r0 with
  | Err er => simp at h
  | Ok u =>
    simp only at h
    obtain ⟨r1, ha, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold impls.array_of at ha
    dsimp only at ha
    split at ha
    · simp only [Array.Insts.CoreConvertTryFromVecVec.try_from] at ha
      rename_i hlen
      rw [dif_pos (by have := congrArg UScalar.val hlen; simpa using this), bind_ok,
        Result.ok.injEq] at ha
      simp only [core.result.Result.Ok.injEq] at ha
      unfold de.decode_array at hd
      refine (read_tuple_sound ((pushed_sound DI hT).below _) hr hd).mono fun j ⟨es, hj, _, hf⟩ => ?_
      obtain ⟨xs, hxs, hf2⟩ := fold_push hf
      rw [vec_up_to_ok hv, List.nil_append] at hxs
      subst ha
      exact ⟨es, hj, by simpa [hxs] using hf2⟩
    · obtain ⟨_, -, ha⟩ := bind_eq_ok ha
      simp at ha

end json.read
