/-
Every element and member the frames can take, they take (`steps`).
-/
module
public import Json.Proofs.LoopWalk
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem rd_eq {q p : Parser} (h : q.remaining_depth.val = p.remaining_depth.val) :
    q.remaining_depth = p.remaining_depth := UScalar.eq_of_val_eq h

theorem within_pos {k : Nat} {j : JVal} (hW : Within k j) (hs : ¬ Scalar j) : 1 ≤ k := by
  cases hW <;> first | omega | exact absurd trivial hs

/-- Every element and member the frames can take, they take. -/
theorem steps {p0 : Parser} {V0 E0} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey}
    (hroom : V0.length + E0.length + p0.src.val.length + 1 ≤ Usize.max) :
    ∀ n, ArrStep p0 V0 E0 floats base skip n ∧ ObjStep p0 V0 E0 floats base skip n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  constructor
  · intro p fr f st L rest sep v R j hn hI hlv h hsep hv hR hW hd
    have hh : scan.rest p.src p.pos = (sep ++ v) ++ R := by rw [h]; simp
    rcases den_cases hv with hs | ⟨es, t, rfl, hvt, hfwd⟩ | ⟨ms, t, rfl, hvt, hfwd⟩
    · obtain ⟨q, fr', ls', hrun, hI', hN, hl, hsp, hrd⟩ := step_scalar_arr hfl hI hlv hroom h hsep hv hR hs hd
      obtain ⟨F', L', rfl, ho, hf⟩ := next_put hN hl
      obtain ⟨st', L'', hI'', hpre, htext⟩ := finish_arr hI hI' (opener_arr hI) ho hf hsp
      exact ⟨q, fr', st', L'', hrun, hI'', rest_of_span hsp hh, hrd, hpre, htext, hsp⟩
    all_goals
      have hpos := within_pos hW (by simp [Scalar])
      obtain ⟨q1, fr1, nf, nfL, ⟨F1, L1⟩, hrun1, hI1, ⟨sc, P, -, hop⟩, hfl1, ho1, -, hsp1, hrd1⟩ :=
        step_open_arr hfl hI hlv (by omega) (x := t) (R := R) (by rw [hvt] at h; exact h) hsep (by decide)
      simp only at hfl1 ho1
      subst hfl1
      have hq1 : q1.src = p.src := hI1.2.1.trans hI.2.1.symm
      obtain ⟨q, fr', F', L', hrun2, hI2, ho2, hf2, hsp2, hrd2⟩ :=
        nested hfl ih hroom hI1 (by omega) (fun k hk => by simp [keyOf] at hk) hop
          (by first | exact .inl ⟨rfl, _, rfl, hfwd⟩ | exact .inr ⟨rfl, _, rfl, hfwd⟩)
          (by rw [show q1.remaining_depth.val = p.remaining_depth.val - 1 by omega]; exact hW) hd
          (by rw [hvt] at hn; simp only [List.length_append, List.length_cons] at hn; omega)
          (R := R) (by rw [hq1]; exact rest_of_span hsp1 (R := t ++ R) (by rw [h, hvt]; simp))
      have hsp : Span p.src p.pos (sep ++ v) q.pos := by
        have := hsp1.trans (hq1 ▸ hsp2); rw [hvt]; simpa using this
      obtain ⟨st', L'', hI'', hpre, htext⟩ := finish_arr hI hI2 (opener_arr hI) (ho2.trans ho1) hf2 hsp
      exact ⟨q, fr', st', L'', hrun1.trans hrun2, hI'', rest_of_span hsp hh, rd_eq (by omega), hpre,
        htext, hsp⟩
  · intro p fr f sk slot st large pre T ms C rest sep cs u w v R s j hn hI hlv h hsep hc hu hwu hw hv
      hR hW hd hfr
    have hh : scan.rest p.src p.pos = ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))) ++ R := by
      rw [h]; simp
    rcases den_cases hv with hs | ⟨es, t, rfl, hvt, hfwd⟩ | ⟨ms', t, rfl, hvt, hfwd⟩
    · obtain ⟨q, fr', ls', hrun, hI', hN, hl, hsp, hrd⟩ :=
        step_scalar_obj hfl hI hlv hroom h hsep hc hu hwu hw hv hR hs hd hfr
      obtain ⟨F', L', rfl, ho, hf⟩ := next_put hN hl
      obtain ⟨sk', slot', st', large', C', hI''⟩ := finish_obj hI hI' ho hf hsp hsep hc hwu hw hv
      exact ⟨q, fr', sk', slot', st', large', C', hrun, hI'', rest_of_span hsp hh, hrd, hsp⟩
    all_goals
      have hpos := within_pos hW (by simp [Scalar])
      obtain ⟨q1, fr1, nf, nfL, ⟨F1, L1⟩, place, hrun1, hI1, ⟨sc, P, -, hop⟩, hfl1, ho1, hms1, hsp1,
          hrd1⟩ :=
        step_open_obj hfl hI hlv (by omega) (x := t) (R := R) (by rw [hvt] at h; exact h) hsep hc hu hwu hw (by decide) hfr
      simp only at hfl1 ho1 hms1
      subst hfl1
      have hq1 : q1.src = p.src := hI1.2.1.trans hI.2.1.symm
      obtain ⟨q, fr', F', L', hrun2, hI2, ho2, hf2, hsp2, hrd2⟩ :=
        nested hfl ih hroom hI1 (by omega)
          (fun k hk => by simp only [keyOf, Option.some.injEq] at hk; subst hk; rw [hms1]; exact hfr) hop
          (by first | exact .inl ⟨rfl, _, rfl, hfwd⟩ | exact .inr ⟨rfl, _, rfl, hfwd⟩)
          (by rw [show q1.remaining_depth.val = p.remaining_depth.val - 1 by omega]; exact hW) hd
          (by rw [hvt] at hn; simp only [List.length_append, List.length_cons] at hn; omega)
          (R := R) (by rw [hq1]; exact rest_of_span hsp1 (R := t ++ R) (by rw [h, hvt]; simp))
      have hsp : Span p.src p.pos ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))) q.pos := by
        have := hsp1.trans (hq1 ▸ hsp2); rw [hvt]; simpa using this
      obtain ⟨sk', slot', st', large', C', hI''⟩ :=
        finish_obj hI hI2 (ho2.trans ho1) hf2 hsp hsep hc hwu hw hv
      exact ⟨q, fr', sk', slot', st', large', C', hrun1.trans hrun2, hI'', rest_of_span hsp hh,
        rd_eq (by omega), hsp⟩

end json.read
