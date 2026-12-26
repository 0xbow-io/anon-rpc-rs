/-
`src/lib.rs`'s `double` and `ladder_step` on the extracted code: each computes RFC 7748 §5's
formulas (`Ecc25519.Ladder.dbl` and the step's `x₃`, `z₃`) in `F` on carried elements.
-/
import X25519.Funs
import Ecc25519.Proofs.LadderMath
import Ecc25519.Proofs.Field

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder

/-- RFC 7748 §5's `a24 = 121665` for curve25519, in `F`. -/
abbrev a24F : F := 121665

theorem elem_congr {a : field.FieldElement} {x y : F} (h : Elem a x) (e : x = y) : Elem a y :=
  e ▸ h

theorem double_spec {x2 z2 : field.FieldElement} {x z : F} (hx : Elem x2 x) (hz : Elem z2 z) :
    x25519.double x2 z2 ⦃ r => Elem r.1 (dbl a24F x z).1 ∧ Elem r.2 (dbl a24F x z).2 ⦄ := by
  unfold x25519.double
  step with add_for_mul hx hz as ⟨s, hs⟩
  step with sum_square hs as ⟨aa, haa⟩
  step with sub_for_mul hx hz as ⟨s1, hs1⟩
  step with sum_square hs1 as ⟨bb, hbb⟩
  step with sub_for_mul haa hbb as ⟨sp, hsp⟩
  step with fe_mul haa hbb as ⟨x21, hx21⟩
  step with sum_mul_a24 hsp as ⟨fe, hfe⟩
  step with add_for_mul haa hfe as ⟨s2, hs2⟩
  step with sum_mul_sum hs2 hsp as ⟨z21, hz21⟩
  exact ⟨hx21, elem_congr hz21 (by simp only [dbl]; ring)⟩

theorem ladder_step_spec {x1 x2 z2 x3 z3 : field.FieldElement} {u a b c d : F}
    (h1 : Elem x1 u) (h2 : Elem x2 a) (h3 : Elem z2 b) (h4 : Elem x3 c) (h5 : Elem z3 d) :
    x25519.ladder_step x1 x2 z2 x3 z3 ⦃ r =>
      Elem r.1 (dbl a24F a b).1 ∧ Elem r.2.1 (dbl a24F a b).2 ∧
      Elem r.2.2.1 (((c - d) * (a + b) + (c + d) * (a - b)) *
        ((c - d) * (a + b) + (c + d) * (a - b))) ∧
      Elem r.2.2.2 (u * (((c - d) * (a + b) - (c + d) * (a - b)) *
        ((c - d) * (a + b) - (c + d) * (a - b)))) ⦄ := by
  unfold x25519.ladder_step
  step with add_for_mul h2 h3 as ⟨sum2, hsum2⟩
  step with sub_for_mul h2 h3 as ⟨diff2, hdiff2⟩
  step with add_for_mul h4 h5 as ⟨sum3, hsum3⟩
  step with sub_for_mul h4 h5 as ⟨diff3, hdiff3⟩
  step with sum_mul_sum hdiff3 hsum2 as ⟨da, hda⟩
  step with sum_mul_sum hsum3 hdiff2 as ⟨cb, hcb⟩
  step with sum_square hsum2 as ⟨aa, haa⟩
  step with sum_square hdiff2 as ⟨bb, hbb⟩
  step with add_for_mul hda hcb as ⟨s, hs⟩
  step with sum_square hs as ⟨x31, hx31⟩
  step with sub_for_mul hda hcb as ⟨s1, hs1⟩
  step with sum_square hs1 as ⟨fe, hfe⟩
  step with fe_mul h1 hfe as ⟨z31, hz31⟩
  step with sub_for_mul haa hbb as ⟨sp, hsp⟩
  step with fe_mul haa hbb as ⟨x21, hx21⟩
  step with sum_mul_a24 hsp as ⟨fe1, hfe1⟩
  step with add_for_mul haa hfe1 as ⟨s2, hs2⟩
  step with sum_mul_sum hsp hs2 as ⟨z21, hz21⟩
  exact ⟨hx21, elem_congr hz21 (by simp only [dbl]), hx31, hz31⟩

end x25519
