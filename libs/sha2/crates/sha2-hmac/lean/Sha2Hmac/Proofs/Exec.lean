import Aeneas

/-!
# From a specification to an equation

A `WP.spec` says what a program returns, and `ok_of_spec` names the value. The proofs that rewrite a
kernel's calls one by one, or that show two programs are the same one, need that equation.
-/

open Aeneas Aeneas.Std Result

namespace Sha2Hmac

theorem ok_of_spec {α : Type} {f : Result α} {p : α → Prop} (h : WP.spec f p) :
    ∃ r, f = ok r ∧ p r := by
  cases hm : f.match with
  | ok r =>
    have e := Result.match.isOk.mp hm
    rw [e, WP.spec_ok] at h
    exact ⟨r, e, h⟩
  | vis e k =>
    have e := Result.match.isVis.mp hm
    rw [e, WP.spec_vis] at h
    exact h.elim
  | div =>
    have e := Result.match.isDiv.mp hm
    rw [e, WP.spec_div] at h
    exact h.elim

/-- A program proved to return exactly `a`. -/
theorem eq_ok {α : Type} {f : Result α} {a : α} (h : WP.spec f (fun r => r = a)) : f = ok a := by
  obtain ⟨r, e, rfl⟩ := ok_of_spec h
  exact e

end Sha2Hmac
