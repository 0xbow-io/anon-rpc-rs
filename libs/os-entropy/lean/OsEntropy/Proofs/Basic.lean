/-
What every proof of the fill loops uses: a terminating computation's value, a loop run to its end
under a relation between each state and the loop's result, and the slice writes the loops make.
-/
module
public import Aeneas
public import OsEntropy.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace os_entropy

/-- A computation whose triple holds returns a value, which meets the postcondition. -/
theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => simp at h
  | div => simp at h

/-- What one pass of a loop from `x` must do: end with a result `R` relates to `x`, or continue
to a state that meets `inv`, with a smaller measure, whose results `R` relates to `x` too. -/
def Steps {α β : Type _} (inv : α → Prop) (measure : α → Nat) (R : α → β → Prop) (x : α) :
    ControlFlow α β → Prop
  | .done y => R x y
  | .cont x' => inv x' ∧ measure x' < measure x ∧ ∀ y, R x' y → R x y

/-- A loop whose every step from a state that meets `inv` returns, and either ends with a result
`R` relates to that state or continues to a state that meets `inv`, with a smaller measure, whose
results `R` relates to the earlier state too, ends with a result that `R` relates to its start. -/
theorem loop_run {α β : Type _} (body : α → Result (ControlFlow α β)) (measure : α → Nat)
    (inv : α → Prop) (R : α → β → Prop)
    (step : ∀ x, inv x → body x ⦃ c => Steps inv measure R x c ⦄)
    (x : α) (hx : inv x) : loop body x ⦃ y => R x y ⦄ := by
  apply loop.spec_decr_nat measure (fun x' => inv x' ∧ ∀ y, R x' y → R x y) (R x) body x
  · rintro x' ⟨hi, hr⟩
    apply WP.spec_mono (step x' hi)
    intro c hstep
    cases c with
    | done y => exact hr y hstep
    | cont x'' =>
      simp only [Steps] at hstep
      exact ⟨⟨hstep.1, fun y hy => hr y (hstep.2.2 y hy)⟩, hstep.2.1⟩
  · exact ⟨hx, fun _ h => h⟩

/-- `get_mut` on a range inside the slice lends that range, and takes back a slice of the same
length in its place. -/
theorem range_get_mut_spec {T : Type _} (s : Slice T) (start stop : Std.Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ s.val.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s
      { start := start, «end» := stop } ⦃ o back =>
      (∃ x : Slice T, o = some x ∧ x.val = List.slice start.val stop.val s.val) ∧
      ∀ y : Slice T, y.val.length = stop.val - start.val →
        (back (some y)).val = List.setSlice! s.val start.val y.val ⦄ := by
  simp only [core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> scalar_tac))]
  simp only [WP.spec_ok]
  refine ⟨⟨_, rfl, by simp [Slice.from_val]⟩, fun y hy => ?_⟩
  have hy' : y.length = stop - start := by scalar_tac
  simp only [hy', _root_.dite_true]
  exact Slice.from_val _ _

/-- Writing `out` back at `start`, when it fits, keeps what comes before and after it. -/
theorem setSlice_fits {α : Type _} (l out : List α) (start : Nat)
    (h : start + out.length ≤ l.length) :
    l.setSlice! start out = l.take start ++ out ++ l.drop (start + out.length) := by
  simp only [List.setSlice!]
  have : min out.length (l.length - start) = out.length := by omega
  rw [this, List.take_of_length_le (le_refl _)]

end os_entropy
