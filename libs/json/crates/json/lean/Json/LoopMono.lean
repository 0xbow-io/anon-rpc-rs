/-
`loop` is monotone in its body. Aeneas's library proves the monotonicity of `bind` but not of
`loop`, so a recursive function whose loop calls it back, as the `Value` and `Map` encoders do,
can't be a `partial_fixpoint` without this.
-/
module
public import Aeneas
import all Init.Internal.Order.Basic

@[expose] public section
open Aeneas Aeneas.Std Lean.Order

namespace json

/-- `loop body x` grows with `body`: a body that answers more makes the loop answer more. -/
@[partial_fixpoint_monotone]
theorem loop_mono {γ : Sort w} [PartialOrder γ] {α : Type u} {β : Type v}
    (body : γ → α → Result (ControlFlow α β)) (x : α) (h : monotone body) :
    monotone (fun g => loop (body g) x) := by
  intro g₁ g₂ hg
  suffices hl : loop (body g₁) ⊑ loop (body g₂) from hl x
  apply loop.fixpoint_induct (body g₁) (fun l => l ⊑ loop (body g₂))
  · unfold admissible
    intro c hc hall
    exact csup_le hc hall
  · intro l hl y
    rw [loop.eq_1 (body g₂) y]
    have hb := bind_mono
      (fun p : Result (ControlFlow α β) ×' (ControlFlow α β → Result β) => p.1)
      (fun p r => p.2 r) (PProd.monotone_fst (f := fun p => p) Lean.Order.monotone_id)
      (monotone_of_monotone_apply _
        (fun r => monotone_apply r _ (PProd.monotone_snd (f := fun p => p) Lean.Order.monotone_id)))
    apply hb ⟨_, _⟩ ⟨_, _⟩
    constructor
    · exact h g₁ g₂ hg y
    · intro r; cases r
      · exact hl _
      · exact PartialOrder.rel_refl

end json
