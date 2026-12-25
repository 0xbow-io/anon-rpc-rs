/-
The facts about the backend that the 64-bit proofs of this crate read beyond ecc-25519's, stated
for i686: the literal one of `field::radix25` and the DIT guard, which is empty there. Each
has the name and the shape of its 64-bit counterpart, which is how `X25519.I686.Transport` finds
it.
-/
import X25519.I686.Transport
import Ecc25519.I686.Proofs.Field

open Aeneas Aeneas.Std Result

namespace x25519.i686

open Ecc25519 hiding Bounded Carried Elem Loose LooseElem Repr limb
open _root_.ecc_25519.i686

theorem elem_one : Elem _root_.ecc_25519.i686.field.radix25.FieldElement.ONE 1 := one_elem

theorem guard_set_spec : ecc_field.dit.no_dit.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.no_dit.Guard.set
  exact (WP.spec_ok (p := fun _ => True) (() : ecc_field.dit.no_dit.Guard)).mpr trivial

end x25519.i686
