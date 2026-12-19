/-
The fact about the backend that the 64-bit proofs of this crate read beyond ecc-25519's, stated
for 32-bit ARM: the DIT guard, which is empty there. It has the name and the shape of its 64-bit
counterpart, which is how `Ed25519.Armv7.Transport` finds it.
-/
import Ed25519.Armv7.Transport

open Aeneas Aeneas.Std Result

namespace ed25519.armv7

theorem guard_set_spec : ecc_field.dit.no_dit.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.no_dit.Guard.set
  exact (WP.spec_ok (p := fun _ => True) (() : ecc_field.dit.no_dit.Guard)).mpr trivial

end ed25519.armv7
