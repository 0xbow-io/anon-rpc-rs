/-
The one fact about the backend that the host proofs of this crate read beyond ecc-25519's and that
differs on x86_64: the DIT guard, which is empty there. It has the name and the shape of its host
counterpart, which is how `X25519.X86.Transport` finds it. x86_64 compiles the host's field, so
the host's `elem_one` carries over.
-/
import X25519.X86.Transport

open Aeneas Aeneas.Std Result

namespace x25519.x86

theorem guard_set_spec : ecc_field.dit.no_dit.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.no_dit.Guard.set
  exact (WP.spec_ok (p := fun _ => True) (() : ecc_field.dit.no_dit.Guard)).mpr trivial

end x25519.x86
