/-
The combiners' labels, byte for byte: X-Wing's `XWingLabel` (draft-connolly-cfrg-xwing-kem §5.3)
and MLKEM1024-P384's `MLKEM1024-P384` (concrete-hybrid-kems §4.3). Each is hashed into every
shared secret, so a wrong byte changes every key the crate derives while the code still agrees
with itself.
-/
import MlKemCrate.Proofs.Common
import XwingMlkemCrate.Funs
import XwingMlkem.Spec.XWing
import XwingMlkem.Spec.Hybrid.MlKem1024P384

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec
open MlKemCrate

namespace XwingMlkemCrate

/-- X-Wing's label is `XWingLabel`. -/
theorem xwing_label : specBytes xwing_mlkem.xwing.LABEL.val = XWing.XWingLabel := by
  unfold xwing_mlkem.xwing.LABEL
  rfl

/-- MLKEM1024-P384's label is the spec's `MLKEM1024-P384`. -/
theorem mlkem1024_p384_label :
    specBytes xwing_mlkem.mlkem1024_p384.LABEL.val = Hybrid.MLKEM1024_P384.Label := by
  unfold xwing_mlkem.mlkem1024_p384.LABEL
  decide

end XwingMlkemCrate
