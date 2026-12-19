/-
The two combiners. X-Wing's (draft-connolly-cfrg-xwing-kem §5.3) is SHA3-256 of `ss_M ‖ ss_X ‖
ct_X ‖ pk_X ‖ XWingLabel`; MLKEM1024-P384's (concrete-hybrid-kems §5.1.3, `C2PRICombiner` with
§4.3's SHA3-256 KDF) is SHA3-256 of `ss_PQ ‖ ss_T ‖ ct_T ‖ ek_T ‖ label`. The code absorbs the five
values into one incremental SHA3-256 in that order, which is the hash of their concatenation.
-/
import MlKemCrate.Proofs.MlKemApi
import XwingMlkemCrate.Proofs.Labels

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec
open MlKemCrate

namespace XwingMlkemCrate

/-- X-Wing's combiner is §5.3's `Combiner` on the bytes it is given. -/
theorem combiner_spec (ss_m ss_x ct_x pk_x : Array Std.U8 32#usize) :
    ∃ r, xwing_mlkem.xwing.combiner ss_m ss_x ct_x pk_x = ok r ∧
      specBytes r.val = XWing.Combiner (specBytes ss_m.val) (specBytes ss_x.val)
        (specBytes ct_x.val) (specBytes pk_x.val) := by
  apply Sample.ok_of_spec
  unfold xwing_mlkem.xwing.combiner
  step*
  simp only [specBytes_append, xwing_label, XWing.Combiner, List.nil_append, List.append_assoc,
    Array.val_to_slice, *]

/-- MLKEM1024-P384's combiner is §5.1.3's `C2PRICombiner` of §4.3's instance on the bytes it is
given. -/
theorem mlkem1024_p384_combiner_spec (ss_pq : Array Std.U8 32#usize)
    (ss_t : Array Std.U8 48#usize) (ct_t ek_t : Array Std.U8 97#usize) :
    ∃ r, xwing_mlkem.mlkem1024_p384.combiner ss_pq ss_t ct_t ek_t = ok r ∧
      specBytes r.val = Hybrid.MLKEM1024_P384.C2PRICombiner (specBytes ss_pq.val)
        (specBytes ss_t.val) (specBytes ct_t.val) (specBytes ek_t.val)
        Hybrid.MLKEM1024_P384.Label := by
  apply Sample.ok_of_spec
  unfold xwing_mlkem.mlkem1024_p384.combiner
  simp only [ml_kem.mlkem.SharedSecret.as_bytes, bind_ok]
  step*
  have hl := mlkem1024_p384_label
  simp only [Hybrid.MLKEM1024_P384] at hl
  simp only [specBytes_append, hl, Hybrid.GroupHybrid.C2PRICombiner, Hybrid.MLKEM1024_P384,
    Hybrid.sha3_256Kdf, List.nil_append, List.append_assoc, Array.val_to_slice, *]

end XwingMlkemCrate
