/-
Wiping a byte array always succeeds. The hybrids wipe their X25519 shared value, their seed
expansion and their P-384 point through this crate's copy of ct-wipe's `Wipe`, which ml-kem's
`Encode.enc_wipe_u8` doesn't cover, so this is that theorem on this crate's copy.
-/
import MlKemCrate.Proofs.EncodeSecret
import XwingMlkemCrate.Funs

open Aeneas Aeneas.Std Result

namespace XwingMlkemCrate

@[step] theorem wipe_u8 {N : Std.Usize} (a : Std.Array Std.U8 N) :
    xwing_mlkem.Array.Insts.Ct_wipeWipeWipe.wipe
      (xwing_mlkem.ct_wipe.wipe.Wipe.Blanket xwing_mlkem.U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  unfold xwing_mlkem.Array.Insts.Ct_wipeWipeWipe.wipe
  obtain ⟨l', hl', hlen⟩ := MlKemCrate.Encode.enc_mapM_ok
    (xwing_mlkem.ct_wipe.wipe.Wipe.Blanket xwing_mlkem.U8.Insts.Ct_wipeWipePlain).wipe
    (fun _ => ⟨_, rfl⟩) a.val
  rw [hl']
  have : l'.length = N.val := by rw [hlen]; exact a.property
  simp [this]

end XwingMlkemCrate
