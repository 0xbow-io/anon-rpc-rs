import AeadCiphers.Funs

/-!
# `sealed_vec`

The vector forms of both AEADs, on every target, end in this crate's `sealed_vec`: the tag
appended to the sealed buffer, or the buffer wiped and the error returned.
-/

open Aeneas Aeneas.Std Result
open aead_ciphers

namespace AeadCiphers.SealedVec

theorem wipe_u8_spec (s : Slice Std.U8) :
    ct.wipe s ⦃ _ => True ⦄ := by
  unfold ct.wipe Slice.Insts.Ct_wipeWipeWipe.wipe
  have hm : ∀ l : List Std.U8,
      l.mapM (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe =
        ok (l.map fun _ => core.default.DefaultU8.default) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.mapM_cons, ih, ct_wipe.wipe.Wipe.Blanket.wipe, U8.Insts.Ct_wipeWipePlain,
        core.default.DefaultU8]
      simp [Functor.map]
  rw [hm]
  simp only [Aeneas.Std.bind_ok]
  split
  · simp only [WP.spec_ok]
  · rename_i h; exact absurd (by simp) h

theorem host_ok (v : alloc.vec.Vec Std.U8) (t : Array Std.U8 16#usize) :
    vector.sealed_vec v (.Ok t) = (do
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t.to_slice
      ok (.Ok v1)) := by
  unfold vector.sealed_vec
  simp only [lift, bind_ok]

theorem host_err (v : alloc.vec.Vec Std.U8) (e : error.Error) :
    vector.sealed_vec v (.Err e) ⦃ r => r = .Err e ⦄ := by
  unfold vector.sealed_vec
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
  step with wipe_u8_spec v.slice

end AeadCiphers.SealedVec
