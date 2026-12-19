import AesGcm.Funs

/-!
# ct-wipe's wipes return

The wipes (`FunsExternal.lean`) write each element's default value, so they always succeed. The
proofs need only that: a wiped value is dead after the wipe.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Wipe

theorem mapM_ok {α β : Type} (f : α → Result β) (g : α → β) (hf : ∀ x, f x = ok (g x))
    (l : List α) : l.mapM f = ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, hf, ih, bind_tc_ok, List.map_cons]
    rfl

theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) (a : Array T N) :
    ∃ r, Array.Insts.Ct_wipeWipeWipe.wipe W a = ok r := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  rw [mapM_ok _ g hW]
  simp

theorem blanket_eq {T : Type} (P : ct_wipe.wipe.Plain T) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d) (x : T) :
    (ct_wipe.wipe.Wipe.Blanket P).wipe x = ok d := hd

theorem array_wipe_fn {T : Type} {N : Std.Usize} (W : ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) :
    ∃ G : Array T N → Array T N, ∀ a, (Array.Insts.Ct_wipeWipeWipe N W).wipe a = ok (G a) := by
  refine ⟨fun a => Classical.choose (array_wipe_eq W g hW a), fun a => ?_⟩
  exact Classical.choose_spec (array_wipe_eq W g hW a)

@[step] theorem wipe_u8s {N : Std.Usize} (a : Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun _ => 0#u8) (blanket_eq U8.Insts.Ct_wipeWipePlain _ rfl) a
  rw [hr]; simp

@[step] theorem wipe_u64s {N : Std.Usize} (a : Array Std.U64 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U64.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun _ => 0#u64) (blanket_eq U64.Insts.Ct_wipeWipePlain _ rfl) a
  rw [hr]; simp

@[step] theorem wipe_u128s {N : Std.Usize} (a : Array Std.U128 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U128.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun _ => 0#u128) (blanket_eq U128.Insts.Ct_wipeWipePlain _ rfl) a
  rw [hr]; simp

@[step] theorem wipe_u8s_arrays {M N : Std.Usize} (a : Array (Array Std.U8 M) N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (Array.Insts.Ct_wipeWipeWipe M
      (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  obtain ⟨G, hG⟩ := array_wipe_fn (N := M) _ (fun _ => 0#u8) (blanket_eq U8.Insts.Ct_wipeWipePlain _ rfl)
  obtain ⟨r, hr⟩ := array_wipe_eq _ G hG a
  rw [hr]; simp

@[step] theorem wipe_u64s_arrays {M N : Std.Usize} (a : Array (Array Std.U64 M) N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (Array.Insts.Ct_wipeWipeWipe M
      (ct_wipe.wipe.Wipe.Blanket U64.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  obtain ⟨G, hG⟩ := array_wipe_fn (N := M) _ (fun _ => 0#u64) (blanket_eq U64.Insts.Ct_wipeWipePlain _ rfl)
  obtain ⟨r, hr⟩ := array_wipe_eq _ G hG a
  rw [hr]; simp

end AesGcm.Wipe
