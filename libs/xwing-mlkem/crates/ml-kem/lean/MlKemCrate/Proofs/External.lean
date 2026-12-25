/-
The ct-choice and ct-wipe operations `MlKemCrate.FunsExternal` defines by hand are those crates'
extractions. The extraction gives this crate its own copies of the traits, `ct_choice::CtSelect`
with the two methods it calls and ct-wipe's `Wipe` and `Plain`, so each theorem takes an instance
of the other crate's trait with the same methods, and the premises that crate's proofs take.
-/
import MlKemCrate.Proofs.Arith
import Ct.Proofs.Collections
import CtWipe.Proofs.Model

open Aeneas Aeneas.Std Result

namespace MlKemCrate.External

/-- `CtSelect::ct_assign`'s default method is ct-choice's. -/
theorem ct_assign_default_eq {T : Type} (inst : ml_kem.ct_choice.traits.CtSelect T)
    (C : ct_choice.traits.CtSelect T) (h : C.ct_select = inst.ct_select) :
    ml_kem.ct_choice.traits.CtSelect.ct_assign.default inst =
      ct_choice.traits.CtSelect.ct_assign.default C := by
  funext a b c
  simp only [ml_kem.ct_choice.traits.CtSelect.ct_assign.default,
    ct_choice.traits.CtSelect.ct_assign.default, h]

/-- Selecting item by item down two lists. -/
theorem mapM_select {T : Type} (sel : T → T → ct_choice.choice.Choice → Result T)
    (c : ct_choice.choice.Choice) (x : Bool) (hs : ∀ a b, sel a b c = ok (if x then b else a)) :
    ∀ (l₁ l₂ : List T), l₁.length = l₂.length →
      (List.zip l₁ l₂).mapM (fun (p : T × T) => sel p.1 p.2 c) = ok (if x then l₂ else l₁)
  | [], [], _ => by cases x <;> rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    rw [mapM_select sel c x hs l₁ l₂ (by simpa using h), hs]
    cases x <;> simp only [bind_tc_ok, pure_tc_eq, Bool.false_eq_true, ↓reduceIte]

/-- An array's `ct_select` is ct-choice's, for an item type whose `ct_select` selects. -/
theorem array_ct_select_eq {T : Type} {N : Std.Usize} (inst : ml_kem.ct_choice.traits.CtSelect T)
    (C : ct_choice.traits.CtSelect T) (h : C.ct_select = inst.ct_select) (hs : ct_choice.Selects C)
    (f t : Array T N) (c : ct_choice.choice.Choice) (x : Bool) (hc : ct_choice.IsChoice c x) :
    ml_kem.Array.Insts.Ct_choiceTraitsCtSelect.ct_select inst f t c =
      ct_choice.Array.Insts.Ct_choiceTraitsCtSelect.ct_select C f t c := by
  have hsel : ∀ a b, inst.ct_select a b c = ok (if x then b else a) := fun a b => by
    obtain ⟨r, hr, e⟩ := MlKemCrate.eq_ok_of_spec (h ▸ hs a b c x hc)
    rw [hr, e]
  obtain ⟨r, hr, e⟩ := MlKemCrate.eq_ok_of_spec (ct_choice.array_ct_select_spec C hs f t c x hc)
  rw [hr, e]
  simp only [ml_kem.Array.Insts.Ct_choiceTraitsCtSelect.ct_select]
  rw [mapM_select inst.ct_select c x hsel f.val t.val (by rw [f.property, t.property]), bind_ok]
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [dite_cond_eq_true (eq_true f.property)]
    exact congrArg ok (Aeneas.Std.Array.ext _ _ (Array.from_val _ _))
  · simp only [↓reduceIte]
    rw [dite_cond_eq_true (eq_true t.property)]
    exact congrArg ok (Aeneas.Std.Array.ext _ _ (Array.from_val _ _))

/-- A `Plain` value's wipe is ct-wipe's, for a type whose default is `d` and copies itself. -/
theorem blanket_wipe_eq {T : Type} (P : ml_kem.ct_wipe.wipe.Plain T) (Q : ct_wipe.wipe.Plain T)
    (h : Q.coredefaultDefaultInst = P.coredefaultDefaultInst) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d)
    (hc : Q.coremarkerCopyInst.cloneInst.clone d = ok d) (x : T) :
    ml_kem.ct_wipe.wipe.Wipe.Blanket.wipe P x = ct_wipe.wipe.Wipe.Blanket.wipe Q x := by
  rw [ct_wipe.plain_wipe_model Q d (h ▸ hd) hc x, h]
  rfl

/-- An array's wipe is ct-wipe's, for an item type whose wipe ct-wipe's proofs cover. -/
theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : ct_wipe.wipe.Wipe T) (f : T → T) (w : Nat)
    (hW : ct_wipe.Wipes W f w) (hw : N.val * w ≤ Usize.max) (a : Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe ⟨W.wipe⟩ a = ct_wipe.Array.Insts.Ct_wipeWipeWipe.wipe W a :=
  (ct_wipe.array_wipe_model W f w hW hw a).symm

end MlKemCrate.External
