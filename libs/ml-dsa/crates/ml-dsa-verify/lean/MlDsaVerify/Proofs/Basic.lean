/-
Lemmas the proofs share: the coefficient-wise loop over a 256-entry array that every `*_poly`
helper and several transforms run, and facts about `Int.bmod` at 32 bits.
-/
import MlDsaVerify.Funs

open Aeneas Aeneas.Std Result

namespace MlDsaVerify

theorem list_take_succ_map_set {α : Type _} (l : List α) (g : α → α) (i : Nat) (hi : i < l.length) :
    ((l.take i).map g ++ l.drop i).set i (g l[i]) = (l.take (i + 1)).map g ++ l.drop (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.sub_self]
  rw [List.drop_eq_getElem_cons hi, List.set_cons_zero]

theorem list_getElem_mid {α : Type _} (l : List α) (g : α → α) (i : Nat) (hi : i < l.length) :
    ((l.take i).map g ++ l.drop i)[i]'(by simp; omega) = l[i] := by
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.sub_self,
    List.getElem_drop, Nat.add_zero]

/-- A loop that replaces each entry `x` of a 256-entry array by `g x`, in index order, given that
the step `f` returns `g x` on every entry that satisfies `P`. -/
theorem map_loop_spec {α : Type} {body : Array α 256#usize × Std.Usize →
      Result (ControlFlow (Array α 256#usize × Std.Usize) (Array α 256#usize))}
    (f : α → Result α) (g : α → α) (P : α → Prop)
    (hf : ∀ x, P x → f x = ok (g x))
    (hbody : ∀ a i, body (a, i) =
      if i < 256#usize then (do
        let x ← Array.index_usize a i
        let y ← f x
        let a1 ← Array.update a i y
        let i1 ← i + 1#usize
        ok (ControlFlow.cont (a1, i1)))
      else ok (ControlFlow.done a))
    (a : Array α 256#usize) (hP : ∀ x ∈ a.val, P x) :
    loop body (a, 0#usize) ⦃ r => r.val = a.val.map g ⦄ := by
  have hlen : a.val.length = 256 := a.property
  apply loop.spec_decr_nat (fun (p : Array α 256#usize × Std.Usize) => 256 - p.2.val)
    (fun p => p.2.val ≤ 256 ∧ p.1.val = (a.val.take p.2.val).map g ++ a.val.drop p.2.val)
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    simp only at hi hb ⊢
    rw [hbody]
    split
    · rename_i hlt
      have hlt' : i.val < 256 := by scalar_tac
      have hbl : b.val.length = 256 := b.property
      step as ⟨x, hx⟩
      have hx' : x = a.val[i.val] := by
        rw [hx]; simp only [hb]; exact list_getElem_mid _ _ _ (by omega)
      rw [hf x (by rw [hx']; exact hP _ (List.getElem_mem _))]
      simp only [bind_ok]
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ha1, Array.set_val_eq, hb, hx', hi1]
      exact list_take_succ_map_set _ _ _ (by omega)
    · rename_i hge
      simp only [WP.spec_ok]
      have : i.val = 256 := by scalar_tac
      rw [hb, this, List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp
  · simp

/-- `map_loop_spec` with a relation: a loop that replaces each entry `x` of a 256-entry array, in
index order, by what the step `f` returns, given that `f` returns some `y` with `R x y` on every
entry that satisfies `P`. -/
theorem map_loop_rel_spec {α : Type} [Inhabited α] {body : Array α 256#usize × Std.Usize →
      Result (ControlFlow (Array α 256#usize × Std.Usize) (Array α 256#usize))}
    (f : α → Result α) (R : α → α → Prop) (P : α → Prop)
    (hf : ∀ x, P x → f x ⦃ y => R x y ⦄)
    (hbody : ∀ a i, body (a, i) =
      if i < 256#usize then (do
        let x ← Array.index_usize a i
        let y ← f x
        let a1 ← Array.update a i y
        let i1 ← i + 1#usize
        ok (ControlFlow.cont (a1, i1)))
      else ok (ControlFlow.done a))
    (a : Array α 256#usize) (hP : ∀ j < 256, P a.val[j]!) :
    loop body (a, 0#usize) ⦃ r => ∀ j < 256, R a.val[j]! r.val[j]! ⦄ := by
  have hlen : a.val.length = 256 := a.property
  apply loop.spec_decr_nat (fun (p : Array α 256#usize × Std.Usize) => 256 - p.2.val)
    (fun p => p.2.val ≤ 256 ∧ (∀ j < p.2.val, R a.val[j]! p.1.val[j]!) ∧
      (∀ j, p.2.val ≤ j → p.1.val[j]! = a.val[j]!))
  · rintro ⟨b, i⟩ ⟨hi, hdone, hrest⟩
    simp only at hi hdone hrest ⊢
    rw [hbody]
    split
    · rename_i hlt
      have hlt' : i.val < 256 := by scalar_tac
      have hbl : b.val.length = 256 := b.property
      step as ⟨x, hx⟩
      have hx' : x = a.val[i.val]! := by
        rw [hx, ← hrest i.val (le_refl _)]; simp [hbl, hlt']
      have := hf x (by rw [hx']; exact hP _ hlt')
      apply WP.spec_bind this
      intro y hy
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro j hj
        rw [ha1, Array.set_val_eq]
        by_cases hji : j = i.val
        · subst hji; rw [← hx']; simp_lists; exact hy
        · have := hdone j (by scalar_tac)
          rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
          exact this
      · intro j hj
        rw [ha1, Array.set_val_eq]
        simp_lists
        exact hrest j (by scalar_tac)
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      exact hdone j (by scalar_tac)
  · refine ⟨by simp, by simp, by simp⟩
