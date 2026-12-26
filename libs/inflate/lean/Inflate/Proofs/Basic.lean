/-
What the proofs share: the loop rule, a terminating computation's value, the byte values of a
slice, and `ByteArray.foldl` as a fold over the bytes' list.
-/
import Aeneas
import Inflate.Funs
open Aeneas Aeneas.Std Result

namespace inflate_decoder

/-- The byte values of a list of `u8`s. -/
abbrev nats (l : List Std.U8) : List Nat := l.map (·.val)

/-- What one round of a loop body must establish: when the loop goes on, the invariant again with a
smaller measure, and any result the rest of the loop gives from there also satisfies `R` from
here; when the loop ends, `R` of the result. -/
def Steps {α β : Type _} (inv : α → Prop) (measure : α → Nat) (R : α → β → Prop) (x : α) :
    ControlFlow α β → Prop
  | ControlFlow.done y => R x y
  | ControlFlow.cont x' => inv x' ∧ measure x' < measure x ∧ ∀ y, R x' y → R x y

/-- A loop whose body keeps the invariant and lowers the measure each round terminates, and its
result satisfies `R` from the start. -/
theorem loop_run {α β : Type _} (body : α → Result (ControlFlow α β)) (measure : α → Nat)
    (inv : α → Prop) (R : α → β → Prop)
    (step : ∀ x, inv x → body x ⦃ c => Steps inv measure R x c ⦄)
    (x : α) (hx : inv x) : loop body x ⦃ y => R x y ⦄ := by
  apply loop.spec_decr_nat measure (fun x' => inv x' ∧ ∀ y, R x' y → R x y) (R x) body x
  · rintro x' ⟨hi, hr⟩
    apply WP.spec_mono (step x' hi)
    intro c hstep
    cases c with
    | done y => exact hr y hstep
    | cont x'' =>
      simp only [Steps] at hstep
      exact ⟨⟨hstep.1, fun y hy => hr y (hstep.2.2 y hy)⟩, hstep.2.1⟩
  · exact ⟨hx, fun _ h => h⟩

/-- A computation whose triple holds returns a value, which meets the postcondition. -/
theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => simp at h
  | div => simp at h

theorem byteArray_loop {β : Type _} (f : β → UInt8 → β) (arr : ByteArray) (h : arr.size ≤ arr.size) :
    ∀ (k j : Nat) (b : β), j + k = arr.size →
      ByteArray.foldlM.loop (m := Id) (fun b x => pure (f b x)) arr arr.size h k j b
        = (arr.data.toList.drop j).foldl f b := by
  intro k
  induction k with
  | zero =>
    intro j b hj
    unfold ByteArray.foldlM.loop
    have : ¬ j < arr.size := by omega
    simp only [this, _root_.dite_false]
    have hd : arr.data.toList.drop j = [] := by
      rw [List.drop_eq_nil_iff]; simp only [ByteArray.size, Array.length_toList] at *; omega
    rw [hd]; rfl
  | succ k ih =>
    intro j b hj
    unfold ByteArray.foldlM.loop
    have hlt : j < arr.size := by omega
    simp only [hlt, _root_.dite_true]
    show ByteArray.foldlM.loop (m := Id) (fun b x => pure (f b x)) arr arr.size h k (j + 1)
      (f b arr[j]) = _
    rw [ih (j + 1) _ (by omega)]
    have hj' : j < arr.data.toList.length := by
      simp only [ByteArray.size, Array.length_toList] at hlt ⊢; omega
    rw [List.drop_eq_getElem_cons hj']
    simp only [List.foldl_cons]
    rfl

/-- `ByteArray.foldl` folds over the bytes in order. -/
theorem byteArray_foldl {β : Type _} (f : β → UInt8 → β) (init : β) (arr : ByteArray) :
    arr.foldl f init = arr.data.toList.foldl f init := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Id.run, Nat.le_refl, _root_.dite_true, Nat.sub_zero]
  rw [byteArray_loop f arr _ arr.size 0 init (by omega), List.drop_zero]

/-- The specification's bytes of a list of `u8`s. -/
def bytesOf (l : List Std.U8) : ByteArray := ⟨(l.map fun b => UInt8.ofNat b.val).toArray⟩

theorem bytesOf_toList (l : List Std.U8) :
    (bytesOf l).data.toList.map (·.toNat) = nats l := by
  simp only [bytesOf, List.map_map, List.toList_toArray]
  apply List.map_congr_left
  intro b _
  have := b.hBounds
  simp only [Function.comp_apply]
  simp

end inflate_decoder
