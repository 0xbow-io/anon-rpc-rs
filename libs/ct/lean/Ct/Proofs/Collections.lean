/-
The slice and array implementations of `CtEq` and `CtSelect` (`src/traits.rs`), proven on the
extracted code for every input and every item type whose own implementation meets the word
specifications: a slice's or array's `ct_difference` is zero exactly when the two are equal, and
an array's `ct_select` returns `if_true` for a true choice and `if_false` for a false one.
-/
import Ct.Proofs.Words

open Aeneas Aeneas.Std Result

namespace ct_choice

/-- What an item type's `ct_select` promises, as the word implementations meet it. -/
def Selects {T : Type _} (inst : traits.CtSelect T) : Prop :=
  ∀ f t c x, IsChoice c x → inst.ct_select f t c ⦃ r => r = if x then t else f ⦄

/-- What an item type's `ct_difference` promises, as the word implementations meet it. -/
def Distinguishes {T : Type _} (inst : traits.CtEq T) : Prop :=
  ∀ a b, inst.ct_difference a b ⦃ d => Differs a b d ⦄

theorem or_zero (d e : Std.U64) : (d ||| e).val = 0 ↔ d.val = 0 ∧ e.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]

/-- The slice comparison's loop: the accumulated difference stays zero exactly while the items
read so far are equal. -/
theorem slice_difference_loop_spec {T : Type _} (inst : traits.CtEq T) (h : Distinguishes inst)
    (s t : Slice T) (hlen : s.length = t.length) (d : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ s.length) (hd : d.val = 0 ↔ ∀ j < i.val, s.val[j]? = t.val[j]?) :
    Slice.Insts.Ct_choiceTraitsCtEq.ct_difference_loop inst s t d i ⦃ r =>
      r.val = 0 ↔ ∀ j < s.length, s.val[j]? = t.val[j]? ⦄ := by
  unfold Slice.Insts.Ct_choiceTraitsCtEq.ct_difference_loop
  apply loop.spec_decr_nat (fun (p : Std.U64 × Std.Usize) => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ (p.1.val = 0 ↔ ∀ j < p.2.val, s.val[j]? = t.val[j]?))
  · rintro ⟨d, i⟩ ⟨hi, hd⟩
    simp only at hi hd ⊢
    unfold Slice.Insts.Ct_choiceTraitsCtEq.ct_difference_loop.body
    dsimp only
    split
    · rename_i hlt
      have hst : s.val.length = t.val.length := hlen
      have hlt' : i.val < s.val.length := by have := Slice.len_val s; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with h x y as ⟨e, he⟩
      step as ⟨e', he'⟩
      step as ⟨d1, hd1, hd1'⟩
      step as ⟨i1, hi1⟩
      unfold Differs at he
      subst he'
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hd1, or_zero, hd, he, hi1, hx, hy]
      constructor
      · rintro ⟨hall, heq⟩ j hj
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem (by omega), heq]
        · exact hall j (by omega)
      · intro hall
        refine ⟨fun j hj => hall j (by omega), ?_⟩
        have := hall i.val (by omega)
        rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
    · rename_i hge
      rw [WP.spec_ok]
      simp only
      have : i.val = s.length := by have := Slice.len_val s; scalar_tac
      rw [hd, this]
  · exact ⟨hi, hd⟩

theorem slice_eq_iff {T : Type _} (s t : Slice T) (hlen : s.length = t.length) :
    (∀ j < s.length, s.val[j]? = t.val[j]?) ↔ s = t := by
  constructor
  · intro hall
    apply Slice.ext
    apply List.ext_getElem? 
    intro j
    by_cases hj : j < s.length
    · exact hall j hj
    · have hs : s.val.length = t.val.length := hlen
      have hj' : s.val.length ≤ j := Nat.le_of_not_lt hj
      rw [List.getElem?_eq_none hj', List.getElem?_eq_none (by omega)]
  · intro e j _; rw [e]

/-- A slice's `ct_difference`: zero exactly when the slices are equal, lengths included. -/
@[step] theorem slice_ct_difference_spec {T : Type _} (inst : traits.CtEq T)
    (h : Distinguishes inst) (s t : Slice T) :
    Slice.Insts.Ct_choiceTraitsCtEq.ct_difference inst s t ⦃ d => Differs s t d ⦄ := by
  unfold Slice.Insts.Ct_choiceTraitsCtEq.ct_difference Differs
  dsimp only
  split
  · rename_i hne
    rw [WP.spec_ok]
    have : s.length ≠ t.length := by simpa using hne
    constructor
    · intro h1; simp at h1
    · intro e; rw [e] at this; exact absurd rfl this
  · rename_i heq
    have hlen : s.length = t.length := by simpa using heq
    have := slice_difference_loop_spec inst h s t hlen 0#u64 0#usize (by simp) (by simp)
    simp only [slice_eq_iff s t hlen] at this
    exact this

/-- An array's `ct_difference`: zero exactly when the arrays are equal. -/
@[step] theorem array_ct_difference_spec {T : Type _} {N : Std.Usize} (inst : traits.CtEq T)
    (h : Distinguishes inst) (a b : Array T N) :
    Array.Insts.Ct_choiceTraitsCtEq.ct_difference inst a b ⦃ d => Differs a b d ⦄ := by
  unfold Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  simp only [lift, bind_ok]
  have key : a.to_slice = b.to_slice ↔ a = b := by
    constructor
    · intro e
      apply Aeneas.Std.Array.ext
      have := congrArg (fun s => s.val) e
      simpa [Array.val_to_slice] using this
    · intro e; rw [e]
  have := slice_ct_difference_spec inst h a.to_slice b.to_slice
  unfold Differs at this ⊢
  simpa only [key] using this

/-- The array select's loop: the items before `i` are chosen and the rest are still
`if_false`'s. -/
theorem array_select_loop_spec {T : Type _} {N : Std.Usize} (inst : traits.CtSelect T)
    (h : Selects inst) (f t : Array T N) (c : Std.U64) (x : Bool) (hc : IsChoice c x)
    (out : Array T N) (i : Std.Usize) (hi : i.val ≤ N.val)
    (hout : ∀ j, out.val[j]? = if j < i.val then (if x then t.val[j]? else f.val[j]?)
      else f.val[j]?) :
    Array.Insts.Ct_choiceTraitsCtSelect.ct_select_loop inst f t c out i ⦃ r =>
      r = if x then t else f ⦄ := by
  unfold Array.Insts.Ct_choiceTraitsCtSelect.ct_select_loop
  apply loop.spec_decr_nat (fun (p : Array T N × Std.Usize) => N.val - p.2.val)
    (fun p => p.2.val ≤ N.val ∧ ∀ j, p.1.val[j]? = if j < p.2.val
      then (if x then t.val[j]? else f.val[j]?) else f.val[j]?)
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout ⊢
    unfold Array.Insts.Ct_choiceTraitsCtSelect.ct_select_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      have hf : i.val < f.val.length := by rw [Array.length_eq]; exact hlt'
      have ht : i.val < t.val.length := by rw [Array.length_eq]; exact hlt'
      have ho : i.val < out.val.length := by rw [Array.length_eq]; exact hlt'
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step with h y z c x hc as ⟨w, hw⟩
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j
      rw [ha, Array.set_val_eq, List.getElem?_set, hi1]
      by_cases hji : i.val = j
      · subst hji
        simp only [ho, ↓reduceIte, Nat.lt_add_one]
        rw [hw, hy, hz]
        cases x <;> simp [List.getElem?_eq_getElem hf, List.getElem?_eq_getElem ht]
      · simp only [hji, ↓reduceIte]
        rw [hout j]
        by_cases hj : j < i.val
        · simp [hj, show j < i.val + 1 by omega]
        · simp [hj, show ¬ j < i.val + 1 by omega]
    · rename_i hge
      rw [WP.spec_ok]
      simp only
      have hiN : i.val = N.val := by scalar_tac
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem?
      intro j
      rw [hout j, hiN]
      by_cases hj : j < N.val
      · cases x <;> simp [hj]
      · cases x <;> simp [hj]
  · exact ⟨hi, hout⟩

/-- An array's `ct_select`: `if_true` for a true choice, `if_false` for a false one. -/
@[step] theorem array_ct_select_spec {T : Type _} {N : Std.Usize} (inst : traits.CtSelect T)
    (h : Selects inst) (f t : Array T N) (c : Std.U64) (x : Bool) (hc : IsChoice c x) :
    Array.Insts.Ct_choiceTraitsCtSelect.ct_select inst f t c ⦃ r => r = if x then t else f ⦄ := by
  unfold Array.Insts.Ct_choiceTraitsCtSelect.ct_select
  exact array_select_loop_spec inst h f t c x hc f 0#usize (by simp) (by intro j; simp)

end ct_choice
