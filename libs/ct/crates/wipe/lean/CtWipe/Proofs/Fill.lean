/-
The fills: `fill` and `fill_volatile` replace every item with the value, whichever way the target
keeps the stores.
-/
import CtWipe.Funs

open Aeneas Aeneas.Std Result

namespace ct_wipe

theorem copies_flatten {T : Type _} (n k : Nat) (v : T) :
    (List.replicate n (List.replicate k v)).flatten = List.replicate (n * k) v := by
  simp [List.flatten_replicate_replicate]

@[step] theorem volatile_each_spec {T : Type _} (c : core.marker.Copy T) (items : Slice T) (v : T) :
    fill.volatile_each c items v ⦃ r => r.val = List.replicate items.val.length v ⦄ := by
  simp [fill.volatile_each, WP.spec_ok]

theorem volatile_chunks_spec {T : Type _} (K : Std.Usize) (hK : 0 < K.val)
    (c : core.marker.Copy T) (items : Slice T) (v : T) :
    fill.volatile_chunks K c items v ⦃ r => r.val = List.replicate items.val.length v ⦄ := by
  unfold fill.volatile_chunks core.slice.Slice.as_chunks_mut fill.volatile_each
  rw [dite_eq_right (by omega : ¬ K.val = 0)]
  have hp : items.val.length ≤ Usize.max := items.property
  have hd := Nat.div_mul_le_self items.val.length K.val
  have e : (items.val.length / K.val) * K.val + (items.val.length - items.val.length / K.val * K.val)
      = items.val.length := by omega
  simp [Array.repeat, List.length_flatten, e, hp]

/-- A slice of a type with one value holds copies of that value. -/
theorem copies_of_one {T : Type _} (h : ∀ x y : T, x = y) (l : List T) (v : T) :
    l = List.replicate l.length v :=
  List.eq_replicate_of_mem fun x _ => h x v

/-- `fill_volatile` replaces every item. -/
@[step] theorem fill_volatile_spec {T : Type _} (c : core.marker.Copy T) (items : Slice T) (v : T) :
    fill.fill_volatile c items v ⦃ r => r.val = List.replicate items.val.length v ⦄ := by
  unfold fill.fill_volatile core.mem.size_of core.sync.atomic.compiler_fence
  simp only [bind_ok]
  split
  · rename_i h
    exact (WP.spec_ok _).mpr (copies_of_one ((sizeOf T).property h) items.val v)
  · apply WP.spec_bind (volatile_chunks_spec 16#usize (by simp) c items v)
    intro r hr
    simpa [WP.spec_ok] using hr
  · apply WP.spec_bind (volatile_chunks_spec 8#usize (by simp) c items v)
    intro r hr
    simpa [WP.spec_ok] using hr
  · simp [fill.volatile_each, WP.spec_ok]

/-- `fill` replaces every item, with the assembly barrier or without it, for a `clone` that copies
the value, as a `Copy` type's does. -/
@[step] theorem fill_spec {T : Type _} (c : core.marker.Copy T) (items : Slice T) (v : T)
    (hc : c.cloneInst.clone v = ok v) :
    fill.fill c items v ⦃ r => r.val = List.replicate items.val.length v ⦄ := by
  unfold fill.fill barrier.ASSEMBLY core.mem.size_of barrier.barrier
  simp only [bind_ok]
  split
  · split
    · apply WP.spec_bind (_root_.Aeneas.Std.core.slice.Slice.fill.spec c.cloneInst items v
        (by rw [hc, WP.spec_ok]))
      rintro r ⟨_, hr⟩
      simpa [WP.spec_ok] using hr
    · rename_i h
      have h0 : (sizeOf T).val.val = 0 := by simpa using h
      exact (WP.spec_ok _).mpr (copies_of_one ((sizeOf T).property h0) items.val v)
  · exact fill_volatile_spec c items v

end ct_wipe
