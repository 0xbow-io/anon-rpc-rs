/-
Sorted maps: `from_sorted` takes entries that fit and are sorted by key.
-/
module
public import Json.Proofs.ValueAccept
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## The pools, on fresh keys -/

theorem sortedBy_complete : ∀ (l : List Entry), Fit l → Sorted l → sortedBy sortedFn l () = ok true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hf, hs => by
    rw [sortedBy_cons2, sorted_call_fit (hf a (by simp)) (hf b (by simp)), bind_ok]
    have hab : BLt (utf8 a.1) (utf8 b.1) := (List.pairwise_cons.mp hs).1 b (by simp)
    have hab' : (bytesCmp (utf8 a.1) (utf8 b.1) == .lt) = true := by
      unfold BLt at hab; rw [hab]; rfl
    simp only [hab', ite_true]
    exact sortedBy_complete (b :: rest) (fun e he => hf e (List.mem_cons_of_mem _ he))
      (List.pairwise_cons.mp hs).2

theorem from_sorted_ok {v : alloc.vec.Vec Entry} (hf : Fit v.val) (hs : Sorted v.val) :
    ∃ m, map.MapStringValue.from_sorted v = ok m := by
  unfold map.MapStringValue.from_sorted
  have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hb : core.slice.Slice.is_sorted_by sortedFn (alloc.vec.Vec.deref v) () = ok true := by
    unfold core.slice.Slice.is_sorted_by; rw [hdv]; exact sortedBy_complete _ hf hs
  simp only []
  rw [hb, bind_ok]
  simp only [massert, ite_true, bind_ok]
  change ∃ m, (if alloc.vec.Vec.len v > map.SMALL_MAX then _ else _) = ok m
  split
  · obtain ⟨ii, hii, hiv⟩ : ∃ ii, alloc.vec.IntoIteratorVec.into_iter v = ok ii ∧ ii.val = v.val :=
      ⟨_, rfl, rfl⟩
    have e : core.iter.traits.iterator.Iterator.collect.default
        (core.iter.traits.iterator.IteratorVecIntoIter Entry)
        (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair
          value.Value alloc.string.String.Insts.CoreCmpOrd) ii =
        alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
          alloc.string.String.Insts.CoreCmpOrd
          (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorVecIntoIter Entry)) ii :=
      rfl
    rw [hii, bind_ok, e, from_iter_vec _ ii ii rfl rfl (hiv ▸ hs), bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end json.read
