/-
Lemmas the proofs share: what the slice lookups, conversions and queue operations the extracted
code calls return.
-/
import AnonRpcNox.Funs
open Aeneas Aeneas.Std Result ControlFlow

namespace AnonRpcNox.Basic
open anon_rpc_nox

theorem get_from {T : Type} (s : Slice T) (k : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := k } =
      ok (if k.val ≤ s.length then some (s.drop k) else none) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split <;> simp_all

theorem get_to {T : Type} (s : Slice T) (k : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := k } =
      ok (if h : k.val ≤ s.length then
        some (Slice.from (s.val.slice 0 k.val) (by scalar_tac)) else none) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split <;> simp_all

theorem get_range {T : Type} (s : Slice T) (a b : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } =
      ok (if h : a.val ≤ b.val ∧ b.val ≤ s.length then
        some (Slice.from (s.val.slice a.val b.val) (by scalar_tac)) else none) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split <;> simp_all

theorem get_usize {T : Type} (s : Slice T) (k : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s k =
      ok (if h : k.val < s.length then some (s.val[k.val]'h) else none) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get]
  split <;> simp_all

theorem usize_lt_64 (x : Std.Usize) : x.val < 2 ^ 64 := by
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits] <;> omega

theorem usize_max_le : Std.Usize.max < 2 ^ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> simp_all [Std.Usize.max, Usize.numBits]

theorem usize_max_ge : 4294967295 ≤ Std.Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;> simp_all [Std.Usize.max, Usize.numBits]

theorem usize_of_u64 (x : Std.U64) (h : x.val ≤ Std.Usize.max) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x =
      ok (.Ok (Std.Usize.ofNatCore x.val (by scalar_tac))) := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  have h' : x.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
  simp only [h', ite_true]
  congr 2
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  scalar_tac

theorem usize_of_u64_ex (x : Std.U64) (h : x.val ≤ Std.Usize.max) :
    ∃ k : Std.Usize, k.val = x.val ∧
      Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok k) :=
  ⟨_, by simp only [Std.Usize.ofNatCore, UScalar.ofNatCore_val_eq], usize_of_u64 x h⟩

theorem deque_len_ex {T A : Type} (q : alloc.collections.vec_deque.VecDeque T A) :
    ∃ k : Std.Usize, k.val = q.val.length ∧ alloc.collections.vec_deque.VecDeque.len q = ok k :=
  ⟨_, UScalar.ofNatCore_val_eq _, rfl⟩

theorem deque_len {T A : Type} (q : alloc.collections.vec_deque.VecDeque T A) :
    alloc.collections.vec_deque.VecDeque.len q =
      ok (Std.Usize.ofNatCore q.val.length (by have := q.property; scalar_tac)) := rfl

theorem append_ok (q : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global)
    (b : Slice Std.U8) (h : q.val.length + b.length ≤ Std.Usize.max) :
    ∃ q' : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global,
      q'.val = q.val ++ b.val ∧ tunnel.receive.append q b = ok q' :=
  ⟨⟨q.val ++ b.val, by simpa using h⟩, rfl, by simp [tunnel.receive.append, h]⟩

theorem append_spec (q : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global)
    (b : Slice Std.U8) (h : q.val.length + b.length ≤ Std.Usize.max) :
    tunnel.receive.append q b ⦃ q' => q'.val = q.val ++ b.val ⦄ := by
  obtain ⟨q', hv, he⟩ := append_ok q b h
  rw [he]; simpa using hv

theorem u64_of_usize_val (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_lt_64 x
  simpa [UScalarTy.numBits] using this

theorem sat_add_val (x y : Std.U64) (h : x.val + y.val ≤ Std.U64.max) :
    (core.num.U64.saturating_add x y).val = x.val + y.val := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  have : x.val + y.val < 2 ^ 64 := by scalar_tac
  simp only [UScalar.val] at h this
  rw [Nat.min_eq_right (by simpa using h)]
  exact Nat.mod_eq_of_lt (by simpa using this)

theorem sat_sub_val (x y : Std.Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalar.val] at this
  omega

theorem empty_slice_val : ((Std.Array.empty Std.U8).to_slice).val = [] := by
  simp [Std.Array.empty, Array.to_slice]

@[simp] theorem residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

@[simp] theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = ok (.Continue v) := rfl

@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl

theorem usize_of_u64_big (x : Std.U64) (h : Std.Usize.max < x.val) :
    ∃ e, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Err e) := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  have h' : ¬ x.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
  simp only [h', ite_false]
  exact ⟨(), trivial⟩

theorem le_usize_max (k : Nat) (h : k ≤ 4294967295) : (k ≤ UScalar.max UScalarTy.Usize) = True := by
  have := usize_max_ge
  simp only [Std.Usize.max] at this
  simp only [eq_iff_iff, iff_true]
  have e : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
    simp [UScalar.max, UScalarTy.numBits]
  rw [e]
  rcases System.Platform.numBits_eq with h' | h' <;> simp [h'] <;> omega

end AnonRpcNox.Basic
