/-
Octet order: the standard library's little- and big-endian conversions on the extracted code as
numbers, `leNat` for little-endian octets and `beNat` for big-endian ones.
-/
import AnonRpcNym.Funs
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.Proofs

/-- The value of little-endian octets. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt (l : List Byte) : leNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leNat]
  | cons b l ih =>
    have hb := b.isLt
    simp only [leNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    have : leNat l + 1 ≤ 2 ^ (8 * l.length) := ih
    have : 256 * (leNat l + 1) ≤ 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 256 this
    omega

theorem fromLEBytes_toNat (l : List Byte) : (BitVec.fromLEBytes l).toNat = leNat l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leNat]
  | cons b l ih =>
    have hb := b.isLt
    have hl := leNat_lt l
    have hp : 2 ^ (8 * l.length) * 256 = 2 ^ (8 * (b :: l).length) := by
      simp [Nat.mul_add, Nat.pow_add]
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih]
    have h1 : b.toNat % 2 ^ (8 * (b :: l).length) = b.toNat := by
      apply Nat.mod_eq_of_lt; rw [← hp]
      have : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
    have h2 : leNat l % 2 ^ (8 * (b :: l).length) = leNat l := by
      apply Nat.mod_eq_of_lt; rw [← hp]; omega
    have h3 : (leNat l <<< 8) % 2 ^ (8 * (b :: l).length) = leNat l <<< 8 := by
      apply Nat.mod_eq_of_lt; rw [← hp, Nat.shiftLeft_eq]
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this]; omega
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb),
      Nat.shiftLeft_eq, leNat]
    simp only [Nat.reducePow]
    rw [Nat.add_comm, Nat.mul_comm]

theorem leNat_toLEBytes {w : Nat} (h : w % 8 = 0) (b : BitVec w) :
    leNat b.toLEBytes = b.toNat := by
  rw [← fromLEBytes_toNat, BitVec.fromLEBytes_toLEBytes h]
  simp

/-- `u16::from_le_bytes([low, high])` is `low + 256 * high`. -/
theorem u16_from_le (low high : Std.U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [low, high])).val = low.val + 256 * high.val := by
  have hm : (Array.make 2#usize [low, high]).val = [low, high] := rfl
  simp only [core.num.U16.from_le_bytes, UScalar.val]
  rw [BitVec.toNat_cast, fromLEBytes_toNat, hm]
  simp only [List.map_cons, List.map_nil, leNat]
  simp only [U8.bv, UScalar.bv_toNat]
  omega

/-- `u16::to_le_bytes` gives the low octet, then the high one. -/
theorem u16_to_le (x : Std.U16) :
    (core.num.U16.to_le_bytes x).val.map (·.val) = [x.val % 256, x.val / 256] := by
  have hl : (core.num.U16.to_le_bytes x).val.length = 2 := by simp
  have hv : leNat ((core.num.U16.to_le_bytes x).val.map U8.bv) = x.val := by
    simp only [core.num.U16.to_le_bytes, Array.from_val, List.map_map]
    rw [show (U8.bv ∘ UScalar.mk (ty := .U8)) = id from rfl, List.map_id]
    exact leNat_toLEBytes (by decide) _
  match h : (core.num.U16.to_le_bytes x).val, hl with
  | [a, b], _ =>
    rw [h] at hv
    simp only [leNat, List.map_cons, List.map_nil] at hv
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    simp only [U8.bv, UScalar.bv_toNat] at hv
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor <;> omega

/-- A computation that meets a postcondition returns a value that meets it. -/
theorem exists_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ y, x = ok y ∧ P y := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem list_ext_bang {α : Type} [Inhabited α] {l1 l2 : List α} (n : Nat) (h1 : l1.length = n)
    (h2 : l2.length = n) (h : ∀ j < n, l1[j]! = l2[j]!) : l1 = l2 :=
  List.ext_getElem (by omega) fun j hj1 hj2 => by
    rw [← getElem!_pos l1 j hj1, ← getElem!_pos l2 j hj2]; exact h j (by omega)

theorem u16_to_le_get (x : Std.U16) (i : Nat) (hi : i < 2) :
    ((core.num.U16.to_le_bytes x).val[i]!).val = if i = 0 then x.val % 256 else x.val / 256 := by
  have h := u16_to_le x
  have hl : (core.num.U16.to_le_bytes x).val.length = 2 := by simp
  rw [getElem!_pos _ i (by omega)]
  have e : ((core.num.U16.to_le_bytes x).val[i]'(by omega)).val =
      ((core.num.U16.to_le_bytes x).val.map (·.val))[i]'(by simp; omega) := by simp
  rw [e]
  simp only [h]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (v : α) :
    List.set_opt l i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

theorem from_slice_set {α : Type} {n : Std.Usize} (a : Array α n) (s : Slice α) (i : Std.Usize)
    (v : α) (hs : s.val.length = n.val) :
    (a.from_slice (s.set_opt i (some v))).val = s.val.set i.val v := by
  rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, set_opt_some, hs])]
  simp [Slice.set_opt_val_eq, set_opt_some]

theorem to_slice_length {α : Type} {n : Std.Usize} (a : Array α n) :
    a.to_slice.val.length = n.val := by simp [Array.val_to_slice]

@[step] theorem slice_get_spec {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i
      ⦃ o => o = some (s.val[i.val]'h) ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem h]

@[step] theorem slice_get_mut_spec {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i
      ⦃ o back => o = some (s.val[i.val]'h) ∧ back = s.set_opt i ⦄ := by
  simp [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem h]

theorem slice_get_none_spec {T : Type} (s : Slice T) (i : Std.Usize) (h : s.length ≤ i.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ o => o = none ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    List.getElem?_eq_none_iff.mpr h]

/-- Octets from their values. -/
def bytesOf (l : List Nat) : List Std.U8 := l.map fun n => UScalar.mk (BitVec.ofNat 8 n)

theorem bytesOf_vals (l : List Std.U8) : bytesOf (l.map (·.val)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [bytesOf, List.map_cons, List.map_map] at ih ⊢
    rw [ih]
    congr 1
    cases x with | mk bv =>
    simp only [UScalar.val, BitVec.ofNat_toNat]
    congr 1

theorem slice_u8_eq (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y
    simp [core.cmp.PartialEqU8, WP.spec_ok])
  cases hx : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b with
  | ret v =>
    rw [hx] at h
    have := (WP.spec_ok _).mp h
    show ok v = ok _
    congr 1
    cases v <;> simp_all
  | vis e k => rw [hx] at h; simp [WP.spec_vis] at h
  | div => rw [hx] at h; simp [WP.spec_div] at h

theorem array_u8_eq {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have h := slice_u8_eq (Slice.from a.val (by scalar_tac)) (Slice.from b.val (by scalar_tac))
  unfold core.slice.cmp.PartialEqSlice.eq at h
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp)]
  rw [if_pos (by simp [Slice.length, Slice.from_val])] at h
  simp only [Slice.from_val] at h
  refine h.trans ?_
  congr 1
  exact decide_eq_decide.mpr ⟨fun e => Std.Array.ext _ _ (by simpa [Slice.from_val] using congrArg Slice.val e),
    fun e => by subst e; rfl⟩

/-- A bind that returns a value ran its first computation to a value. -/
theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

end AnonRpcNym.Proofs
