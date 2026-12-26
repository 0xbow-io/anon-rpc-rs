import TlsClient.Funs
import Tls.Spec.Bytes

/-!
# Bytes

The extraction's bytes are lists of `Std.U8`, the specification's a `ByteArray`. `bs` maps one to
the other, and the list lemmas here are the ones every proof about the Rust's buffers uses.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient

/-- A Rust byte as the specification's. -/
def w8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv

@[simp] theorem w8_toNat (x : Std.U8) : (w8 x).toNat = x.val := by
  simp [w8, UInt8.toNat]

theorem w8_ofNat (x : Std.U8) : w8 x = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  rw [w8_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]

theorem w8_inj (x y : Std.U8) (h : w8 x = w8 y) : x = y := by
  have := congrArg UInt8.toNat h
  simp only [w8_toNat] at this
  scalar_tac

/-- A Rust byte list as the specification's byte string. -/
def bs (l : List Std.U8) : ByteArray := ⟨(l.map w8).toArray⟩

@[simp] theorem bs_size (l : List Std.U8) : (bs l).size = l.length := by
  simp [bs, ByteArray.size]

@[simp] theorem bs_nil : bs [] = ByteArray.empty := rfl

theorem bs_append (a b : List Std.U8) : bs (a ++ b) = bs a ++ bs b := by
  apply ByteArray.ext
  simp [bs]

theorem bs_data (l : List Std.U8) : (bs l).data.toList = l.map w8 := by
  simp [bs]

theorem bs_inj (a b : List Std.U8) (h : bs a = bs b) : a = b := by
  have h1 := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [bs_data] at h1
  exact List.map_injective_iff.mpr (fun x y hxy => w8_inj x y hxy) h1

theorem bs_extract (l : List Std.U8) (n : Nat) : (bs l).extract 0 n = bs (l.take n) := by
  apply ByteArray.ext
  simp [bs, List.map_take]

/-- `set` at the end of a known prefix extends it. -/
theorem take_set {α} (l : List α) (o : Nat) (x : α) (P : List α) (hP : l.take o = P)
    (ho : o < l.length) : (l.set o x).take (o + 1) = P ++ [x] := by
  rw [← hP, List.take_add_one, List.getElem?_set_self ho]
  simp [List.take_set_of_le (Nat.le_refl o)]

/-- `setSlice!` at the end of a known prefix extends it. -/
theorem take_setSlice {α} (l s : List α) (o : Nat) (P : List α) (hP : l.take o = P)
    (h : o + s.length ≤ l.length) : (l.setSlice! o s).take (o + s.length) = P ++ s := by
  have h1 : (l.take o ++ s).length = o + s.length := by simp; omega
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
    List.take_append_of_le_length (by rw [h1]), List.take_of_length_le (by rw [h1]), hP]

@[simp] theorem length_setSlice {α} (l s : List α) (o : Nat) :
    (l.setSlice! o s).length = l.length := by
  simp [List.setSlice!]
  omega

theorem ite_of_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem getElem!_set_ne' {α : Type _} [Inhabited α] (l : List α) (i j : Nat) (x : α)
    (h : i ≠ j) : (l.set i x)[j]! = l[j]! := by
  simp [getElem!_def, List.getElem?_set_ne h]

@[step]
theorem contains_usize_spec (r : core.ops.range.RangeInclusive Std.Usize) (x : Std.Usize) :
    tls_client.core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize r x ⦃ b => b = (r.start.val ≤ x.val ∧ x.val ≤ r.«end».val) ⦄ := by
  simp only [tls_client.core.ops.range.RangeInclusive.contains, liftFun2]
  by_cases h : r.start.val ≤ x.val <;> simp [h, core.cmp.impls.PartialOrdUsize.le]

/-- `u8::try_from` keeps a value that fits and refuses every other. -/
@[step]
theorem try_from_u8_spec (i : Std.Usize) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i ⦃ r =>
      (∃ y : Std.U8, r = .Ok y ∧ y.val = i.val ∧ i.val < 256) ∨ (∃ e, r = .Err e ∧ 256 ≤ i.val) ⦄ := by
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · rename_i hc
    have hc' : i.val < 256 := by simp [U8.max, U8.numBits] at hc; omega
    rw [WP.spec_ok]; exact Or.inl ⟨_, rfl, by simp; omega, hc'⟩
  · rename_i hc
    have hc' : 256 ≤ i.val := by simp [U8.max, U8.numBits] at hc; omega
    rw [WP.spec_ok]; exact Or.inr ⟨_, rfl, hc'⟩

/-- `u16::try_from` keeps a value that fits and refuses every other. -/
@[step]
theorem try_from_u16_spec (i : Std.Usize) :
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i ⦃ r =>
      (∃ y : Std.U16, r = .Ok y ∧ y.val = i.val ∧ i.val < 65536) ∨ (∃ e, r = .Err e ∧ 65536 ≤ i.val) ⦄ := by
  simp only [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · rename_i hc
    have hc' : i.val < 65536 := by simp [U16.max, U16.numBits] at hc; omega
    rw [WP.spec_ok]; exact Or.inl ⟨_, rfl, by simp; omega, hc'⟩
  · rename_i hc
    have hc' : 65536 ≤ i.val := by simp [U16.max, U16.numBits] at hc; omega
    rw [WP.spec_ok]; exact Or.inr ⟨_, rfl, hc'⟩

theorem mapM_const {α} (f : α → Result Std.U8) (z : Std.U8) (hf : ∀ x, f x = ok z) (l : List α) :
    l.mapM f = ok (List.replicate l.length z) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, hf, ih, List.length_cons, List.replicate_succ]
    simp [pure]

/-- The wipe of a byte array writes zeros and cannot fail. -/
@[step]
theorem wipe_u8_spec {N : Std.Usize} (a : Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a
      ⦃ a' => a'.val = List.replicate N.val 0#u8 ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  rw [mapM_const (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe 0#u8 (fun _ => rfl)]
  simp

end TlsClient
