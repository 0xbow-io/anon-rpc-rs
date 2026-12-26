import Sha2Hmac.Proofs.Exec
import Sha2Hmac.Proofs.Targets
import Sha2Hmac.Simd128.Funs
import WasmSimd128.Lanes

/-!
# What the two `simd128` schedules share

The portable functions of the wasm32 build with `simd128` are the host's (`carry_portable`), and the
load that both schedules start from (`hw.wasm32.load_bytes`, in safe code) puts sixteen bytes of the
block in the vector's octets, the first in octet 0.
-/

open Aeneas Aeneas.Std Result
open ArmA64 (be32 be64)

namespace sha2_hmac.simd128

carry_portable

end sha2_hmac.simd128

namespace Sha2Hmac.SimdLoad

open sha2_hmac.simd128 WasmSimd128
open Hw256 (toNat_append' getD_slice lift_eq)

/-- An element of an array written out. -/
theorem make_get {α : Type} {n : Std.Usize} (l : List α) (h : l.length = n.val) (i : Std.Usize)
    (hi : i.val < l.length) : Array.index_usize (Array.make n l h) i = ok l[i.val] := by
  have hv : (Array.make n l h).val = l := by simp [Array.make]
  rw [Array.index_usize, Array.getElem?_Usize_eq, hv, List.getElem?_eq_getElem hi]

/-- Sixteen bytes as the vector a load puts them in. -/
def bytes (b : Nat → Std.U8) : V128 :=
  u64x2
    ((b 7).bv ++ (b 6).bv ++ (b 5).bv ++ (b 4).bv ++ (b 3).bv ++ (b 2).bv ++ (b 1).bv ++ (b 0).bv)
    ((b 15).bv ++ (b 14).bv ++ (b 13).bv ++ (b 12).bv ++ (b 11).bv ++ (b 10).bv ++ (b 9).bv ++
      (b 8).bv)

/-- Octet `j` of eight octets side by side. -/
theorem octets8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    let v := x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0
    v.extractLsb' 0 8 = x0 ∧ v.extractLsb' 8 8 = x1 ∧ v.extractLsb' 16 8 = x2 ∧
      v.extractLsb' 24 8 = x3 ∧ v.extractLsb' 32 8 = x4 ∧ v.extractLsb' 40 8 = x5 ∧
      v.extractLsb' 48 8 = x6 ∧ v.extractLsb' 56 8 = x7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bits

theorem octet_bytes (b : Nat → Std.U8) (i : Fin 16) : (bytes b).octet i = (b i.val).bv := by
  have lo := octets8 (b 0).bv (b 1).bv (b 2).bv (b 3).bv (b 4).bv (b 5).bv (b 6).bv (b 7).bv
  have hi := octets8 (b 8).bv (b 9).bv (b 10).bv (b 11).bv (b 12).bv (b 13).bv (b 14).bv (b 15).bv
  obtain ⟨i, hi16⟩ := i
  match i, hi16 with
  | 0, _ => with_unfolding_all exact lo.1
  | 1, _ => with_unfolding_all exact lo.2.1
  | 2, _ => with_unfolding_all exact lo.2.2.1
  | 3, _ => with_unfolding_all exact lo.2.2.2.1
  | 4, _ => with_unfolding_all exact lo.2.2.2.2.1
  | 5, _ => with_unfolding_all exact lo.2.2.2.2.2.1
  | 6, _ => with_unfolding_all exact lo.2.2.2.2.2.2.1
  | 7, _ => with_unfolding_all exact lo.2.2.2.2.2.2.2
  | 8, _ => with_unfolding_all exact hi.1
  | 9, _ => with_unfolding_all exact hi.2.1
  | 10, _ => with_unfolding_all exact hi.2.2.1
  | 11, _ => with_unfolding_all exact hi.2.2.2.1
  | 12, _ => with_unfolding_all exact hi.2.2.2.2.1
  | 13, _ => with_unfolding_all exact hi.2.2.2.2.2.1
  | 14, _ => with_unfolding_all exact hi.2.2.2.2.2.2.1
  | 15, _ => with_unfolding_all exact hi.2.2.2.2.2.2.2
  | n + 16, h => omega

theorem le128_bv (b : Nat → Std.U8) (h) :
    (core.num.U128.from_le_bytes (Array.make 16#usize [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8,
      b 9, b 10, b 11, b 12, b 13, b 14, b 15] h)).bv =
      ((b 15).bv ++ (b 14).bv ++ (b 13).bv ++ (b 12).bv ++ (b 11).bv ++ (b 10).bv ++ (b 9).bv ++
        (b 8).bv) ++
      ((b 7).bv ++ (b 6).bv ++ (b 5).bv ++ (b 4).bv ++ (b 3).bv ++ (b 2).bv ++ (b 1).bv ++
        (b 0).bv) := by
  apply BitVec.eq_of_toNat_eq
  have e : (core.num.U128.from_le_bytes (Array.make 16#usize [b 0, b 1, b 2, b 3, b 4, b 5, b 6,
      b 7, b 8, b 9, b 10, b 11, b 12, b 13, b 14, b 15] h)).bv.toNat =
      (BitVec.fromLEBytes [(b 0).bv, (b 1).bv, (b 2).bv, (b 3).bv, (b 4).bv, (b 5).bv, (b 6).bv,
        (b 7).bv, (b 8).bv, (b 9).bv, (b 10).bv, (b 11).bv, (b 12).bv, (b 13).bv, (b 14).bv,
        (b 15).bv]).toNat :=
    BitVec.toNat_cast (by simp [h]) _
  rw [e, fromLEBytes_toNat]
  simp only [toNat_append', leNat, Nat.reducePow]
  ring

theorem halves (h l : BitVec 64) :
    (h ++ l).setWidth 64 = l ∧ ((h ++ l) >>> 64).setWidth 64 = h := by
  constructor <;> bits

theorem load_bytes_spec (s : Slice Std.U8) (i : Std.Usize) (h : 16 * i.val + 16 ≤ s.length) :
    hw.wasm32.load_bytes s i ⦃ v => v = bytes fun k => s.val.getD (16 * i.val + k) 0#u8 ⦄ := by
  unfold hw.wasm32.load_bytes
  have hmax := Slice.property s
  step with Array.to_slice_mut_spec (Array.repeat 16#usize 0#u8) as ⟨d, back, hd, hback⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 d s1
    (by rw [hs1l, hi2, hi1]; simp only [Slice.length, hd]; simp) as ⟨s2, hs2⟩
  have hs2 : s2 = s1 := hs2
  subst hs2
  have hl : s2.val.length = 16 := by scalar_tac
  have hv : back s2 = Array.make 16#usize ((List.range 16).map fun k =>
      s.val.getD (16 * i.val + k) 0#u8) (by simp) := by
    apply Aeneas.Std.Array.ext
    rw [hback, Array.from_slice_val _ _ (by rw [hl]; simp)]
    apply List.ext_getElem
    · simp [hl, Array.make]
    · intro k h1 h2
      have hk : k < 16 := by omega
      have e : s2.val[k] = s2.val.getD k 0#u8 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      rw [e, hs1, getD_slice _ _ _ _ _ ⟨by scalar_tac, by scalar_tac⟩, hi1]
      simp [Array.make]
  rw [hv]
  simp only [lift_eq, bind_ok]
  step as ⟨high, _, hhigh⟩
  have e := le128_bv (fun k => s.val.getD (16 * i.val + k) 0#u8) (by simp)
  simp only [core.core_arch.wasm32.simd128.u64x2, WP.spec_ok]
  exact (congrArg (fun x : BitVec 128 => u64x2 _ (x.setWidth 64)) hhigh).trans
    ((congrArg (fun x : BitVec 128 => u64x2 (x.setWidth 64) ((x >>> 64).setWidth 64)) e).trans
      (congrArg₂ u64x2 (halves _ _).1 (halves _ _).2))

/-- The shuffle that reverses each 4 bytes. -/
def rev32 : Fin 16 → Fin 32 := fun k =>
  ⟨[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12][k], by revert k; decide⟩

/-- Reversing each four bytes makes big-endian words. -/
theorem reverse32 (b : Nat → Std.U8) (I : Fin 16 → Fin 32)
    (hI : ∀ k : Fin 16, (I k).val = [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12][k]) :
    i8x16_shuffle I (bytes b) (bytes b) =
      u32x4 (be32 (b 0).bv (b 1).bv (b 2).bv (b 3).bv) (be32 (b 4).bv (b 5).bv (b 6).bv (b 7).bv)
        (be32 (b 8).bv (b 9).bv (b 10).bv (b 11).bv)
        (be32 (b 12).bv (b 13).bv (b 14).bv (b 15).bv) := by
  rw [show I = rev32 from funext fun k => Fin.ext (hI k)]
  have join : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8,
      x4 ++ x5 ++ x6 ++ x7 ++ x0 ++ x1 ++ x2 ++ x3 = be32 x4 x5 x6 x7 ++ be32 x0 x1 x2 x3 := by
    intros
    unfold be32
    bits
  funext k
  match k with
  | 0 =>
    have e : i8x16_shuffle rev32 (bytes b) (bytes b) 0 =
        (bytes b).octet 4 ++ (bytes b).octet 5 ++ (bytes b).octet 6 ++ (bytes b).octet 7 ++
          (bytes b).octet 0 ++ (bytes b).octet 1 ++ (bytes b).octet 2 ++ (bytes b).octet 3 := by
      with_unfolding_all rfl
    refine e.trans ?_
    rw [octet_bytes b 4, octet_bytes b 5, octet_bytes b 6, octet_bytes b 7,
      octet_bytes b 0, octet_bytes b 1, octet_bytes b 2, octet_bytes b 3]
    with_unfolding_all exact join _ _ _ _ _ _ _ _
  | 1 =>
    have e : i8x16_shuffle rev32 (bytes b) (bytes b) 1 =
        (bytes b).octet 12 ++ (bytes b).octet 13 ++ (bytes b).octet 14 ++ (bytes b).octet 15 ++
          (bytes b).octet 8 ++ (bytes b).octet 9 ++ (bytes b).octet 10 ++ (bytes b).octet 11 := by
      with_unfolding_all rfl
    refine e.trans ?_
    rw [octet_bytes b 12, octet_bytes b 13, octet_bytes b 14, octet_bytes b 15,
      octet_bytes b 8, octet_bytes b 9, octet_bytes b 10, octet_bytes b 11]
    with_unfolding_all exact join _ _ _ _ _ _ _ _

/-- The shuffle that reverses each 8 bytes. -/
def rev64 : Fin 16 → Fin 32 := fun k =>
  ⟨[7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8][k], by revert k; decide⟩

/-- Reversing each eight bytes makes big-endian 64-bit words. -/
theorem reverse64 (b : Nat → Std.U8) (I : Fin 16 → Fin 32)
    (hI : ∀ k : Fin 16, (I k).val = [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8][k]) :
    i8x16_shuffle I (bytes b) (bytes b) =
      u64x2
        (be64 (b 0).bv (b 1).bv (b 2).bv (b 3).bv (b 4).bv (b 5).bv (b 6).bv (b 7).bv)
        (be64 (b 8).bv (b 9).bv (b 10).bv (b 11).bv (b 12).bv (b 13).bv (b 14).bv (b 15).bv) := by
  rw [show I = rev64 from funext fun k => Fin.ext (hI k)]
  funext k
  match k with
  | 0 =>
    have e : i8x16_shuffle rev64 (bytes b) (bytes b) 0 =
        (bytes b).octet 0 ++ (bytes b).octet 1 ++ (bytes b).octet 2 ++ (bytes b).octet 3 ++
          (bytes b).octet 4 ++ (bytes b).octet 5 ++ (bytes b).octet 6 ++ (bytes b).octet 7 := by
      with_unfolding_all rfl
    refine e.trans ?_
    rw [octet_bytes b 0, octet_bytes b 1, octet_bytes b 2, octet_bytes b 3,
      octet_bytes b 4, octet_bytes b 5, octet_bytes b 6, octet_bytes b 7]
    with_unfolding_all exact rfl
  | 1 =>
    have e : i8x16_shuffle rev64 (bytes b) (bytes b) 1 =
        (bytes b).octet 8 ++ (bytes b).octet 9 ++ (bytes b).octet 10 ++ (bytes b).octet 11 ++
          (bytes b).octet 12 ++ (bytes b).octet 13 ++ (bytes b).octet 14 ++ (bytes b).octet 15 := by
      with_unfolding_all rfl
    refine e.trans ?_
    rw [octet_bytes b 8, octet_bytes b 9, octet_bytes b 10, octet_bytes b 11,
      octet_bytes b 12, octet_bytes b 13, octet_bytes b 14, octet_bytes b 15]
    with_unfolding_all exact rfl

end Sha2Hmac.SimdLoad
