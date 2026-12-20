import Sha2Hmac.Proofs.Total256

/-!
# The padded block of a SHA-256 digest

The HMAC-SHA-256 finish compresses the inner hash, a 32-byte digest after one 64-byte block, into
the outer keyed state. `padBlock` is that digest's words followed by the padding of a 96-byte
message. The aarch64 kernel (`hw.aarch64.sha256.hmac_tail`) loads the padding from `TAIL_PAD`
into two registers (`P0`, `P1`), so `compress_regs` on a digest's words and those registers
compresses `padBlock`; `hl_pad` shows that the specification's hash of the same bytes takes the
same one compression.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac ArmA64
open core.core_arch.arm_shared.neon

namespace Sha2Hmac.C256

/-- Word `i` of the padding after a 32-byte digest that follows one 64-byte block: the bit "1",
zeros, and the bit length 768. -/
def tailW (i : Nat) : UInt32 := if i = 0 then 0x80000000 else if i = 7 then 0x300 else 0

/-- The block of a digest's words and the padding after it. -/
def padBlock (U : Sha256.HashValue) : Block32 :=
  Vector.ofFn fun i => if h : i.val < 8 then U[i.val] else tailW (i.val - 8)

end Sha2Hmac.C256

namespace Sha2Hmac.Hw256

open Arm256 (L)
open C256 (sch hv padBlock tailW)

theorem xor_lanes32 (a b c d e f g h : BitVec 32) :
    lanes32 a b c d ^^^ lanes32 e f g h = lanes32 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  bits

/-- The padding's words in two registers. -/
def P0 : BitVec 128 := L (tailW 0) (tailW 1) (tailW 2) (tailW 3)
def P1 : BitVec 128 := L (tailW 4) (tailW 5) (tailW 6) (tailW 7)

/-- `TAIL_PAD` loads as the padding's two registers. -/
theorem tail_pad : HL (hv hw.aarch64.TAIL_PAD) = P0 ∧ HR (hv hw.aarch64.TAIL_PAD) = P1 := by
  simp only [HL, HR, P0, P1, hv, Vector.getElem_ofFn, hw.aarch64.TAIL_PAD]
  decide

theorem pad_lo (U : Sha256.HashValue) (i : Nat) (h : i < 8) :
    (padBlock U)[i]'(by omega) = U[i] := by
  simp [padBlock, h]

theorem pad_hi (U : Sha256.HashValue) (i : Nat) (h1 : 8 ≤ i) (h2 : i < 16) :
    (padBlock U)[i] = tailW (i - 8) := by
  simp [padBlock, show ¬ i < 8 by omega]

theorem Wq_pad (U : Sha256.HashValue) :
    Wq (padBlock U) 0 = HL U ∧ Wq (padBlock U) 4 = HR U ∧ Wq (padBlock U) 8 = P0 ∧
      Wq (padBlock U) 12 = P1 := by
  simp only [Wq, HL, HR, P0, P1, Nat.reduceAdd]
  rw [C256.sch_lt _ 0 (by decide), C256.sch_lt _ 1 (by decide), C256.sch_lt _ 2 (by decide),
    C256.sch_lt _ 3 (by decide), C256.sch_lt _ 4 (by decide), C256.sch_lt _ 5 (by decide),
    C256.sch_lt _ 6 (by decide), C256.sch_lt _ 7 (by decide), C256.sch_lt _ 8 (by decide),
    C256.sch_lt _ 9 (by decide), C256.sch_lt _ 10 (by decide), C256.sch_lt _ 11 (by decide),
    C256.sch_lt _ 12 (by decide), C256.sch_lt _ 13 (by decide), C256.sch_lt _ 14 (by decide),
    C256.sch_lt _ 15 (by decide), pad_lo U 0 (by decide), pad_lo U 1 (by decide),
    pad_lo U 2 (by decide), pad_lo U 3 (by decide), pad_lo U 4 (by decide), pad_lo U 5 (by decide),
    pad_lo U 6 (by decide), pad_lo U 7 (by decide), pad_hi U 8 (by decide) (by decide),
    pad_hi U 9 (by decide) (by decide), pad_hi U 10 (by decide) (by decide),
    pad_hi U 11 (by decide) (by decide), pad_hi U 12 (by decide) (by decide),
    pad_hi U 13 (by decide) (by decide), pad_hi U 14 (by decide) (by decide),
    pad_hi U 15 (by decide) (by decide)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `compress_regs` on a digest's words and the padding registers compresses the padded block. -/
theorem compress_regs_pad_spec (G U : Sha256.HashValue) (kv : Array uint32x4_t 16#usize)
    (hk : ∀ j, j < 16 → kv.val[j]! = Kq (4 * j)) :
    hw.aarch64.sha256.compress_regs (HL G, HR G) (HL U, HR U, P0, P1) kv ⦃ r =>
      r = (HL (Sha256.compress G (padBlock U)), HR (Sha256.compress G (padBlock U))) ⦄ := by
  have h := compress_regs_spec G (padBlock U) kv hk
  obtain ⟨h0, h4, h8, h12⟩ := Wq_pad U
  rwa [h0, h4, h8, h12] at h

/-- Loading a hash value's words into two registers gives `HL` and `HR` of it. -/
theorem load_pair_spec {β : Type} (a : Array Std.U32 8#usize)
    (k : uint32x4_t → uint32x4_t → Result β) (P : β → Prop) (h : k (HL (hv a)) (HR (hv a)) ⦃ P ⦄) :
    (do
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a { «end» := 4#usize }
      let r ← core.array.TryFromSharedArraySlice.try_from 4#usize s
      let b ← core.result.Result.expect core.fmt.DebugTryFromSliceError r (toStr "four words")
      let v ← hw.aarch64.load_u32x4 b
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32)) a { start := 4#usize }
      let r1 ← core.array.TryFromSharedArraySlice.try_from 4#usize s1
      let b1 ← core.result.Result.expect core.fmt.DebugTryFromSliceError r1 (toStr "four words")
      let v1 ← hw.aarch64.load_u32x4 b1
      k v v1) ⦃ P ⦄ := by
  have hlen : a.val.length = 8 := by scalar_tac
  step as ⟨sa, hsa, hsal⟩
  have h1 : sa.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h1, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsa, Array.val_to_slice, bind_ok]
  step as ⟨sb, hsb, hsbl⟩
  have h2 : sb.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h2, _root_.dite_true,
    core.result.Result.expect, load_u32x4_eq, Array.from_val, hsb, Array.val_to_slice, bind_ok,
    getD_slice0, getD_drop, hlen, Nat.reduceAdd, state_lo, state_hi]
  exact h

end Sha2Hmac.Hw256

namespace Sha2Hmac.C256

/-- The bytes of a list of `l.length` chunks of four: chunk `j` is bytes `4 j` to `4 j + 3`. -/
theorem chunk4 {α β : Type _} (l : List β) (g : β → List α) (hg : ∀ x, (g x).length = 4) (j : Nat)
    (hj : j < l.length) : ((l.flatMap g).drop (4 * j)).take 4 = g l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [hg x]),
        List.take_of_length_le (by rw [hg x])]
      rfl
    | succ j =>
      rw [show 4 * (j + 1) = (g x).length + 4 * j by rw [hg x]; omega, List.drop_append,
        List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact ih j (by simpa using hj)

theorem word32_beBytes (x : UInt32) : UInt32.ofNat (Model.beNat (Model.beBytes 4 x.toNat)) = x := by
  rw [SpecBytes.beNat_beBytes, Nat.mod_eq_of_lt (by have := x.toNat_lt; simpa using this)]
  exact UInt32.ofNat_toNat

theorem word32_digest (H : Sha256.HashValue) (j : Nat) (hj : j < 8) :
    Model.word32 (Model.digest32 H) (4 * j) = H[j] := by
  rw [Model.word32, Model.digest32, chunk4 H.toList (fun x : UInt32 => Model.beBytes 4 x.toNat)
    (fun x => beBytes_len 4 x.toNat) j (by simpa)]
  simp only [Vector.getElem_toList]
  exact word32_beBytes _

/-- The bytes of a 32-byte digest and the padding after one 64-byte block are `padBlock`. -/
theorem block_pad (U : Sha256.HashValue) :
    Model.block32 (Model.digest32 U ++ Model.pad256 96) 0 = padBlock U := by
  apply Vector.ext
  intro j hj
  simp only [Model.block32, Vector.getElem_ofFn, padBlock, Nat.mul_zero, Nat.zero_add]
  split
  · rename_i h
    rw [word32_append_left _ _ _ (by rw [digest32_len]; omega), word32_digest U j h]
  · rename_i h
    rw [show 4 * j = (Model.digest32 U).length + 4 * (j - 8) by rw [digest32_len]; omega,
      word32_append_right]
    have : j - 8 < 8 := by omega
    generalize j - 8 = i at this ⊢
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The blocks of a 32-byte digest and the padding after one 64-byte block are `padBlock`. -/
theorem hl_pad (G U : Sha256.HashValue) :
    (Model.blocks32 (Model.digest32 U ++ Model.pad256 96)).foldl Sha256.compress G =
      Sha256.compress G (padBlock U) := by
  rw [blocks32_one _ (by simp [digest32_len, Model.pad256, Model.padZeros256, beBytes_len]),
    block_pad]
  rfl

end Sha2Hmac.C256
