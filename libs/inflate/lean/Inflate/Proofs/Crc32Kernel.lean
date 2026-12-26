import Inflate.Proofs.Crc32
import ArmA64.CrcLanes

/-!
# The aarch64 CRC-32 kernel

`arch::aarch64::crc32` (src/arch/aarch64.rs) runs the CRC32 instructions over three interleaved
lanes of 1536-byte blocks, then doublewords, then bytes. Through the instruction models of
`lean/arm-a64` (`ArmA64.crc32b_eq`, `ArmA64.crc32d_eq`), `kernel_spec` shows the kernel returns
RFC 1952's register after every byte, so `crc32_kernel` discharges `Crc32Kernel` and
`crc32_rfc1952` holds for the shipped `crc32` with no premise, on a CPU with or without
`FEAT_CRC32`.
-/
open Aeneas Aeneas.Std Result ControlFlow

namespace inflate_decoder

theorem zb_crcStep (r : BitVec 32) : zb r = ArmA64.crcStep r := rfl

theorem zs_crcSteps (n : Nat) (r : BitVec 32) : zs n r = ArmA64.crcSteps n r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zs_succ', ih, zb_crcStep]; rfl

theorem zs_join4_32 (b0 b1 b2 b3 : BitVec 8) :
    zs 32 (join4 b0 b1 b2 b3) = zs 32 (wb b0) ^^^ zs 24 (wb b1) ^^^ zs 16 (wb b2) ^^^ zs 8 (wb b3) := by
  simp only [join4, zs_xor]
  have h1 : zs 32 (wb b1 <<< 8) = zs 24 (wb b1) := by
    have e := zs_add 24 8 (wb b1 <<< 8)
    rw [zs_shifted _ _ (by omega)] at e
    exact e
  have h2 : zs 32 (wb b2 <<< 16) = zs 16 (wb b2) := by
    have e := zs_add 16 16 (wb b2 <<< 16)
    rw [zs_shifted _ _ (by omega)] at e
    exact e
  have h3 : zs 32 (wb b3 <<< 24) = zs 8 (wb b3) := by
    have e := zs_add 8 24 (wb b3 <<< 24)
    rw [zs_shifted _ _ (by omega)] at e
    exact e
  rw [h1, h2, h3]

/-- A doubleword's low word is its first four bytes, little-endian. -/
theorem fromLE8_lo (l : List (BitVec 8)) (hl : l.length = 8) (h : 8 * l.length = 64) :
    ((BitVec.fromLEBytes l).cast h).setWidth 32 =
      join4 (l[0]'(by omega)) (l[1]'(by omega)) (l[2]'(by omega)) (l[3]'(by omega)) := by
  rw [← fromLE4 _ _ _ _ (by simp)]
  ext j hj
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_cast,
    BitVec.getElem_cast, BitVec.fromLEBytes_getElem _ _ (by omega),
    BitVec.fromLEBytes_getElem _ _ (by simp; omega)]
  rcases (by omega : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3) with h | h | h | h <;>
    simp [h]

/-- And its high word the last four. -/
theorem fromLE8_hi (l : List (BitVec 8)) (hl : l.length = 8) (h : 8 * l.length = 64) :
    (((BitVec.fromLEBytes l).cast h) >>> 32).setWidth 32 =
      join4 (l[4]'(by omega)) (l[5]'(by omega)) (l[6]'(by omega)) (l[7]'(by omega)) := by
  rw [← fromLE4 _ _ _ _ (by simp)]
  ext j hj
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_eq_getElem (by omega),
    BitVec.getElem_cast, BitVec.getElem_cast, BitVec.fromLEBytes_getElem _ _ (by omega),
    BitVec.fromLEBytes_getElem _ _ (by simp; omega)]
  have e : (32 + j) % 8 = j % 8 := by omega
  rcases (by omega : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3) with h | h | h | h <;>
    simp [h, e, show (32 + j) / 8 = j / 8 + 4 by omega]

/-- `CRC32X` on a word's little-endian doubleword is RFC 1952's register after its eight bytes. -/
theorem crc32d_word (crc : BitVec 32) (w : Std.Array Std.U8 8#usize) (h : 8 * (w.val.map (·.bv)).length = 64) :
    ArmA64.crc32d crc ((BitVec.fromLEBytes (w.val.map (·.bv))).cast h) = crcL crc (bvs w.val) := by
  have hl : (w.val.map (·.bv)).length = 8 := by simp
  rw [ArmA64.crc32d_eq, fromLE8_lo _ hl, fromLE8_hi _ hl, ← zs_crcSteps, ← zs_crcSteps, zs_xor,
    zs_join4, zs_join4_32]
  have hb := list8 (bvs w.val) hl
  rw [hb, crcL_eight]
  simp only [bvs, List.getElem_map]
  ac_rfl

@[step]
theorem crc32d_spec (crc : Std.U32) (x : Std.U64) :
    core.core_arch.aarch64.neon.generated.__crc32d crc x ⦃ r => r.bv = ArmA64.crc32d crc.bv x.bv ⦄ := by
  simp [core.core_arch.aarch64.neon.generated.__crc32d, WP.spec_ok]

@[step]
theorem crc32b_spec (crc : Std.U32) (b : Std.U8) :
    core.core_arch.arm_shared.neon.generated.__crc32b crc b ⦃ r => r.bv = cb crc.bv b.bv ⦄ := by
  simp only [core.core_arch.arm_shared.neon.generated.__crc32b, WP.spec_ok]
  rw [ArmA64.crc32b_eq, cb, zs_crcSteps]

theorem kernel_lane_words_ok : arch.aarch64.LANE_WORDS = ok 64#usize := by
  unfold arch.aarch64.LANE_WORDS crc32.lanes.LANE_BYTES arch.aarch64.WORD_BYTES; rfl

theorem word_post (crc : Std.U32) (a : Word) (i1 : Std.U64)
    (h : i1.bv = (BitVec.fromLEBytes (a.val.map (·.bv))).cast (by simp)) :
    ArmA64.crc32d crc.bv i1.bv = crcL crc.bv (bvs a.val) := by
  rw [h, crc32d_word]

theorem kernel_lanes_loop_spec (c : BitVec 32) (words : Slice Word) (hw : words.length = 192)
    (crc one two : Std.U32) (at0 : Std.Usize) (hk : at0.val ≤ 64)
    (hinv : LanesAt c words.val at0.val (crc, one, two)) :
    arch.aarch64.crc32_words_loop 64#usize words crc one two at0 ⦃ r => LanesAt c words.val 64 r ⦄ := by
  unfold arch.aarch64.crc32_words_loop
  refine loop_run _ (fun x : BlockState => 64 - x.2.2.2.val)
    (fun x : BlockState => x.2.2.2.val ≤ 64 ∧ LanesAt c words.val x.2.2.2.val (x.1, x.2.1, x.2.2.1))
    (fun (_ : BlockState) r => LanesAt c words.val 64 r) ?_ (crc, one, two, at0) ⟨hk, hinv⟩
  rintro ⟨c1, o1, t1, k⟩ ⟨hk, h1, h2, h3⟩
  dsimp only at hk h1 h2 h3 ⊢
  unfold arch.aarch64.crc32_words_loop.body
  split
  · rename_i hlt
    have hk' : k.val < 64 := by scalar_tac
    have hl : words.val.length = 192 := hw
    step*
    simp only [Steps]
    have hat : at1.val = k.val + 1 := by scalar_tac
    refine ⟨⟨by scalar_tac, ?_, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [hat, crc1_post, word_post _ _ _ i1_post, h1]
      have := crcL_seg_succ c words.val 0 k.val (by omega)
      simp only [List.drop_zero, Nat.zero_add] at this
      rw [this, a_post]
    · rw [hat, one1_post, word_post _ _ _ i3_post, h2, crcL_seg_succ 0 words.val 64 k.val (by omega),
        a1_post]
      congr 3; scalar_tac
    · rw [hat, two1_post, word_post _ _ _ i6_post, h3,
        crcL_seg_succ 0 words.val 128 k.val (by omega), a2_post]
      congr 3; scalar_tac
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = 64 := by scalar_tac
    rw [this] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- Three lanes of 64 words through `CRC32X`, side by side and joined, are the register after all
of them. -/
theorem kernel_words_spec (crc : Std.U32) (words : Slice Word) (hw : words.length = 192) :
    arch.aarch64.crc32_words crc words ⦃ r => r.bv = crcL crc.bv (wbytes words.val) ⦄ := by
  unfold arch.aarch64.crc32_words
  rw [kernel_lane_words_ok]
  simp only [bind_ok, Slice.len]
  step*
  have hl : words.val.length = 192 := hw
  apply WP.spec_bind (kernel_lanes_loop_spec crc.bv words hw crc 0#u32 0#u32 0#usize (by simp)
    ⟨by simp [wbytes, crcL_nil], by simp [wbytes, crcL_nil], by simp [wbytes, crcL_nil]⟩)
  rintro ⟨c1, one, two⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  step*
  simp only [UScalar.bv_xor]
  have e1 := crcL_lanes crc.bv words.val 64 64 (by omega)
  have e2 := crcL_lanes crc.bv words.val 128 64 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMul] at e1 e2
  rw [List.take_of_length_le (by omega)] at e2
  rw [e2, e1]
  simp only [i4_post, crc2_post1, i3_post, h1, h2, h3]

/-- A block of three lanes. -/
@[step]
theorem kernel_block_spec (crc : Std.U32) (block : Std.Array Std.U8 1536#usize) :
    arch.aarch64.crc32_block crc block ⦃ r => r.bv = crcL crc.bv (bvs block.val) ⦄ := by
  unfold arch.aarch64.crc32_block
  have h8 : 0 < (8#usize : Std.Usize).val := by simp
  simp only [lift, bind_ok, core.slice.Slice.as_chunks, dite_eq_left h8, Array.to_slice]
  have hl : block.val.length = 1536 := by simp
  apply WP.spec_mono (kernel_words_spec crc _ (by
    simp [Slice.length, Slice.from_val, chunksOf_length, hl]))
  intro r hr
  rw [hr, Slice.from_val, wbytes_chunks]
  simp only [Slice.from_val]
  rw [hl, List.take_of_length_le (by omega)]

theorem iter_next_eq {T : Type _} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it =
      if h : it.i < it.slice.val.length then ok (some (it.slice.val[it.i]'h), { it with i := it.i + 1 })
      else ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : it.i < it.slice.val.length
  · have h' : it.i < it.slice.len.val := by simp [h]
    simp only [h', ↓reduceDIte, h]
    rfl
  · simp [h]

abbrev IterState (T : Type _) := core.slice.iter.Iter T × Std.U32

/-- The blocks' loop. -/
theorem kernel_blocks_spec (c : BitVec 32) (it : core.slice.iter.Iter (Std.Array Std.U8 1536#usize))
    (crc : Std.U32) (hk : it.i ≤ it.slice.length)
    (hc : crc.bv = crcL c (cbytes (it.slice.val.take it.i))) :
    arch.aarch64.crc32_kernel_loop0 it crc ⦃ r => r.bv = crcL c (cbytes it.slice.val) ⦄ := by
  unfold arch.aarch64.crc32_kernel_loop0
  refine loop_run _ (fun x : IterState _ => x.1.slice.length - x.1.i)
    (fun x : IterState _ => x.1.slice = it.slice ∧ x.1.i ≤ it.slice.length ∧
      x.2.bv = crcL c (cbytes (it.slice.val.take x.1.i)))
    (fun (_ : IterState _) (r : Std.U32) => r.bv = crcL c (cbytes it.slice.val)) ?_
    (it, crc) ⟨rfl, hk, hc⟩
  rintro ⟨it1, crc⟩ ⟨hs, hk, hc⟩
  dsimp only at hs hk hc ⊢
  unfold arch.aarch64.crc32_kernel_loop0.body
  rw [iter_next_eq]
  split
  · rename_i hlt
    simp only [bind_ok]
    step*
    simp only [Steps]
    refine ⟨⟨hs, by simp [Slice.length] at hk ⊢; rw [hs] at hlt; omega, ?_⟩, by
      simp [Slice.length]; omega, fun _ h => h⟩
    have hlt' : it1.i < it.slice.val.length := by rw [← hs]; exact hlt
    rw [crcL_cbytes_succ _ _ _ hlt', ← hc, crc1_post]
    simp [hs]
  · rename_i hge
    rw [hs] at hge
    rw [cbytes_all _ _ (by omega)] at hc
    simp only [Steps]; simp [hc]

/-- The words' loop. -/
theorem kernel_wordsLoop_spec (c : BitVec 32) (it : core.slice.iter.Iter Word)
    (crc : Std.U32) (hk : it.i ≤ it.slice.length)
    (hc : crc.bv = crcL c (wbytes (it.slice.val.take it.i))) :
    arch.aarch64.crc32_kernel_loop1 it crc ⦃ r => r.bv = crcL c (wbytes it.slice.val) ⦄ := by
  unfold arch.aarch64.crc32_kernel_loop1
  refine loop_run _ (fun x : IterState _ => x.1.slice.length - x.1.i)
    (fun x : IterState _ => x.1.slice = it.slice ∧ x.1.i ≤ it.slice.length ∧
      x.2.bv = crcL c (wbytes (it.slice.val.take x.1.i)))
    (fun (_ : IterState _) (r : Std.U32) => r.bv = crcL c (wbytes it.slice.val)) ?_
    (it, crc) ⟨rfl, hk, hc⟩
  rintro ⟨it1, crc⟩ ⟨hs, hk, hc⟩
  dsimp only at hs hk hc ⊢
  unfold arch.aarch64.crc32_kernel_loop1.body
  rw [iter_next_eq]
  split
  · rename_i hlt
    simp only [bind_ok]
    step*
    simp only [Steps]
    refine ⟨⟨hs, by simp [Slice.length] at hk ⊢; rw [hs] at hlt; omega, ?_⟩, by
      simp [Slice.length]; omega, fun _ h => h⟩
    have hlt' : it1.i < it.slice.val.length := by rw [← hs]; exact hlt
    have := crcL_seg_succ c it.slice.val 0 it1.i (by omega)
    simp only [List.drop_zero, Nat.zero_add] at this
    rw [this, ← hc, crc1_post, word_post _ _ _ i_post]
    simp [hs]
  · rename_i hge
    rw [hs] at hge
    rw [List.take_of_length_le (by omega)] at hc
    simp only [Steps]; simp [hc]

/-- The bytes' loop. -/
theorem kernel_bytesLoop_spec (c : BitVec 32) (it : core.slice.iter.Iter Std.U8)
    (crc : Std.U32) (hk : it.i ≤ it.slice.length)
    (hc : crc.bv = crcL c (bvs (it.slice.val.take it.i))) :
    arch.aarch64.crc32_kernel_loop2 it crc ⦃ r => r.bv = crcL c (bvs it.slice.val) ⦄ := by
  unfold arch.aarch64.crc32_kernel_loop2
  refine loop_run _ (fun x : IterState _ => x.1.slice.length - x.1.i)
    (fun x : IterState _ => x.1.slice = it.slice ∧ x.1.i ≤ it.slice.length ∧
      x.2.bv = crcL c (bvs (it.slice.val.take x.1.i)))
    (fun (_ : IterState _) (r : Std.U32) => r.bv = crcL c (bvs it.slice.val)) ?_
    (it, crc) ⟨rfl, hk, hc⟩
  rintro ⟨it1, crc⟩ ⟨hs, hk, hc⟩
  dsimp only at hs hk hc ⊢
  unfold arch.aarch64.crc32_kernel_loop2.body
  rw [iter_next_eq]
  split
  · rename_i hlt
    simp only [bind_ok]
    step*
    simp only [Steps]
    refine ⟨⟨hs, by simp [Slice.length] at hk ⊢; rw [hs] at hlt; omega, ?_⟩, by
      simp [Slice.length]; omega, fun _ h => h⟩
    have hlt' : it1.i < it.slice.val.length := by rw [← hs]; exact hlt
    rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some, bvs,
      List.map_append, ← bvs, crcL_append, ← hc, crc1_post]
    simp [hs, crcL_cons, crcL_nil]
  · rename_i hge
    rw [hs] at hge
    rw [List.take_of_length_le (by omega)] at hc
    simp only [Steps]; simp [hc]

/-- The kernel: blocks of three lanes, then words, then bytes. -/
theorem kernel_spec (crc : Std.U32) (bytes : Slice Std.U8) :
    arch.aarch64.crc32_kernel crc bytes ⦃ r => r.bv = crcL crc.bv (bvs bytes.val) ⦄ := by
  unfold arch.aarch64.crc32_kernel
  have h2 : 0 < (1536#usize : Std.Usize).val := by simp
  have h3 : 0 < (8#usize : Std.Usize).val := by simp
  simp only [core.slice.Slice.as_chunks, dite_eq_left h2, dite_eq_left h3, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  apply WP.spec_bind (kernel_blocks_spec crc.bv _ crc (by simp) (by simp [cbytes, crcL_nil]))
  intro crc1 hc1
  apply WP.spec_bind (kernel_wordsLoop_spec crc1.bv _ crc1 (by simp) (by simp [wbytes, crcL_nil]))
  intro crc2 hc2
  apply WP.spec_mono (kernel_bytesLoop_spec crc2.bv _ crc2 (by simp) (by simp [crcL_nil]))
  intro r hr
  rw [hr, hc2, hc1]
  simp only [Slice.from_val, cbytes_chunks, wbytes_chunks, show (8#usize : Std.Usize).val = 8 from rfl]
  rw [← crcL_take_drop, ← crcL_take_drop]

/-- The CRC32-instruction kernel either declines, when the CPU lacks `FEAT_CRC32`, and leaves the
register as it was, or runs over all the bytes and returns RFC 1952's register after them. -/
theorem crc32_kernel : Crc32Kernel := by
  intro register bytes
  unfold arch.aarch64.crc32 arch.aarch64.crc_available
  simp only [bind_ok]
  split
  · apply WP.spec_bind (kernel_spec register bytes)
    intro r hr
    simp only [WP.spec_ok]
    refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
    rw [crcRegister_eq, bv_ofNat, ← hr]; rfl
  · simp [WP.spec_ok]

/-- The shipped `crc32`, from RFC 1952's check of `prev`, is RFC 1952's check of `prev` and then
the bytes, for every input and every split. -/
theorem crc32_rfc1952 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.crc32 (bytesOf prev)) (bytes : Slice Std.U8) :
    crc32.crc32 check bytes ⦃ r =>
      r.val = Inflate.Spec.crc32 (bytesOf (prev ++ bytes.val)) ⦄ :=
  crc32_rfc1952_of crc32_kernel prev check hc bytes

end inflate_decoder
