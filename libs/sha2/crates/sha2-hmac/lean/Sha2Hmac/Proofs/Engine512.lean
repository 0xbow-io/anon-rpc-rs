import Sha2Hmac.Proofs.Hw512

/-!
# The SHA-512 engine

`Engine` holds the hash value after every whole block absorbed so far, the bytes of the partial
block (zero past them), and the count of whole blocks. `EInv` relates an engine to the message it
has absorbed after a prefix of `nb0` whole blocks that left the hash value `S0`; `update` keeps
it, and `finalize` pads the message as section 5.1.2 does and compresses the last blocks.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

theorem word64_append_left (A B : List UInt8) (i : Nat) (h : i + 8 ≤ A.length) :
    Model.word64 (A ++ B) i = Model.word64 A i := by
  simp only [Model.word64, List.drop_append_of_le_length (by omega : i ≤ A.length)]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem word64_append_right (A B : List UInt8) (i : Nat) :
    Model.word64 (A ++ B) (A.length + i) = Model.word64 B i := by
  simp [Model.word64, List.drop_append]

theorem block64_append_left (A B : List UInt8) (i : Nat) (h : 128 * i + 128 ≤ A.length) :
    Model.block64 (A ++ B) i = Model.block64 A i := by
  apply Vector.ext; intro j hj
  simp only [Model.block64, Vector.getElem_ofFn]
  exact word64_append_left A B _ (by omega)

theorem block64_append_right (A B : List UInt8) (a i : Nat) (h : A.length = 128 * a) :
    Model.block64 (A ++ B) (a + i) = Model.block64 B i := by
  apply Vector.ext; intro j hj
  simp only [Model.block64, Vector.getElem_ofFn]
  rw [show 128 * (a + i) + 8 * j = A.length + (128 * i + 8 * j) by rw [h]; omega]
  exact word64_append_right A B _

theorem blocks64_append (A B : List UInt8) (h : A.length % 128 = 0) :
    Model.blocks64 (A ++ B) = Model.blocks64 A ++ Model.blocks64 B := by
  obtain ⟨a, ha⟩ : ∃ a, A.length = 128 * a := ⟨A.length / 128, by omega⟩
  have hl : (A ++ B).length / 128 = a + B.length / 128 := by simp; omega
  simp only [Model.blocks64, hl, List.range_add, List.map_append, List.map_map, ha,
    show 128 * a / 128 = a by omega]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    exact block64_append_left A B i (by omega)
  · apply List.map_congr_left
    intro i _
    exact block64_append_right A B a i ha

theorem blocks64_short (L : List UInt8) (h : L.length < 128) : Model.blocks64 L = [] := by
  simp [Model.blocks64, show L.length / 128 = 0 by omega]

theorem blocks64_one (L : List UInt8) (h : L.length = 128) :
    Model.blocks64 L = [Model.block64 L 0] := by
  simp [Model.blocks64, h]

/-- The bytes of `m` past its last whole block. -/
def tailOf (m : List Std.U8) : List Std.U8 := m.drop (128 * (m.length / 128))

/-- `e` has absorbed `m` after a prefix of `nb0` whole blocks that left the hash value `S0`. -/
def EInv (S0 : Sha512.HashValue) (nb0 : Nat) (m : List Std.U8) (e : sha512.Engine) : Prop :=
  hv e.state = (Model.blocks64 (m.map w8)).foldl Sha512.compress S0 ∧
  e.buffered.val = m.length % 128 ∧
  e.blocks.val = nb0 + m.length / 128 ∧
  e.buffer.val = tailOf m ++ List.replicate (128 - m.length % 128) 0#u8

@[step] theorem min_spec (a b : Std.Usize) : sha512.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold sha512.min
  split <;> simp only [WP.spec_ok] <;> scalar_tac

attribute [step] compress_spec

/-- Copying `rest` to the front of the zero buffer, as `update` stores the bytes past its last
whole block. -/
theorem fill_spec (buf : Array Std.U8 128#usize) (rest : Slice Std.U8) (b : Bool)
    (hb : (b = true) = (rest.length = 0)) (hz : buf.val = List.replicate 128 0#u8)
    (hr : rest.length < 128) :
    (if b = true then ok buf else do
      let (s, index_mut_back) ←
        core.array.Array.index_mut
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
          { «end» := rest.len }
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s rest
      ok (index_mut_back s1)) ⦃ a => a.val = rest.val ++ List.replicate (128 - rest.length) 0#u8 ⦄ := by
  split
  · rw [WP.spec_ok]
    have : rest.length = 0 := by simp_all
    rw [hz, List.eq_nil_of_length_eq_zero this]
    simp [this]
  · step*
    rw [s_post2, s1_post, hz]
    simp only [List.setSlice!, List.take_zero, List.length_replicate, Nat.sub_zero,
      List.nil_append, Nat.zero_add, List.drop_replicate]
    have : rest.val.length = rest.length := rfl
    rw [Nat.min_eq_left (by omega), List.take_of_length_le (by omega), this]

theorem setSlice_append {α} (A B C : List α) (h : C.length ≤ B.length) :
    (A ++ B).setSlice! A.length C = A ++ C ++ B.drop C.length := by
  simp only [List.setSlice!, List.take_left', List.length_append, Nat.add_sub_cancel_left,
    Nat.min_eq_left h, List.take_of_length_le (le_refl _), List.append_assoc]
  rw [List.drop_append]
  simp

theorem tail_zero (m : List Std.U8) (h : m.length % 128 = 0) : tailOf m = [] := by
  simp [tailOf]; omega

theorem tail_app (m d : List Std.U8) (h : m.length % 128 = 0) :
    tailOf (m ++ d) = d.drop (d.length - d.length % 128) := by
  simp only [tailOf, List.length_append]
  rw [show 128 * ((m.length + d.length) / 128) = m.length + (d.length - d.length % 128) by omega,
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem blocks_app (m d : List Std.U8) (h : m.length % 128 = 0) :
    Model.blocks64 ((m ++ d).map w8) = Model.blocks64 (m.map w8) ++
      Model.blocks64 ((d.take (d.length - d.length % 128)).map w8) := by
  rw [List.map_append, blocks64_append _ _ (by simpa using h)]
  congr 1
  rw [← List.take_append_drop (d.length - d.length % 128) d, List.map_append,
    blocks64_append _ _ (by simp; omega), blocks64_short (List.map w8 (List.drop _ d)) (by simp; omega)]
  simp

theorem tail_len (m : List Std.U8) : (tailOf m).length = m.length % 128 := by
  simp [tailOf]; omega

theorem blocks_tail (m Y : List Std.U8) :
    Model.blocks64 ((m ++ Y).map w8) =
      Model.blocks64 (m.map w8) ++ Model.blocks64 ((tailOf m ++ Y).map w8) := by
  have hm : m = m.take (128 * (m.length / 128)) ++ tailOf m := (List.take_append_drop _ _).symm
  have hW : (m.take (128 * (m.length / 128))).length % 128 = 0 := by simp; omega
  conv => lhs; rw [hm, List.append_assoc, List.map_append, blocks64_append _ _ (by simpa using hW)]
  conv => rhs; rw [hm, List.map_append, blocks64_append _ _ (by simpa using hW),
    blocks64_short ((tailOf _).map w8) (by simp [tail_len]; omega)]
  simp [← hm]

theorem tail_short (m d : List Std.U8) (h : m.length % 128 + d.length < 128) :
    tailOf (m ++ d) = tailOf m ++ d := by
  simp only [tailOf, List.length_append]
  rw [show (m.length + d.length) / 128 = m.length / 128 by omega,
    List.drop_append_of_le_length (by omega)]

/-- `update`'s path once the buffer is empty and the message a whole number of blocks: the whole
blocks of `data` go to the compression and the rest to the buffer. -/
theorem absorb_spec (S0 : Sha512.HashValue) (nb0 : Nat) (m : List Std.U8)
    (st : Array Std.U64 8#usize) (buf : Array Std.U8 128#usize) (blk : Std.U64)
    (data : Slice Std.U8) (whole : Std.Usize) (hw : whole.val = data.length - data.length % 128)
    (hm : m.length % 128 = 0)
    (hs : hv st = (Model.blocks64 (m.map w8)).foldl Sha512.compress S0)
    (hblk : blk.val = nb0 + m.length / 128) (hbv : buf.val = List.replicate 128 0#u8)
    (hb : 128 * nb0 + m.length + data.length < 2 ^ 64) :
    (do
      let (a, i3) ←
        if whole > 0#usize
        then
          do
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) data
              { «end» := whole }
          let a1 ← sha512.compress st s
          let i4 ← whole / sha512.SHA512_BLOCK_LEN
          let i5 ← lift (UScalar.cast .U64 i4)
          let i6 ← blk + i5
          ok (a1, i6)
        else ok (st, blk)
      let rest ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data
          { start := whole }
      let b ← core.slice.Slice.is_empty rest
      let a1 ←
        if b
        then ok buf
        else
          do
          let i4 := Slice.len rest
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
              { «end» := i4 }
          let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s rest
          ok (index_mut_back s1)
      let i4 := Slice.len rest
      ok ({ state := a, buffer := a1, buffered := i4, blocks := i3 } : sha512.Engine))
      ⦃ e' => EInv S0 nb0 (m ++ data.val) e' ⦄ := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  have hd : data.val.length = data.length := rfl
  have hwl : whole.val ≤ data.length := by omega
  split
  · step as ⟨x, hx, hxl⟩
    have hxm : x.length % 128 = 0 := by omega
    step as ⟨st', hst⟩
    step as ⟨q, hq⟩
    step as ⟨qc, hqc⟩
    step as ⟨nb, hnb⟩
    step as ⟨rest, hrest, hrestl⟩
    step as ⟨b, hb'⟩
    step with fill_spec buf rest b hb' hbv (by scalar_tac) as ⟨a1, ha1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hst, hs, ← List.foldl_append, blocks_app m data.val hm, hx, List.slice]
      simp only [List.drop_zero, Nat.sub_zero, hd]
      congr 3
      scalar_tac
    · simp only [List.length_append]; scalar_tac
    · simp only [List.length_append, hnb, hqc, usize_cast_u64, hq, hL, hblk]
      scalar_tac
    · rw [ha1, tail_app m data.val hm, hrest]
      simp only [List.length_append]
      congr 2; scalar_tac
  · simp only [bind_ok]
    step as ⟨rest, hrest, hrestl⟩
    step as ⟨b, hb'⟩
    step with fill_spec buf rest b hb' hbv (by scalar_tac) as ⟨a1, ha1⟩
    have hw0 : whole.val = 0 := by scalar_tac
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs, blocks_app m data.val hm, show data.val.length - data.val.length % 128 = 0 by
        scalar_tac]
      simp [Model.blocks64]
    · simp only [List.length_append]; scalar_tac
    · simp only [List.length_append]; scalar_tac
    · rw [ha1, tail_app m data.val hm, hrest]
      simp only [List.length_append]
      congr 2; scalar_tac

theorem update_spec (S0 : Sha512.HashValue) (nb0 : Nat) (m : List Std.U8) (e : sha512.Engine)
    (data : Slice Std.U8) (h : EInv S0 nb0 m e) (hb : 128 * nb0 + m.length + data.length < 2 ^ 64) :
    sha512.Engine.update e data ⦃ e' => EInv S0 nb0 (m ++ data.val) e' ⦄ := by
  obtain ⟨hs, hbuf, hblk, hbv⟩ := h
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  unfold sha512.Engine.update
  step
  split
  · have hr : e.buffered.val = (tailOf m).length := by rw [tail_len]; exact hbuf
    have hd : data.val.length = data.length := rfl
    step*
    · scalar_tac
    · have hk : take.val = data.length := by scalar_tac
      have hsh : m.length % 128 + data.length < 128 := by scalar_tac
      have hs1 : s1.val = data.val := by
        rw [s1_post, List.slice, List.drop_zero, Nat.sub_zero, hk, ← hd, List.take_length]
      clear s1_post
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [blocks_tail m data.val,
          blocks64_short ((tailOf m ++ data.val).map w8) (by simp [tail_len]; omega),
          List.append_nil]
        exact hs
      · simp only [List.length_append]; scalar_tac
      · simp only [List.length_append]; scalar_tac
      · rw [s_post2, s2_post, hs1, hbv, hr, setSlice_append _ _ _ (by simp; omega),
          tail_short m data.val (by omega)]
        simp only [List.drop_replicate, List.append_assoc, List.length_append]
        rw [show 128 - m.length % 128 - data.val.length = 128 - (m.length + data.val.length) % 128 by
          omega]
    · have hk : take.val = 128 - m.length % 128 := by scalar_tac
      have hs1 : s1.val = data.val.take take.val := by
        rw [s1_post, List.slice, List.drop_zero, Nat.sub_zero]
      clear s1_post
      have htd : take.val ≤ data.val.length := by scalar_tac
      have hX : s3.val = tailOf m ++ data.val.take take.val := by
        rw [s3_post, Array.val_to_slice, s_post2, s2_post, hs1, hbv, hr,
          setSlice_append _ _ _ (by simp; omega)]
        simp only [List.drop_replicate, List.length_take]
        rw [show 128 - m.length % 128 - min take.val data.val.length = 0 by omega]
        simp
      have hmd : m ++ data.val = (m ++ s1.val) ++ data1.val := by
        rw [hs1, data1_post, List.append_assoc, List.take_append_drop]
      have hm' : (m ++ s1.val).length % 128 = 0 := by
        rw [hs1]; simp; scalar_tac
      rw [hmd]
      apply absorb_spec S0 nb0 (m ++ s1.val) a1 (Array.repeat 128#usize 0#u8) i3 data1 whole
        (by scalar_tac) hm'
      · rw [a1_post, hX, hs, ← List.foldl_append, ← blocks_tail, hs1]
      · rw [i3_post, hblk, hs1]; simp; scalar_tac
      · simp
      · rw [hs1]; simp; scalar_tac
  · have hm : m.length % 128 = 0 := by scalar_tac
    step*
    exact absorb_spec S0 nb0 m e.state e.buffer e.blocks data whole (by scalar_tac) hm hs hblk
      (by rw [hbv, tail_zero m hm, hm]; rfl) hb

end Sha2Hmac.C512
