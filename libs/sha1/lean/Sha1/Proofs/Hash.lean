import Sha1.Proofs.Kernel
import Sha1.Proofs.SpecBytes

/-!
# The SHA-1 hasher

`Sha1` holds the hash value after every whole block absorbed so far, the bytes of the partial
block in front of its buffer with zeros after them, and the message length in bytes modulo
`2^64` as two 32-bit words. `Absorbed` relates a hasher to the message it has absorbed; `new`
starts it, `update` keeps it, and `finalize` writes section 5.1.1's padding into the buffer,
compresses the last one or two blocks and writes the hash value big-endian, which is the
specification's SHA-1 of the message, on every CPU: `compress_spec` covers the FEAT_SHA1 kernel
and the portable code.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec

namespace Sha1

open Sha2Hmac.Model (blocks32 block32 word32)

/-! ## Blocks of byte lists -/

theorem word32_append_left (A B : List UInt8) (i : Nat) (h : i + 4 ≤ A.length) :
    word32 (A ++ B) i = word32 A i := by
  simp only [word32, List.drop_append_of_le_length (by omega : i ≤ A.length)]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem word32_append_right (A B : List UInt8) (i : Nat) :
    word32 (A ++ B) (A.length + i) = word32 B i := by
  simp [word32, List.drop_append]

theorem block32_append_left (A B : List UInt8) (i : Nat) (h : 64 * i + 64 ≤ A.length) :
    block32 (A ++ B) i = block32 A i := by
  apply Vector.ext; intro j hj
  simp only [block32, Vector.getElem_ofFn]
  exact word32_append_left A B _ (by omega)

theorem block32_append_right (A B : List UInt8) (a i : Nat) (h : A.length = 64 * a) :
    block32 (A ++ B) (a + i) = block32 B i := by
  apply Vector.ext; intro j hj
  simp only [block32, Vector.getElem_ofFn]
  rw [show 64 * (a + i) + 4 * j = A.length + (64 * i + 4 * j) by rw [h]; omega]
  exact word32_append_right A B _

theorem blocks32_append (A B : List UInt8) (h : A.length % 64 = 0) :
    blocks32 (A ++ B) = blocks32 A ++ blocks32 B := by
  obtain ⟨a, ha⟩ : ∃ a, A.length = 64 * a := ⟨A.length / 64, by omega⟩
  have hl : (A ++ B).length / 64 = a + B.length / 64 := by simp; omega
  simp only [Sha2Hmac.Model.blocks32, hl, List.range_add, List.map_append, List.map_map, ha,
    show 64 * a / 64 = a by omega]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    exact block32_append_left A B i (by omega)
  · apply List.map_congr_left
    intro i _
    exact block32_append_right A B a i ha

theorem blocks32_short (L : List UInt8) (h : L.length < 64) : blocks32 L = [] := by
  simp [Sha2Hmac.Model.blocks32, show L.length / 64 = 0 by omega]

theorem blocks32_one (L : List UInt8) (h : L.length = 64) : blocks32 L = [block32 L 0] := by
  simp [Sha2Hmac.Model.blocks32, h]

/-- The bytes of `m` past its last whole block. -/
def tailOf (m : List Std.U8) : List Std.U8 := m.drop (64 * (m.length / 64))

theorem tail_len (m : List Std.U8) : (tailOf m).length = m.length % 64 := by
  simp [tailOf]; omega

theorem tail_app (m d : List Std.U8) (h : m.length % 64 = 0) :
    tailOf (m ++ d) = d.drop (64 * (d.length / 64)) := by
  simp only [tailOf, List.length_append]
  rw [show 64 * ((m.length + d.length) / 64) = m.length + 64 * (d.length / 64) by omega,
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem tail_short (m d : List Std.U8) (h : m.length % 64 + d.length < 64) :
    tailOf (m ++ d) = tailOf m ++ d := by
  simp only [tailOf, List.length_append]
  rw [show (m.length + d.length) / 64 = m.length / 64 by omega,
    List.drop_append_of_le_length (by omega)]

theorem blocks_tail (m Y : List Std.U8) :
    blocks32 ((m ++ Y).map w8) = blocks32 (m.map w8) ++ blocks32 ((tailOf m ++ Y).map w8) := by
  have hm : m = m.take (64 * (m.length / 64)) ++ tailOf m := (List.take_append_drop _ _).symm
  have hW : (m.take (64 * (m.length / 64))).length % 64 = 0 := by simp; omega
  conv => lhs; rw [hm, List.append_assoc, List.map_append, blocks32_append _ _ (by simpa using hW)]
  conv => rhs; rw [hm, List.map_append, blocks32_append _ _ (by simpa using hW),
    blocks32_short ((tailOf _).map w8) (by simp [tail_len]; omega)]
  simp [← hm]

theorem drop_take_drop {α} (L : List α) (a k : Nat) (hk : k + 4 ≤ 64) :
    (((L.drop a).take 64).drop k).take 4 = (L.drop (a + k)).take 4 := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem chunkOf_val (l : List Std.U8) (i : Fin (l.length / (64#usize : Std.Usize).val)) :
    (sha1.chunkOf 64#usize l i).val = (l.drop (64 * i.val)).take 64 := by
  simp [sha1.chunkOf]

/-- `as_chunks::<64>`'s arrays, read as blocks, are the whole blocks of the slice. -/
theorem chunks_blocks (l : List Std.U8) :
    blocksOf ((List.finRange (l.length / (64#usize : Std.Usize).val)).map (sha1.chunkOf 64#usize l)) =
      blocks32 (l.map w8) := by
  simp only [blocksOf, Sha2Hmac.Model.blocks32, List.map_map, List.length_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Function.comp,
      blockOf, chunkOf_val]
    apply Vector.ext; intro j hj
    simp only [block32, Vector.getElem_ofFn, word32, Nat.mul_zero, Nat.zero_add, List.map_take,
      List.map_drop, Fin.val_cast]
    rw [drop_take_drop _ _ _ (by omega)]

theorem blocks_tail8 (m : List Std.U8) (Y : List UInt8) :
    blocks32 (m.map w8 ++ Y) = blocks32 (m.map w8) ++ blocks32 ((tailOf m).map w8 ++ Y) := by
  have hm : m = m.take (64 * (m.length / 64)) ++ tailOf m := (List.take_append_drop _ _).symm
  have hW : ((m.take (64 * (m.length / 64))).map w8).length % 64 = 0 := by simp; omega
  conv => lhs; rw [hm, List.map_append, List.append_assoc, blocks32_append _ _ hW]
  conv => rhs; rw [hm, List.map_append, blocks32_append _ _ hW,
    blocks32_short ((tailOf _).map w8) (by simp [tail_len]; omega)]
  simp [← hm]

theorem blocks32_two (L : List UInt8) (h : L.length = 128) :
    blocks32 L = [block32 L 0, block32 L 1] := by
  simp [Sha2Hmac.Model.blocks32, h, List.range_succ]

theorem setSlice_mid {α} (A Z B : List α) (h : B.length ≤ Z.length) :
    (A ++ Z).setSlice! A.length B = A ++ B ++ Z.drop B.length := by
  simp only [List.setSlice!, List.length_append, List.take_left', List.drop_append,
    List.append_assoc]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (by omega),
    List.drop_eq_nil_of_le (by simp), List.nil_append, Nat.add_comm, Nat.add_sub_cancel]

theorem setSlice_take {α} (l s : List α) (o : Nat) (h : o + s.length ≤ l.length) :
    (l.setSlice! o s).take (o + s.length) = l.take o ++ s := by
  have h1 : (l.take o ++ s).length = o + s.length := by simp; omega
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
    List.take_append_of_le_length (by rw [h1]), List.take_of_length_le (by rw [h1])]

theorem setSlice_full {α} (l s : List α) (o : Nat) (h : o + s.length = l.length) :
    l.setSlice! o s = l.take o ++ s := by
  rw [← setSlice_take l s o (by omega), List.take_of_length_le (by simp [List.setSlice!]; omega)]

theorem setSlice_zeros (R : List Std.U8) (h : R.length ≤ 64) :
    (List.replicate 64 0#u8).setSlice! 0 R = R ++ List.replicate (64 - R.length) 0#u8 := by
  have := setSlice_mid [] (List.replicate 64 0#u8) R (by rw [List.length_replicate]; exact h)
  rw [List.nil_append, List.length_nil, List.nil_append, List.drop_replicate] at this
  exact this

theorem set_mid {α} (A B : List α) (x y : α) : (A ++ y :: B).set A.length x = A ++ x :: B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [ih]

theorem set_block (T : List Std.U8) (r : Nat) (hT : T.length = r) (hr : r < 64) :
    (T ++ List.replicate (64 - r) 0#u8).set r 128#u8 =
      T ++ 128#u8 :: List.replicate (63 - r) 0#u8 := by
  subst hT
  rw [show 64 - T.length = (63 - T.length) + 1 by omega, List.replicate_succ, set_mid]

/-! ## The hasher -/

/-- The message length a hasher counts, from its two 32-bit words, low first. -/
def len64 (b : Array Std.U32 2#usize) : Nat := b.val[0]!.val + 2 ^ 32 * b.val[1]!.val

/-- `h` has absorbed the bytes `m`: its hash value is section 6.1.2's after the whole blocks of
`m`, its buffer holds the bytes past them and zeros after those, and it counts `m`'s length
modulo `2^64`. -/
def Absorbed (m : List Std.U8) (h : sha1.Sha1) : Prop :=
  hv h.state = (blocks32 (m.map w8)).foldl Spec.compress Spec.H0 ∧
  h.block.val = tailOf m ++ List.replicate (64 - m.length % 64) 0#u8 ∧
  len64 h.bytes = m.length % 2 ^ 64

theorem len64_lt (b : Array Std.U32 2#usize) : len64 b < 2 ^ 64 := by
  have h0 := b.val[0]!.hBounds
  have h1 := b.val[1]!.hBounds
  simp only [UScalarTy.numBits] at h0 h1
  unfold len64
  omega

theorem used_spec (h : sha1.Sha1) : sha1.Sha1.used h ⦃ u => u.val = len64 h.bytes % 64 ⦄ := by
  unfold sha1.Sha1.used
  have hL : sha1.BLOCK_LEN.val = 64 := by simp [sha1.BLOCK_LEN]
  step*
  have h0 : h.bytes.val[0]'(by simp) = h.bytes.val[0]! := (getElem!_pos _ _ _).symm
  have h1 : (h.bytes.val[1]!).val < 2 ^ 32 := (h.bytes.val[1]!).hBounds
  have hi2 : i2.val = (h.bytes.val[0]!).val % 64 := by
    rw [i2_post, i_post, i1_post, UScalar.cast_val_eq, hL, h0]; rfl
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt, hi2]
  · unfold len64; omega
  · rcases System.Platform.numBits_eq with hp | hp <;> simp only [UScalarTy.numBits, hp] <;> omega

theorem length_spec (h : sha1.Sha1) : sha1.Sha1.length h ⦃ l => l.val = len64 h.bytes ⦄ := by
  unfold sha1.Sha1.length
  step*
  have h0 : h.bytes.val[0]'(by simp) = h.bytes.val[0]! := (getElem!_pos _ _ _).symm
  have h1 : h.bytes.val[1]'(by simp) = h.bytes.val[1]! := (getElem!_pos _ _ _).symm
  have b0 : (h.bytes.val[0]!).val < 2 ^ 32 := (h.bytes.val[0]!).hBounds
  have b1 : (h.bytes.val[1]!).val < 2 ^ 32 := (h.bytes.val[1]!).hBounds
  have hi1 : i1.val = (h.bytes.val[0]!).val := by
    rw [i1_post, i_post, h0, UScalar.cast_val_eq,
      Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  have hi4 : i4.val = (h.bytes.val[1]!).val <<< 32 := by
    have hi3 : i3.val = (h.bytes.val[1]!).val := by
      rw [i3_post, i2_post, h1, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt; simp only [UScalarTy.numBits]; omega
    have hs : U64.size = 2 ^ 64 := U64.size_eq
    rw [i4_post, hi3, hs, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    omega
  rw [UScalar.val_or, hi1, hi4, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt b0,
    Nat.shiftLeft_eq]
  unfold len64
  omega

theorem new_spec : sha1.Sha1.new ⦃ h => Absorbed [] h ⦄ := by
  unfold sha1.Sha1.new
  simp only [WP.spec_ok]
  refine ⟨?_, by simp [tailOf, Array.repeat_val], by simp [len64, Array.repeat_val]⟩
  simp only [List.map_nil, blocks32_short [] (by simp), List.foldl_nil]
  unfold sha1.IV
  apply Vector.ext; intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A clone is the hasher itself, so it has absorbed the same message. -/
theorem clone_spec (h : sha1.Sha1) : sha1.Sha1.Insts.CoreCloneClone.clone h ⦃ h' => h' = h ⦄ := by
  unfold sha1.Sha1.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ _ (fun _ _ => rfl))
  rintro _ rfl
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ _ (fun _ _ => rfl))
  rintro _ rfl
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ _ (fun _ _ => rfl))
  rintro _ rfl
  simp only [WP.spec_ok]

theorem compress_blocks_some (h : sha1.Sha1)
    (blocks : Slice (Array Std.U8 64#usize)) :
    sha1.Sha1.compress_blocks h (some blocks) ⦃ h' =>
      h'.block = h.block ∧ h'.bytes = h.bytes ∧
      hv h'.state = (blocksOf blocks.val).foldl Spec.compress (hv h.state) ⦄ := by
  unfold sha1.Sha1.compress_blocks
  simp only [sha1.core.slice.raw.from_ref, lift, bind_ok, core.option.Option.unwrap_or_some]
  step with compress_spec h.state blocks true as ⟨st, hst⟩
  simpa using hst

theorem compress_blocks_none (h : sha1.Sha1) :
    sha1.Sha1.compress_blocks h none ⦃ h' =>
      h'.block = h.block ∧ h'.bytes = h.bytes ∧
      hv h'.state = Spec.compress (hv h.state) (blockOf h.block.val) ⦄ := by
  unfold sha1.Sha1.compress_blocks
  simp only [sha1.core.slice.raw.from_ref, lift, bind_ok, core.option.Option.unwrap_or_none]
  step with compress_spec h.state _ true as ⟨st, hst⟩
  simpa [blocksOf, Slice.from_val] using hst

theorem from_len (l : List Std.U8) (hp : l.length ≤ Usize.max) :
    (Slice.from l hp).len.val = l.length := by
  rw [Slice.len_val]; simp [Slice.length, Slice.from_val]

/-- `update`'s path once the message so far is a whole number of blocks: the whole blocks of
`data` go to the compression, and the rest to a zeroed buffer. -/
theorem absorb_spec (m : List Std.U8) (h : sha1.Sha1) (data : Slice Std.U8)
    (hm : m.length % 64 = 0) (hs : hv h.state = (blocks32 (m.map w8)).foldl Spec.compress Spec.H0)
    (hb : len64 h.bytes = (m.length + data.length) % 2 ^ 64) :
    (do
      let (whole, rest) ← sha1.core.slice.Slice.as_chunks 64#usize data
      let self1 ← sha1.Sha1.compress_blocks h (some whole)
      let block := Array.repeat 64#usize 0#u8
      let i6 := Slice.len rest
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
          { «end» := i6 }
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s rest
      let block1 := index_mut_back s1
      ok { self1 with block := block1 } : Result sha1.Sha1)
      ⦃ h' => Absorbed (m ++ data.val) h' ⦄ := by
  simp only [sha1.core.slice.Slice.as_chunks, show (64#usize : Std.Usize).val ≠ 0 by simp, ite_false,
    bind_ok]
  step with compress_blocks_some h _ as ⟨h2, hb2, hy2, hs2⟩
  step*
  · show _ ≤ (64#usize : Std.Usize).val
    rw [from_len, List.length_drop]; simp; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [Slice.from_val, chunks_blocks, hs, ← List.foldl_append,
        ← blocks32_append _ _ (by simpa using hm), ← List.map_append] at hs2
      exact hs2
    · show (index_mut_back s1).val = _
      have h64 : (64#usize : Std.Usize).val = 64 := by simp
      rw [s_post2, s1_post, Slice.from_val, Array.repeat_val, h64,
        setSlice_zeros _ (by rw [List.length_drop]; omega), tail_app m data.val hm]
      simp only [List.length_append, List.length_drop]
      congr 2
      omega
    · show len64 h2.bytes = _
      rw [hy2, hb, List.length_append]

@[simp, scalar_tac_simps] theorem usize_cast_u64 (x : Std.Usize) :
    (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this ⊢ <;>
    omega

theorem update_spec (m : List Std.U8) (h : sha1.Sha1) (data : Slice Std.U8)
    (hA : Absorbed m h) :
    sha1.Sha1.update h data ⦃ h' => Absorbed (m ++ data.val) h' ⦄ := by
  obtain ⟨hs, hblk, hby⟩ := hA
  have hL : sha1.BLOCK_LEN.val = 64 := by simp [sha1.BLOCK_LEN]
  have hd : data.val.length = data.length := rfl
  have hbl : h.block.val.length = 64 := by simp
  unfold sha1.Sha1.update
  step with used_spec h as ⟨used, hu⟩
  step with length_spec h as ⟨len, hlen⟩
  step as ⟨i2, hi2⟩
  step as ⟨length, hlength⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hlv : length.val = (m.length + data.length) % 2 ^ 64 := by
    rw [hlength, core.num.U64.wrapping_add_val_eq, hi2, usize_cast_u64, hlen, hby, Slice.len_val]
    simp only [UScalar.size, UScalarTy.numBits]
    omega
  have hby2 : ∀ hl,
      len64 (Array.make 2#usize [i3, i5] hl) = (m.length + data.length) % 2 ^ 64 := by
    intro hl
    have hl64 : length.val < 2 ^ 64 := length.hBounds
    have e3 : i3.val = length.val % 2 ^ 32 := by rw [hi3, UScalar.cast_val_eq]; rfl
    have e5 : i5.val = length.val / 2 ^ 32 % 2 ^ 32 := by
      rw [hi5, UScalar.cast_val_eq, hi4, Nat.shiftRight_eq_div_pow]; rfl
    simp only [len64, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, e3, e5]
    omega
  have hu' : used.val = m.length % 64 := by rw [hu, hby]; omega
  split
  · rename_i hpos
    have hu0 : 0 < used.val := hpos
    step as ⟨i7, hi7⟩
    step as ⟨taken, htaken⟩
    have htk : taken.val = min data.length (64 - used.val) := by
      rw [htaken, core.cmp.impls.OrdUsize.min_val, Slice.len_val, hi7, hL]
    step as ⟨head, tail, hhl, htl, hh, ht⟩
    step as ⟨i8, hi8⟩
    step as ⟨s, back, hsv, hsl, hback⟩
    step as ⟨s1, hs1⟩
    · rw [hsl, hhl, hi8]; omega
    have hbk : (back s1).val = h.block.val.setSlice! used.val head.val := by rw [hback, hs1]
    have hhv : head.val.length = taken.val := hhl
    have hT : (tailOf m).length = used.val := by rw [tail_len, hu']
    have hmid : (back s1).val = tailOf m ++ head.val ++
        List.replicate (64 - m.length % 64 - head.val.length) 0#u8 := by
      rw [hbk, hblk, ← hT, setSlice_mid _ _ _ (by simp; omega), List.drop_replicate]
    split
    · rename_i hlt
      have hlt' : i8.val < 64 := by rw [← hL]; exact hlt
      have hk' : taken.val = data.length := by omega
      have hsh : m.length % 64 + data.length < 64 := by omega
      have hhd : head.val = data.val := by rw [hh, hk', ← hd, List.take_length]
      rw [WP.spec_ok]
      refine ⟨?_, ?_, ?_⟩
      · show hv h.state = _
        rw [blocks_tail m data.val, blocks32_short ((tailOf m ++ data.val).map w8)
          (by rw [List.length_map, List.length_append, tail_len]; omega), List.append_nil]
        exact hs
      · show (back s1).val = _
        rw [hmid, tail_short m data.val (by omega), hhd]
        simp only [List.length_append]
        congr 2
        omega
      · rw [List.length_append, hd]
        exact hby2 (by simp)
    · rename_i hge
      have hge' : ¬ i8.val < 64 := by rw [← hL]; exact hge
      have hk' : taken.val = 64 - used.val := by omega
      step with compress_blocks_none as ⟨h1, hb1, hy1, hs1'⟩
      have hm' : (m ++ head.val).length % 64 = 0 := by simp only [List.length_append]; omega
      have hfull : (back s1).val = tailOf m ++ head.val := by
        rw [hmid, show 64 - m.length % 64 - head.val.length = 0 by omega, List.replicate_zero,
          List.append_nil]
      have hmd : m ++ data.val = (m ++ head.val) ++ tail.val := by
        rw [hh, ht, List.append_assoc, List.take_append_drop]
      rw [hmd]
      refine absorb_spec (m ++ head.val) h1 tail hm' ?_ ?_
      · rw [hs1', hs, blocks_tail m head.val, List.foldl_append,
          blocks32_one ((tailOf m ++ head.val).map w8)
            (by rw [List.length_map, List.length_append, tail_len]; omega)]
        simp only [List.foldl_cons, List.foldl_nil, blockOf, hfull]
      · rw [hy1, hby2 (by simp)]
        simp only [List.length_append]
        have : tail.length = tail.val.length := rfl
        omega
  · have hm : m.length % 64 = 0 := by
      rename_i hpos
      have : ¬ 0 < used.val := hpos
      omega
    exact absorb_spec m _ data hm hs (hby2 (by simp))

/-! ## Padding and output -/

theorem beBytes8_mod (x : Nat) :
    Sha2Hmac.Model.beBytes 8 (x % 2 ^ 64) = Sha2Hmac.Model.beBytes 8 x := by
  simp only [Sha2Hmac.Model.beBytes]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  have h64 : (2 : Nat) ^ 64 = 256 ^ (8 - 1 - i) * 256 ^ (i + 1) := by
    rw [← Nat.pow_add, show 8 - 1 - i + (i + 1) = 8 by omega]; rfl
  rw [h64, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (by
    have : (2 : Nat) ^ 8 = 256 ^ 1 := rfl
    rw [this]; exact Nat.pow_dvd_pow 256 (by omega))

theorem beBytes_len (k x : Nat) : (Sha2Hmac.Model.beBytes k x).length = k := by
  simp [Sha2Hmac.Model.beBytes]

/-- The big-endian bytes of the first `i` words of `st`. -/
def pre (st : Array Std.U32 5#usize) (i : Nat) : List UInt8 :=
  (List.range i).flatMap fun j => Sha2Hmac.Model.beBytes 4 (st.val.getD j 0#u32).val

theorem pre_len (st : Array Std.U32 5#usize) (i : Nat) : (pre st i).length = 4 * i := by
  induction i with
  | zero => simp [pre]
  | succ i ih =>
    simp only [pre, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp [Sha2Hmac.Model.beBytes]; omega

theorem pre_succ (st : Array Std.U32 5#usize) (i : Nat) :
    pre st (i + 1) = pre st i ++ Sha2Hmac.Model.beBytes 4 (st.val.getD i 0#u32).val := by
  simp [pre, List.range_succ, List.flatMap_append]

theorem pre_five (st : Array Std.U32 5#usize) : pre st 5 = SpecBytes.digest (hv st) := by
  simp only [pre, SpecBytes.digest, hv, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.range_succ, List.range_zero]
  rfl


theorem finalize_loop_spec (self : sha1.Sha1) (out : Array Std.U8 20#usize)
    (i : Std.Usize) (hi : i.val ≤ 5)
    (hf : out.val.map w8 = pre self.state i.val ++ List.replicate (20 - 4 * i.val) 0) :
    sha1.Sha1.finalize_loop self out i ⦃ f => f.val.map w8 = pre self.state 5 ⦄ := by
  unfold sha1.Sha1.finalize_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 20#usize × Std.Usize) => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧
      x.1.val.map w8 = pre self.state x.2.val ++ List.replicate (20 - 4 * x.2.val) 0)
  · rintro ⟨f, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold sha1.Sha1.finalize_loop.body
    step as ⟨sv, hsv⟩
    have hsl : sv.len.val = 5 := by rw [Slice.len_val]; simp [Slice.length, hsv, sha1.IV]
    split
    · step*
      have hil : i.val < 5 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hab : a.val.map w8 = Sha2Hmac.Model.beBytes 4 (self.state.val.getD i.val 0#u32).val := by
        rw [a_post, be_bytes_w8 i4 4 rfl, i4_post, List.getD_eq_getElem]
      have hset := setSlice_mid (pre self.state i.val) (List.replicate (20 - 4 * i.val) (0 : UInt8))
        (Sha2Hmac.Model.beBytes 4 (self.state.val.getD i.val 0#u32).val)
        (by simp [beBytes_len]; omega)
      rw [pre_len] at hset
      rw [s1_post2, List.map_setSlice!, hf, s3_post, s2_post, Array.val_to_slice, hab, i2_post,
        hset, i5_post, pre_succ, beBytes_len, List.drop_replicate,
        show 20 - 4 * i.val - 4 = 20 - 4 * (i.val + 1) by omega]
    · have : i.val = 5 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hf
  · exact ⟨hi, hf⟩


theorem take_block (T : List Std.U8) (r : Nat) (hT : T.length = r) (hr : r < 56) :
    (T ++ 128#u8 :: List.replicate (63 - r) 0#u8).take 56 =
      T ++ 128#u8 :: List.replicate (55 - r) 0#u8 := by
  subst hT
  rw [show 63 - T.length = (55 - T.length) + 8 by omega, ← List.replicate_append_replicate,
    ← List.cons_append, ← List.append_assoc, List.take_left' (by simp; omega)]

theorem finalize_spec (m : List Std.U8) (h : sha1.Sha1) (hA : Absorbed m h) :
    sha1.Sha1.finalize h ⦃ out =>
      out.val.map w8 = SpecBytes.digest (SpecBytes.hash (m.map w8)) ⦄ := by
  obtain ⟨hs, hblk, hby⟩ := hA
  have hL : sha1.BLOCK_LEN.val = 64 := by simp [sha1.BLOCK_LEN]
  have hF : sha1.LENGTH_LEN.val = 8 := by simp [sha1.LENGTH_LEN]
  have hr : m.length % 64 < 64 := Nat.mod_lt _ (by omega)
  unfold sha1.Sha1.finalize
  step with used_spec h as ⟨used, hu⟩
  step with length_spec h as ⟨len, hlen⟩
  step as ⟨i1, hi1⟩
  step as ⟨bits, hbits0⟩
  step as ⟨x, back, hx, hback⟩
  step as ⟨i2, hi2⟩
  have hu' : used.val = m.length % 64 := by rw [hu, hby]; omega
  have hi2' : i2.val = 56 := by rw [hi2, hL, hF]
  have hbits : bits.val.map w8 = Sha2Hmac.Model.beBytes 8 (8 * m.length) := by
    rw [hbits0, be_bytes_w8 i1 8 rfl, hi1, core.num.U64.wrapping_mul_val_eq, hlen, hby,
      UScalar.size_def]
    rw [show (8#u64 : Std.U64).val = 8 from rfl, show UScalarTy.U64.numBits = 64 from rfl,
      Nat.mod_mul_mod, Nat.mul_comm, beBytes8_mod]
  have hblen : bits.val.length = 8 := by simp
  have e128 : w8 128#u8 = 128 := rfl
  have e0 : w8 0#u8 = 0 := rfl
  have hset : (back 128#u8).val =
      tailOf m ++ 128#u8 :: List.replicate (63 - m.length % 64) 0#u8 := by
    rw [hback, Array.set_val_eq, hblk, hu', set_block _ _ (tail_len m) hr]
  apply WP.spec_bind (Pₘ := fun h1 : sha1.Sha1 => hv h1.state =
    (blocks32 (m.map w8 ++ Sha2Hmac.Model.pad256 m.length)).foldl Spec.compress Spec.H0)
  · split
    · rename_i hlt
      have hlt' : m.length % 64 < 56 := by have : used.val < i2.val := hlt; omega
      step as ⟨s, back1, hsv, hsl, hback1⟩
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      step with compress_blocks_none as ⟨h1, hb1, hy1, hs1'⟩
      have hfin : (back1 s2).val.map w8 = (tailOf m).map w8 ++ Sha2Hmac.Model.pad256 m.length := by
        rw [hback1, hs2, hs1, Array.val_to_slice, hset, hi2',
          setSlice_full _ _ _ (by simp [tail_len, hblen]; omega), take_block _ _ (tail_len m) hlt']
        simp only [List.map_append, List.map_cons, List.map_replicate, hbits, e128, e0,
          Sha2Hmac.Model.pad256, Sha2Hmac.Model.padZeros256]
        rw [show (119 - m.length % 64) % 64 = 55 - m.length % 64 by omega]
        simp [List.append_assoc]
      rw [hs1', blocks_tail8, List.foldl_append, ← hfin,
        blocks32_one (List.map w8 (back1 s2).val) (by simp)]
      simp only [hs, List.foldl_cons, List.foldl_nil, blockOf]
    · rename_i hge
      have hge' : 56 ≤ m.length % 64 := by have : ¬ used.val < i2.val := hge; omega
      step as ⟨a2, back1, ha2, hback1⟩
      step as ⟨s, back2, hsv, hsl, hback2⟩
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      step as ⟨s3, hs3⟩
      step with compress_blocks_some as ⟨h1, hb1, hy1, hs1'⟩
      have ha2' : a2.val = List.replicate 64 0#u8 := by
        rw [ha2]; simp [Array.make_val, Array.repeat_val]
      have hlast : (back2 s2).val = List.replicate 56 0#u8 ++ bits.val := by
        rw [hback2, hs2, hs1, Array.val_to_slice, ha2', hi2', setSlice_full _ _ _ (by simp [hblen]),
          List.take_replicate]
        rfl
      have hs3' : s3.val = [back 128#u8, back2 s2] := by
        rw [hs3, Array.val_to_slice, hback1, Array.set_val_eq, Array.make_val]; rfl
      have hfin : ((back 128#u8).val ++ (back2 s2).val).map w8 =
          (tailOf m).map w8 ++ Sha2Hmac.Model.pad256 m.length := by
        rw [hset, hlast]
        simp only [List.map_append, List.map_cons, List.map_replicate, hbits, e128, e0,
          Sha2Hmac.Model.pad256, Sha2Hmac.Model.padZeros256]
        rw [show (119 - m.length % 64) % 64 = (63 - m.length % 64) + 56 by omega,
          ← List.replicate_append_replicate]
        simp [List.append_assoc]
      have hA64 : ((back 128#u8).val.map w8).length = 64 * 1 := by simp
      have hright :=
        block32_append_right ((back 128#u8).val.map w8) ((back2 s2).val.map w8) 1 0 hA64
      rw [hs1', blocks_tail8, List.foldl_append, ← hfin,
        blocks32_two (List.map w8 ((back 128#u8).val ++ (back2 s2).val)) (by simp), List.map_append,
        block32_append_left ((back 128#u8).val.map w8) ((back2 s2).val.map w8) 0 (by simp)]
      rw [Nat.add_zero] at hright
      rw [hright]
      simp only [hs, hs3', blocksOf, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        blockOf]
  intro h1 hs1
  step with finalize_loop_spec h1 (Array.repeat 20#usize 0#u8) 0#usize (by simp)
    (by simp [pre, Array.repeat_val]; rfl) as ⟨f, hf⟩
  rw [hf, pre_five, hs1, SpecBytes.hash, List.length_map]

/-! ## Headline theorems -/

/-- `sha1` returns FIPS 180-4's SHA-1 of its input. -/
theorem sha1_spec (data : Slice Std.U8) :
    sha1.sha1 data ⦃ out =>
      Sha2Hmac.Model.bytes (out.val.map w8) = Spec.Bytes.sha1 (Sha2Hmac.Model.bytes (data.val.map w8)) ⦄ := by
  unfold sha1.sha1
  step with new_spec as ⟨h0, hA0⟩
  step with update_spec [] h0 data hA0 as ⟨h1, hA1⟩
  step with finalize_spec _ h1 hA1 as ⟨out, hout⟩
  rw [hout, SpecBytes.sha1_eq, List.nil_append]

/-- A hasher fed the bytes `m` then `data` finishes with the SHA-1 of `m ++ data`: `update`
splits a message at any point without changing the hash value. -/
theorem update_finalize_spec (m : List Std.U8) (h : sha1.Sha1)
    (hA : Absorbed m h) (data : Slice Std.U8) :
    (do let h1 ← sha1.Sha1.update h data; sha1.Sha1.finalize h1) ⦃ out =>
      Sha2Hmac.Model.bytes (out.val.map w8) =
        Spec.Bytes.sha1 (Sha2Hmac.Model.bytes ((m ++ data.val).map w8)) ⦄ := by
  step with update_spec m h data hA as ⟨h1, hA1⟩
  step with finalize_spec _ h1 hA1 as ⟨out, hout⟩
  rw [hout, SpecBytes.sha1_eq]

/-- The portable compression function is section 6.1.2's, on the big-endian bytes of the hash
value and the block. -/
theorem portable_bytes_spec (state : Array Std.U32 5#usize) (block : Array Std.U8 64#usize) :
    sha1.portable state block ⦃ r =>
      Sha2Hmac.Model.bytes (SpecBytes.digest (hv r)) =
        Spec.Bytes.sha1Compress (Sha2Hmac.Model.bytes (SpecBytes.digest (hv state)))
          (Sha2Hmac.Model.bytes (block.val.map w8)) ⦄ := by
  step with portable_spec state block as ⟨r, hr⟩
  rw [hr, SpecBytes.sha1Compress_eq]
  rfl

end Sha1
