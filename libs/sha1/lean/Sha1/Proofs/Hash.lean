import Sha1.Proofs.Compress
import Sha1.Proofs.SpecBytes

/-!
# The SHA-1 hasher

`Sha1` holds the hash value after every whole block absorbed so far, the bytes of the partial
block in front of its buffer, and the message length in bytes modulo `2^64`. `Absorbed` relates a
hasher to the message it has absorbed; `new` starts it, `update` keeps it, and `finalize` appends
section 5.1.1's padding through `update` and writes the hash value big-endian, which is the
specification's SHA-1 of the message. Every theorem that compresses takes `KernelOk`, which holds
at once when the CPU lacks FEAT_SHA1; `portable_bytes_spec` needs no hypothesis.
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
    (chunkOf 64#usize l i).val = (l.drop (64 * i.val)).take 64 := by
  simp [chunkOf]

/-- `as_chunks::<64>`'s arrays, read as blocks, are the whole blocks of the slice. -/
theorem chunks_blocks (l : List Std.U8) :
    blocksOf ((List.finRange (l.length / (64#usize : Std.Usize).val)).map (chunkOf 64#usize l)) =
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

/-! ## The hasher -/

/-- `h` has absorbed the bytes `m`: its hash value is section 6.1.2's after the whole blocks of
`m`, its buffer starts with the bytes past them, and it counts `m`'s length modulo `2^64`. -/
def Absorbed (m : List Std.U8) (h : sha1.Sha1) : Prop :=
  hv h.state = (blocks32 (m.map w8)).foldl Spec.compress Spec.H0 ∧
  h.used.val = m.length % 64 ∧
  h.block.val.take (m.length % 64) = tailOf m ∧
  h.bytes.val = m.length % 2 ^ 64

theorem new_spec : sha1.Sha1.new ⦃ h => Absorbed [] h ⦄ := by
  unfold sha1.Sha1.new
  simp only [WP.spec_ok]
  refine ⟨?_, by simp, by simp [tailOf], by simp⟩
  simp only [List.map_nil, blocks32_short [] (by simp), List.foldl_nil]
  unfold sha1.IV
  apply Vector.ext; intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem compress_blocks_some (hk : KernelOk) (h : sha1.Sha1)
    (blocks : Slice (Array Std.U8 64#usize)) :
    sha1.Sha1.compress_blocks h (some blocks) ⦃ h' =>
      h'.block = h.block ∧ h'.used = h.used ∧ h'.bytes = h.bytes ∧
      hv h'.state = (blocksOf blocks.val).foldl Spec.compress (hv h.state) ⦄ := by
  unfold sha1.Sha1.compress_blocks
  simp only [core.slice.raw.from_ref, lift, bind_ok, core.option.Option.unwrap_or_some]
  step with compress_spec h.state blocks true hk as ⟨st, hst⟩
  simpa using hst

theorem compress_blocks_none (hk : KernelOk) (h : sha1.Sha1) :
    sha1.Sha1.compress_blocks h none ⦃ h' =>
      h'.block = h.block ∧ h'.used = h.used ∧ h'.bytes = h.bytes ∧
      hv h'.state = Spec.compress (hv h.state) (blockOf h.block.val) ⦄ := by
  unfold sha1.Sha1.compress_blocks
  simp only [core.slice.raw.from_ref, lift, bind_ok, core.option.Option.unwrap_or_none]
  step with compress_spec h.state _ true hk as ⟨st, hst⟩
  simpa [blocksOf, Slice.from_val] using hst

theorem from_len (l : List Std.U8) (hp : l.length ≤ Usize.max) :
    (Slice.from l hp).len.val = l.length := by
  rw [Slice.len_val]; simp [Slice.length, Slice.from_val]

/-- `update`'s path once the buffer is empty and the message so far a whole number of blocks:
the whole blocks of `data` go to the compression and the rest to the buffer. -/
theorem absorb_spec (hk : KernelOk) (m : List Std.U8) (h : sha1.Sha1) (data : Slice Std.U8)
    (hm : m.length % 64 = 0) (hs : hv h.state = (blocks32 (m.map w8)).foldl Spec.compress Spec.H0)
    (hb : h.bytes.val = (m.length + data.length) % 2 ^ 64) :
    (do
      let (whole, rest) ← core.slice.Slice.as_chunks 64#usize data
      let self2 ← sha1.Sha1.compress_blocks h (some whole)
      let i6 := Slice.len rest
      let (s2, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self2.block
          { «end» := i6 }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 rest
      let i7 := Slice.len rest
      massert (i7 < sha1.BLOCK_LEN)
      let a1 := index_mut_back1 s3
      ok { self2 with block := a1, used := i7 } : Result sha1.Sha1)
      ⦃ h' => Absorbed (m ++ data.val) h' ⦄ := by
  have hL : sha1.BLOCK_LEN.val = 64 := by simp [sha1.BLOCK_LEN]
  simp only [core.slice.Slice.as_chunks, show (64#usize : Std.Usize).val ≠ 0 by simp, ite_false,
    bind_ok]
  step with compress_blocks_some hk h _ as ⟨h2, hb2, hu2, hy2, hs2⟩
  step*
  · show _ ≤ (64#usize : Std.Usize).val
    rw [from_len, List.length_drop]; simp; omega
  · show _ < sha1.BLOCK_LEN.val
    rw [from_len, List.length_drop, hL]; simp; omega
  · have hd : data.val.length = data.length := rfl
    have hbl : h2.block.val.length = 64 := by simp
    rw [Slice.from_val, chunks_blocks, hs, ← List.foldl_append,
      ← blocks32_append _ _ (by simpa using hm), ← List.map_append] at hs2
    refine ⟨hs2, ?_, ?_, ?_⟩
    · rw [from_len, List.length_drop, List.length_append]; simp; omega
    · rw [s2_post2, s3_post, Slice.from_val, tail_app m data.val hm]
      simp only [List.length_append, List.setSlice!, List.take_zero, List.nil_append,
        Nat.zero_add, List.length_drop]
      rw [show (m.length + data.val.length) % 64 = data.val.length - 64 * (data.val.length / 64)
        by omega]
      rw [Nat.min_eq_left (by omega), List.take_append_of_le_length (by simp),
        List.take_take, Nat.min_self, List.take_of_length_le (by simp)]
    · simp only [List.length_append]
      rw [hy2, hb]

theorem setSlice_take {α} (l s : List α) (o : Nat) (h : o + s.length ≤ l.length) :
    (l.setSlice! o s).take (o + s.length) = l.take o ++ s := by
  have h1 : (l.take o ++ s).length = o + s.length := by simp; omega
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
    List.take_append_of_le_length (by rw [h1]), List.take_of_length_le (by rw [h1])]

theorem setSlice_full {α} (l s : List α) (o : Nat) (h : o + s.length = l.length) :
    l.setSlice! o s = l.take o ++ s := by
  rw [← setSlice_take l s o (by omega), List.take_of_length_le (by simp [List.setSlice!]; omega)]

@[simp, scalar_tac_simps] theorem usize_cast_u64 (x : Std.Usize) :
    (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this ⊢ <;>
    omega

theorem update_spec (hk : KernelOk) (m : List Std.U8) (h : sha1.Sha1) (data : Slice Std.U8)
    (hA : Absorbed m h) :
    sha1.Sha1.update h data ⦃ h' => Absorbed (m ++ data.val) h' ⦄ := by
  obtain ⟨hs, hu, hblk, hby⟩ := hA
  have hL : sha1.BLOCK_LEN.val = 64 := by simp [sha1.BLOCK_LEN]
  have hd : data.val.length = data.length := rfl
  have hbl : h.block.val.length = 64 := by simp
  unfold sha1.Sha1.update
  step
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hby2 : i2.val = (m.length + data.length) % 2 ^ 64 := by
    rw [hi2, core.num.U64.wrapping_add_val_eq, hi1, usize_cast_u64, hby, Slice.len_val]
    simp only [UScalar.size, UScalarTy.numBits]
    omega
  split
  · rename_i hpos
    have hu0 : 0 < h.used.val := by scalar_tac
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨taken, htaken⟩
    have htk : taken.val = min data.length (64 - h.used.val) := by
      rw [htaken, core.cmp.impls.OrdUsize.min_val, Slice.len_val, hi4, hL]
    step as ⟨head, tail, hhl, htl, hh, ht⟩
    step as ⟨i5, hi5⟩
    step as ⟨s, back, hsv, hsl, hback⟩
    step as ⟨s1, hs1⟩
    · rw [hsl, hhl, hi5]; omega
    have hbk : (back s1).val = h.block.val.setSlice! h.used.val head.val := by rw [hback, hs1]
    have hhv : head.val.length = taken.val := hhl
    split
    · rename_i hlt
      have hk' : taken.val = data.length := by scalar_tac
      have h5 : i5.val < sha1.BLOCK_LEN.val := hlt
      have hsh : m.length % 64 + data.length < 64 := by omega
      have hhd : head.val = data.val := by rw [hh, hk', ← hd, List.take_length]
      rw [WP.spec_ok]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [blocks_tail m data.val, blocks32_short ((tailOf m ++ data.val).map w8)
          (by rw [List.length_map, List.length_append, tail_len]; omega), List.append_nil]
        exact hs
      · simp only [List.length_append]; omega
      · rw [show (m ++ data.val).length % 64 = h.used.val + head.val.length by
          simp only [List.length_append]; omega, hbk,
          setSlice_take _ _ _ (by omega), tail_short m data.val (by omega), hu, hblk, hhd]
      · show i2.val = _
        rw [hby2, List.length_append, hd]
    · rename_i hge
      have hk' : taken.val = 64 - h.used.val := by scalar_tac
      step with compress_blocks_none hk
        { h with block := back s1, used := i5, bytes := i2 } as ⟨h1, hb1, hu1, hy1, hs1'⟩
      have hm' : (m ++ head.val).length % 64 = 0 := by
        simp only [List.length_append]; omega
      have hfull : (back s1).val = tailOf m ++ head.val := by
        rw [hbk, setSlice_full _ _ _ (by omega), hu, hblk]
      have hmd : m ++ data.val = (m ++ head.val) ++ tail.val := by
        rw [hh, ht, List.append_assoc, List.take_append_drop]
      rw [hmd]
      refine absorb_spec hk (m ++ head.val) { h1 with used := 0#usize } tail hm' ?_ ?_
      · simp only at hs1' ⊢
        rw [hs1', hs, blocks_tail m head.val, List.foldl_append,
          blocks32_one ((tailOf m ++ head.val).map w8)
            (by rw [List.length_map, List.length_append, tail_len]; omega)]
        simp only [List.foldl_cons, List.foldl_nil, blockOf, hfull]
      · simp only at hy1 ⊢
        rw [hy1, hby2]
        simp only [List.length_append]
        congr 1
        have : tail.length = tail.val.length := rfl
        omega
  · have hm : m.length % 64 = 0 := by scalar_tac
    exact absorb_spec hk m { h with bytes := i2 } data hm hs hby2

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

theorem setSlice_mid {α} (A Z B : List α) (h : B.length ≤ Z.length) :
    (A ++ Z).setSlice! A.length B = A ++ B ++ Z.drop B.length := by
  simp only [List.setSlice!, List.length_append, List.take_left', List.drop_append,
    List.append_assoc]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (by omega),
    List.drop_eq_nil_of_le (by simp), List.nil_append, Nat.add_comm, Nat.add_sub_cancel]

theorem finalize_loop_spec (st : Array Std.U32 5#usize) (out : Array Std.U8 20#usize)
    (i : Std.Usize) (hi : i.val ≤ 5)
    (hf : out.val.map w8 = pre st i.val ++ List.replicate (20 - 4 * i.val) 0) :
    sha1.Sha1.finalize_loop st out i ⦃ f => f.val.map w8 = pre st 5 ⦄ := by
  unfold sha1.Sha1.finalize_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 20#usize × Std.Usize) => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧
      x.1.val.map w8 = pre st x.2.val ++ List.replicate (20 - 4 * x.2.val) 0)
  · rintro ⟨f, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold sha1.Sha1.finalize_loop.body
    step as ⟨sv, hsv⟩
    have hsl : sv.len.val = 5 := by rw [Slice.len_val]; simp [Slice.length, hsv, sha1.IV]
    split
    · step*
      have hil : i.val < 5 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hab : a1.val.map w8 = Sha2Hmac.Model.beBytes 4 (st.val.getD i.val 0#u32).val := by
        rw [a1_post, be_bytes_w8 i4 4 rfl, i4_post, List.getD_eq_getElem]
      have hset := setSlice_mid (pre st i.val) (List.replicate (20 - 4 * i.val) (0 : UInt8))
        (Sha2Hmac.Model.beBytes 4 (st.val.getD i.val 0#u32).val) (by simp [beBytes_len]; omega)
      rw [pre_len] at hset
      rw [s1_post2, List.map_setSlice!, hf, s3_post, s2_post, Array.val_to_slice, hab, i2_post,
        hset, i5_post, pre_succ, beBytes_len, List.drop_replicate,
        show 20 - 4 * i.val - 4 = 20 - 4 * (i.val + 1) by omega]
    · have : i.val = 5 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hf
  · exact ⟨hi, hf⟩

theorem pad_list {α} (x o : α) (z : Nat) (hz : z ≤ 63) (B : List α) (hB : B.length = 8) :
    (((List.replicate 72 o).set 0 x).setSlice! (z + 1) B).take (z + 9) =
      x :: (List.replicate z o ++ B) := by
  have h72 : List.replicate 72 o = o :: (List.replicate z o ++ List.replicate (71 - z) o) := by
    rw [← List.replicate_add, show z + (71 - z) = 71 by omega]; rfl
  have hset := setSlice_mid (x :: List.replicate z o) (List.replicate (71 - z) o) B
    (by simp; omega)
  simp only [List.length_cons, List.length_replicate, List.cons_append] at hset
  rw [h72, List.set_cons_zero, hset, show z + 9 = (z + 8) + 1 from rfl, List.take_succ_cons,
    List.take_left' (by simp [hB])]

theorem finalize_spec (hk : KernelOk) (m : List Std.U8) (h : sha1.Sha1) (hA : Absorbed m h) :
    sha1.Sha1.finalize h ⦃ out => out.val.map w8 = SpecBytes.digest (SpecBytes.hash (m.map w8)) ⦄ := by
  have hA' := hA
  obtain ⟨hs, hu, hblk, hby⟩ := hA'
  have hL : sha1.BLOCK_LEN.val = 64 := by simp [sha1.BLOCK_LEN]
  have hF : sha1.LENGTH_LEN.val = 8 := by simp [sha1.LENGTH_LEN]
  have hr : m.length % 64 < 64 := Nat.mod_lt _ (by omega)
  unfold sha1.Sha1.finalize
  step*
  apply WP.spec_bind (Pₘ := fun p : Std.Usize => p.val = Sha2Hmac.Model.padZeros256 m.length + 1)
  · split
    · step*
      simp only [Sha2Hmac.Model.padZeros256]
      scalar_tac
    · step*
      simp only [Sha2Hmac.Model.padZeros256]
      scalar_tac
  intro pad_len hp
  have hz : Sha2Hmac.Model.padZeros256 m.length ≤ 63 := by
    simp only [Sha2Hmac.Model.padZeros256]; omega
  step as ⟨padding1, hp1⟩
  step as ⟨total, htot⟩
  step as ⟨sl, back, hsl, hsl1, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  · rw [hsl1, htot, hF, hs1]; simp
  step as ⟨s3, hs3, hs3l⟩
  have hbits : bits.val.map w8 = Sha2Hmac.Model.beBytes 8 (8 * m.length) := by
    rw [bits_post, be_bytes_w8 i 8 rfl, i_post, core.num.U64.wrapping_mul_val_eq, hby,
      UScalar.size_def]
    rw [show (8#u64 : Std.U64).val = 8 from rfl, show UScalarTy.U64.numBits = 64 from rfl,
      Nat.mod_mul_mod, Nat.mul_comm, beBytes8_mod]
  have hblen : bits.val.length = 8 := by simp
  have hP : s3.val.map w8 = Sha2Hmac.Model.pad256 m.length := by
    rw [hs3, Array.val_to_slice, hback, hs2, hs1, Array.val_to_slice, hp1, Array.set_val_eq,
      Array.repeat_val, List.slice, List.drop_zero, Nat.sub_zero, htot, hp, hF,
      show (72#usize : Std.Usize).val = 72 from rfl, show (0#usize : Std.Usize).val = 0 from rfl,
      show Sha2Hmac.Model.padZeros256 m.length + 1 + 8 = Sha2Hmac.Model.padZeros256 m.length + 9
        by omega, pad_list _ _ _ hz _ hblen]
    simp only [List.map_cons, List.map_append, List.map_replicate, hbits, Sha2Hmac.Model.pad256]
    rfl
  have hPl : s3.val.length = Sha2Hmac.Model.padZeros256 m.length + 9 := by
    rw [← List.length_map (f := w8), hP]
    simp [Sha2Hmac.Model.pad256, beBytes_len]
  step with update_spec hk m h s3 hA as ⟨h1, hA1⟩
  obtain ⟨hs1', hu1, -, -⟩ := hA1
  have hu0 : h1.used.val = 0 := by
    rw [hu1, List.length_append, hPl]
    simp only [Sha2Hmac.Model.padZeros256]
    omega
  step*
  step with finalize_loop_spec h1.state (Array.repeat 20#usize 0#u8) 0#usize (by simp)
    (by simp [pre, Array.repeat_val]; rfl) as ⟨f, hf⟩
  rw [hf, pre_five, hs1', List.map_append, hP, ← List.length_map (f := w8)]
  rfl

/-! ## Headline theorems -/

/-- `sha1` returns FIPS 180-4's SHA-1 of its input. -/
theorem sha1_spec (hk : KernelOk) (data : Slice Std.U8) :
    sha1.sha1 data ⦃ out =>
      Sha2Hmac.Model.bytes (out.val.map w8) = Spec.Bytes.sha1 (Sha2Hmac.Model.bytes (data.val.map w8)) ⦄ := by
  unfold sha1.sha1
  step with new_spec as ⟨h0, hA0⟩
  step with update_spec hk [] h0 data hA0 as ⟨h1, hA1⟩
  step with finalize_spec hk _ h1 hA1 as ⟨out, hout⟩
  rw [hout, SpecBytes.sha1_eq, List.nil_append]

/-- A hasher fed the bytes `m` then `data` finishes with the SHA-1 of `m ++ data`: `update`
splits a message at any point without changing the hash value. -/
theorem update_finalize_spec (hk : KernelOk) (m : List Std.U8) (h : sha1.Sha1)
    (hA : Absorbed m h) (data : Slice Std.U8) :
    (do let h1 ← sha1.Sha1.update h data; sha1.Sha1.finalize h1) ⦃ out =>
      Sha2Hmac.Model.bytes (out.val.map w8) =
        Spec.Bytes.sha1 (Sha2Hmac.Model.bytes ((m ++ data.val).map w8)) ⦄ := by
  step with update_spec hk m h data hA as ⟨h1, hA1⟩
  step with finalize_spec hk _ h1 hA1 as ⟨out, hout⟩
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
