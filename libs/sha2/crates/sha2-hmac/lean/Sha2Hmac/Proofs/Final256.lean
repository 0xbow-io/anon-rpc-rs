import Sha2Hmac.Proofs.Engine256
import Sha2Hmac.Proofs.BeBytes

/-!
# SHA-256 padding and output

`finalize` appends the byte `0x80`, zeros and the 64-bit bit length to the buffered bytes, which
is section 5.1.1's padding of the absorbed message, and compresses the one or two blocks that
makes. `digest_bytes` writes the hash value big-endian and keeps its first `N` bytes.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C256

theorem blocks_tail' (m : List Std.U8) (P : List UInt8) :
    Model.blocks32 (m.map w8 ++ P) =
      Model.blocks32 (m.map w8) ++ Model.blocks32 ((tailOf m).map w8 ++ P) := by
  have hm : m = m.take (64 * (m.length / 64)) ++ tailOf m := (List.take_append_drop _ _).symm
  have hW : (m.take (64 * (m.length / 64))).length % 64 = 0 := by simp; omega
  conv => lhs; rw [hm, List.map_append, List.append_assoc, blocks32_append _ _ (by simpa using hW)]
  conv => rhs; rw [hm, List.map_append, blocks32_append _ _ (by simpa using hW),
    blocks32_short ((tailOf _).map w8) (by simp [tail_len]; omega)]
  simp [← hm]

theorem beBytes8_mod (x : Nat) : Model.beBytes 8 (x % 2 ^ 64) = Model.beBytes 8 x := by
  simp only [Model.beBytes]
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

theorem beBytes_len (k x : Nat) : (Model.beBytes k x).length = k := by simp [Model.beBytes]

theorem w8_128 : w8 128#u8 = 0x80 := rfl

theorem w8_0 : w8 0#u8 = 0 := rfl

theorem pad_one (T : List UInt8) (n r : Nat) (hr : n % 64 = r) (hT : T.length = r) (h : r < 56) :
    (T ++ 0x80 :: List.replicate (63 - r) 0).setSlice! 56 (Model.beBytes 8 (8 * n)) =
      T ++ Model.pad256 n := by
  have hz : Model.padZeros256 n = 55 - r := by unfold Model.padZeros256; omega
  have hs := setSlice_append (T ++ 0x80 :: List.replicate (55 - r) 0) (List.replicate 8 0)
    (Model.beBytes 8 (8 * n)) (by simp [beBytes_len])
  have hl : (T ++ (0x80 : UInt8) :: List.replicate (55 - r) (0 : UInt8)).length = 56 := by
    simp; omega
  rw [hl] at hs
  rw [show 63 - r = 55 - r + 8 by omega, List.replicate_add, ← List.cons_append, ← List.append_assoc,
    hs]
  simp [Model.pad256, hz, beBytes_len]

theorem pad_two (T : List UInt8) (n r : Nat) (hr : n % 64 = r) (hT : T.length = r) (h : 56 ≤ r) :
    (T ++ 0x80 :: List.replicate (63 - r) 0) ++
      (List.replicate 64 0).setSlice! 56 (Model.beBytes 8 (8 * n)) = T ++ Model.pad256 n := by
  have hz : Model.padZeros256 n = 119 - r := by unfold Model.padZeros256; omega
  have hs := setSlice_append (List.replicate 56 (0 : UInt8)) (List.replicate 8 0)
    (Model.beBytes 8 (8 * n)) (by simp [beBytes_len])
  rw [List.length_replicate, ← List.replicate_add] at hs
  rw [hs]
  simp [Model.pad256, hz, beBytes_len, show 119 - r = 63 - r + 56 by omega, List.replicate_add]

theorem set_mid {α} (A : List α) (k : Nat) (x y : α) :
    (A ++ List.replicate (k + 1) x).set A.length y = A ++ y :: List.replicate k x := by
  simp [List.set_append_right, List.replicate_succ]

/-- The big-endian bytes of the first `i` words of `st`. -/
def pre (st : Array Std.U32 8#usize) (i : Nat) : List UInt8 :=
  (List.range i).flatMap fun j => Model.beBytes 4 (st.val.getD j 0#u32).val

theorem pre_len (st : Array Std.U32 8#usize) (i : Nat) : (pre st i).length = 4 * i := by
  induction i with
  | zero => simp [pre]
  | succ i ih =>
    simp only [pre, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp [Model.beBytes]; omega

theorem pre_succ (st : Array Std.U32 8#usize) (i : Nat) :
    pre st (i + 1) = pre st i ++ Model.beBytes 4 (st.val.getD i 0#u32).val := by
  simp [pre, List.range_succ, List.flatMap_append]

theorem w32_toNat (x : Std.U32) : (w32 x).toNat = x.val := rfl

theorem pre_eight (st : Array Std.U32 8#usize) : pre st 8 = Model.digest32 (hv st) := by
  simp only [pre, Model.digest32, hv, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.range_succ, List.range_zero]
  rfl

theorem digest_bytes_loop_spec (st : Array Std.U32 8#usize) (full : Array Std.U8 32#usize)
    (i : Std.Usize) (hi : i.val ≤ 8)
    (hf : full.val.map w8 = pre st i.val ++ List.replicate (32 - 4 * i.val) 0) :
    sha256.digest_bytes_loop st full i ⦃ f => f.val.map w8 = pre st 8 ⦄ := by
  unfold sha256.digest_bytes_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      x.1.val.map w8 = pre st x.2.val ++ List.replicate (32 - 4 * x.2.val) 0)
  · rintro ⟨f, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold sha256.digest_bytes_loop.body
    split
    · step*
      have hil : i.val < 8 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hab : a.val.map w8 = Model.beBytes 4 (st.val.getD i.val 0#u32).val := by
        rw [a_post, be_bytes_w8 i3 4 rfl, i3_post, List.getD_eq_getElem]
      have hset := setSlice_append (pre st i.val) (List.replicate (32 - 4 * i.val) (0 : UInt8))
        (Model.beBytes 4 (st.val.getD i.val 0#u32).val) (by simp [beBytes_len]; omega)
      rw [pre_len] at hset
      rw [s_post2, List.map_setSlice!, hf, s2_post, s1_post, Array.val_to_slice, hab, i1_post,
        hset, i4_post, pre_succ, beBytes_len, List.drop_replicate,
        show 32 - 4 * i.val - 4 = 32 - 4 * (i.val + 1) by omega]
    · have : i.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hf
  · exact ⟨hi, hf⟩

theorem digest_bytes_spec (N : Std.Usize) (st : Array Std.U32 8#usize) (hN : N.val ≤ 32) :
    sha256.digest_bytes N st ⦃ r => r.val.map w8 = (Model.digest32 (hv st)).take N.val ⦄ := by
  unfold sha256.digest_bytes
  step with digest_bytes_loop_spec st (Array.repeat 32#usize 0#u8) 0#usize (by simp)
    (by simp [pre, Array.repeat]; rfl) as ⟨full, hfull⟩
  step*
  rw [s2_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac), s1_post,
    Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, List.map_take, hfull, pre_eight]

/-- The bytes `finalize` compresses: the buffered tail and the padding. -/
theorem finalize_spec (S0 : Sha256.HashValue) (nb0 : Nat) (m : List Std.U8) (e : sha256.Engine)
    (h : EInv S0 nb0 m e) (hb : 64 * nb0 + m.length < 2 ^ 64) :
    sha256.Engine.finalize e ⦃ r =>
      hv r.state = (Model.blocks32 (m.map w8 ++ Model.pad256 (64 * nb0 + m.length))).foldl
        Sha256.compress S0 ⦄ := by
  obtain ⟨hs, hbuf, hblk, hbv⟩ := h
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
  have hr : e.buffered.val < 64 := by omega
  unfold sha256.Engine.finalize
  step*
  have hi3 : i3.val = 64 * nb0 + m.length := by
    rw [i3_post, i1_post, i2_post, i_post, usize_cast_u64, usize_cast_u64, hL, hblk, hbuf]
    omega
  have hbits : bits.val = 8 * (64 * nb0 + m.length) % 2 ^ 64 := by
    rw [bits_post, core.num.U64.wrapping_mul_val_eq, hi3, UScalar.size_def, Nat.mul_comm]
    rfl
  have hE : «end».val = 56 := by rw [end_post, hL, hF]
  have hset : (index_mut_back 128#u8).val =
      tailOf m ++ 128#u8 :: List.replicate (63 - m.length % 64) 0#u8 := by
    rw [index_mut_back_post, Array.set_val_eq, hbv, show 64 - m.length % 64 = 63 - m.length % 64 + 1
      by omega, show e.buffered.val = (tailOf m).length by rw [tail_len, hbuf], set_mid]
  clear index_mut_back_post
  have hn : (64 * nb0 + m.length) % 64 = m.length % 64 := by omega
  have hT : ((tailOf m).map w8).length = m.length % 64 := by simp [tail_len]
  split
  · step as ⟨b1, hb1⟩
    step as ⟨a3, ha3⟩
    step as ⟨sl, hsl, hback⟩
    obtain ⟨sl, back⟩ := sl
    simp only at hsl hback ⊢
    step as ⟨z, hz1, hz2⟩
    step*
    have hsl64 : sl.length = 64 := by scalar_tac
    have hz : (back z).val = List.replicate 64 0#u8 := by
      rw [hback, Array.from_slice_val _ _ (by scalar_tac), hz2, hsl64]
    have hB1 : b1.val.map w8 =
        (tailOf m).map w8 ++ 0x80 :: List.replicate (63 - m.length % 64) 0 := by
      rw [hb1, Array.val_to_slice, hset]
      simp only [List.map_append, List.map_cons, List.map_replicate, w8_128, w8_0]
    have hB2 : s3.val.map w8 =
        (List.replicate 64 0).setSlice! 56 (Model.beBytes 8 (8 * (64 * nb0 + m.length))) := by
      rw [s3_post, Array.val_to_slice, s_post2, s2_post, s1_post, Array.val_to_slice, hz, a2_post,
        hE, List.map_setSlice!, be_bytes_w8 bits 8 rfl, hbits, beBytes8_mod]
      simp only [List.map_replicate, w8_0]
    have hl1 : (b1.val.map w8).length % 64 = 0 := by rw [hB1]; simp [tail_len]; omega
    rw [a4_post, ha3, hs, ← List.foldl_append, ← List.foldl_append,
      ← blocks32_append _ _ hl1, hB1, hB2, pad_two _ _ _ hn hT (by scalar_tac), ← blocks_tail']
  · step*
    have hX : s3.val.map w8 = (tailOf m).map w8 ++ Model.pad256 (64 * nb0 + m.length) := by
      rw [s3_post, Array.val_to_slice, s_post2, s2_post, s1_post, Array.val_to_slice, hset, a2_post,
        hE, List.map_setSlice!, be_bytes_w8 bits 8 rfl, hbits, beBytes8_mod]
      simp only [List.map_append, List.map_cons, List.map_replicate, w8_128, w8_0]
      exact pad_one _ _ _ hn hT (by scalar_tac)
    rw [a4_post, hX, hs, ← List.foldl_append, ← blocks_tail']

end Sha2Hmac.C256
