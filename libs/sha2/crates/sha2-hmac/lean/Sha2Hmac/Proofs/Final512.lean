import Sha2Hmac.Proofs.Engine512
import Sha2Hmac.Proofs.Final256

/-!
# SHA-512 padding and output

`finalize` appends the byte `0x80`, zeros and the 128-bit bit length to the buffered bytes, which
is section 5.1.2's padding of the absorbed message, and compresses the one or two blocks that
makes. The bit length is a `u128` product, exact for every message the `u64` block count allows.
`digest_bytes` writes the hash value big-endian and keeps its first `N` bytes.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

@[simp, scalar_tac_simps] theorem usize_cast_u128 (x : Std.Usize) :
    (UScalar.cast .U128 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this ⊢ <;>
    omega

theorem blocks_tail' (m : List Std.U8) (P : List UInt8) :
    Model.blocks64 (m.map w8 ++ P) =
      Model.blocks64 (m.map w8) ++ Model.blocks64 ((tailOf m).map w8 ++ P) := by
  have hm : m = m.take (128 * (m.length / 128)) ++ tailOf m := (List.take_append_drop _ _).symm
  have hW : (m.take (128 * (m.length / 128))).length % 128 = 0 := by simp; omega
  conv => lhs; rw [hm, List.map_append, List.append_assoc, blocks64_append _ _ (by simpa using hW)]
  conv => rhs; rw [hm, List.map_append, blocks64_append _ _ (by simpa using hW),
    blocks64_short ((tailOf _).map w8) (by simp [tail_len]; omega)]
  simp [← hm]

theorem pad_one (T : List UInt8) (n r : Nat) (hr : n % 128 = r) (hT : T.length = r) (h : r < 112) :
    (T ++ 0x80 :: List.replicate (127 - r) 0).setSlice! 112 (Model.beBytes 16 (8 * n)) =
      T ++ Model.pad512 n := by
  have hz : Model.padZeros512 n = 111 - r := by unfold Model.padZeros512; omega
  have hs := setSlice_append (T ++ 0x80 :: List.replicate (111 - r) 0) (List.replicate 16 0)
    (Model.beBytes 16 (8 * n)) (by simp [C256.beBytes_len])
  have hl : (T ++ (0x80 : UInt8) :: List.replicate (111 - r) (0 : UInt8)).length = 112 := by
    simp; omega
  rw [hl] at hs
  rw [show 127 - r = 111 - r + 16 by omega, List.replicate_add, ← List.cons_append,
    ← List.append_assoc, hs]
  simp [Model.pad512, hz, C256.beBytes_len]

theorem pad_two (T : List UInt8) (n r : Nat) (hr : n % 128 = r) (hT : T.length = r) (h : 112 ≤ r) :
    (T ++ 0x80 :: List.replicate (127 - r) 0) ++
      (List.replicate 128 0).setSlice! 112 (Model.beBytes 16 (8 * n)) = T ++ Model.pad512 n := by
  have hz : Model.padZeros512 n = 239 - r := by unfold Model.padZeros512; omega
  have hs := setSlice_append (List.replicate 112 (0 : UInt8)) (List.replicate 16 0)
    (Model.beBytes 16 (8 * n)) (by simp [C256.beBytes_len])
  rw [List.length_replicate, ← List.replicate_add] at hs
  rw [hs]
  simp [Model.pad512, hz, C256.beBytes_len, show 239 - r = 127 - r + 112 by omega,
    List.replicate_add]

/-- The big-endian bytes of the first `i` words of `st`. -/
def pre (st : Array Std.U64 8#usize) (i : Nat) : List UInt8 :=
  (List.range i).flatMap fun j => Model.beBytes 8 (st.val.getD j 0#u64).val

theorem pre_len (st : Array Std.U64 8#usize) (i : Nat) : (pre st i).length = 8 * i := by
  induction i with
  | zero => simp [pre]
  | succ i ih =>
    simp only [pre, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp [Model.beBytes]; omega

theorem pre_succ (st : Array Std.U64 8#usize) (i : Nat) :
    pre st (i + 1) = pre st i ++ Model.beBytes 8 (st.val.getD i 0#u64).val := by
  simp [pre, List.range_succ, List.flatMap_append]

theorem pre_eight (st : Array Std.U64 8#usize) : pre st 8 = Model.digest64 (hv st) := by
  simp only [pre, Model.digest64, hv, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.range_succ, List.range_zero]
  rfl

theorem digest_bytes_loop_spec (st : Array Std.U64 8#usize) (full : Array Std.U8 64#usize)
    (i : Std.Usize) (hi : i.val ≤ 8)
    (hf : full.val.map w8 = pre st i.val ++ List.replicate (64 - 8 * i.val) 0) :
    sha512.digest_bytes_loop st full i ⦃ f => f.val.map w8 = pre st 8 ⦄ := by
  unfold sha512.digest_bytes_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 64#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      x.1.val.map w8 = pre st x.2.val ++ List.replicate (64 - 8 * x.2.val) 0)
  · rintro ⟨f, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold sha512.digest_bytes_loop.body
    split
    · step*
      have hil : i.val < 8 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hab : a.val.map w8 = Model.beBytes 8 (st.val.getD i.val 0#u64).val := by
        rw [a_post, be_bytes_w8 i3 8 rfl, i3_post, List.getD_eq_getElem]
      have hset := setSlice_append (pre st i.val) (List.replicate (64 - 8 * i.val) (0 : UInt8))
        (Model.beBytes 8 (st.val.getD i.val 0#u64).val) (by simp [C256.beBytes_len]; omega)
      rw [pre_len] at hset
      rw [s_post2, List.map_setSlice!, hf, s2_post, s1_post, Array.val_to_slice, hab, i1_post,
        hset, i4_post, pre_succ, C256.beBytes_len, List.drop_replicate,
        show 64 - 8 * i.val - 8 = 64 - 8 * (i.val + 1) by omega]
    · have : i.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      simpa [this] using hf
  · exact ⟨hi, hf⟩

theorem digest_bytes_spec (N : Std.Usize) (st : Array Std.U64 8#usize) (hN : N.val ≤ 64) :
    sha512.digest_bytes N st ⦃ r => r.val.map w8 = (Model.digest64 (hv st)).take N.val ⦄ := by
  unfold sha512.digest_bytes
  step with digest_bytes_loop_spec st (Array.repeat 64#usize 0#u8) 0#usize (by simp)
    (by simp [pre, Array.repeat]; rfl) as ⟨full, hfull⟩
  step*
  rw [s2_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac), s1_post,
    Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, List.map_take, hfull, pre_eight]

theorem from_u64_spec (x : Std.U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact core.convert.num.FromU128U64.from_val_eq x

attribute [local step] from_u64_spec

/-- The bytes `finalize` compresses: the buffered tail and the padding. -/
theorem finalize_spec (S0 : Sha512.HashValue) (nb0 : Nat) (m : List Std.U8) (e : sha512.Engine)
    (h : EInv S0 nb0 m e) (hb : 128 * nb0 + m.length < 2 ^ 64) :
    sha512.Engine.finalize e ⦃ r =>
      hv r.state = (Model.blocks64 (m.map w8 ++ Model.pad512 (128 * nb0 + m.length))).foldl
        Sha512.compress S0 ⦄ := by
  obtain ⟨hs, hbuf, hblk, hbv⟩ := h
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  have hF : sha512.LENGTH_FIELD.val = 16 := by simp [sha512.LENGTH_FIELD]
  have hr : e.buffered.val < 128 := by omega
  unfold sha512.Engine.finalize
  step*
  have hi4 : i4.val = 128 * nb0 + m.length := by scalar_tac
  have hbits : bits.val = 8 * (128 * nb0 + m.length) := by scalar_tac
  have hE : «end».val = 112 := by rw [end_post, hL, hF]
  have hset : (index_mut_back 128#u8).val =
      tailOf m ++ 128#u8 :: List.replicate (127 - m.length % 128) 0#u8 := by
    rw [index_mut_back_post, Array.set_val_eq, hbv,
      show 128 - m.length % 128 = 127 - m.length % 128 + 1 by omega,
      show e.buffered.val = (tailOf m).length by rw [tail_len, hbuf], C256.set_mid]
  clear index_mut_back_post
  have hn : (128 * nb0 + m.length) % 128 = m.length % 128 := by omega
  have hT : ((tailOf m).map w8).length = m.length % 128 := by simp [tail_len]
  split
  · step as ⟨b1, hb1⟩
    step as ⟨a3, ha3⟩
    step as ⟨sl, hsl, hback⟩
    obtain ⟨sl, back⟩ := sl
    simp only at hsl hback ⊢
    step as ⟨z, hz1, hz2⟩
    step*
    have hsl128 : sl.length = 128 := by scalar_tac
    have hz : (back z).val = List.replicate 128 0#u8 := by
      rw [hback, Array.from_slice_val _ _ (by scalar_tac), hz2, hsl128]
    have hB1 : b1.val.map w8 =
        (tailOf m).map w8 ++ 0x80 :: List.replicate (127 - m.length % 128) 0 := by
      rw [hb1, Array.val_to_slice, hset]
      simp only [List.map_append, List.map_cons, List.map_replicate, C256.w8_128, C256.w8_0]
    have hB2 : s3.val.map w8 =
        (List.replicate 128 0).setSlice! 112 (Model.beBytes 16 (8 * (128 * nb0 + m.length))) := by
      rw [s3_post, Array.val_to_slice, s_post2, s2_post, s1_post, Array.val_to_slice, hz, a2_post,
        hE, List.map_setSlice!, be_bytes_w8 bits 16 rfl, hbits]
      simp only [List.map_replicate, C256.w8_0]
    have hl1 : (b1.val.map w8).length % 128 = 0 := by rw [hB1]; simp [tail_len]; omega
    rw [a4_post, ha3, hs, ← List.foldl_append, ← List.foldl_append,
      ← blocks64_append _ _ hl1, hB1, hB2, pad_two _ _ _ hn hT (by scalar_tac), ← blocks_tail']
  · step*
    have hX : s3.val.map w8 = (tailOf m).map w8 ++ Model.pad512 (128 * nb0 + m.length) := by
      rw [s3_post, Array.val_to_slice, s_post2, s2_post, s1_post, Array.val_to_slice, hset, a2_post,
        hE, List.map_setSlice!, be_bytes_w8 bits 16 rfl, hbits]
      simp only [List.map_append, List.map_cons, List.map_replicate, C256.w8_128, C256.w8_0]
      exact pad_one _ _ _ hn hT (by scalar_tac)
    rw [a4_post, hX, hs, ← List.foldl_append, ← blocks_tail']

end Sha2Hmac.C512
