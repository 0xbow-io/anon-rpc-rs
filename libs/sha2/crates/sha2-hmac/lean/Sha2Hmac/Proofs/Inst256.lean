import Sha2Hmac.Proofs.Chain256
import Sha2Hmac.Proofs.Tail256
import Sha2Hmac.Proofs.Hmac

/-!
# SHA-224 and SHA-256 as HMAC hashes

`PAbs` says an engine has absorbed a message after a prefix of whole blocks from the hash value
`S0`, which covers both a fresh hasher and one resumed from a keyed state. `finish_spec` proves the
one-block finish of a 64-byte block followed by an `N`-byte tail. `finish_tail_spec` proves the
HMAC-SHA-256 finish from an inner engine with fewer than 56 buffered bytes, and `tail_tag_eq`
that its aarch64 kernel and portable function agree. `lawful256` and `lawful224` give
the `HmacP.Lawful` facts, so `hmac_sha256_spec` and `hmac_sha224_spec` follow from
`HmacP.hmac_spec`.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C256

/-- `e` has absorbed `m` from the hash value `S0`, its first `p.length / 64` blocks before `e`
was created. -/
def PAbs (S0 : Sha256.HashValue) (m : List Std.U8) (e : sha256.Engine) : Prop :=
  ∃ p r, m = p ++ r ∧ p.length % 64 = 0 ∧
    EInv ((Model.blocks32 (p.map w8)).foldl Sha256.compress S0) (p.length / 64) r e

/-- `st` is the hash value after the one block `b` from `S0`. -/
def KS (S0 : Sha256.HashValue) (b : List Std.U8) (st : Array Std.U32 8#usize) : Prop :=
  b.length = 64 ∧ hv st = (Model.blocks32 (b.map w8)).foldl Sha256.compress S0

theorem engine_new_spec' (iv : Array Std.U32 8#usize) (nb : Std.U64) :
    sha256.Engine.new iv nb ⦃ e => EInv (hv iv) nb.val [] e ⦄ := by
  unfold sha256.Engine.new
  simp only [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Model.blocks32, tailOf, Array.repeat]

theorem p_new (iv : Array Std.U32 8#usize) :
    sha256.Engine.new iv 0#u64 ⦃ e => PAbs (hv iv) [] e ⦄ := by
  apply WP.spec_mono (engine_new_spec iv)
  intro e he
  exact ⟨[], [], rfl, rfl, by simpa [Model.blocks32] using he⟩

theorem p_update (S0 : Sha256.HashValue) (m : List Std.U8) (e : sha256.Engine) (data : Slice Std.U8)
    (h : PAbs S0 m e) (hb : m.length + data.length < 2 ^ 64) :
    sha256.Engine.update e data ⦃ e' => PAbs S0 (m ++ data.val) e' ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := h
  simp only [List.length_append] at hb
  apply WP.spec_mono (update_spec _ _ r e data he (by omega))
  intro e' he'
  exact ⟨p, r ++ data.val, by simp, hp, he'⟩

theorem p_finalize (S0 : Sha256.HashValue) (m : List Std.U8) (e : sha256.Engine)
    (h : PAbs S0 m e) (hb : m.length < 2 ^ 64) :
    sha256.Engine.finalize e ⦃ r => hv r.state = Model.hash256 S0 (m.map w8) ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := h
  simp only [List.length_append] at hb
  apply WP.spec_mono (finalize_spec _ _ r e he (by omega))
  intro a ha
  rw [ha, ← List.foldl_append, ← blocks32_append _ _ (by simpa using hp), Model.hash256,
    show 64 * (p.length / 64) + r.length = ((p ++ r).map w8).length by simp; omega,
    List.map_append, List.append_assoc]

theorem bytes_data (l : List UInt8) : (Model.bytes l).data.toList = l := by simp [Model.bytes]

/-- The one-block finish: a 64-byte block hashed into `st`, then the `N`-byte `tail`. -/
theorem finish_spec {N : Std.Usize} (st : Array Std.U32 8#usize) (tail : Array Std.U8 N)
    (hN : N.val ≤ 32) :
    sha256.finish_second_block st tail ⦃ r =>
      r.val.map w8 = (Model.digest32 ((Model.blocks32 (tail.val.map w8 ++
        Model.pad256 (64 + N.val))).foldl Sha256.compress (hv st))).take N.val ⦄ := by
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
  unfold sha256.finish_second_block
  step*
  case h => simp [s3_post1, s4_post, end_post, hL, hF]
  have hE : «end».val = 56 := by rw [end_post, hL, hF]
  have hNE : N.val < 56 := by scalar_tac
  have hbits : bits.val = 8 * (64 + N.val) := by
    rw [bits_post, i1_post, usize_cast_u64, i_post, hL]
    omega
  have h1 : (index_mut_back s2).val = tail.val ++ List.replicate (64 - N.val) 0#u8 := by
    rw [s_post2, s2_post, s1_post, Array.val_to_slice, Array.repeat_val]
    have := setSlice_append [] (List.replicate (64#usize).val 0#u8) tail.val (by simp; scalar_tac)
    simp only [List.nil_append, List.length_nil, List.drop_replicate] at this
    rw [this, tail.property]
    rfl
  have hlast2 : last2.val = tail.val ++ 128#u8 :: List.replicate (63 - N.val) 0#u8 := by
    rw [last2_post, Array.set_val_eq, h1, show 64 - N.val = 63 - N.val + 1 by omega,
      show N.val = tail.val.length from tail.property.symm, set_mid]
  have hX : s6.val.map w8 = tail.val.map w8 ++ Model.pad256 (64 + N.val) := by
    rw [s6_post, Array.val_to_slice, s3_post2, s5_post, s4_post, Array.val_to_slice, a_post,
      hlast2, hE, List.map_setSlice!, be_bytes_w8 bits 8 rfl, hbits]
    simp only [List.map_append, List.map_cons, List.map_replicate, w8_128, w8_0]
    exact pad_one _ _ _ (by omega) (by rw [List.length_map]; exact tail.property) hNE
  step with digest_bytes_spec N state1 hN as ⟨d, hd⟩
  step*

/-- The finish's digest is the hash of the keyed block followed by the tail. -/
theorem finish_hash (S0 : Sha256.HashValue) (b : List Std.U8) (st : Array Std.U32 8#usize)
    (t : List Std.U8) (hk : KS S0 b st) :
    (Model.blocks32 (t.map w8 ++ Model.pad256 (64 + t.length))).foldl Sha256.compress (hv st) =
      Model.hash256 S0 ((b ++ t).map w8) := by
  rw [Model.hash256, List.map_append, List.length_append, List.length_map, List.length_map, hk.1,
    List.append_assoc, blocks32_append (b.map w8) _ (by simp [hk.1]), List.foldl_append, ← hk.2]

/-- The digest of a keyed block and a 32-byte digest `V` is one compression of `padBlock V`
from the keyed state. -/
theorem hash_pad (S0 : Sha256.HashValue) (b : List Std.U8) (st : Array Std.U32 8#usize)
    (hk : KS S0 b st) (V : Sha256.HashValue) :
    Model.digest32 (Model.hash256 S0 (b.map w8 ++ Model.digest32 V)) =
      Model.digest32 (Sha256.compress (hv st) (padBlock V)) := by
  rw [Model.hash256, List.length_append, List.length_map, hk.1, digest32_len,
    show 64 + 32 = 96 from rfl, List.append_assoc, blocks32_append (b.map w8) _ (by simp [hk.1]), List.foldl_append, ← hk.2,
    hl_pad]

theorem tail_tag_portable_spec (inner outer : Array Std.U32 8#usize) (tail : Array Std.U8 64#usize)
    (used : Std.Usize) (bits : Std.U64) (hu : used.val < 56) :
    sha256.tail_tag_portable inner outer tail used bits ⦃ r =>
      r.val.map w8 = tailTag (hv inner) (hv outer) tail.val used.val bits ⦄ := by
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
  have htv : tail.val.length = 64 := by scalar_tac
  unfold sha256.tail_tag_portable
  step*
  case h => simp [s_post1, s1_post, end_post, hL, hF]
  have hE : «end».val = 56 := by rw [end_post, hL, hF]
  have hi : i1 = tail.val.getD used.val 0#u8 ^^^ 128#u8 := by
    apply UScalar.eq_of_val_eq
    rw [i1_post, i_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have hs3 : s3.val = tailBlock tail.val used.val bits := by
    rw [s3_post, Array.val_to_slice, s_post2, s2_post, s1_post, Array.val_to_slice, a_post,
      ← to_be_bytes_val, tail1_post, Array.set_val_eq, hi, hE]
    exact portable_block tail.val htv used.val hu bits
  have hS3 : s3.length = 64 := by
    rw [Slice.length, hs3, tailBlock_len]
  rw [hs3, blocks32_one _ (by rw [List.length_map, tailBlock_len])] at inner1_post
  simp only [List.foldl_cons, List.foldl_nil] at inner1_post
  step with digest_bytes_spec 32#usize inner1 (by simp) as ⟨d, hd⟩
  step with finish_spec outer d (by simp) as ⟨t, ht⟩
  simp only [Hw256.lift_eq, bind_ok, wipe.wipe_words32, Array.to_slice_mut]
  step with HmacP.wipe_bytes_spec _
  step with HmacP.wipe_bytes_spec _
  rw [ht, hd, List.take_of_length_le (by simp [digest32_len]),
    List.take_of_length_le (by simp [digest32_len]), show (64 : Nat) + 32 = 96 from rfl, hl_pad,
    inner1_post, tailTag]
  rfl

theorem eq_of_bytes {f g : Result (Array Std.U8 32#usize)} {X : List UInt8}
    (hf : f ⦃ r => r.val.map w8 = X ⦄) (hg : g ⦃ r => r.val.map w8 = X ⦄) : f = g := by
  obtain ⟨x, rfl, hx⟩ := ok_of_spec hf
  obtain ⟨y, rfl, hy⟩ := ok_of_spec hg
  have h : x.val = y.val := List.map_injective_iff.mpr HmacP.w8_injective (hx.trans hy.symm)
  rw [Aeneas.Std.Array.ext x y h]

/-- `tail_tag` takes the kernel when the CPU has `FEAT_SHA256` and the portable function
otherwise; both are `tailTag`. -/
theorem tail_tag_spec (inner outer : Array Std.U32 8#usize) (tail : Array Std.U8 64#usize)
    (used : Std.Usize) (bits : Std.U64) (hu : used.val < 56) :
    sha256.tail_tag inner outer tail used bits ⦃ r =>
      r.val.map w8 = tailTag (hv inner) (hv outer) tail.val used.val bits ⦄ := by
  unfold sha256.tail_tag
  simp only [hw.aarch64.sha256_available, bind_ok]
  cases hc : cpuHasSha256
  · simp only [Bool.false_eq_true, ite_false]
    exact tail_tag_portable_spec inner outer tail used bits hu
  · simp only [ite_true]
    exact Hw256.sha256_hmac_tail_spec inner outer tail used bits hu hc

/-- On every input, `tail_tag` is the portable function. -/
theorem tail_tag_eq : sha256.tail_tag = sha256.tail_tag_portable := by
  funext inner outer tail used bits
  by_cases hu : used.val < 56
  · exact eq_of_bytes (tail_tag_spec inner outer tail used bits hu)
      (tail_tag_portable_spec inner outer tail used bits hu)
  · have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
    have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
    have h2 : sha256.SHA256_BLOCK_LEN - sha256.LENGTH_FIELD = ok 56#usize := by
      apply eq_ok
      step as ⟨r, hr⟩
      apply UScalar.eq_of_val_eq
      simp [hr, hL, hF]
    have h3 : ¬ used < 56#usize := by scalar_tac
    unfold sha256.tail_tag sha256.tail_tag_portable hw.aarch64.sha256_hmac_tail
    simp only [hw.aarch64.sha256_available, bind_ok, h2, Hw256.block_minus_8, massert, h3, ↓reduceIte]
    cases cpuHasSha256 <;> simp

/-- The block of an engine's buffered tail and the padding: the bytes `finalize` compresses
last when fewer than 56 are buffered. -/
theorem tail_pad_block (S0 : Sha256.HashValue) (nb0 : Nat) (m : List Std.U8) (e : sha256.Engine)
    (h : EInv S0 nb0 m e) (hr : m.length % 64 < 56) (bits : Std.U64)
    (hbits : bits.val = 8 * (64 * nb0 + m.length) % 2 ^ 64) :
    (tailBlock e.buffer.val e.buffered.val bits).map w8 =
      (tailOf m).map w8 ++ Model.pad256 (64 * nb0 + m.length) := by
  obtain ⟨hs, hbuf, hblk, hbv⟩ := h
  have hlen : e.buffer.val.length = 64 := by scalar_tac
  have hT : (tailOf m).length = m.length % 64 := tail_len m
  have hset : e.buffer.val.set e.buffered.val (e.buffer.val.getD e.buffered.val 0#u8 ^^^ 128#u8) =
      tailOf m ++ 128#u8 :: List.replicate (63 - m.length % 64) 0#u8 := by
    have hz : e.buffer.val.getD e.buffered.val 0#u8 = 0#u8 := by
      rw [hbv, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hT, hbuf]),
        hT, hbuf, Nat.sub_self, List.getElem?_replicate]
      simp only [show 0 < 64 - m.length % 64 by omega, ite_true, Option.getD_some]
    rw [hz, show (0#u8 ^^^ 128#u8) = 128#u8 by decide, hbv,
      show 64 - m.length % 64 = 63 - m.length % 64 + 1 by omega,
      show e.buffered.val = (tailOf m).length by rw [hT, hbuf], set_mid]
  rw [← portable_block e.buffer.val hlen e.buffered.val (by omega) bits, hset,
    List.map_setSlice!]
  have hB := core.num.U64.to_be_bytes.step_spec bits
  simp only [lift, WP.spec_ok] at hB
  rw [hB, be_bytes_w8 bits 8 rfl, hbits, beBytes8_mod]
  simp only [List.map_append, List.map_cons, List.map_replicate, w8_128, w8_0]
  exact pad_one _ _ _ (by omega) (by simp [hT]) hr

/-- `finish_tail` with a 32-byte digest and fewer than 56 buffered bytes finishes the HMAC in one
pass; otherwise it returns `false`. -/
theorem finish_tail_spec (N : Std.Usize) (S0 : Sha256.HashValue) (m : List Std.U8)
    (e : sha256.Engine) (outer : Array Std.U32 8#usize) (b : List Std.U8) (out : Slice Std.U8)
    (hm : PAbs S0 m e) (hk : KS S0 b outer) (hb : m.length < 2 ^ 64) :
    sha256.finish_tail N e outer out ⦃ r o => o.length = out.length ∧
      (r = true → o.val.map w8 = Model.digest32 (Model.hash256 S0 (b.map w8 ++
        Model.digest32 (Model.hash256 S0 (m.map w8))))) ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  have he' := he
  obtain ⟨hs, hbuf, hblk, hbv⟩ := he
  simp only [List.length_append] at hb
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
  have hN : sha256.SHA256_LEN.val = 32 := by simp [sha256.SHA256_LEN]
  unfold sha256.finish_tail
  step as ⟨en, hen⟩
  have hE : en.val = 56 := by rw [hen, hL, hF]
  split
  · simp [WP.spec_ok]
  split
  · simp [WP.spec_ok]
  split
  · simp [WP.spec_ok]
  rename_i hused
  have hu : e.buffered.val < 56 := by
    have : ¬ (e.buffered.val ≥ en.val) := by simpa using hused
    omega
  step*
  have hi4 : i4.val = 64 * (p.length / 64) + r.length := by
    rw [i4_post, i2_post, i3_post, i1_post, usize_cast_u64, usize_cast_u64, hL, hblk, hbuf]
    omega
  have hbits : bits.val = 8 * (64 * (p.length / 64) + r.length) % 2 ^ 64 := by
    rw [bits_post, core.num.U64.wrapping_mul_val_eq, hi4, UScalar.size_def, Nat.mul_comm]
    rfl
  have hM : Model.hash256 S0 ((p ++ r).map w8) =
      Sha256.compress (hv e.state) (blockOf (tailBlock e.buffer.val e.buffered.val bits)) := by
    rw [Model.hash256, show ((p ++ r).map w8).length = 64 * (p.length / 64) + r.length by
        simp; omega,
      List.map_append, List.append_assoc, blocks32_append _ _ (by simpa using hp), blocks_tail' r,
      ← tail_pad_block _ _ r e he' (by omega) bits hbits,
      blocks32_one ((tailBlock e.buffer.val e.buffered.val bits).map w8)
        (by rw [List.length_map, tailBlock_len]), List.foldl_append, List.foldl_append,
      ← hs]
    simp only [List.foldl_cons, List.foldl_nil]
    rfl
  step with tail_tag_spec e.state outer e.buffer e.buffered bits hu as ⟨tag, htag⟩
  step*
  refine ⟨?_, fun _ => ?_⟩
  · rw [out1_post, s_post]
    scalar_tac
  · rw [out1_post, s_post, Array.val_to_slice, htag, tailTag, hash_pad S0 b outer hk, hM]

/-- On digests, PBKDF2's loop with the keyed states of `ki` and `ko` is `chainW`. -/
theorem iter_chain (S0 : Sha256.HashValue) (ki ko : List Std.U8) (si so : Array Std.U32 8#usize)
    (hi : KS S0 ki si) (ho : KS S0 ko so) (n : Nat) (U T : Sha256.HashValue) :
    HmacP.iterL (fun X => Model.digest32 (Model.hash256 S0 (ko.map w8 ++
        Model.digest32 (Model.hash256 S0 (ki.map w8 ++ X))))) n
        (Model.digest32 U, Model.digest32 T) =
      (Model.digest32 (chainW (hv si) (hv so) n (U, T)).1,
        Model.digest32 (chainW (hv si) (hv so) n (U, T)).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [HmacP.iterL, ih, chainW_succ]
    rw [hash_pad S0 ki si hi, hash_pad S0 ko so ho, digest32_xor]
    rfl

/-- `hmac_chain` with a 32-byte digest and an engine keyed with one block runs PBKDF2's loop
`count` times when it returns `true`, and returns its inputs otherwise. -/
theorem hmac_chain_spec (N : Std.Usize) (S0 : Sha256.HashValue) (ki ko : List Std.U8)
    (e : sha256.Engine) (outer : Array Std.U32 8#usize) (u t : Slice Std.U8) (count : Std.U32)
    (hi : PAbs S0 ki e) (hki : ki.length = 64) (ho : KS S0 ko outer) :
    sha256.hmac_chain N e outer u t count ⦃ b u' t' =>
      u'.length = u.length ∧ t'.length = t.length ∧
      (b = true → (u'.val.map w8, t'.val.map w8) =
        HmacP.iterL (fun X => Model.digest32 (Model.hash256 S0 (ko.map w8 ++
          Model.digest32 (Model.hash256 S0 (ki.map w8 ++ X))))) count.val
          (u.val.map w8, t.val.map w8)) ∧
      (b = false → u' = u ∧ t' = t) ⦄ := by
  have hs : KS S0 ki e.state := by
    obtain ⟨p, r, rfl, hp, he⟩ := hi
    refine ⟨hki, ?_⟩
    rw [he.1, List.map_append, blocks32_append _ _ (by simpa using hp), List.foldl_append]
  have hno : (ok (false, u, t) : Result (Bool × Slice Std.U8 × Slice Std.U8)) ⦃ b u' t' =>
      u'.length = u.length ∧ t'.length = t.length ∧
      (b = true → (u'.val.map w8, t'.val.map w8) =
        HmacP.iterL (fun X => Model.digest32 (Model.hash256 S0 (ko.map w8 ++
          Model.digest32 (Model.hash256 S0 (ki.map w8 ++ X))))) count.val
          (u.val.map w8, t.val.map w8)) ∧
      (b = false → u' = u ∧ t' = t) ⦄ := by
    simp [WP.spec_ok]
  unfold sha256.hmac_chain
  split <;> simp only [bind_ok]
  all_goals split
  all_goals try exact hno
  all_goals split
  all_goals try exact hno
  all_goals split
  all_goals try exact hno
  all_goals split
  all_goals try exact hno
  all_goals
    rename_i hu ht
    have hul : u.length = 32 := by
      simp [sha256.SHA256_LEN] at hu
      scalar_tac
    have htl : t.length = 32 := by
      simp [sha256.SHA256_LEN] at ht
      scalar_tac
    step with digest_words_spec u hul as ⟨wu, hwu⟩
    step with digest_words_spec t htl as ⟨wt, hwt⟩
    step with chain_words_spec e.state outer wu wt count as ⟨c1, s1, hcs⟩
    step with digest_bytes_spec 32#usize c1 (by simp) as ⟨last, hlast⟩
    step with digest_bytes_spec 32#usize s1 (by simp) as ⟨total, htotal⟩
    simp only [Hw256.lift_eq, bind_ok]
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 u (Array.to_slice last)
      (by simp [Slice.length, Array.val_to_slice]; scalar_tac) as ⟨u1, hu1⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t (Array.to_slice total)
      (by simp [Slice.length, Array.val_to_slice]; scalar_tac) as ⟨t1, ht1⟩
    subst hu1 ht1
    simp only [wipe.wipe_words32, sha2_hmac.wipe.wipe_frames, bind_ok, Array.to_slice_mut]
    step
    step
    have hlen : ∀ a : Array Std.U8 32#usize, (Array.to_slice a).length = 32 := by
      intro a; simp [Slice.length, Array.val_to_slice]
    refine ⟨by rw [hlen, hul], by rw [hlen, htl], fun _ => ?_, fun h => by cases h⟩
    rw [Array.val_to_slice, Array.val_to_slice, hlast, htotal, ← hwu, ← hwt,
      iter_chain S0 ki ko e.state outer hs ho, ← hcs,
      List.take_of_length_le (digest32_len _).le, List.take_of_length_le (digest32_len _).le]

theorem engine_clone (e : sha256.Engine) :
    sha256.Engine.Insts.CoreCloneClone.clone e ⦃ e' => e' = e ⦄ := by
  unfold sha256.Engine.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ e.state (by simp [liftFun1]))
  intro a ha
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ e.buffer (by simp [liftFun1]))
  intro a1 ha1
  subst ha ha1
  simp [lift, WP.spec_ok]

theorem state_clone (S0 : Sha256.HashValue) (b : List Std.U8) (st : Array Std.U32 8#usize)
    (hk : KS S0 b st) :
    (core.clone.CloneArray 8#usize core.marker.CopyU32.cloneInst).clone st ⦃ st' =>
      KS S0 b st' ⦄ := by
  apply WP.spec_mono (core.array.CloneArray.clone_spec _ st (by simp [liftFun1]))
  intro st' h
  rw [← h]
  exact hk

/-- Whether MGF1 takes the paired loop is whether the CPU has the instructions. -/
theorem pair_available_spec : sha256.pair_available ⦃ _ => True ⦄ := by
  simp only [sha256.pair_available, hw.aarch64.sha256_available, bind_ok]
  split <;> simp [WP.spec_ok]

theorem hl256 (l : List UInt8) :
    HmacP.hl HashFunction.sha256 l = Model.digest32 (Model.hash256 Sha256.H0_256 l) := by
  rw [HmacP.hl, show HashFunction.sha256.hash = Bytes.sha256 from rfl, SpecBytes.sha256_eq,
    bytes_data]

theorem i256_new : sha256.Sha256.new ⦃ h => PAbs Sha256.H0_256 [] h.engine ⦄ := by
  unfold sha256.Sha256.new
  apply WP.spec_bind (p_new _)
  intro e he
  rw [iv256] at he
  exact (WP.spec_ok _).mpr he

theorem i256_update (m : List Std.U8) (h : sha256.Sha256) (d : Slice Std.U8)
    (hm : PAbs Sha256.H0_256 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha256.Sha256.update h d ⦃ h' => PAbs Sha256.H0_256 (m ++ d.val) h'.engine ⦄ := by
  simp only [sha256.Sha256.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem i256_update_unwiped (m : List Std.U8) (h : sha256.Sha256) (d : Slice Std.U8)
    (hm : PAbs Sha256.H0_256 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha256.Sha256.update_unwiped h d ⦃ h' => PAbs Sha256.H0_256 (m ++ d.val) h'.engine ⦄ := by
  unfold sha256.Sha256.update_unwiped
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem i256_finalize (m : List Std.U8) (h : sha256.Sha256) (hm : PAbs Sha256.H0_256 m h.engine)
    (hb : m.length < 2 ^ 64) :
    sha256.Sha256.finalize h ⦃ d => d.val.map w8 = HmacP.hl HashFunction.sha256 (m.map w8) ⦄ := by
  simp only [sha256.Sha256.finalize, sha256.Sha256.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 32#usize e.state (by simp))
  intro r hr
  rw [hl256, hr, ← ha, List.take_of_length_le (by simp [digest32_len])]

theorem i256_finalize_unwiped (m : List Std.U8) (h : sha256.Sha256)
    (hm : PAbs Sha256.H0_256 m h.engine) (hb : m.length < 2 ^ 64) :
    sha256.Sha256.finalize_unwiped h ⦃ d _ =>
      d.val.map w8 = HmacP.hl HashFunction.sha256 (m.map w8) ⦄ := by
  unfold sha256.Sha256.finalize_unwiped sha256.Sha256.digest
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_bind (digest_bytes_spec 32#usize e.state (by simp))
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  rw [hl256, hr, ← ha, List.take_of_length_le (by simp [digest32_len])]

theorem i256_first (blk : Slice Std.U8) (hl : blk.length = 64) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block blk ⦃ st =>
      KS Sha256.H0_256 blk.val st ⦄ := by
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  unfold sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
  step*
  exact ⟨hl, by rw [st_post, iv256]⟩

theorem i256_after (b : List Std.U8) (st : Array Std.U32 8#usize) (hk : KS Sha256.H0_256 b st) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block st ⦃ h =>
      PAbs Sha256.H0_256 b h.engine ⦄ := by
  unfold sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
    sha256.Sha256.from_state
  apply WP.spec_bind (engine_new_spec' st 1#u64)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨b, [], by simp, by rw [hk.1], ?_⟩
  rw [← hk.2, hk.1]
  exact he

theorem i256_finish (b : List Std.U8) (st : Array Std.U32 8#usize) (tail out : Slice Std.U8)
    (hk : KS Sha256.H0_256 b st) (ht : tail.length = 32) (ho : out.length = 32) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = HmacP.hl HashFunction.sha256 ((b ++ tail.val).map w8) ⦄ := by
  unfold sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
  have h : tail.len = 32#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect]
  step*
  step with finish_spec (N := 32#usize) st _ (by simp) as ⟨a, ha⟩
  step*
  have ht' : tail.val.length = 32 := ht
  rw [o_post, s_post, Array.val_to_slice, ha, Array.from_val, hl256,
    ← finish_hash Sha256.H0_256 b st tail.val hk, ht',
    List.take_of_length_le (by simp [digest32_len])]

theorem i256_clone (m : List Std.U8) (h : sha256.Sha256) (hm : PAbs Sha256.H0_256 m h.engine) :
    sha256.Sha256.Insts.CoreCloneClone.clone h ⦃ h' => PAbs Sha256.H0_256 m h'.engine ⦄ := by
  unfold sha256.Sha256.Insts.CoreCloneClone.clone
  apply WP.spec_bind (engine_clone h.engine)
  intro e he
  subst he
  exact (WP.spec_ok _).mpr hm

theorem i256_hash_len (l : List UInt8) :
    (HashFunction.sha256.hash (Model.bytes l)).size = HashFunction.sha256.L := by
  rw [show HashFunction.sha256.hash = Bytes.sha256 from rfl, SpecBytes.sha256_eq,
    SpecBytes.size_bytes, digest32_len]
  rfl

theorem i256_pair (a b : Slice Std.U8) (ha : a.length = 64) (hb : b.length = 64) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block_pair a b ⦃ x y =>
      KS Sha256.H0_256 a.val x ∧ KS Sha256.H0_256 b.val y ⦄ := by
  simp only [hash.sealed.Sealed.first_block_pair.default]
  step with i256_first a ha as ⟨x, hx⟩
  step with i256_first b hb as ⟨y, hy⟩
  exact ⟨hx, hy⟩

theorem i256_pairs (m : List Std.U8) (h : sha256.Sha256) (d : Slice Std.U8)
    (hm : PAbs Sha256.H0_256 m h.engine) (hb : m.length < 2 ^ 63)
    (hd : d.length ≤ 2 ^ 32 * HashFunction.sha256.L) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * HashFunction.sha256.L ∧
        Mgf1P.Masked HashFunction.sha256 (m.map w8) d.val d'.val c d.length ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  unfold sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
  exact counter_pairs_spec HashFunction.sha256 Sha256.H0_256 32#usize (by simp) (by simp; rfl)
    (by simp) i256_hash_len (fun l => by rw [hl256, List.take_of_length_le (by simp [digest32_len])])
    p r hp h.engine he hb d hd

theorem i256_chain (ki ko : List Std.U8) (h : sha256.Sha256) (st : Array Std.U32 8#usize)
    (u t : Slice Std.U8) (count : Std.U32) (hi : PAbs Sha256.H0_256 ki h.engine)
    (ho : KS Sha256.H0_256 ko st) (hki : ki.length = HashFunction.sha256.B)
    (hu : u.length = HashFunction.sha256.L) (ht : t.length = HashFunction.sha256.L) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain h st u t count ⦃ b u' t' =>
      u'.length = HashFunction.sha256.L ∧ t'.length = HashFunction.sha256.L ∧
      (b = true → (u'.val.map w8, t'.val.map w8) =
        HmacP.iterL (fun U => HmacP.hl HashFunction.sha256 (ko.map w8 ++
          HmacP.hl HashFunction.sha256 (ki.map w8 ++ U))) count.val
          (u.val.map w8, t.val.map w8)) ∧
      (b = false → u' = u ∧ t' = t) ⦄ := by
  unfold sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain
  apply WP.spec_mono (hmac_chain_spec 32#usize Sha256.H0_256 ki ko h.engine st u t count hi
    hki ho)
  rintro ⟨b, u', t'⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨by rw [h1, hu], by rw [h2, ht], fun hb => ?_, h4⟩
  rw [h3 hb]
  simp only [hl256]

theorem i256_tail (m : List Std.U8) (h : sha256.Sha256) (b : List Std.U8)
    (st : Array Std.U32 8#usize) (out : Slice Std.U8) (hm : PAbs Sha256.H0_256 m h.engine)
    (hk : KS Sha256.H0_256 b st) (hb : m.length < 2 ^ 64)
    (_ho : out.length = HashFunction.sha256.L) :
    sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail h st out ⦃ r o =>
      o.length = out.length ∧ (r = true → o.val.map w8 = HmacP.hl HashFunction.sha256
        (b.map w8 ++ HmacP.hl HashFunction.sha256 (m.map w8))) ⦄ := by
  unfold sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
  apply WP.spec_mono (finish_tail_spec 32#usize Sha256.H0_256 m h.engine st b out hm hk hb)
  rintro ⟨r, o⟩ ⟨h1, h2⟩
  exact ⟨h1, fun hr => by rw [h2 hr, hl256, hl256]⟩

theorem lawful256 : HmacP.Lawful sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328
    HashFunction.sha256 (fun m h => PAbs Sha256.H0_256 m h.engine) (KS Sha256.H0_256) (·.val) where
  hB := by decide
  hLB := by decide
  hHL := i256_hash_len
  block_len := by
    simp [WP.spec_ok, sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN,
      sha256.SHA256_BLOCK_LEN, HashFunction.sha256]
  output_len := by
    simp [WP.spec_ok, sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN,
      sha256.SHA256_LEN, HashFunction.sha256]
  new := i256_new
  update := i256_update
  finalize := i256_finalize
  update_unwiped := i256_update_unwiped
  finalize_unwiped := i256_finalize_unwiped
  zero := by
    simp [WP.spec_ok, sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest,
      HashFunction.sha256]
  as_ref d := Array.Insts.CoreConvertAsRefSlice.as_ref.spec d
  as_mut d := by
    apply WP.spec_mono (Array.Insts.CoreConvertAsMutSlice.as_mut.spec d)
    rintro ⟨s, back⟩ ⟨h1, _, h3⟩
    exact ⟨h1, fun s' hs' => h3 s' (by rw [hs']; exact d.property)⟩
  first := i256_first
  after := i256_after
  finish := i256_finish
  ks_len _ _ hk := by rw [hk.1]; rfl
  hL0 := by decide
  hL64 := by decide
  clone := i256_clone
  state_clone := state_clone Sha256.H0_256
  in_pairs := by simp [WP.spec_ok, hash.sealed.Sealed.keys_in_pairs.default]
  first_pair := i256_pair
  counter_pairs := pair_available_spec
  xor_pairs := i256_pairs
  chain := i256_chain
  finish_tail := i256_tail

/-- HMAC-SHA-256 (RFC 2104 with FIPS 180-4's SHA-256) of any key and of any message shorter
than `2^63` bytes. -/
theorem hmac_sha256_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
    hmac.hmac sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 key data ⦃ tag =>
      Model.bytes (tag.val.map w8) = Sha2.Spec.hmac HashFunction.sha256
        (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ :=
  HmacP.hmac_spec lawful256 key data hd

theorem hl224 (l : List UInt8) :
    HmacP.hl HashFunction.sha224 l = (Model.digest32 (Model.hash256 Sha256.H0_224 l)).take 28 := by
  rw [HmacP.hl, show HashFunction.sha224.hash = Bytes.sha224 from rfl, SpecBytes.sha224_eq,
    bytes_data]

theorem i224_new : sha256.Sha224.new ⦃ h => PAbs Sha256.H0_224 [] h.engine ⦄ := by
  unfold sha256.Sha224.new
  apply WP.spec_bind (p_new _)
  intro e he
  rw [iv224] at he
  exact (WP.spec_ok _).mpr he

theorem i224_update (m : List Std.U8) (h : sha256.Sha224) (d : Slice Std.U8)
    (hm : PAbs Sha256.H0_224 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha256.Sha224.update h d ⦃ h' => PAbs Sha256.H0_224 (m ++ d.val) h'.engine ⦄ := by
  simp only [sha256.Sha224.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem i224_update_unwiped (m : List Std.U8) (h : sha256.Sha224) (d : Slice Std.U8)
    (hm : PAbs Sha256.H0_224 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha256.Sha224.update_unwiped h d ⦃ h' => PAbs Sha256.H0_224 (m ++ d.val) h'.engine ⦄ := by
  unfold sha256.Sha224.update_unwiped
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem i224_finalize (m : List Std.U8) (h : sha256.Sha224) (hm : PAbs Sha256.H0_224 m h.engine)
    (hb : m.length < 2 ^ 64) :
    sha256.Sha224.finalize h ⦃ d => d.val.map w8 = HmacP.hl HashFunction.sha224 (m.map w8) ⦄ := by
  simp only [sha256.Sha224.finalize, sha256.Sha224.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 28#usize e.state (by simp))
  intro r hr
  rw [hl224, hr, ← ha]
  rfl

theorem i224_finalize_unwiped (m : List Std.U8) (h : sha256.Sha224)
    (hm : PAbs Sha256.H0_224 m h.engine) (hb : m.length < 2 ^ 64) :
    sha256.Sha224.finalize_unwiped h ⦃ d _ =>
      d.val.map w8 = HmacP.hl HashFunction.sha224 (m.map w8) ⦄ := by
  unfold sha256.Sha224.finalize_unwiped sha256.Sha224.digest
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_bind (digest_bytes_spec 28#usize e.state (by simp))
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  rw [hl224, hr, ← ha]
  rfl

theorem i224_first (blk : Slice Std.U8) (hl : blk.length = 64) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block blk ⦃ st =>
      KS Sha256.H0_224 blk.val st ⦄ := by
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  unfold sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
  step*
  exact ⟨hl, by rw [st_post, iv224]⟩

theorem i224_after (b : List Std.U8) (st : Array Std.U32 8#usize) (hk : KS Sha256.H0_224 b st) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block st ⦃ h =>
      PAbs Sha256.H0_224 b h.engine ⦄ := by
  unfold sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
    sha256.Sha224.from_state
  apply WP.spec_bind (engine_new_spec' st 1#u64)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨b, [], by simp, by rw [hk.1], ?_⟩
  rw [← hk.2, hk.1]
  exact he

theorem i224_finish (b : List Std.U8) (st : Array Std.U32 8#usize) (tail out : Slice Std.U8)
    (hk : KS Sha256.H0_224 b st) (ht : tail.length = 28) (ho : out.length = 28) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = HmacP.hl HashFunction.sha224 ((b ++ tail.val).map w8) ⦄ := by
  unfold sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
  have h : tail.len = 28#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect]
  step*
  step with finish_spec (N := 28#usize) st _ (by simp) as ⟨a, ha⟩
  step*
  have ht' : tail.val.length = 28 := ht
  rw [o_post, s_post, Array.val_to_slice, ha, Array.from_val, hl224,
    ← finish_hash Sha256.H0_224 b st tail.val hk, ht']

theorem i224_clone (m : List Std.U8) (h : sha256.Sha224) (hm : PAbs Sha256.H0_224 m h.engine) :
    sha256.Sha224.Insts.CoreCloneClone.clone h ⦃ h' => PAbs Sha256.H0_224 m h'.engine ⦄ := by
  unfold sha256.Sha224.Insts.CoreCloneClone.clone
  apply WP.spec_bind (engine_clone h.engine)
  intro e he
  subst he
  exact (WP.spec_ok _).mpr hm

theorem i224_hash_len (l : List UInt8) :
    (HashFunction.sha224.hash (Model.bytes l)).size = HashFunction.sha224.L := by
  rw [show HashFunction.sha224.hash = Bytes.sha224 from rfl, SpecBytes.sha224_eq,
    SpecBytes.size_bytes, List.length_take, digest32_len]
  rfl

theorem i224_pair (a b : Slice Std.U8) (ha : a.length = 64) (hb : b.length = 64) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block_pair a b ⦃ x y =>
      KS Sha256.H0_224 a.val x ∧ KS Sha256.H0_224 b.val y ⦄ := by
  simp only [hash.sealed.Sealed.first_block_pair.default]
  step with i224_first a ha as ⟨x, hx⟩
  step with i224_first b hb as ⟨y, hy⟩
  exact ⟨hx, hy⟩

theorem i224_pairs (m : List Std.U8) (h : sha256.Sha224) (d : Slice Std.U8)
    (hm : PAbs Sha256.H0_224 m h.engine) (hb : m.length < 2 ^ 63)
    (hd : d.length ≤ 2 ^ 32 * HashFunction.sha224.L) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * HashFunction.sha224.L ∧
        Mgf1P.Masked HashFunction.sha224 (m.map w8) d.val d'.val c d.length ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  unfold sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
  exact counter_pairs_spec HashFunction.sha224 Sha256.H0_224 28#usize (by simp) (by simp; rfl)
    (by simp) i224_hash_len (fun l => by rw [hl224]; rfl)
    p r hp h.engine he hb d hd

theorem i224_chain (ki ko : List Std.U8) (h : sha256.Sha224) (st : Array Std.U32 8#usize)
    (u t : Slice Std.U8) (count : Std.U32) (hi : PAbs Sha256.H0_224 ki h.engine)
    (ho : KS Sha256.H0_224 ko st) (hki : ki.length = HashFunction.sha224.B)
    (hu : u.length = HashFunction.sha224.L) (ht : t.length = HashFunction.sha224.L) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain h st u t count ⦃ b u' t' =>
      u'.length = HashFunction.sha224.L ∧ t'.length = HashFunction.sha224.L ∧
      (b = true → (u'.val.map w8, t'.val.map w8) =
        HmacP.iterL (fun U => HmacP.hl HashFunction.sha224 (ko.map w8 ++
          HmacP.hl HashFunction.sha224 (ki.map w8 ++ U))) count.val
          (u.val.map w8, t.val.map w8)) ∧
      (b = false → u' = u ∧ t' = t) ⦄ := by
  unfold sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain sha256.hmac_chain
  have hN : (28#usize != sha256.SHA256_LEN) = true := by simp [sha256.SHA256_LEN]
  split <;> simp only [bind_ok, hN, ite_true] <;> simp [WP.spec_ok, hu, ht]

theorem i224_tail (m : List Std.U8) (h : sha256.Sha224) (b : List Std.U8)
    (st : Array Std.U32 8#usize) (out : Slice Std.U8) (_hm : PAbs Sha256.H0_224 m h.engine)
    (_hk : KS Sha256.H0_224 b st) (_hb : m.length < 2 ^ 64)
    (_ho : out.length = HashFunction.sha224.L) :
    sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail h st out ⦃ r o =>
      o.length = out.length ∧ (r = true → o.val.map w8 = HmacP.hl HashFunction.sha224
        (b.map w8 ++ HmacP.hl HashFunction.sha224 (m.map w8))) ⦄ := by
  unfold sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail sha256.finish_tail
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  have hF : sha256.LENGTH_FIELD.val = 8 := by simp [sha256.LENGTH_FIELD]
  step as ⟨en, hen⟩
  have hN : (28#usize != sha256.SHA256_LEN) = true := by simp [sha256.SHA256_LEN]
  simp [hN, WP.spec_ok]

theorem lawful224 : HmacP.Lawful sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328
    HashFunction.sha224 (fun m h => PAbs Sha256.H0_224 m h.engine) (KS Sha256.H0_224) (·.val) where
  hB := by decide
  hLB := by decide
  hHL := i224_hash_len
  block_len := by
    simp [WP.spec_ok, sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328.BLOCK_LEN,
      sha256.SHA256_BLOCK_LEN, HashFunction.sha224]
  output_len := by
    simp [WP.spec_ok, sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328.OUTPUT_LEN,
      sha256.SHA224_LEN, HashFunction.sha224]
  new := i224_new
  update := i224_update
  finalize := i224_finalize
  update_unwiped := i224_update_unwiped
  finalize_unwiped := i224_finalize_unwiped
  zero := by
    simp [WP.spec_ok, sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328.zero_digest,
      HashFunction.sha224]
  as_ref d := Array.Insts.CoreConvertAsRefSlice.as_ref.spec d
  as_mut d := by
    apply WP.spec_mono (Array.Insts.CoreConvertAsMutSlice.as_mut.spec d)
    rintro ⟨s, back⟩ ⟨h1, _, h3⟩
    exact ⟨h1, fun s' hs' => h3 s' (by rw [hs']; exact d.property)⟩
  first := i224_first
  after := i224_after
  finish := i224_finish
  ks_len _ _ hk := by rw [hk.1]; rfl
  hL0 := by decide
  hL64 := by decide
  clone := i224_clone
  state_clone := state_clone Sha256.H0_224
  in_pairs := by simp [WP.spec_ok, hash.sealed.Sealed.keys_in_pairs.default]
  first_pair := i224_pair
  counter_pairs := pair_available_spec
  xor_pairs := i224_pairs
  chain := i224_chain
  finish_tail := i224_tail

/-- HMAC-SHA-224 (RFC 2104 with FIPS 180-4's SHA-224) of any key and of any message shorter
than `2^63` bytes. -/
theorem hmac_sha224_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
    hmac.hmac sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328 key data ⦃ tag =>
      Model.bytes (tag.val.map w8) = Sha2.Spec.hmac HashFunction.sha224
        (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ :=
  HmacP.hmac_spec lawful224 key data hd

/-- `sha256_compress_pair` compresses one block into each state. -/
theorem sha256_compress_pair_spec (sa : Array Std.U32 8#usize) (ba : Array Std.U8 64#usize)
    (sb : Array Std.U32 8#usize) (bb : Array Std.U8 64#usize) :
    sha256.sha256_compress_pair sa ba sb bb ⦃ x y =>
      hv x = Sha256.compress (hv sa) (blockOf ba.val) ∧
        hv y = Sha256.compress (hv sb) (blockOf bb.val) ⦄ := by
  unfold sha256.sha256_compress_pair
  simp only [lift, bind_ok, bind_wipe_frames_pair]
  apply WP.spec_mono (compress_pair_spec sa ba.to_slice sb bb.to_slice (by simp) (by simp))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [Array.val_to_slice, foldOf_one _ _ (by simp)] at hx hy
  exact ⟨hx, hy⟩

/-- As `sha256_compress_pair_spec`, without the stack wipe. -/
theorem sha256_compress_pair_unwiped_spec (sa : Array Std.U32 8#usize) (ba : Array Std.U8 64#usize)
    (sb : Array Std.U32 8#usize) (bb : Array Std.U8 64#usize) :
    sha256.sha256_compress_pair_unwiped sa ba sb bb ⦃ x y =>
      hv x = Sha256.compress (hv sa) (blockOf ba.val) ∧
        hv y = Sha256.compress (hv sb) (blockOf bb.val) ⦄ := by
  unfold sha256.sha256_compress_pair_unwiped
  simp only [lift, bind_ok]
  apply WP.spec_mono (compress_pair_spec sa ba.to_slice sb bb.to_slice (by simp) (by simp))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [Array.val_to_slice, foldOf_one _ _ (by simp)] at hx hy
  exact ⟨hx, hy⟩

/-- `from_state` resumes the hash whose whole blocks `p` left `st`. -/
theorem sha256_from_state_spec (p : List Std.U8) (st : Array Std.U32 8#usize) (nb : Std.U64)
    (hp : p.length = 64 * nb.val)
    (hst : hv st = (Model.blocks32 (p.map w8)).foldl Sha256.compress Sha256.H0_256) :
    sha256.Sha256.from_state st nb ⦃ h => PAbs Sha256.H0_256 p h.engine ⦄ := by
  unfold sha256.Sha256.from_state
  apply WP.spec_bind (engine_new_spec' st nb)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨p, [], by simp, by omega, ?_⟩
  rw [← hst, show p.length / 64 = nb.val by omega]
  exact he

/-- `from_state` resumes the hash whose whole blocks `p` left `st`. -/
theorem sha224_from_state_spec (p : List Std.U8) (st : Array Std.U32 8#usize) (nb : Std.U64)
    (hp : p.length = 64 * nb.val)
    (hst : hv st = (Model.blocks32 (p.map w8)).foldl Sha256.compress Sha256.H0_224) :
    sha256.Sha224.from_state st nb ⦃ h => PAbs Sha256.H0_224 p h.engine ⦄ := by
  unfold sha256.Sha224.from_state
  apply WP.spec_bind (engine_new_spec' st nb)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨p, [], by simp, by omega, ?_⟩
  rw [← hst, show p.length / 64 = nb.val by omega]
  exact he

end Sha2Hmac.C256
