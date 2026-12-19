import Sha2Hmac.Proofs.Counter512
import Sha2Hmac.Proofs.Inst256

/-!
# SHA-384, SHA-512, SHA-512/224 and SHA-512/256 as HMAC hashes

The 128-byte-block counterpart of `Inst256`: `PAbs`, `KS` and the one-block finish over
`sha512.Engine`, then the `HmacP.Lawful` facts for each hasher and its HMAC theorem.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

/-- `e` has absorbed `m` from the hash value `S0`, its first `p.length / 128` blocks before `e`
was created. -/
def PAbs (S0 : Sha512.HashValue) (m : List Std.U8) (e : sha512.Engine) : Prop :=
  ∃ p r, m = p ++ r ∧ p.length % 128 = 0 ∧
    EInv ((Model.blocks64 (p.map w8)).foldl Sha512.compress S0) (p.length / 128) r e

/-- `st` is the hash value after the one block `b` from `S0`. -/
def KS (S0 : Sha512.HashValue) (b : List Std.U8) (st : Array Std.U64 8#usize) : Prop :=
  b.length = 128 ∧ hv st = (Model.blocks64 (b.map w8)).foldl Sha512.compress S0

theorem engine_new_spec' (iv : Array Std.U64 8#usize) (nb : Std.U64) :
    sha512.Engine.new iv nb ⦃ e => EInv (hv iv) nb.val [] e ⦄ := by
  unfold sha512.Engine.new
  simp only [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Model.blocks64, tailOf, Array.repeat]

theorem p_new (iv : Array Std.U64 8#usize) :
    sha512.Engine.new iv 0#u64 ⦃ e => PAbs (hv iv) [] e ⦄ := by
  apply WP.spec_mono (engine_new_spec iv)
  intro e he
  exact ⟨[], [], rfl, rfl, by simpa [Model.blocks64] using he⟩

theorem p_update (S0 : Sha512.HashValue) (m : List Std.U8) (e : sha512.Engine) (data : Slice Std.U8)
    (h : PAbs S0 m e) (hb : m.length + data.length < 2 ^ 64) :
    sha512.Engine.update e data ⦃ e' => PAbs S0 (m ++ data.val) e' ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := h
  simp only [List.length_append] at hb
  apply WP.spec_mono (update_spec _ _ r e data he (by omega))
  intro e' he'
  exact ⟨p, r ++ data.val, by simp, hp, he'⟩

theorem p_finalize (S0 : Sha512.HashValue) (m : List Std.U8) (e : sha512.Engine)
    (h : PAbs S0 m e) (hb : m.length < 2 ^ 64) :
    sha512.Engine.finalize e ⦃ r => hv r.state = Model.hash512 S0 (m.map w8) ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := h
  simp only [List.length_append] at hb
  apply WP.spec_mono (finalize_spec _ _ r e he (by omega))
  intro a ha
  rw [ha, ← List.foldl_append, ← blocks64_append _ _ (by simpa using hp), Model.hash512,
    show 128 * (p.length / 128) + r.length = ((p ++ r).map w8).length by simp; omega,
    List.map_append, List.append_assoc]

/-- The one-block finish: a 128-byte block hashed into `st`, then the `N`-byte `tail`. -/
theorem finish_spec {N : Std.Usize} (st : Array Std.U64 8#usize) (tail : Array Std.U8 N)
    (hN : N.val ≤ 64) :
    sha512.finish_second_block st tail ⦃ r =>
      r.val.map w8 = (Model.digest64 ((Model.blocks64 (tail.val.map w8 ++
        Model.pad512 (128 + N.val))).foldl Sha512.compress (hv st))).take N.val ⦄ := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  have hF : sha512.LENGTH_FIELD.val = 16 := by simp [sha512.LENGTH_FIELD]
  unfold sha512.finish_second_block
  step*
  case h => simp [s3_post1, s4_post, end_post, hL, hF]
  have hE : «end».val = 112 := by rw [end_post, hL, hF]
  have hNE : N.val < 112 := by scalar_tac
  have hbits : bits.val = 8 * (128 + N.val) := by
    rw [bits_post, i1_post, usize_cast_u128, i_post, hL]
    omega
  have h1 : (index_mut_back s2).val = tail.val ++ List.replicate (128 - N.val) 0#u8 := by
    rw [s_post2, s2_post, s1_post, Array.val_to_slice, Array.repeat_val]
    have := C256.setSlice_append [] (List.replicate (128#usize).val 0#u8) tail.val
      (by simp; scalar_tac)
    simp only [List.nil_append, List.length_nil, List.drop_replicate] at this
    rw [this, tail.property]
    rfl
  have hlast2 : last2.val = tail.val ++ 128#u8 :: List.replicate (127 - N.val) 0#u8 := by
    rw [last2_post, Array.set_val_eq, h1, show 128 - N.val = 127 - N.val + 1 by omega,
      show N.val = tail.val.length from tail.property.symm, C256.set_mid]
  have hX : s6.val.map w8 = tail.val.map w8 ++ Model.pad512 (128 + N.val) := by
    rw [s6_post, Array.val_to_slice, s3_post2, s5_post, s4_post, Array.val_to_slice, a_post,
      hlast2, hE, List.map_setSlice!, be_bytes_w8 bits 16 rfl, hbits]
    simp only [List.map_append, List.map_cons, List.map_replicate, C256.w8_128, C256.w8_0]
    exact pad_one _ _ _ (by omega) (by rw [List.length_map]; exact tail.property) hNE
  step with digest_bytes_spec N state1 hN as ⟨d, hd⟩
  step*

theorem engine_clone (e : sha512.Engine) :
    sha512.Engine.Insts.CoreCloneClone.clone e ⦃ e' => e' = e ⦄ := by
  unfold sha512.Engine.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ e.state (by simp [liftFun1]))
  intro a ha
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ e.buffer (by simp [liftFun1]))
  intro a1 ha1
  subst ha ha1
  simp [lift, WP.spec_ok]

theorem state_clone (S0 : Sha512.HashValue) (b : List Std.U8) (st : Array Std.U64 8#usize)
    (hk : KS S0 b st) :
    (core.clone.CloneArray 8#usize core.marker.CopyU64.cloneInst).clone st ⦃ st' =>
      KS S0 b st' ⦄ := by
  apply WP.spec_mono (core.array.CloneArray.clone_spec _ st (by simp [liftFun1]))
  intro st' h
  rw [← h]
  exact hk

/-- The finish's digest is the hash of the keyed block followed by the tail. -/
theorem finish_hash (S0 : Sha512.HashValue) (b : List Std.U8) (st : Array Std.U64 8#usize)
    (t : List Std.U8) (hk : KS S0 b st) :
    (Model.blocks64 (t.map w8 ++ Model.pad512 (128 + t.length))).foldl Sha512.compress (hv st) =
      Model.hash512 S0 ((b ++ t).map w8) := by
  rw [Model.hash512, List.map_append, List.length_append, List.length_map, List.length_map, hk.1,
    List.append_assoc, blocks64_append (b.map w8) _ (by simp [hk.1]), List.foldl_append, ← hk.2]

/-- Whether HMAC pads its two keys together is whether the CPU has the instructions. -/
theorem pair_instructions_spec : sha512.pair_instructions ⦃ _ => True ⦄ := by
  simp only [sha512.pair_instructions, hw.aarch64.sha512_available, bind_ok]
  split <;> simp [WP.spec_ok]

/-- Whether MGF1 takes the paired loop is whether the CPU has the instructions. -/
theorem pair_available_spec : sha512.pair_available ⦃ _ => True ⦄ := by
  simp only [sha512.pair_available, sha512.pair_instructions, hw.aarch64.sha512_available, bind_ok]
  cases cpuHasSha512 <;> simp [WP.spec_ok]

theorem hl_sha512 (l : List UInt8) :
    HmacP.hl HashFunction.sha512 l = Model.digest64 (Model.hash512 Sha512.H0_512 l) := by
  rw [HmacP.hl, show HashFunction.sha512.hash = Bytes.sha512 from rfl, SpecBytes.sha512_eq,
    C256.bytes_data]

theorem sha512_new : sha512.Sha512.new ⦃ h => PAbs Sha512.H0_512 [] h.engine ⦄ := by
  unfold sha512.Sha512.new
  apply WP.spec_bind (p_new _)
  intro e he
  rw [iv_sha512] at he
  exact (WP.spec_ok _).mpr he

theorem sha512_update (m : List Std.U8) (h : sha512.Sha512) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha512.update h d ⦃ h' => PAbs Sha512.H0_512 (m ++ d.val) h'.engine ⦄ := by
  simp only [sha512.Sha512.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_update_unwiped (m : List Std.U8) (h : sha512.Sha512) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha512.update_unwiped h d ⦃ h' => PAbs Sha512.H0_512 (m ++ d.val) h'.engine ⦄ := by
  unfold sha512.Sha512.update_unwiped
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_finalize (m : List Std.U8) (h : sha512.Sha512) (hm : PAbs Sha512.H0_512 m h.engine)
    (hb : m.length < 2 ^ 64) :
    sha512.Sha512.finalize h ⦃ d => d.val.map w8 = HmacP.hl HashFunction.sha512 (m.map w8) ⦄ := by
  simp only [sha512.Sha512.finalize, sha512.Sha512.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 64#usize e.state (by simp))
  intro r hr
  rw [hl_sha512, hr, ← ha, List.take_of_length_le (by simp [digest64_len])]

theorem sha512_finalize_unwiped (m : List Std.U8) (h : sha512.Sha512)
    (hm : PAbs Sha512.H0_512 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha512.finalize_unwiped h ⦃ d _ =>
      d.val.map w8 = HmacP.hl HashFunction.sha512 (m.map w8) ⦄ := by
  unfold sha512.Sha512.finalize_unwiped sha512.Sha512.digest
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_bind (digest_bytes_spec 64#usize e.state (by simp))
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  rw [hl_sha512, hr, ← ha, List.take_of_length_le (by simp [digest64_len])]

theorem sha512_first (blk : Slice Std.U8) (hl : blk.length = 128) :
    sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block blk ⦃ st =>
      KS Sha512.H0_512 blk.val st ⦄ := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  unfold sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block
  step*
  exact ⟨hl, by rw [st_post, iv_sha512]⟩

theorem sha512_after (b : List Std.U8) (st : Array Std.U64 8#usize) (hk : KS Sha512.H0_512 b st) :
    sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block st ⦃ h =>
      PAbs Sha512.H0_512 b h.engine ⦄ := by
  unfold sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block
    sha512.Sha512.from_state
  apply WP.spec_bind (engine_new_spec' st 1#u64)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨b, [], by simp, by rw [hk.1], ?_⟩
  rw [← hk.2, hk.1]
  exact he

theorem sha512_finish (b : List Std.U8) (st : Array Std.U64 8#usize) (tail out : Slice Std.U8)
    (hk : KS Sha512.H0_512 b st) (ht : tail.length = 64) (ho : out.length = 64) :
    sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = HmacP.hl HashFunction.sha512 ((b ++ tail.val).map w8) ⦄ := by
  unfold sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block
  have h : tail.len = 64#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect]
  step*
  step with finish_spec (N := 64#usize) st _ (by simp) as ⟨a, ha⟩
  step*
  have ht' : tail.val.length = 64 := ht
  rw [o_post, s_post, Array.val_to_slice, ha, Array.from_val, hl_sha512,
    ← finish_hash Sha512.H0_512 b st tail.val hk, ht',
    List.take_of_length_le (by simp [digest64_len])]

theorem sha512_clone (m : List Std.U8) (h : sha512.Sha512) (hm : PAbs Sha512.H0_512 m h.engine) :
    sha512.Sha512.Insts.CoreCloneClone.clone h ⦃ h' => PAbs Sha512.H0_512 m h'.engine ⦄ := by
  unfold sha512.Sha512.Insts.CoreCloneClone.clone
  apply WP.spec_bind (engine_clone h.engine)
  intro e he
  subst he
  exact (WP.spec_ok _).mpr hm

theorem sha512_hash_len (l : List UInt8) :
    (HashFunction.sha512.hash (Model.bytes l)).size = HashFunction.sha512.L := by
  rw [show HashFunction.sha512.hash = Bytes.sha512 from rfl, SpecBytes.sha512_eq,
    SpecBytes.size_bytes, digest64_len]
  rfl

theorem sha512_pair (a b : Slice Std.U8) (ha : a.length = 128) (hb : b.length = 128) :
    sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair a b ⦃ x y =>
      KS Sha512.H0_512 a.val x ∧ KS Sha512.H0_512 b.val y ⦄ := by
  unfold sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair
  apply WP.spec_mono (compress_pair_spec sha512.SHA512_IV a sha512.SHA512_IV b ha hb)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [foldOf, iv_sha512] at hx hy
  exact ⟨⟨ha, hx⟩, hb, hy⟩

theorem sha512_pairs (m : List Std.U8) (h : sha512.Sha512) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512 m h.engine) (hb : m.length < 2 ^ 63)
    (hd : d.length ≤ 2 ^ 32 * HashFunction.sha512.L) :
    sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * HashFunction.sha512.L ∧
        Mgf1P.Masked HashFunction.sha512 (m.map w8) d.val d'.val c d.length ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  unfold sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs
  exact counter_pairs_spec HashFunction.sha512 Sha512.H0_512 64#usize (by simp) (by simp; rfl)
    (by simp) sha512_hash_len (fun l => by rw [hl_sha512, List.take_of_length_le (by simp [digest64_len])])
    p r hp h.engine he hb d hd

theorem lawful_sha512 : HmacP.Lawful sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648
    HashFunction.sha512 (fun m h => PAbs Sha512.H0_512 m h.engine) (KS Sha512.H0_512) (·.val) where
  hB := by decide
  hLB := by decide
  hHL := sha512_hash_len
  block_len := by
    simp [WP.spec_ok, sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648.BLOCK_LEN,
      sha512.SHA512_BLOCK_LEN, HashFunction.sha512]
  output_len := by
    simp [WP.spec_ok, sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648.OUTPUT_LEN,
      sha512.SHA512_LEN, HashFunction.sha512]
  new := sha512_new
  update := sha512_update
  finalize := sha512_finalize
  update_unwiped := sha512_update_unwiped
  finalize_unwiped := sha512_finalize_unwiped
  zero := by
    simp [WP.spec_ok, sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648.zero_digest,
      HashFunction.sha512]
  as_ref d := Array.Insts.CoreConvertAsRefSlice.as_ref.spec d
  as_mut d := by
    apply WP.spec_mono (Array.Insts.CoreConvertAsMutSlice.as_mut.spec d)
    rintro ⟨s, back⟩ ⟨h1, _, h3⟩
    exact ⟨h1, fun s' hs' => h3 s' (by rw [hs']; exact d.property)⟩
  first := sha512_first
  after := sha512_after
  finish := sha512_finish
  ks_len _ _ hk := by rw [hk.1]; rfl
  hL0 := by decide
  hL64 := by decide
  clone := sha512_clone
  state_clone := state_clone Sha512.H0_512
  in_pairs := pair_instructions_spec
  first_pair := sha512_pair
  counter_pairs := pair_available_spec
  xor_pairs := sha512_pairs
  chain _ _ _ _ _ _ _ _ _ _ hu ht := by
    simp [sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.hmac_chain, WP.spec_ok, hu, ht]
  finish_tail _ _ _ _ _ _ _ _ _ := by
    simp [WP.spec_ok, sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail]

/-- HMAC-SHA-512 (RFC 2104 with FIPS 180-4's SHA-512) of any key and of any message shorter
than `2^63` bytes. -/
theorem hmac_sha512_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
    hmac.hmac sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648 key data ⦃ tag =>
      Model.bytes (tag.val.map w8) = Sha2.Spec.hmac HashFunction.sha512
        (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ :=
  HmacP.hmac_spec lawful_sha512 key data hd

theorem hl_sha384 (l : List UInt8) :
    HmacP.hl HashFunction.sha384 l = (Model.digest64 (Model.hash512 Sha512.H0_384 l)).take 48 := by
  rw [HmacP.hl, show HashFunction.sha384.hash = Bytes.sha384 from rfl, SpecBytes.sha384_eq,
    C256.bytes_data]

theorem sha384_new : sha512.Sha384.new ⦃ h => PAbs Sha512.H0_384 [] h.engine ⦄ := by
  unfold sha512.Sha384.new
  apply WP.spec_bind (p_new _)
  intro e he
  rw [iv_sha384] at he
  exact (WP.spec_ok _).mpr he

theorem sha384_update (m : List Std.U8) (h : sha512.Sha384) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_384 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha384.update h d ⦃ h' => PAbs Sha512.H0_384 (m ++ d.val) h'.engine ⦄ := by
  simp only [sha512.Sha384.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha384_update_unwiped (m : List Std.U8) (h : sha512.Sha384) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_384 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha384.update_unwiped h d ⦃ h' => PAbs Sha512.H0_384 (m ++ d.val) h'.engine ⦄ := by
  unfold sha512.Sha384.update_unwiped
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha384_finalize (m : List Std.U8) (h : sha512.Sha384) (hm : PAbs Sha512.H0_384 m h.engine)
    (hb : m.length < 2 ^ 64) :
    sha512.Sha384.finalize h ⦃ d => d.val.map w8 = HmacP.hl HashFunction.sha384 (m.map w8) ⦄ := by
  simp only [sha512.Sha384.finalize, sha512.Sha384.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 48#usize e.state (by simp))
  intro r hr
  rw [hl_sha384, hr, ← ha]
  rfl

theorem sha384_finalize_unwiped (m : List Std.U8) (h : sha512.Sha384)
    (hm : PAbs Sha512.H0_384 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha384.finalize_unwiped h ⦃ d _ =>
      d.val.map w8 = HmacP.hl HashFunction.sha384 (m.map w8) ⦄ := by
  unfold sha512.Sha384.finalize_unwiped sha512.Sha384.digest
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_bind (digest_bytes_spec 48#usize e.state (by simp))
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  rw [hl_sha384, hr, ← ha]
  rfl

theorem sha384_first (blk : Slice Std.U8) (hl : blk.length = 128) :
    sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block blk ⦃ st =>
      KS Sha512.H0_384 blk.val st ⦄ := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  unfold sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block
  step*
  exact ⟨hl, by rw [st_post, iv_sha384]⟩

theorem sha384_after (b : List Std.U8) (st : Array Std.U64 8#usize) (hk : KS Sha512.H0_384 b st) :
    sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block st ⦃ h =>
      PAbs Sha512.H0_384 b h.engine ⦄ := by
  unfold sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block
    sha512.Sha384.from_state
  apply WP.spec_bind (engine_new_spec' st 1#u64)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨b, [], by simp, by rw [hk.1], ?_⟩
  rw [← hk.2, hk.1]
  exact he

theorem sha384_finish (b : List Std.U8) (st : Array Std.U64 8#usize) (tail out : Slice Std.U8)
    (hk : KS Sha512.H0_384 b st) (ht : tail.length = 48) (ho : out.length = 48) :
    sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = HmacP.hl HashFunction.sha384 ((b ++ tail.val).map w8) ⦄ := by
  unfold sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block
  have h : tail.len = 48#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect]
  step*
  step with finish_spec (N := 48#usize) st _ (by simp) as ⟨a, ha⟩
  step*
  have ht' : tail.val.length = 48 := ht
  rw [o_post, s_post, Array.val_to_slice, ha, Array.from_val, hl_sha384,
    ← finish_hash Sha512.H0_384 b st tail.val hk, ht']

theorem sha384_clone (m : List Std.U8) (h : sha512.Sha384) (hm : PAbs Sha512.H0_384 m h.engine) :
    sha512.Sha384.Insts.CoreCloneClone.clone h ⦃ h' => PAbs Sha512.H0_384 m h'.engine ⦄ := by
  unfold sha512.Sha384.Insts.CoreCloneClone.clone
  apply WP.spec_bind (engine_clone h.engine)
  intro e he
  subst he
  exact (WP.spec_ok _).mpr hm

theorem sha384_hash_len (l : List UInt8) :
    (HashFunction.sha384.hash (Model.bytes l)).size = HashFunction.sha384.L := by
  rw [show HashFunction.sha384.hash = Bytes.sha384 from rfl, SpecBytes.sha384_eq,
    SpecBytes.size_bytes, List.length_take, digest64_len]
  rfl

theorem sha384_pair (a b : Slice Std.U8) (ha : a.length = 128) (hb : b.length = 128) :
    sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair a b ⦃ x y =>
      KS Sha512.H0_384 a.val x ∧ KS Sha512.H0_384 b.val y ⦄ := by
  unfold sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair
  apply WP.spec_mono (compress_pair_spec sha512.SHA384_IV a sha512.SHA384_IV b ha hb)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [foldOf, iv_sha384] at hx hy
  exact ⟨⟨ha, hx⟩, hb, hy⟩

theorem sha384_pairs (m : List Std.U8) (h : sha512.Sha384) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_384 m h.engine) (hb : m.length < 2 ^ 63)
    (hd : d.length ≤ 2 ^ 32 * HashFunction.sha384.L) :
    sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * HashFunction.sha384.L ∧
        Mgf1P.Masked HashFunction.sha384 (m.map w8) d.val d'.val c d.length ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  unfold sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs
  exact counter_pairs_spec HashFunction.sha384 Sha512.H0_384 48#usize (by simp) (by simp; rfl)
    (by simp) sha384_hash_len (fun l => by rw [hl_sha384]; rfl)
    p r hp h.engine he hb d hd

theorem lawful_sha384 : HmacP.Lawful sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648
    HashFunction.sha384 (fun m h => PAbs Sha512.H0_384 m h.engine) (KS Sha512.H0_384) (·.val) where
  hB := by decide
  hLB := by decide
  hHL := sha384_hash_len
  block_len := by
    simp [WP.spec_ok, sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.BLOCK_LEN,
      sha512.SHA512_BLOCK_LEN, HashFunction.sha384]
  output_len := by
    simp [WP.spec_ok, sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.OUTPUT_LEN,
      sha512.SHA384_LEN, HashFunction.sha384]
  new := sha384_new
  update := sha384_update
  finalize := sha384_finalize
  update_unwiped := sha384_update_unwiped
  finalize_unwiped := sha384_finalize_unwiped
  zero := by
    simp [WP.spec_ok, sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.zero_digest,
      HashFunction.sha384]
  as_ref d := Array.Insts.CoreConvertAsRefSlice.as_ref.spec d
  as_mut d := by
    apply WP.spec_mono (Array.Insts.CoreConvertAsMutSlice.as_mut.spec d)
    rintro ⟨s, back⟩ ⟨h1, _, h3⟩
    exact ⟨h1, fun s' hs' => h3 s' (by rw [hs']; exact d.property)⟩
  first := sha384_first
  after := sha384_after
  finish := sha384_finish
  ks_len _ _ hk := by rw [hk.1]; rfl
  hL0 := by decide
  hL64 := by decide
  clone := sha384_clone
  state_clone := state_clone Sha512.H0_384
  in_pairs := pair_instructions_spec
  first_pair := sha384_pair
  counter_pairs := pair_available_spec
  xor_pairs := sha384_pairs
  chain _ _ _ _ _ _ _ _ _ _ hu ht := by
    simp [sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.hmac_chain, WP.spec_ok, hu, ht]
  finish_tail _ _ _ _ _ _ _ _ _ := by
    simp [WP.spec_ok, sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail]

/-- HMAC-SHA-384 (RFC 2104 with FIPS 180-4's SHA-384) of any key and of any message shorter
than `2^63` bytes. -/
theorem hmac_sha384_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
    hmac.hmac sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648 key data ⦃ tag =>
      Model.bytes (tag.val.map w8) = Sha2.Spec.hmac HashFunction.sha384
        (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ :=
  HmacP.hmac_spec lawful_sha384 key data hd

theorem hl_sha512_224 (l : List UInt8) :
    HmacP.hl HashFunction.sha512_224 l = (Model.digest64 (Model.hash512 Sha512.H0_512_224 l)).take 28 := by
  rw [HmacP.hl, show HashFunction.sha512_224.hash = Bytes.sha512_224 from rfl, SpecBytes.sha512_224_eq,
    C256.bytes_data]

theorem sha512_224_new : sha512.Sha512_224.new ⦃ h => PAbs Sha512.H0_512_224 [] h.engine ⦄ := by
  unfold sha512.Sha512_224.new
  apply WP.spec_bind (p_new _)
  intro e he
  rw [iv_sha512_224] at he
  exact (WP.spec_ok _).mpr he

theorem sha512_224_update (m : List Std.U8) (h : sha512.Sha512_224) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512_224 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha512_224.update h d ⦃ h' => PAbs Sha512.H0_512_224 (m ++ d.val) h'.engine ⦄ := by
  simp only [sha512.Sha512_224.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_224_update_unwiped (m : List Std.U8) (h : sha512.Sha512_224) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512_224 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha512_224.update_unwiped h d ⦃ h' =>
      PAbs Sha512.H0_512_224 (m ++ d.val) h'.engine ⦄ := by
  unfold sha512.Sha512_224.update_unwiped
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_224_finalize (m : List Std.U8) (h : sha512.Sha512_224) (hm : PAbs Sha512.H0_512_224 m h.engine)
    (hb : m.length < 2 ^ 64) :
    sha512.Sha512_224.finalize h ⦃ d => d.val.map w8 = HmacP.hl HashFunction.sha512_224 (m.map w8) ⦄ := by
  simp only [sha512.Sha512_224.finalize, sha512.Sha512_224.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 28#usize e.state (by simp))
  intro r hr
  rw [hl_sha512_224, hr, ← ha]
  rfl

theorem sha512_224_finalize_unwiped (m : List Std.U8) (h : sha512.Sha512_224)
    (hm : PAbs Sha512.H0_512_224 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha512_224.finalize_unwiped h ⦃ d _ =>
      d.val.map w8 = HmacP.hl HashFunction.sha512_224 (m.map w8) ⦄ := by
  unfold sha512.Sha512_224.finalize_unwiped sha512.Sha512_224.digest
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_bind (digest_bytes_spec 28#usize e.state (by simp))
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  rw [hl_sha512_224, hr, ← ha]
  rfl

theorem sha512_224_first (blk : Slice Std.U8) (hl : blk.length = 128) :
    sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block blk ⦃ st =>
      KS Sha512.H0_512_224 blk.val st ⦄ := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  unfold sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block
  step*
  exact ⟨hl, by rw [st_post, iv_sha512_224]⟩

theorem sha512_224_after (b : List Std.U8) (st : Array Std.U64 8#usize) (hk : KS Sha512.H0_512_224 b st) :
    sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block st ⦃ h =>
      PAbs Sha512.H0_512_224 b h.engine ⦄ := by
  unfold sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block
    sha512.Sha512_224.from_state
  apply WP.spec_bind (engine_new_spec' st 1#u64)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨b, [], by simp, by rw [hk.1], ?_⟩
  rw [← hk.2, hk.1]
  exact he

theorem sha512_224_finish (b : List Std.U8) (st : Array Std.U64 8#usize) (tail out : Slice Std.U8)
    (hk : KS Sha512.H0_512_224 b st) (ht : tail.length = 28) (ho : out.length = 28) :
    sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = HmacP.hl HashFunction.sha512_224 ((b ++ tail.val).map w8) ⦄ := by
  unfold sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block
  have h : tail.len = 28#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect]
  step*
  step with finish_spec (N := 28#usize) st _ (by simp) as ⟨a, ha⟩
  step*
  have ht' : tail.val.length = 28 := ht
  rw [o_post, s_post, Array.val_to_slice, ha, Array.from_val, hl_sha512_224,
    ← finish_hash Sha512.H0_512_224 b st tail.val hk, ht']

theorem sha512_224_clone (m : List Std.U8) (h : sha512.Sha512_224) (hm : PAbs Sha512.H0_512_224 m h.engine) :
    sha512.Sha512_224.Insts.CoreCloneClone.clone h ⦃ h' => PAbs Sha512.H0_512_224 m h'.engine ⦄ := by
  unfold sha512.Sha512_224.Insts.CoreCloneClone.clone
  apply WP.spec_bind (engine_clone h.engine)
  intro e he
  subst he
  exact (WP.spec_ok _).mpr hm

theorem sha512_224_hash_len (l : List UInt8) :
    (HashFunction.sha512_224.hash (Model.bytes l)).size = HashFunction.sha512_224.L := by
  rw [show HashFunction.sha512_224.hash = Bytes.sha512_224 from rfl, SpecBytes.sha512_224_eq,
    SpecBytes.size_bytes, List.length_take, digest64_len]
  rfl

theorem sha512_224_pair (a b : Slice Std.U8) (ha : a.length = 128) (hb : b.length = 128) :
    sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair a b ⦃ x y =>
      KS Sha512.H0_512_224 a.val x ∧ KS Sha512.H0_512_224 b.val y ⦄ := by
  unfold sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair
  apply WP.spec_mono (compress_pair_spec sha512.SHA512_224_IV a sha512.SHA512_224_IV b ha hb)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [foldOf, iv_sha512_224] at hx hy
  exact ⟨⟨ha, hx⟩, hb, hy⟩

theorem sha512_224_pairs (m : List Std.U8) (h : sha512.Sha512_224) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512_224 m h.engine) (hb : m.length < 2 ^ 63)
    (hd : d.length ≤ 2 ^ 32 * HashFunction.sha512_224.L) :
    sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * HashFunction.sha512_224.L ∧
        Mgf1P.Masked HashFunction.sha512_224 (m.map w8) d.val d'.val c d.length ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  unfold sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs
  exact counter_pairs_spec HashFunction.sha512_224 Sha512.H0_512_224 28#usize (by simp) (by simp; rfl)
    (by simp) sha512_224_hash_len (fun l => by rw [hl_sha512_224]; rfl)
    p r hp h.engine he hb d hd

theorem lawful_sha512_224 : HmacP.Lawful sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648
    HashFunction.sha512_224 (fun m h => PAbs Sha512.H0_512_224 m h.engine) (KS Sha512.H0_512_224) (·.val) where
  hB := by decide
  hLB := by decide
  hHL := sha512_224_hash_len
  block_len := by
    simp [WP.spec_ok, sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648.BLOCK_LEN,
      sha512.SHA512_BLOCK_LEN, HashFunction.sha512_224]
  output_len := by
    simp [WP.spec_ok, sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648.OUTPUT_LEN,
      sha512.SHA512_224_LEN, HashFunction.sha512_224]
  new := sha512_224_new
  update := sha512_224_update
  finalize := sha512_224_finalize
  update_unwiped := sha512_224_update_unwiped
  finalize_unwiped := sha512_224_finalize_unwiped
  zero := by
    simp [WP.spec_ok, sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648.zero_digest,
      HashFunction.sha512_224]
  as_ref d := Array.Insts.CoreConvertAsRefSlice.as_ref.spec d
  as_mut d := by
    apply WP.spec_mono (Array.Insts.CoreConvertAsMutSlice.as_mut.spec d)
    rintro ⟨s, back⟩ ⟨h1, _, h3⟩
    exact ⟨h1, fun s' hs' => h3 s' (by rw [hs']; exact d.property)⟩
  first := sha512_224_first
  after := sha512_224_after
  finish := sha512_224_finish
  ks_len _ _ hk := by rw [hk.1]; rfl
  hL0 := by decide
  hL64 := by decide
  clone := sha512_224_clone
  state_clone := state_clone Sha512.H0_512_224
  in_pairs := pair_instructions_spec
  first_pair := sha512_224_pair
  counter_pairs := pair_available_spec
  xor_pairs := sha512_224_pairs
  chain _ _ _ _ _ _ _ _ _ _ hu ht := by
    simp [sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.hmac_chain, WP.spec_ok, hu, ht]
  finish_tail _ _ _ _ _ _ _ _ _ := by
    simp [WP.spec_ok, sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail]

/-- HMAC-SHA-512/224 (RFC 2104 with FIPS 180-4's SHA-512/224) of any key and of any message shorter
than `2^63` bytes. -/
theorem hmac_sha512_224_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
    hmac.hmac sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648 key data ⦃ tag =>
      Model.bytes (tag.val.map w8) = Sha2.Spec.hmac HashFunction.sha512_224
        (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ :=
  HmacP.hmac_spec lawful_sha512_224 key data hd

theorem hl_sha512_256 (l : List UInt8) :
    HmacP.hl HashFunction.sha512_256 l = (Model.digest64 (Model.hash512 Sha512.H0_512_256 l)).take 32 := by
  rw [HmacP.hl, show HashFunction.sha512_256.hash = Bytes.sha512_256 from rfl, SpecBytes.sha512_256_eq,
    C256.bytes_data]

theorem sha512_256_new : sha512.Sha512_256.new ⦃ h => PAbs Sha512.H0_512_256 [] h.engine ⦄ := by
  unfold sha512.Sha512_256.new
  apply WP.spec_bind (p_new _)
  intro e he
  rw [iv_sha512_256] at he
  exact (WP.spec_ok _).mpr he

theorem sha512_256_update (m : List Std.U8) (h : sha512.Sha512_256) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512_256 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha512_256.update h d ⦃ h' => PAbs Sha512.H0_512_256 (m ++ d.val) h'.engine ⦄ := by
  simp only [sha512.Sha512_256.update, sha2_hmac.wipe.wipe_frames, bind_ok]
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_256_update_unwiped (m : List Std.U8) (h : sha512.Sha512_256) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512_256 m h.engine) (hb : m.length + d.length < 2 ^ 64) :
    sha512.Sha512_256.update_unwiped h d ⦃ h' =>
      PAbs Sha512.H0_512_256 (m ++ d.val) h'.engine ⦄ := by
  unfold sha512.Sha512_256.update_unwiped
  apply WP.spec_bind (p_update _ m h.engine d hm hb)
  intro e he
  exact (WP.spec_ok _).mpr he

theorem sha512_256_finalize (m : List Std.U8) (h : sha512.Sha512_256) (hm : PAbs Sha512.H0_512_256 m h.engine)
    (hb : m.length < 2 ^ 64) :
    sha512.Sha512_256.finalize h ⦃ d => d.val.map w8 = HmacP.hl HashFunction.sha512_256 (m.map w8) ⦄ := by
  simp only [sha512.Sha512_256.finalize, sha512.Sha512_256.digest, sha2_hmac.wipe.wipe_frames,
    Std.bind_assoc, bind_ok, Std.uncurry_apply_pair, Std.bind_pure]
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_mono (digest_bytes_spec 32#usize e.state (by simp))
  intro r hr
  rw [hl_sha512_256, hr, ← ha]
  rfl

theorem sha512_256_finalize_unwiped (m : List Std.U8) (h : sha512.Sha512_256)
    (hm : PAbs Sha512.H0_512_256 m h.engine) (hb : m.length < 2 ^ 64) :
    sha512.Sha512_256.finalize_unwiped h ⦃ d _ =>
      d.val.map w8 = HmacP.hl HashFunction.sha512_256 (m.map w8) ⦄ := by
  unfold sha512.Sha512_256.finalize_unwiped sha512.Sha512_256.digest
  apply WP.spec_bind (p_finalize _ m h.engine hm hb)
  intro e ha
  apply WP.spec_bind (digest_bytes_spec 32#usize e.state (by simp))
  intro r hr
  simp only [WP.spec_ok, WP.uncurry']
  rw [hl_sha512_256, hr, ← ha]
  rfl

theorem sha512_256_first (blk : Slice Std.U8) (hl : blk.length = 128) :
    sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block blk ⦃ st =>
      KS Sha512.H0_512_256 blk.val st ⦄ := by
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  unfold sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block
  step*
  exact ⟨hl, by rw [st_post, iv_sha512_256]⟩

theorem sha512_256_after (b : List Std.U8) (st : Array Std.U64 8#usize) (hk : KS Sha512.H0_512_256 b st) :
    sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block st ⦃ h =>
      PAbs Sha512.H0_512_256 b h.engine ⦄ := by
  unfold sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block
    sha512.Sha512_256.from_state
  apply WP.spec_bind (engine_new_spec' st 1#u64)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨b, [], by simp, by rw [hk.1], ?_⟩
  rw [← hk.2, hk.1]
  exact he

theorem sha512_256_finish (b : List Std.U8) (st : Array Std.U64 8#usize) (tail out : Slice Std.U8)
    (hk : KS Sha512.H0_512_256 b st) (ht : tail.length = 32) (ho : out.length = 32) :
    sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block st tail out ⦃ o =>
      o.val.map w8 = HmacP.hl HashFunction.sha512_256 ((b ++ tail.val).map w8) ⦄ := by
  unfold sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block
  have h : tail.len = 32#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h, _root_.dite_true,
    core.result.Result.expect]
  step*
  step with finish_spec (N := 32#usize) st _ (by simp) as ⟨a, ha⟩
  step*
  have ht' : tail.val.length = 32 := ht
  rw [o_post, s_post, Array.val_to_slice, ha, Array.from_val, hl_sha512_256,
    ← finish_hash Sha512.H0_512_256 b st tail.val hk, ht']

theorem sha512_256_clone (m : List Std.U8) (h : sha512.Sha512_256) (hm : PAbs Sha512.H0_512_256 m h.engine) :
    sha512.Sha512_256.Insts.CoreCloneClone.clone h ⦃ h' => PAbs Sha512.H0_512_256 m h'.engine ⦄ := by
  unfold sha512.Sha512_256.Insts.CoreCloneClone.clone
  apply WP.spec_bind (engine_clone h.engine)
  intro e he
  subst he
  exact (WP.spec_ok _).mpr hm

theorem sha512_256_hash_len (l : List UInt8) :
    (HashFunction.sha512_256.hash (Model.bytes l)).size = HashFunction.sha512_256.L := by
  rw [show HashFunction.sha512_256.hash = Bytes.sha512_256 from rfl, SpecBytes.sha512_256_eq,
    SpecBytes.size_bytes, List.length_take, digest64_len]
  rfl

theorem sha512_256_pair (a b : Slice Std.U8) (ha : a.length = 128) (hb : b.length = 128) :
    sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair a b ⦃ x y =>
      KS Sha512.H0_512_256 a.val x ∧ KS Sha512.H0_512_256 b.val y ⦄ := by
  unfold sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block_pair
  apply WP.spec_mono (compress_pair_spec sha512.SHA512_256_IV a sha512.SHA512_256_IV b ha hb)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [foldOf, iv_sha512_256] at hx hy
  exact ⟨⟨ha, hx⟩, hb, hy⟩

theorem sha512_256_pairs (m : List Std.U8) (h : sha512.Sha512_256) (d : Slice Std.U8)
    (hm : PAbs Sha512.H0_512_256 m h.engine) (hb : m.length < 2 ^ 63)
    (hd : d.length ≤ 2 ^ 32 * HashFunction.sha512_256.L) :
    sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs h d ⦃ d' =>
      ∃ c, d.length ≤ c * HashFunction.sha512_256.L ∧
        Mgf1P.Masked HashFunction.sha512_256 (m.map w8) d.val d'.val c d.length ⦄ := by
  obtain ⟨p, r, rfl, hp, he⟩ := hm
  unfold sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs
  exact counter_pairs_spec HashFunction.sha512_256 Sha512.H0_512_256 32#usize (by simp) (by simp; rfl)
    (by simp) sha512_256_hash_len (fun l => by rw [hl_sha512_256]; rfl)
    p r hp h.engine he hb d hd

theorem lawful_sha512_256 : HmacP.Lawful sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648
    HashFunction.sha512_256 (fun m h => PAbs Sha512.H0_512_256 m h.engine) (KS Sha512.H0_512_256) (·.val) where
  hB := by decide
  hLB := by decide
  hHL := sha512_256_hash_len
  block_len := by
    simp [WP.spec_ok, sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648.BLOCK_LEN,
      sha512.SHA512_BLOCK_LEN, HashFunction.sha512_256]
  output_len := by
    simp [WP.spec_ok, sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648.OUTPUT_LEN,
      sha512.SHA512_256_LEN, HashFunction.sha512_256]
  new := sha512_256_new
  update := sha512_256_update
  finalize := sha512_256_finalize
  update_unwiped := sha512_256_update_unwiped
  finalize_unwiped := sha512_256_finalize_unwiped
  zero := by
    simp [WP.spec_ok, sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648.zero_digest,
      HashFunction.sha512_256]
  as_ref d := Array.Insts.CoreConvertAsRefSlice.as_ref.spec d
  as_mut d := by
    apply WP.spec_mono (Array.Insts.CoreConvertAsMutSlice.as_mut.spec d)
    rintro ⟨s, back⟩ ⟨h1, _, h3⟩
    exact ⟨h1, fun s' hs' => h3 s' (by rw [hs']; exact d.property)⟩
  first := sha512_256_first
  after := sha512_256_after
  finish := sha512_256_finish
  ks_len _ _ hk := by rw [hk.1]; rfl
  hL0 := by decide
  hL64 := by decide
  clone := sha512_256_clone
  state_clone := state_clone Sha512.H0_512_256
  in_pairs := pair_instructions_spec
  first_pair := sha512_256_pair
  counter_pairs := pair_available_spec
  xor_pairs := sha512_256_pairs
  chain _ _ _ _ _ _ _ _ _ _ hu ht := by
    simp [sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.hmac_chain, WP.spec_ok, hu, ht]
  finish_tail _ _ _ _ _ _ _ _ _ := by
    simp [WP.spec_ok, sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail]

/-- HMAC-SHA-512/256 (RFC 2104 with FIPS 180-4's SHA-512/256) of any key and of any message shorter
than `2^63` bytes. -/
theorem hmac_sha512_256_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
    hmac.hmac sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648 key data ⦃ tag =>
      Model.bytes (tag.val.map w8) = Sha2.Spec.hmac HashFunction.sha512_256
        (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ :=
  HmacP.hmac_spec lawful_sha512_256 key data hd

/-- `from_state` resumes the hash whose whole blocks `p` left `st`. -/
theorem sha512_from_state_spec (p : List Std.U8) (st : Array Std.U64 8#usize) (nb : Std.U64)
    (hp : p.length = 128 * nb.val)
    (hst : hv st = (Model.blocks64 (p.map w8)).foldl Sha512.compress Sha512.H0_512) :
    sha512.Sha512.from_state st nb ⦃ h => PAbs Sha512.H0_512 p h.engine ⦄ := by
  unfold sha512.Sha512.from_state
  apply WP.spec_bind (engine_new_spec' st nb)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨p, [], by simp, by omega, ?_⟩
  rw [← hst, show p.length / 128 = nb.val by omega]
  exact he

/-- `from_state` resumes the hash whose whole blocks `p` left `st`. -/
theorem sha384_from_state_spec (p : List Std.U8) (st : Array Std.U64 8#usize) (nb : Std.U64)
    (hp : p.length = 128 * nb.val)
    (hst : hv st = (Model.blocks64 (p.map w8)).foldl Sha512.compress Sha512.H0_384) :
    sha512.Sha384.from_state st nb ⦃ h => PAbs Sha512.H0_384 p h.engine ⦄ := by
  unfold sha512.Sha384.from_state
  apply WP.spec_bind (engine_new_spec' st nb)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨p, [], by simp, by omega, ?_⟩
  rw [← hst, show p.length / 128 = nb.val by omega]
  exact he

/-- `from_state` resumes the hash whose whole blocks `p` left `st`. -/
theorem sha512_224_from_state_spec (p : List Std.U8) (st : Array Std.U64 8#usize) (nb : Std.U64)
    (hp : p.length = 128 * nb.val)
    (hst : hv st = (Model.blocks64 (p.map w8)).foldl Sha512.compress Sha512.H0_512_224) :
    sha512.Sha512_224.from_state st nb ⦃ h => PAbs Sha512.H0_512_224 p h.engine ⦄ := by
  unfold sha512.Sha512_224.from_state
  apply WP.spec_bind (engine_new_spec' st nb)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨p, [], by simp, by omega, ?_⟩
  rw [← hst, show p.length / 128 = nb.val by omega]
  exact he

/-- `from_state` resumes the hash whose whole blocks `p` left `st`. -/
theorem sha512_256_from_state_spec (p : List Std.U8) (st : Array Std.U64 8#usize) (nb : Std.U64)
    (hp : p.length = 128 * nb.val)
    (hst : hv st = (Model.blocks64 (p.map w8)).foldl Sha512.compress Sha512.H0_512_256) :
    sha512.Sha512_256.from_state st nb ⦃ h => PAbs Sha512.H0_512_256 p h.engine ⦄ := by
  unfold sha512.Sha512_256.from_state
  apply WP.spec_bind (engine_new_spec' st nb)
  intro e he
  apply (WP.spec_ok _).mpr
  refine ⟨p, [], by simp, by omega, ?_⟩
  rw [← hst, show p.length / 128 = nb.val by omega]
  exact he

end Sha2Hmac.C512
