import AesGcmSiv.Android.Funs
import AesGcm.Proofs.SivAndroid
import AesGcm.Proofs.SivArmv8
import AesGcm.Proofs.SivHash

/-!
# The per-nonce keys on Android aarch64

`record(nonce)` (`src/lib.rs`) runs RFC 8452 section 4's key derivation: AES-256 under the
key-generating key of the six blocks `little_endian_uint32(i) ++ nonce`, as the counter mode of
`siv_ctr` from `0^32 ++ nonce` over 96 zeros, then the first half of each block. The record keys
POLYVAL with `message_authentication_key` and AES-256 with `message_encryption_key`
(`record_spec`).

The host's proof (`AesGcmSiv/Proofs/Record.lean`) for the Android aarch64 extraction, which calls
aes-gcm's Android aarch64 `Aes256Enc` (`SivAndroid`) and the host's `Uhf`. It rests on `cpuHasAes`,
`cpuHasPmull` and the Arm models, on the backends that use them.
-/

open Aeneas Aeneas.Std Result
open aes_gcm_siv.android

namespace AesGcmSiv.Android

open Aead.Spec AesGcm.GhashHash AesGcm.SivAndroid

/-! ## Keys and blocks -/

/-- A 32-octet key as FIPS 197 reads it. -/
abbrev keyOf (key : Std.Array Std.U8 32#usize) : GcmSiv.Key := AesGcm.CtrHost.key256 key

/-- A 12-octet nonce as RFC 8452 reads it. -/
def nonceOf (n : Std.Array Std.U8 12#usize) : GcmSiv.Nonce := ⟨(n.val.map toU8).toArray, by simp⟩

/-- AES-256's schedule for the key `K`. -/
def sched (K : GcmSiv.Key) : _root_.Array Aes.Word := Aes.keyExpansion 8 14 (toBytes K)

theorem aes_eq (K : GcmSiv.Key) (B : GcmSiv.Block) : GcmSiv.aes K B = Aes.cipher B 14 (sched K) :=
  rfl

/-- `s` encrypts under the key-generating key `K`. -/
def SivKeyed (s : Aes256GcmSiv) (K : GcmSiv.Key) : Prop := Keyed s.key_generating (sched K)

/-- `r` holds the keys that RFC 8452 section 4 derives: POLYVAL keyed with `H`, AES-256 keyed with
`E`. -/
def RecordKeyed (r : Record) (H : GcmSiv.Block) (E : GcmSiv.Key) : Prop :=
  AesGcm.Cgo.Host.PolyvalKeyed r.auth H ∧ Keyed r.enc (sched E)

theorem new_spec (key : Std.Array Std.U8 32#usize) :
    Aes256GcmSiv.new key ⦃ s => SivKeyed s (keyOf key) ⦄ := by
  unfold Aes256GcmSiv.new
  step with AesGcm.SivAndroid.new_spec key as ⟨e, he⟩
  exact he

/-! ## Constants -/

theorem block_len_eq : aes_gcm_siv.android.aes_gcm.block.BLOCK_LEN = ok 16#usize := by
  unfold aes_gcm_siv.android.aes_gcm.block.BLOCK_LEN _root_.aes_gcm.block.BLOCK_LEN; rfl

@[step] theorem half_spec : HALF ⦃ h => h.val = 8 ⦄ := by
  unfold HALF
  rw [block_len_eq, bind_ok]
  step*

theorem derived_val : DERIVED_BLOCKS.val = 6 := by unfold DERIVED_BLOCKS; rfl
theorem auth_blocks_val : AUTH_KEY_BLOCKS.val = 2 := by unfold AUTH_KEY_BLOCKS; rfl
theorem nonce_bytes_val : NONCE_BYTES.val = 12 := by unfold NONCE_BYTES; rfl

/-! ## ct-wipe's wipes -/

theorem wipe_u8_eq (x : Std.U8) :
    ct_wipe.wipe.Wipe.Blanket.wipe U8.Insts.Ct_wipeWipePlain x = ok 0#u8 := rfl

@[step] theorem wipe_u8s {N : Std.Usize} (a : Std.Array Std.U8 N) :
    aes_gcm_siv.android.Array.Insts.Ct_wipeWipeWipe.wipe
      (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  unfold aes_gcm_siv.android.Array.Insts.Ct_wipeWipeWipe.wipe
  rw [AesGcm.Wipe.mapM_ok (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe (fun _ => 0#u8) (fun _ => rfl)]
  simp

/-- Wiping a buffer leaves zeros of its length. -/
@[step] theorem wipe_slice (s : Slice Std.U8) :
    aes_gcm_siv.android.Slice.Insts.Ct_wipeWipeWipe.wipe
      (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) s ⦃ r =>
        r.val = List.replicate s.length 0#u8 ⦄ := by
  unfold aes_gcm_siv.android.Slice.Insts.Ct_wipeWipeWipe.wipe
  rw [AesGcm.Wipe.mapM_ok (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe (fun _ => 0#u8) (fun _ => rfl)]
  have hl : (s.val.map fun _ => 0#u8).length ≤ Usize.max := by simp
  simp only [bind_ok, hl, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  simp [Slice.length]

/-! ## The derivation blocks -/

theorem toU8_getElem! (l : List Std.U8) (j : Nat) (hj : j < l.length) :
    toU8 (l[j]!) = (u8s l)[j]'(by simp [u8s]; omega) := by
  simp [u8s, getElem!_pos, hj]

theorem toU8_getElem!' (l : List Std.U8) (j : Nat) (hj : j < l.length) :
    toU8 (l[j]!) = (u8s l)[j]! := by
  rw [getElem!_pos l j hj, getElem!_pos (u8s l) j (by simp [u8s]; omega)]
  simp [u8s]

/-- Counter block `i` from `little_endian_uint32(0) ++ nonce` is `little_endian_uint32(i) ++
nonce`. -/
theorem counterBlock_derive (N : GcmSiv.Nonce) (i : Nat) (hi : i < 2 ^ 32) :
    GcmSiv.counterBlock (GcmSiv.deriveInput N 0) i = GcmSiv.deriveInput N i := by
  have e : ∀ k (hk : k < 4), ((GcmSiv.deriveInput N 0)[k]'(by omega)).toNat = 0 := by
    intro k hk
    simp [GcmSiv.deriveInput, hk]
  have h0 : leBytesToNum (slice (toBytes (GcmSiv.deriveInput N 0)) 0 4) = 0 := by
    rw [AesGcm.SivCtr.le32_eq]
    have d0 := AesGcm.SivCtr.int_rev_digit (GcmSiv.deriveInput N 0) 0 (by omega)
    have d1 := AesGcm.SivCtr.int_rev_digit (GcmSiv.deriveInput N 0) 1 (by omega)
    have d2 := AesGcm.SivCtr.int_rev_digit (GcmSiv.deriveInput N 0) 2 (by omega)
    have d3 := AesGcm.SivCtr.int_rev_digit (GcmSiv.deriveInput N 0) 3 (by omega)
    rw [e 0 (by omega)] at d0
    rw [e 1 (by omega)] at d1
    rw [e 2 (by omega)] at d2
    rw [e 3 (by omega)] at d3
    norm_num at d0 d1 d2 d3
    omega
  apply Vector.ext
  intro k hk
  simp only [GcmSiv.counterBlock, h0, zero_add, Nat.mod_eq_of_lt hi, Vector.getElem_ofFn]
  split
  · rename_i hk4
    simp [GcmSiv.deriveInput, hk4]
  · rename_i hk4
    simp [GcmSiv.deriveInput, hk4]

/-- `0^32 ++ nonce`, written over sixteen zeros, is `little_endian_uint32(0) ++ nonce`. -/
theorem initial_blk (nonce : Std.Array Std.U8 12#usize) (a : Std.Array Std.U8 16#usize)
    (h : a.val = (Std.Array.repeat 16#usize 0#u8).val.setSlice! 4 nonce.val) :
    blk a = GcmSiv.deriveInput (nonceOf nonce) 0 := by
  have hn : nonce.val.length = 12 := by simp
  apply Vector.ext
  intro k hk
  rw [blk_getElem _ k hk, ← getElem!_pos, h]
  simp only [GcmSiv.deriveInput, Vector.getElem_ofFn]
  split
  · rename_i hk4
    rw [List.getElem!_setSlice!_prefix _ _ _ _ hk4]
    simp only [Std.Array.repeat]
    interval_cases k <;> rfl
  · rename_i hk4
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
    simp only [nonceOf]
    rw [getElem!_pos _ _ (by omega)]
    simp

/-! ## `record` -/

/-- The loop of `record`: the first halves of blocks 0 and 1 are the authentication key, those of
blocks 2 to 5 the encryption key. -/
theorem record_loop_spec (blocks : Std.Array Std.U8 96#usize) (auth : Std.Array Std.U8 16#usize)
    (enc : Std.Array Std.U8 32#usize) :
    Aes256GcmSiv.record_loop blocks auth enc 0#usize ⦃ p =>
      (∀ j < 16, p.1.val[j]! = blocks.val[16 * (j / 8) + j % 8]!) ∧
      (∀ j < 32, p.2.val[j]! = blocks.val[16 * (2 + j / 8) + j % 8]!) ⦄ := by
  unfold Aes256GcmSiv.record_loop
  have hbl : blocks.val.length = 96 := by simp
  apply loop.spec_decr_nat
    (fun (x : Std.Array Std.U8 16#usize × Std.Array Std.U8 32#usize × Std.Usize) => 6 - x.2.2.val)
    (fun x => x.2.2.val ≤ 6 ∧
      (∀ j < 8 * min x.2.2.val 2, x.1.val[j]! = blocks.val[16 * (j / 8) + j % 8]!) ∧
      (∀ j < 8 * (x.2.2.val - 2), x.2.1.val[j]! = blocks.val[16 * (2 + j / 8) + j % 8]!))
  · rintro ⟨a, e, i⟩ ⟨hi, ha, he⟩
    simp only at hi ha he ⊢
    unfold Aes256GcmSiv.record_loop.body
    split
    · rename_i hlt
      have hi6 : i.val < 6 := by have := derived_val; scalar_tac
      rw [block_len_eq, bind_ok]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with half_spec as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := i2, «end» := i5 } blocks.to_slice (by scalar_tac)
        (by simp [Slice.length, Std.Array.to_slice]; omega) as ⟨half, hh, hhl⟩
      try simp only at hh hhl
      rw [show blocks.to_slice.val = blocks.val by simp [Std.Array.to_slice]] at hh
      split
      · rename_i hlt2
        have hi2' : i.val < 2 := by have := auth_blocks_val; scalar_tac
        step as ⟨i6, hi6'⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step a
          { start := i6, «end» := i8 } (by scalar_tac) (by scalar_tac) as ⟨sl, hs, hsl, hback⟩
        obtain ⟨sl, back⟩ := sl
        simp only at hs hsl hback ⊢
        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sl half
          (by rw [hsl, hhl]; scalar_tac) as ⟨s1, hs1⟩
        subst s1
        step as ⟨i9, hi9⟩
        rw [hi4] at hi6' hi8
        have hhv : half.val.length = 8 := by simp only [Slice.length] at hhl; omega
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro j hj
          rw [hback]
          by_cases hj1 : j < 8 * i.val
          · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
            exact ha j (by omega)
          · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, hh,
              List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
            congr 1
            omega
        · intro j hj
          rw [show i9.val - 2 = 0 by omega] at hj
          omega
      · rename_i hge2
        have hi2' : 2 ≤ i.val := by have := auth_blocks_val; scalar_tac
        step as ⟨i6, hi6'⟩
        step as ⟨at_, hat⟩
        step as ⟨i7, hi7⟩
        have hab := auth_blocks_val
        step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step e
          { start := at_, «end» := i7 } (by scalar_tac) (by scalar_tac) as ⟨sl, hs, hsl, hback⟩
        obtain ⟨sl, back⟩ := sl
        simp only at hs hsl hback ⊢
        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sl half
          (by rw [hsl, hhl]; scalar_tac) as ⟨s1, hs1⟩
        subst s1
        step as ⟨i9, hi9⟩
        rw [hi4] at hat hi7
        rw [hab] at hi6'
        have hhv : half.val.length = 8 := by simp only [Slice.length] at hhl; omega
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro j hj
          exact ha j (by omega)
        · intro j hj
          rw [hback]
          by_cases hj1 : j < 8 * (i.val - 2)
          · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
            exact he j (by omega)
          · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, hh,
              List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
            congr 1
            omega
    · simp only [WP.spec_ok]
      have : ¬ i.val < 6 := by have := derived_val; scalar_tac
      have hi6 : i.val = 6 := by omega
      rw [hi6] at ha he
      exact ⟨fun j hj => ha j (by omega), fun j hj => he j (by omega)⟩
  · exact ⟨by simp, fun j hj => by simp at hj, fun j hj => by simp at hj⟩

theorem record_new_spec (auth : Std.Array Std.U8 16#usize) (enc : Std.Array Std.U8 32#usize) :
    Record.new auth enc ⦃ r => RecordKeyed r (blk auth) (keyOf enc) ⦄ := by
  unfold Record.new
  step with AesGcm.Cgo.Host.polyval_new_spec 8#usize (Or.inr rfl) auth as ⟨u, hu⟩
  step with AesGcm.SivAndroid.new_spec enc as ⟨e, he⟩
  exact ⟨hu, he⟩

/-- RFC 8452 section 4's key derivation: `record(nonce)` keys POLYVAL with
`message_authentication_key` and AES-256 with `message_encryption_key`. -/
theorem record_spec (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) :
    Aes256GcmSiv.record s nonce ⦃ r =>
      RecordKeyed r (GcmSiv.authKey K (nonceOf nonce)) (GcmSiv.encKey K (nonceOf nonce)) ⦄ := by
  unfold Aes256GcmSiv.record
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice (Std.Array.repeat 16#usize 0#u8)
    { start := 4#usize } (by scalar_tac) as ⟨s0, back0, hs0, hsl0, hback0⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0
    (Std.Array.to_slice nonce) (by rw [hsl0]; simp [Std.Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  subst hs2
  have hinit := initial_blk nonce (back0 (Std.Array.to_slice nonce))
    (by rw [hback0]; simp [Std.Array.to_slice])
  simp only [Std.Array.to_slice_mut]
  generalize hs3e : Std.Array.to_slice (Std.Array.repeat 96#usize 0#u8) = s3
  generalize hb3e : Std.Array.from_slice (Std.Array.repeat 96#usize 0#u8) = back3
  have hs3 : s3.val = (Std.Array.repeat 96#usize 0#u8).val := by rw [← hs3e]; rfl
  have hback3 : back3 = Std.Array.from_slice (Std.Array.repeat 96#usize 0#u8) := hb3e.symm
  step with AesGcm.SivAndroid.siv_ctr_spec s.key_generating (sched K) hs _ s3
    (by have : s3.length = 96 := by simp [Slice.length, hs3]
        rw [this]; scalar_tac) as ⟨s4, hs4⟩
  have hbyte : ∀ j < 96, toU8 ((back3 s4).val[j]!) =
      (GcmSiv.aes K (GcmSiv.deriveInput (nonceOf nonce) (j / 16)))[j % 16]'(Nat.mod_lt _ (by decide)) := by
    intro j hj
    have hl3 : (bytesOf s3.val).size = 96 := by
      rw [AesGcm.GcmSeal.bytesOf_size, hs3]; simp
    have hl4 : s4.val.length = 96 := by
      have := congrArg ByteArray.size hs4
      rwa [AesGcm.GcmSeal.bytesOf_size, AesGcm.SivCtr.ctr_size, hl3] at this
    have hv : (back3 s4).val = s4.val := by
      rw [hback3, Std.Array.from_slice_val _ _ (by simp [hl4])]
    have h0 : u8s s4.val = (bytesOf s4.val).data.toList := by simp [bytesOf]
    rw [hv, toU8_getElem!' _ _ (by omega), h0, hs4, AesGcm.SivCtr.ctr_data,
      getElem!_pos _ _ (by simp [hl3]; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [AesGcm.GcmSeal.bytesOf_get! _ _ (by rw [hs3]; simp; omega)]
    simp only [hinit, counterBlock_derive _ (j / 16) (by omega)]
    rw [show s3.val[j]! = 0#u8 by
      rw [hs3, Std.Array.repeat_val, getElem!_pos (List.replicate _ _) j (by simp; omega),
        List.getElem_replicate]]
    have : toU8 0#u8 = 0 := rfl
    rw [this, UInt8.zero_xor]
    rfl
  step with record_loop_spec (back3 s4) (Std.Array.repeat 16#usize 0#u8)
    (Std.Array.repeat 32#usize 0#u8) as ⟨auth1, enc1, ha, he⟩
  step with record_new_spec auth1 enc1 as ⟨r, hr⟩
  step*
  have hauth : blk auth1 = GcmSiv.authKey K (nonceOf nonce) := by
    apply Vector.ext
    intro j hj
    rw [blk_getElem _ j hj, ← getElem!_pos, ha j hj, hbyte _ (by omega)]
    have e1 : (16 * (j / 8) + j % 8) / 16 = j / 8 := by omega
    have e2 : (16 * (j / 8) + j % 8) % 16 = j % 8 := by omega
    simp only [GcmSiv.authKey, Vector.getElem_ofFn, e1, e2]
  have henc : keyOf enc1 = GcmSiv.encKey K (nonceOf nonce) := by
    apply Vector.ext
    intro j hj
    have hj' : j < 32 := by simpa [Aes.aes256] using hj
    show ((List.map toU8 enc1.val).toArray)[j]'(by simp; omega) = _
    simp only [List.getElem_toArray, List.getElem_map]
    rw [← getElem!_pos enc1.val j (by simp; omega), he j hj', hbyte _ (by omega)]
    have e1 : (16 * (2 + j / 8) + j % 8) / 16 = 2 + j / 8 := by omega
    have e2 : (16 * (2 + j / 8) + j % 8) % 16 = j % 8 := by omega
    simp only [GcmSiv.encKey, Vector.getElem_ofFn, e1, e2]
  rw [← hauth, ← henc]
  exact hr

end AesGcmSiv.Android
