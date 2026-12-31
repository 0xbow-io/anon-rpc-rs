import AesGcm.Proofs.SivArmv8
import AesGcm.Proofs.CtrAndroidBatch
import AesGcm.Proofs.CtrAndroid

/-!
# `Aes256Enc` and RFC 8452's counter mode on the Android extraction

The Android extraction's `Aes256Enc` (`src/block.rs` for `aarch64-linux-android`) is the host's code
under the namespace `aes_gcm.android`: `new`, `encrypt4` and `encrypt` are AES-256 (`new_spec`,
`encrypt4_spec`, `encrypt_spec`) and `siv_ctr` is RFC 8452 section 4's `AES_CTR` (`siv_ctr_spec`),
by the host's proofs (`SivBlock`, `SivCtr`, `SivArmv8`) for this extraction's names. Its `Backend`
and the whole `aes::armv8` module are the host's.

The Armv8 path rests on the host's named externals: `cpuHasAes`, the models of `load`,
`load_words`, `store`, `load_at` and `store_at` as LD1 and ST1, and the `AESE`, `AESMC` and NEON
models of `lean/arm-a64`. The portable path rests on none.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.SivAndroid


theorem mrk_val : android.aes.MAX_ROUND_KEYS.val = 15 := by unfold android.aes.MAX_ROUND_KEYS; rfl

section
open Aead.Spec AesGcm.Bitsliced AesGcm.AesKey AesGcm.Armv8 AesGcm.CtrHost

/-- AES-256's schedule for the key `key`. -/
def W256 (key : Std.Array Std.U8 32#usize) : _root_.Array Aes.Word :=
  Aes.keyExpansion 8 14 (toBytes (key256 key))

/-- `e` holds the round keys of the schedule `W`, and its Armv8 backend runs only on a CPU that
has the AES instructions. -/
def Keyed (e : android.block.Aes256Enc) (W : _root_.Array Aes.Word) : Prop :=
  KeysOk e.keys W 14 ∧ (e.backend = .Armv8 → cpuHasAes = true)

theorem rounds_val : android.block.AES256_ROUNDS.val = 14 := by unfold android.block.AES256_ROUNDS; rfl

/-- Whether a backend is the Armv8 one. -/
def isArmv8 : aes.Backend → Bool
  | .Armv8 => true
  | .Portable => false

theorem eq_armv8 (a : aes.Backend) :
    android.aes.Backend.Insts.CoreCmpPartialEqBackend.eq a .Armv8 = ok (isArmv8 a) := by
  cases a <;> simp [android.aes.Backend.Insts.CoreCmpPartialEqBackend.eq, aes.Backend.read_discriminant,
    isArmv8] <;> simp [Std.read_discriminant, Std.Discriminant.read_discriminant, aes.Backend.read_discriminant] <;> decide

/-- `keyed(key, backend)` expands a 32-octet key with Algorithm 2 on either backend. -/
theorem keyed_spec (key : Std.Array Std.U8 32#usize) (b : aes.Backend)
    (hb : b = .Armv8 → cpuHasAes = true) :
    android.block.Aes256Enc.keyed key b ⦃ e => e.backend = b ∧ Keyed e (W256 key) ⦄ := by
  unfold android.block.Aes256Enc.keyed
  have hl : (Std.Array.to_slice key).length = 32 := by simp [Std.Array.to_slice, Slice.length]
  rw [eq_armv8]
  cases b with
  | Armv8 =>
    have hcpu := hb rfl
    simp only [isArmv8, ↓reduceIte, lift, bind_ok]
    unfold aes.armv8.expand aes.armv8.available
    have hq : ∀ c : Std.Usize, Slice.len (Std.Array.to_slice key) = c ↔
        (Std.Array.to_slice key).length = c.val := fun c => by
      rw [← Slice.len_val]; exact UScalar.eq_equiv _ c
    simp only [hcpu, bind_ok, massert, ↓reduceIte, hq, hl]
    simp
    step with expand256_spec (Std.Array.to_slice key) hl as ⟨ks, hks⟩
    refine ⟨?_, fun _ => hcpu⟩
    simpa [W256, keyBytes256] using hks
  | Portable =>
    simp only [isArmv8, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    step with key_expansion_spec (Std.Array.to_slice key) (by omega) as ⟨w, nk, nr, hp, hw⟩
    have e : nk = 8 ∧ nr = 14 := by rw [hl] at hp; unfold Params at hp; omega
    obtain ⟨rfl, rfl⟩ := e
    step with round_keys_spec w as ⟨keys, hk⟩
    step*
    refine ⟨fun i hi => ?_, fun h => nomatch h⟩
    rw [sv_roundKey w keys _ 14 (by omega) hw hk i hi, W256, keyBytes256]

/-- `Aes256Enc::new(key)` expands a 32-octet key with Algorithm 2 on the backend the CPU has. -/
theorem new_spec (key : Std.Array Std.U8 32#usize) :
    android.block.Aes256Enc.new key ⦃ e => Keyed e (W256 key) ⦄ := by
  unfold android.block.Aes256Enc.new
  step with CtrAndroid.aes_detect_spec as ⟨b, hb⟩
  apply WP.spec_mono (keyed_spec key b hb)
  exact fun e he => he.2

/-! ## The bitsliced lanes -/

theorem sliced_keys_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W 14)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (i : Std.Usize) (hi : i.val ≤ 15)
    (hs : ∀ i' < i.val, Holds (sliced.val[i']!) (fun _ => roundKey W i')) :
    android.block.sliced_keys_loop keys sliced i ⦃ r => KeysHold r W 14 ⦄ := by
  unfold android.block.sliced_keys_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U64 8#usize) 15#usize × Std.Usize) => 15 - x.2.val)
    (fun x => x.2.val ≤ 15 ∧ ∀ i' < x.2.val, Holds (x.1.val[i']!) (fun _ => roundKey W i'))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold android.block.sliced_keys_loop.body
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by rw [← mrk_val]; scalar_tac
      step as ⟨a, ha⟩
      step with pack_spec (Std.Array.make 4#usize [a, a, a, a]) as ⟨q, hq⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro i' hi'
      have h15 : j.val < (15#usize : Std.Usize).val := hj15
      rw [ht1, set_getElem! _ _ _ _ h15]
      split
      · subst i'
        apply holds_congr q _ _ hq
        intro k hk'
        rw [blocksOf_rep a k hk', ha, ← getElem!_pos]
        exact hk j.val (by omega)
      · exact ht i' (by scalar_tac)
    · simp only [WP.spec_ok]
      have : ¬ j.val < 15 := by rw [← mrk_val]; scalar_tac
      intro i' hi'
      exact ht i' (by omega)
  · exact ⟨hi, hs⟩

/-- `sliced_keys` holds each round key in all four lanes. -/
theorem sliced_keys_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W 14) :
    android.block.sliced_keys keys ⦃ r => KeysHold r W 14 ⦄ := by
  unfold android.block.sliced_keys
  exact sliced_keys_loop_spec keys W hk _ 0#usize (by simp) (by simp)

/-- `encrypt4_sliced` runs `CIPHER()` with 14 rounds on each of four blocks. -/
theorem encrypt4_sliced_spec (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysHold sliced W 14)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    android.block.encrypt4_sliced sliced blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  unfold android.block.encrypt4_sliced
  step with pack_spec blocks as ⟨q, hq⟩
  rw [← rounds_val] at hk
  step with encrypt_spec sliced W android.block.AES256_ROUNDS (by rw [rounds_val]; omega) hk q _ hq
    as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨r, hr⟩
  step*
  intro k hk
  rw [hr k hk, rounds_val]

/-! ## `encrypt4` and `encrypt` -/

/-- FIPS 197 section 5.1 on either backend: `encrypt4` runs `CIPHER()` with 14 rounds on each of
four blocks. -/
theorem encrypt4_spec (e : android.block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    android.block.Aes256Enc.encrypt4 e blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  obtain ⟨hk, hcpu⟩ := he
  unfold android.block.Aes256Enc.encrypt4
  cases hb : e.backend with
  | Portable =>
    simp only
    step with sliced_keys_spec e.keys W hk as ⟨s, hs⟩
    step with encrypt4_sliced_spec s W hs blocks as ⟨r, hr⟩
    step*
  | Armv8 =>
    simp only
    rw [← rounds_val] at hk
    apply WP.spec_mono (Armv8.encrypt4_spec e.keys W android.block.AES256_ROUNDS (hcpu hb)
      (by rw [rounds_val]; omega) hk blocks)
    intro r hr k hk'
    rw [hr k hk', rounds_val]

/-- FIPS 197 section 5.1 on either backend: `encrypt` runs `CIPHER()` with 14 rounds on one
block. -/
theorem encrypt_spec (e : android.block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (octets : Std.Array Std.U8 16#usize) :
    android.block.Aes256Enc.encrypt e octets ⦃ r => sv r = Aes.cipher (sv octets) 14 W ⦄ := by
  unfold android.block.Aes256Enc.encrypt
  rw [eq_armv8]
  cases hb : e.backend with
  | Armv8 =>
    simp only [isArmv8, ↓reduceIte, bind_ok]
    have hk := he.1
    rw [← rounds_val] at hk
    apply WP.spec_mono (encrypt_one_spec (he.2 hb) e.keys android.block.AES256_ROUNDS
      (by rw [rounds_val]; omega) W hk octets)
    intro r hr
    rw [hr, rounds_val]
  | Portable =>
    simp only [isArmv8, Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with encrypt4_spec e W he _ as ⟨bs, hbs⟩
    step as ⟨o, ho⟩
    step*
    have := hbs 0 (by omega)
    simp only [blocksOf] at this
    rw [ho, ← getElem!_pos, this]
    rfl

end

section
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop
  AesGcm.PolyvalSpec AesGcm.Bitsliced AesGcm.AesKey
open AesGcm.SivCtr (sivBlock le_splice from_le4_val ctrDone_siv)

/-! ## `siv_ctr_with` on the bitsliced lanes -/

/-- Four blocks, one per lane. -/
abbrev Lanes4 := Std.Array (Std.Array Std.U8 16#usize) 4#usize

theorem bs_val : android.block.SIV_BATCH.val = 4 := by unfold android.block.SIV_BATCH; rfl
theorem step_val : android.block.SIV_STEP.val = 4 := by unfold android.block.SIV_STEP; rfl
theorem blen_val : android.block.BLOCK_LEN.val = 16 := by unfold android.block.BLOCK_LEN; rfl

theorem wrapping_add_val (a b : Std.U32) : (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by
  simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]

/-- The four counter blocks of a turn: blocks `4q` to `4q + 3`. -/
theorem fill_spec (initial : Std.Array Std.U8 16#usize) (first n : Std.U32) (q : Nat)
    (hf : first.val = int (rev (blk initial)) % 2 ^ 32) (hn : n.val = 4 * q % 2 ^ 32) :
    android.block.siv_ctr_with_loop0_loop0 first n (Std.Array.repeat 4#usize initial) 0#usize 0#u32 ⦃ r =>
      ∀ k < 4, blk (r.val[k]!) = sivBlock (blk initial) (4 * q + k) ⦄ := by
  unfold android.block.siv_ctr_with_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 4#usize × Std.Usize × Std.U32) => 4 - x.2.1.val)
    (fun x => x.2.1.val ≤ 4 ∧ x.2.2.val = x.2.1.val ∧
      (∀ k < x.2.1.val, blk (x.1.val[k]!) = sivBlock (blk initial) (4 * q + k)) ∧
      ∀ k < 4, x.2.1.val ≤ k → x.1.val[k]! = initial)
  · rintro ⟨t, k, st⟩ ⟨hk, hst, ht, hrest⟩
    simp only at hk hst ht hrest ⊢
    unfold android.block.siv_ctr_with_loop0_loop0.body
    split
    · rename_i hlt
      have hk4 : k.val < 4 := by rw [← bs_val]; scalar_tac
      step as ⟨i, hi⟩
      step as ⟨cnt, hcnt⟩
      step as ⟨a, back, ha, hback⟩
      have hai : a = initial := by rw [ha, ← getElem!_pos]; exact hrest k.val hk4 le_rfl
      subst hai
      step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := 4#usize } (by simp)
        as ⟨s, back1, hs, hsl, hback1⟩
      step as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
        (Std.Array.to_slice a1) (by rw [hsl]; simp [Std.Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
      subst hs2
      step as ⟨k1, hk1⟩
      step as ⟨st1, hst1⟩
      have hcv : cnt.val = (int (rev (blk a)) % 2 ^ 32 + (4 * q + k.val)) % 2 ^ 32 := by
        rw [hcnt, wrapping_add_val, hi, wrapping_add_val, hf, hn, hst]
        omega
      have ha3 := le_splice a cnt _ hcv a1 ha1 back1 hback1
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [hback, set_getElem! _ _ _ _ (by simpa using hk4)]
        split
        · rename_i hjk; rw [hjk, ha3]
        · exact ht j (by omega)
      · intro j hj hj'
        rw [hback, set_getElem!_ne _ _ _ _ (by omega)]
        exact hrest j hj (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < 4 := by have := bs_val; scalar_tac
      intro j hj
      exact ht j (by omega)
  · refine ⟨by simp, by simp, by simp, fun k hk _ => ?_⟩
    rw [Std.Array.repeat_val, getElem!_pos _ _ (by simp; omega)]
    simp
    interval_cases k <;> rfl

/-- The octet loop XORs block `k`'s keystream into the buffer up to `end`. -/
theorem octets_spec (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8)
    (blocks : Lanes4) (q : Nat)
    (hb : ∀ m < 4, blk (blocks.val[m]!) = ciph (ofInt (incN c (4 * q + m))))
    (offset k e : Std.Usize) (hk : k.val < 4) (ho : offset.val = 64 * q + 16 * k.val)
    (he : e.val = min b0.length (offset.val + 16)) (hoe : offset.val < e.val)
    (hd : CtrDone ciph c b0 b offset.val) :
    android.block.siv_ctr_with_loop0_loop1_loop0 b offset blocks k e 0#usize ⦃ r =>
      CtrDone ciph c b0 r e.val ⦄ := by
  unfold android.block.siv_ctr_with_loop0_loop1_loop0
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => e.val - offset.val - x.2.val)
    (fun x => offset.val + x.2.val ≤ e.val ∧ CtrDone ciph c b0 x.1 (offset.val + x.2.val))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold android.block.siv_ctr_with_loop0_loop1_loop0.body
    have htl : t.length = b0.length := ht.1
    have htlv : t.val.length = b0.val.length := by simpa [Slice.length] using htl
    step as ⟨i1, hi1⟩
    split
    · rename_i hc
      have hc' : i1.val < e.val := by scalar_tac
      have hi16 : i.val < 16 := by omega
      step as ⟨a, ha⟩
      step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      step as ⟨t1, ht1⟩
      step as ⟨i2, hi2⟩
      have hb0 : b0.length = b0.val.length := rfl
      have hlv : i1.val < t.val.length := by omega
      refine ⟨by omega, ⟨by rw [ht1]; simpa using htl, ?_, ?_⟩, by omega⟩
      · intro j hj
        rw [ht1, Slice.set_val_eq]
        by_cases hj1 : j = i1.val
        · subst hj1
          rw [List.set_getElem!_eq _ _ _ _ ⟨hlv, rfl⟩]
          have h2 := ht.2.2 i1.val (by omega)
          rw [hx, ← getElem!_pos, h2]
          unfold ksByte
          have hv : ∀ v : Block, v[i1.val % 16]'(by omega) = v[i.val]'hi16 :=
            fun v => by congr 1; omega
          rw [hv, show i1.val / 16 = 4 * q + k.val by omega, ← hb k.val hk, blk_getElem _ _ hi16,
            hp, ha, getElem!_pos blocks.val k.val (by simp; try omega)]
          try rfl
        · rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
          exact ht.2.1 j (by omega)
      · intro j hj
        rw [ht1, Slice.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
        exact ht.2.2 j (by omega)
    · rename_i hc
      simp only [WP.spec_ok]
      rw [show e.val = offset.val + i.val by scalar_tac]
      exact ht
  · exact ⟨by simpa using hoe.le, by simpa using hd⟩

/-- The block loop XORs the four blocks' keystream into the buffer, up to its end. -/
theorem blocks_spec (ciph : Block → Block) (c : Nat) (b0 : Slice Std.U8) (len : Std.Usize)
    (hlen : len.val = b0.length) (hroom : b0.length + 16 ≤ Usize.max)
    (blocks : Lanes4) (q : Nat)
    (hb : ∀ m < 4, blk (blocks.val[m]!) = ciph (ofInt (incN c (4 * q + m))))
    (b : Slice Std.U8) (offset : Std.Usize) (ho : offset.val = min (64 * q) len.val)
    (hd : CtrDone ciph c b0 b offset.val) :
    android.block.siv_ctr_with_loop0_loop1 b len offset blocks 0#usize ⦃ r =>
      r.2.val = min (64 * q + 64) len.val ∧ CtrDone ciph c b0 r.1 r.2.val ⦄ := by
  unfold android.block.siv_ctr_with_loop0_loop1
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧ x.2.1.val = min (64 * q + 16 * x.2.2.val) len.val ∧
      CtrDone ciph c b0 x.1 x.2.1.val)
  · rintro ⟨t, o, k⟩ ⟨hk, ho', ht⟩
    simp only at hk ho' ht ⊢
    unfold android.block.siv_ctr_with_loop0_loop1.body
    split
    · rename_i hk4
      have hk4' : k.val < 4 := by rw [← bs_val]; scalar_tac
      split
      · rename_i hol
        have hol' : o.val < len.val := by scalar_tac
        have hb16 := blen_val
        step as ⟨i, hi⟩
        try simp only [lift, bind_ok]
        have hev : (core.cmp.impls.OrdUsize.min len i).val = min b0.length (o.val + 16) := by
          simp only [core.cmp.impls.OrdUsize.min]
          split <;> scalar_tac
        step with octets_spec ciph c b0 t blocks q hb o k _ hk4' (by omega) hev
          (by rw [hev]; try omega) ht as ⟨t1, ht1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, by rw [hev, hk1]; try omega, ht1, by omega⟩
      · simp only [WP.spec_ok]
        have : o.val = len.val := by scalar_tac
        exact ⟨by omega, ht⟩
    · simp only [WP.spec_ok]
      have : k.val = 4 := by
        have : ¬ k.val < android.block.SIV_BATCH.val := by scalar_tac
        rw [bs_val] at this; omega
      rw [this] at ho'
      exact ⟨ho', ht⟩
  · exact ⟨by simp, by simpa using ho, hd⟩

/-- RFC 8452 section 4's `AES_CTR` through four bitsliced lanes: `siv_ctr_with(initial, buffer,
Sliced(keys))` XORs octet `j` of the buffer with octet `j mod 16` of `CIPHER()` of counter block
`j / 16`. -/
theorem siv_ctr_with_spec (W : _root_.Array Aes.Word)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (hk : KeysHold sliced W 14)
    (initial : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    android.block.siv_ctr_with initial buffer (android.block.Lanes.Sliced sliced) ⦃ r =>
      CtrDone (fun B => Aes.cipher (rev B) 14 W) (int (rev (blk initial))) buffer r
        buffer.length ⦄ := by
  unfold android.block.siv_ctr_with
  simp only
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  simp only [lift, bind_ok]
  have hf := from_le4_val initial i0 i1 i2 i3 (by rw [h0, getElem!_pos]) (by rw [h1, getElem!_pos])
    (by rw [h2, getElem!_pos]) (by rw [h3, getElem!_pos])
  generalize core.num.U32.from_le_bytes (Std.Array.make 4#usize [i0, i1, i2, i3]) = first at hf
  have hl : (Slice.len buffer).val = buffer.length := by simp
  generalize Slice.len buffer = len at hl
  unfold android.block.siv_ctr_with_loop0
  have hmax : buffer.length ≤ Usize.max := buffer.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => ∃ q : Nat, x.2.2.val = 4 * q % 2 ^ 32 ∧ x.2.1.val = min (64 * q) len.val ∧
      CtrDone (fun B => Aes.cipher (rev B) 14 W) (int (rev (blk initial))) buffer x.1 x.2.1.val)
  · rintro ⟨t, o, n⟩ ⟨q, hn, ho, ht⟩
    simp only at hn ho ht ⊢
    unfold android.block.siv_ctr_with_loop0.body
    split
    · rename_i hol
      have hol' : o.val < len.val := by scalar_tac
      step with fill_spec initial first n q hf hn as ⟨bl, hbl⟩
      unfold android.block.Lanes.encrypt4
      simp only
      step with encrypt4_sliced_spec sliced W hk bl as ⟨bl2, hbl2⟩
      have hbb : ∀ m < 4, blk (bl2.val[m]!) =
          (fun B => Aes.cipher (rev B) 14 W) (ofInt (incN (int (rev (blk initial))) (4 * q + m))) := by
        intro m hm
        have := hbl2 m hm
        simp only [Bitsliced.blocksOf] at this
        show sv _ = _
        rw [this]
        show Aes.cipher (blk _) 14 W = _
        rw [hbl m hm, sivBlock]
      step with blocks_spec _ _ buffer len hl hroom bl2 q hbb t o ho ht as ⟨t1, o1, ho1, ht1⟩
      step*
      have hn1 : n1.val = (n.val + 4) % 2 ^ 32 := by
        rw [n1_post, wrapping_add_val, step_val]
      refine ⟨⟨q + 1, by rw [hn1, hn]; omega, by rw [ho1]; ring_nf, ht1⟩, by omega⟩
    · simp only [WP.spec_ok]
      have : o.val = len.val := by
        have : ¬ o.val < len.val := by scalar_tac
        omega
      rw [← hl, ← this]; exact ht
  · exact ⟨0, by simp, by simp, by simp [CtrDone]⟩

end

section
open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop AesGcm.PolyvalSpec AesGcm.Armv8
open AesGcm.SivCtr (sivBlock ctrDone_siv)
open AesGcm.SivArmv8 (sivCiph)

/-! ## `Aes256Enc::siv_ctr` -/

/-- RFC 8452 section 4's `AES_CTR` on either backend: `siv_ctr(initial, buffer)` leaves
`AES_CTR(key, initial, buffer)` in the buffer. -/
theorem siv_ctr_spec (e : android.block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (initial : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    android.block.Aes256Enc.siv_ctr e initial buffer ⦃ r =>
      bytesOf r.val = GcmSiv.ctr (fun B => Aes.cipher B 14 W) (blk initial) (bytesOf buffer.val) ⦄ := by
  obtain ⟨hk, hcpu⟩ := he
  unfold android.block.Aes256Enc.siv_ctr
  cases hb : e.backend with
  | Portable =>
    simp only
    step with sliced_keys_spec e.keys W hk as ⟨s, hs⟩
    step with siv_ctr_with_spec W s hs initial buffer hroom as ⟨r, hr⟩
    step*
    exact ctrDone_siv (fun B => Aes.cipher B 14 W) (blk initial) buffer r hr
  | Armv8 =>
    simp only
    rw [← rounds_val] at hk
    apply WP.spec_mono (SivArmv8.siv_ctr_armv8_spec (hcpu hb) e.keys android.block.AES256_ROUNDS
      (by rw [rounds_val]; omega) W hk initial buffer)
    intro r hr
    rw [rounds_val] at hr
    exact ctrDone_siv (fun B => Aes.cipher B 14 W) (blk initial) buffer r hr

end

end AesGcm.SivAndroid
