import AesGcm.Proofs.SivArmv8
import AesGcm.Proofs.SivHash
import AesGcm.Proofs.CgoX86

/-!
# `Aes256Enc`, RFC 8452's counter mode and POLYVAL's segments on x86_64

The x86_64 extraction's `Aes256Enc` (`src/block.rs` for `x86_64-apple-darwin`) has the AES-NI
backend and the bitsliced one: `new` expands a 32-octet key with FIPS 197's Algorithm 2 on the
backend the CPU has (`new_spec`), `encrypt4` and `encrypt` run `CIPHER()` with 14 rounds
(`encrypt4_spec`, `encrypt_spec`), and `siv_ctr` is RFC 8452 section 4's `AES_CTR` through four
lanes of either backend (`siv_ctr_spec`). Its `Uhf` has the GHASH form, and `hash_segments` is RFC
8452 section 3's `POLYVAL` over the padded segments (`hash_segments_spec`). The proofs are the
host's (`SivBlock`, `SivCtr`, `SivHash`) for this extraction's names.

The AES-NI path rests on the named externals of `AesGcm/X86/FunsExternal.lean`: the feature check
`cpuHasAesNi` and lean/x86-64's models of `AESENC`, `AESENCLAST` and the SSE moves. The GHASH form
rests on `cpuHasPclmulqdq` and the `PCLMULQDQ` model when it picks CLMUL. The bitsliced path rests
on none.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.SivX86

/-! ## Keys -/

theorem mrk_val : x86.aes.MAX_ROUND_KEYS.val = 15 := by unfold x86.aes.MAX_ROUND_KEYS; rfl

theorem rounds_val : x86.block.AES256_ROUNDS.val = 14 := by
  unfold x86.block.AES256_ROUNDS; rfl

@[step] theorem wipe_u64s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U64 M) N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U64 M, ∃ r, (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => AesGcm.X86.array_wipe_eq _ (fun _ => 0#u64) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := AesGcm.X86.array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

section
open Aead.Spec AesGcm.Bitsliced AesGcm.AesKey AesGcm.CtrHost
open AesGcm.Armv8 (KeysOk)

/-- `e` holds the round keys of AES-256's schedule `W`, and its AES-NI backend runs only on a CPU
that has the instructions. -/
def Keyed (e : x86.block.Aes256Enc) (W : _root_.Array Aes.Word) : Prop :=
  KeysOk e.keys W 14 ∧ (e.backend = .AesNi → x86.cpuHasAesNi = true)

/-- `keyed(key, backend)` expands a 32-octet key with Algorithm 2. -/
theorem keyed_spec (key : Std.Array Std.U8 32#usize) (b : x86.aes.Backend)
    (hb : b = .AesNi → x86.cpuHasAesNi = true) :
    x86.block.Aes256Enc.keyed key b ⦃ e => e.backend = b ∧ Keyed e (SivBlock.W256 key) ⦄ := by
  unfold x86.block.Aes256Enc.keyed
  have hl : (Std.Array.to_slice key).length = 32 := by simp [Std.Array.to_slice, Slice.length]
  simp only [lift, bind_ok]
  step with key_expansion_spec (Std.Array.to_slice key) (by omega) as ⟨w, nk, nr, hp, hw⟩
  have e : nk = 8 ∧ nr = 14 := by rw [hl] at hp; unfold Params at hp; omega
  obtain ⟨rfl, rfl⟩ := e
  step with round_keys_spec w as ⟨keys, hk⟩
  step*
  refine ⟨fun i hi => ?_, hb⟩
  rw [sv_roundKey w keys _ 14 (by omega) hw hk i hi, SivBlock.W256, keyBytes256]

/-- `Aes256Enc::new(key)` expands a 32-octet key with Algorithm 2 on the backend the CPU has. -/
theorem new_spec (key : Std.Array Std.U8 32#usize) :
    x86.block.Aes256Enc.new key ⦃ e => Keyed e (SivBlock.W256 key) ⦄ := by
  unfold x86.block.Aes256Enc.new
  step with AesGcm.X86.aes_detect_spec as ⟨b, hb⟩
  apply WP.spec_mono (keyed_spec key b hb)
  exact fun e he => he.2

/-! ## The bitsliced lanes -/

theorem sliced_keys_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W 14)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (i : Std.Usize) (hi : i.val ≤ 15)
    (hs : ∀ i' < i.val, Holds (sliced.val[i']!) (fun _ => roundKey W i')) :
    x86.block.sliced_keys_loop keys sliced i ⦃ r => KeysHold r W 14 ⦄ := by
  unfold x86.block.sliced_keys_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U64 8#usize) 15#usize × Std.Usize) => 15 - x.2.val)
    (fun x => x.2.val ≤ 15 ∧ ∀ i' < x.2.val, Holds (x.1.val[i']!) (fun _ => roundKey W i'))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold x86.block.sliced_keys_loop.body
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
    x86.block.sliced_keys keys ⦃ r => KeysHold r W 14 ⦄ := by
  unfold x86.block.sliced_keys
  exact sliced_keys_loop_spec keys W hk _ 0#usize (by simp) (by simp)

/-- `encrypt4_sliced` runs `CIPHER()` with 14 rounds on each of four blocks. -/
theorem encrypt4_sliced_spec (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysHold sliced W 14)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.block.encrypt4_sliced sliced blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  unfold x86.block.encrypt4_sliced
  step with pack_spec blocks as ⟨q, hq⟩
  rw [← rounds_val] at hk
  step with encrypt_spec sliced W x86.block.AES256_ROUNDS (by rw [rounds_val]; omega) hk q _ hq
    as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨r, hr⟩
  step*
  intro k hk
  rw [hr k hk, rounds_val]

/-! ## `encrypt4` and `encrypt` -/

/-- `aes::x86::encrypt4` with AES-256's round keys, on a CPU with AES-NI. -/
theorem aesni_encrypt4_spec (hcpu : x86.cpuHasAesNi = true)
    (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W 14) (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.aes.x86.encrypt4 keys x86.block.AES256_ROUNDS blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  simp only [x86.aes.x86.encrypt4, x86.aes.x86.available, hcpu, bind_ok, massert, ↓reduceIte]
  rw [← rounds_val] at hk
  have := AesGcm.X86.encrypt4_aesni_spec keys W x86.block.AES256_ROUNDS
    (by rw [rounds_val]; omega) hk blocks
  rw [rounds_val] at this
  exact this

/-- FIPS 197 section 5.1 on either backend: `encrypt4` runs `CIPHER()` with 14 rounds on each of
four blocks. -/
theorem encrypt4_spec (e : x86.block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.block.Aes256Enc.encrypt4 e blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  obtain ⟨hk, hcpu⟩ := he
  unfold x86.block.Aes256Enc.encrypt4
  cases hb : e.backend with
  | Portable =>
    simp only
    step with sliced_keys_spec e.keys W hk as ⟨s, hs⟩
    step with encrypt4_sliced_spec s W hs blocks as ⟨r, hr⟩
    step*
  | AesNi =>
    simp only
    exact aesni_encrypt4_spec (hcpu hb) e.keys W hk blocks

/-- FIPS 197 section 5.1 on either backend: `encrypt` runs `CIPHER()` with 14 rounds on one
block. -/
theorem encrypt_spec (e : x86.block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (octets : Std.Array Std.U8 16#usize) :
    x86.block.Aes256Enc.encrypt e octets ⦃ r => sv r = Aes.cipher (sv octets) 14 W ⦄ := by
  unfold x86.block.Aes256Enc.encrypt
  step with encrypt4_spec e W he _ as ⟨bs, hbs⟩
  step as ⟨o, ho⟩
  step*
  have := hbs 0 (by omega)
  simp only [blocksOf] at this
  rw [ho, ← getElem!_pos, this]
  rfl

/-- The keys of four lanes: AES-256's schedule `W`, bitsliced or as blocks on a CPU with AES-NI. -/
def LanesOk (l : x86.block.Lanes) (W : _root_.Array Aes.Word) : Prop :=
  match l with
  | .Sliced s => KeysHold s W 14
  | .AesNi keys => KeysOk keys W 14 ∧ x86.cpuHasAesNi = true

/-- `Lanes::encrypt4` runs `CIPHER()` with 14 rounds on each of four blocks. -/
theorem lanes_encrypt4_spec (l : x86.block.Lanes) (W : _root_.Array Aes.Word) (hl : LanesOk l W)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.block.Lanes.encrypt4 l blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  unfold x86.block.Lanes.encrypt4
  cases l with
  | Sliced s => exact encrypt4_sliced_spec s W hl blocks
  | AesNi keys => exact aesni_encrypt4_spec hl.2 keys W hl.1 blocks

end

section
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop
  AesGcm.PolyvalSpec AesGcm.Bitsliced AesGcm.AesKey
open AesGcm.SivCtr (sivBlock le_splice from_le4_val ctrDone_siv)

/-! ## `siv_ctr_with` on the bitsliced lanes -/

/-- Four blocks, one per lane. -/
abbrev Lanes4 := Std.Array (Std.Array Std.U8 16#usize) 4#usize

theorem bs_val : x86.block.SIV_BATCH.val = 4 := by unfold x86.block.SIV_BATCH; rfl
theorem step_val : x86.block.SIV_STEP.val = 4 := by unfold x86.block.SIV_STEP; rfl
theorem blen_val : x86.block.BLOCK_LEN.val = 16 := by unfold x86.block.BLOCK_LEN; rfl

theorem wrapping_add_val (a b : Std.U32) : (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by
  simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]

/-- The four counter blocks of a turn: blocks `4q` to `4q + 3`. -/
theorem fill_spec (initial : Std.Array Std.U8 16#usize) (first n : Std.U32) (q : Nat)
    (hf : first.val = int (rev (blk initial)) % 2 ^ 32) (hn : n.val = 4 * q % 2 ^ 32) :
    x86.block.siv_ctr_with_loop0_loop0 first n (Std.Array.repeat 4#usize initial) 0#usize 0#u32 ⦃ r =>
      ∀ k < 4, blk (r.val[k]!) = sivBlock (blk initial) (4 * q + k) ⦄ := by
  unfold x86.block.siv_ctr_with_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 4#usize × Std.Usize × Std.U32) => 4 - x.2.1.val)
    (fun x => x.2.1.val ≤ 4 ∧ x.2.2.val = x.2.1.val ∧
      (∀ k < x.2.1.val, blk (x.1.val[k]!) = sivBlock (blk initial) (4 * q + k)) ∧
      ∀ k < 4, x.2.1.val ≤ k → x.1.val[k]! = initial)
  · rintro ⟨t, k, st⟩ ⟨hk, hst, ht, hrest⟩
    simp only at hk hst ht hrest ⊢
    unfold x86.block.siv_ctr_with_loop0_loop0.body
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
    x86.block.siv_ctr_with_loop0_loop1_loop0 b offset blocks k e 0#usize ⦃ r =>
      CtrDone ciph c b0 r e.val ⦄ := by
  unfold x86.block.siv_ctr_with_loop0_loop1_loop0
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => e.val - offset.val - x.2.val)
    (fun x => offset.val + x.2.val ≤ e.val ∧ CtrDone ciph c b0 x.1 (offset.val + x.2.val))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold x86.block.siv_ctr_with_loop0_loop1_loop0.body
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
    x86.block.siv_ctr_with_loop0_loop1 b len offset blocks 0#usize ⦃ r =>
      r.2.val = min (64 * q + 64) len.val ∧ CtrDone ciph c b0 r.1 r.2.val ⦄ := by
  unfold x86.block.siv_ctr_with_loop0_loop1
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧ x.2.1.val = min (64 * q + 16 * x.2.2.val) len.val ∧
      CtrDone ciph c b0 x.1 x.2.1.val)
  · rintro ⟨t, o, k⟩ ⟨hk, ho', ht⟩
    simp only at hk ho' ht ⊢
    unfold x86.block.siv_ctr_with_loop0_loop1.body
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
        have : ¬ k.val < x86.block.SIV_BATCH.val := by scalar_tac
        rw [bs_val] at this; omega
      rw [this] at ho'
      exact ⟨ho', ht⟩
  · exact ⟨by simp, by simpa using ho, hd⟩

/-- RFC 8452 section 4's `AES_CTR` through four lanes: `siv_ctr_with(initial, buffer, lanes)` XORs octet `j` of the buffer with octet `j mod 16` of `CIPHER()` of counter block
`j / 16`. -/
theorem siv_ctr_with_spec (W : _root_.Array Aes.Word)
    (lanes : x86.block.Lanes) (hk : LanesOk lanes W)
    (initial : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    x86.block.siv_ctr_with initial buffer lanes ⦃ r =>
      CtrDone (fun B => Aes.cipher (rev B) 14 W) (int (rev (blk initial))) buffer r
        buffer.length ⦄ := by
  unfold x86.block.siv_ctr_with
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
  unfold x86.block.siv_ctr_with_loop0
  have hmax : buffer.length ≤ Usize.max := buffer.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => ∃ q : Nat, x.2.2.val = 4 * q % 2 ^ 32 ∧ x.2.1.val = min (64 * q) len.val ∧
      CtrDone (fun B => Aes.cipher (rev B) 14 W) (int (rev (blk initial))) buffer x.1 x.2.1.val)
  · rintro ⟨t, o, n⟩ ⟨q, hn, ho, ht⟩
    simp only at hn ho ht ⊢
    unfold x86.block.siv_ctr_with_loop0.body
    split
    · rename_i hol
      have hol' : o.val < len.val := by scalar_tac
      step with fill_spec initial first n q hf hn as ⟨bl, hbl⟩
      step with lanes_encrypt4_spec lanes W hk bl as ⟨bl2, hbl2⟩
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

/-! ## `Aes256Enc::siv_ctr` -/

/-- RFC 8452 section 4's `AES_CTR` on either backend: `siv_ctr(initial, buffer)` leaves
`AES_CTR(key, initial, buffer)` in the buffer. -/
theorem siv_ctr_spec (e : x86.block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (initial : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    x86.block.Aes256Enc.siv_ctr e initial buffer ⦃ r =>
      bytesOf r.val = GcmSiv.ctr (fun B => Aes.cipher B 14 W) (blk initial) (bytesOf buffer.val) ⦄ := by
  obtain ⟨hk, hcpu⟩ := he
  unfold x86.block.Aes256Enc.siv_ctr
  cases hb : e.backend with
  | Portable =>
    simp only
    step with sliced_keys_spec e.keys W hk as ⟨s, hs⟩
    step with siv_ctr_with_spec W (.Sliced s) hs initial buffer hroom as ⟨r, hr⟩
    step*
    exact ctrDone_siv (fun B => Aes.cipher B 14 W) (blk initial) buffer r hr
  | AesNi =>
    simp only
    apply WP.spec_mono (siv_ctr_with_spec W (.AesNi e.keys) ⟨hk, hcpu hb⟩ initial buffer hroom)
    intro r hr
    exact ctrDone_siv (fun B => Aes.cipher B 14 W) (blk initial) buffer r hr

end

section
open aead_ciphers (ld1Octets st1Octets st1Into)
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.PolyvalSpec AesGcm.PolyvalGhash
open AesGcm.Cgo.X86 (MulBy reversed_block_spec blocks_loop_spec digest_spec)

/-! ## The GHASH form -/

/-- The blocks of `data` padded with zeros, reversed, through GHASH's step from `Y`. -/
theorem reversed_padded_spec (g : x86.ghash.Ghash) (H Y : Block) (hk : MulBy g.key H)
    (hy : g.y.val = int Y) (data : Slice Std.U8) :
    x86.polyval.reversed_padded g data ⦃ g' => g'.key = g.key ∧
      g'.y.val = int (((padBlocks (u8s data.val)).map rev).foldl (gstep H) Y) ⦄ := by
  unfold x86.polyval.reversed_padded
  have hul : (u8s data.val).length = data.length := by simp [u8s]
  have hbl : (chunksOf 16#usize data).val.map (fun b => rev (blk b)) =
      ((List.range (data.length / 16)).map (chunk (u8s data.val))).map rev := by
    rw [← chunks_blk, List.map_map]
    rfl
  have hpad := padBlocks_split (u8s data.val)
  rw [hul] at hpad
  step with as_chunks_spec data as ⟨blocks, part, hb, hp⟩
  subst hb hp
  have hloop : x86.polyval.reversed_padded_loop g.key g.y (chunksOf 16#usize data) 0#usize ⦃ p =>
      p.1 = g.key ∧ p.2.val = int ((chunksOf 16#usize data).val.foldl (rstep H) Y) ⦄ := by
    unfold x86.polyval.reversed_padded_loop
    exact blocks_loop_spec g.key H Y hk (chunksOf 16#usize data)
      (fun s k y i => x86.polyval.reversed_padded_loop.body s k y i) (fun k y i => rfl) g.y 0#usize
      (by simp) (by simpa using hy)
  step with hloop as ⟨k1, y1, hk1, hy1⟩
  subst hk1
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i hemp
    have hz : data.length % 16 = 0 := by
      rw [← chunksRest_len]
      simpa [Slice.length] using hemp
    simp only [WP.spec_ok, true_and]
    rw [hy1, fold_rstep, hpad, hz]
    simp only [↓reduceIte, List.append_nil]
    rw [hbl]
  · rename_i hne
    have hz : data.length % 16 ≠ 0 := by
      intro h0
      apply hne
      have : (chunksRest 16#usize data).val.length = 0 := by rw [chunksRest_len, h0]
      simpa [Slice.length] using this
    have hpl : (Slice.len (chunksRest 16#usize data)).val ≤ 16 := by
      simp only [Slice.len_val]
      show (chunksRest 16#usize data).val.length ≤ 16
      rw [chunksRest_len]; omega
    step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := Slice.len (chunksRest 16#usize data) } hpl as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
      (chunksRest 16#usize data) (by rw [hsl]; simp) as ⟨s1, hs1⟩
    have hlast : blk (back s1) = chunk (u8s data.val) (data.length / 16) := by
      apply last_blk data (back s1)
      rw [hback, hs1]
      rfl
    step with reversed_block_spec { key := g.key, y := y1 } H _ hk hy1 (back s1) as ⟨g2, hgk, hgy⟩
    step*
    refine ⟨hgk, ?_⟩
    rw [hgy, rstep, hlast, fold_rstep, hpad]
    simp only [hz, ↓reduceIte, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    rw [hbl]

/-- `ghash_segments(key, aad, text, last)` on a key that multiplies by `H`: `ByteReverse` of GHASH
over the reversed blocks of the padded additional data, the padded text and `last`. -/
theorem ghash_segments_spec (k : x86.ghash.Key) (H : Block) (hk : MulBy k H) (aad text : Slice Std.U8)
    (last : Std.Array Std.U8 16#usize) :
    x86.polyval.ghash_segments k aad text last ⦃ out =>
      blk out = rev (ghashBlocks H ((padBlocks (u8s aad.val) ++ padBlocks (u8s text.val) ++
        [blk last]).map rev)) ⦄ := by
  unfold x86.polyval.ghash_segments
  step with Cgo.X86.ghash_new_spec k as ⟨g0, hg0k, hg0y⟩
  have hk0 : MulBy g0.key H := hg0k ▸ hk
  step with reversed_padded_spec g0 H _ hk0 hg0y aad as ⟨g1, hg1k, hg1y⟩
  step with reversed_padded_spec g1 H _ (hg1k ▸ hk0) hg1y text as ⟨g2, hg2k, hg2y⟩
  step with reversed_block_spec g2 H _ (hg2k ▸ hg1k ▸ hk0) hg2y last as ⟨g3, hg3k, hg3y⟩
  obtain ⟨k3, y3⟩ := g3
  apply WP.spec_mono (digest_spec k3 y3)
  intro out hout
  rw [hout]
  simp only at hg3y
  rw [hg3y, ofInt_int, rstep, ghashBlocks_eq]
  simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]

/-! ## `Uhf::hash_segments` -/

/-- RFC 8452 section 3: `hash_segments(aad, text, last)` is `POLYVAL(H, X_1, ..., X_n)` over the
additional data padded with zeros, the text padded with zeros, and `last`. -/
theorem hash_segments_spec {N : Std.Usize} (u : x86.polyval.Uhf N) (H : Vector UInt8 16)
    (hu : Cgo.X86.PolyvalKeyed u H) (aad text : Slice Std.U8) (last : Std.Array Std.U8 16#usize) :
    x86.polyval.Uhf.hash_segments u aad text last ⦃ out =>
      blk out = Polyval.polyval H (Polyval.padBlocks (bytesOf aad.val) ++
        Polyval.padBlocks (bytesOf text.val) ++ [blk last]) ⦄ := by
  obtain ⟨key, b, rfl, hk, hb⟩ := hu
  unfold x86.polyval.Uhf.hash_segments
  simp only
  step with AesGcm.X86.key_new_spec key b hb as ⟨k, hkh⟩
  step with ghash_segments_spec k (blk key) hkh aad text last as ⟨out, hout⟩
  rw [hout, polyval_eq_ghash, ← hk, PolyvalPmull.padBlocks_bytesOf,
    PolyvalPmull.padBlocks_bytesOf]

end

end AesGcm.SivX86
