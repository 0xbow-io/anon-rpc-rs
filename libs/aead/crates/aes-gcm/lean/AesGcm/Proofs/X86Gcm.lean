import AesGcm.Proofs.GcmAead
import AesGcm.Proofs.X86Aes
import AesGcm.Proofs.X86Ghash

/-!
# AES-GCM on x86_64 against SP 800-38D

The x86_64 extraction's `Gcm` (`src/gcm.rs`) runs counter mode through `encrypt4` and the tag
through `ghash::Key`, each portable or on AES-NI and `PCLMULQDQ`. `Gcm::seal` and `Gcm::open`
compute `GCM-AE_K` and `GCM-AD_K` for a 96-bit IV and a 128-bit tag on every mix of the two
(`seal_spec`, `open_spec`), and so do the ciphers that `Aes128Gcm::new` and `Aes256Gcm::new` build
on the backends the CPU has (`aes128_seal`, `aes128_open`, `aes256_seal`, `aes256_open`). The
functions whose types both extractions share are equal, so the host's proofs cover them.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.X86

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmXor AesGcm.GcmCtrLoop AesGcm.GcmGctr AesGcm.AesKey

/-! ## Counter mode -/

/-- The loop over a batch's blocks is the host extraction's. -/
theorem ctr_inner_eq : x86.gcm.Gcm.ctr_loop0_loop0 = gcm.Gcm.ctr_loop0_loop0 := by
  with_unfolding_all rfl

/-- SP 800-38D section 6.5: with a cipher running `CIPH_K`, `Gcm::ctr(icb, buffer)` XORs
octet `j` of the buffer with octet `j mod 16` of `CIPH_K(inc_32^(j/16)(ICB))`. -/
theorem ctr_spec (g : x86.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hc : AesHolds g.aes nr W)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (icb : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    x86.gcm.Gcm.ctr g icb buffer ⦃ r =>
      CtrDone (fun B => Aes.cipher B nr W) (int (blk icb)) buffer r buffer.length ⦄ := by
  unfold x86.gcm.Gcm.ctr x86.gcm.Gcm.ctr_loop0
  have hl : (Slice.len buffer).val = buffer.length := by simp
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => buffer.length - x.2.1.val)
    (fun x => ∃ q : Nat, x.2.2.val = 4 * q % 2 ^ 32 ∧ x.2.1.val = min (64 * q) buffer.length ∧
      CtrDone (fun B => Aes.cipher B nr W) (int (blk icb)) buffer x.1 x.2.1.val)
  · rintro ⟨t, o, n⟩ ⟨q, hn, ho, ht⟩
    simp only at hn ho ht ⊢
    unfold x86.gcm.Gcm.ctr_loop0.body
    rw [ctr_inner_eq]
    split
    · rename_i hol
      have hol' : o.val < buffer.length := by rw [← hl]; scalar_tac
      step with counter_k icb n q 0 hn n (by simp) as ⟨a, ha⟩
      step as ⟨i, hi⟩
      step with counter_k icb n q 1 hn i (by rw [hi]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits])
        as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      step with counter_k icb n q 2 hn i1 (by rw [hi1]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits])
        as ⟨a2, ha2⟩
      step as ⟨i2, hi2⟩
      step with counter_k icb n q 3 hn i2 (by rw [hi2]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits])
        as ⟨a3, ha3⟩
      step with encrypt4_spec g.aes nr W hc hnr (Std.Array.make 4#usize [a, a1, a2, a3])
        as ⟨bl, hbl⟩
      have hsv : ∀ x, AesGcm.Bitsliced.sv x = blk x := fun _ => rfl
      have hbb : ∀ m < 4, blk (bl.val[m]!) =
          (fun B => Aes.cipher B nr W) (ofInt (incN (int (blk icb)) (4 * q + m))) := by
        intro m hm
        have := hbl m hm
        simp only [AesGcm.Bitsliced.blocksOf, hsv] at this
        rw [this]
        interval_cases m
        · rw [← ha]; rfl
        · rw [← ha1]; rfl
        · rw [← ha2]; rfl
        · rw [← ha3]; rfl
      step with inner_spec (fun B => Aes.cipher B nr W) (int (blk icb)) buffer (Slice.len buffer) bl
        hl q hbb t o 0#usize (by simp)
        (by have := ho; simp only [Slice.length] at this; simpa using this) ht as ⟨t1, o1, ho1, ht1⟩
      · step*
        have hn1 : n1.val = (n.val + 4) % 2 ^ 32 := by
          rw [n1_post]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
        rw [hl] at ho1
        refine ⟨⟨q + 1, by rw [hn1, hn]; omega, by rw [ho1]; ring_nf, ht1⟩, by omega⟩
    · simp only [WP.spec_ok]
      have : o.val = buffer.length := by
        have : ¬ o.val < (Slice.len buffer).val := by scalar_tac
        omega
      rw [← this]; exact ht
  · exact ⟨0, by simp, by simp, by simp [CtrDone]⟩

/-- SP 800-38D sections 7.1 steps 3 and 6, on either backend: `Gcm::gctr(J0, buffer)` returns
`CIPH_K(J0)` and `GCTR_K(inc_32(J0), buffer)`. -/
theorem gctr_spec (g : x86.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds g.aes nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (j0 : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    x86.gcm.Gcm.gctr g j0 buffer ⦃ p => blk p.1 = Aes.cipher (blk j0) nr W ∧
      bytesOf p.2.val = gctr (fun B => Aes.cipher B nr W) (inc32 (blk j0)) (bytesOf buffer.val) ⦄ := by
  unfold x86.gcm.Gcm.gctr x86.aes.Aes.gctr
  simp only [bind_ok]
  step with counter_block_spec j0 1#u32 as ⟨a, ha⟩
  step with ctr_spec g nr W hc hnr a buffer as ⟨b, hb⟩
  step with encrypt1_spec g.aes nr W hc hnr j0 as ⟨p, hp⟩
  step
  refine ⟨hp, ?_⟩
  rw [GcmSeal.ctrDone_gctr _ (blk a) buffer b hb, ha, ← inc32_eq]

/-! ## The tag -/

open AesGcm.GcmTag hiding tag_spec

/-- `lengths(a, c)` (`src/gcm.rs`) is `[8a]_64 || [8c]_64`. -/
theorem gcm_lengths_spec (na nc : Std.Usize) (hA : na.val < 2 ^ 61) (hC : nc.val < 2 ^ 61) :
    x86.gcm.lengths na nc ⦃ l => u8s l.val =
      (numToBeBytes (8 * na.val) 8 ++ numToBeBytes (8 * nc.val) 8).data.toList ⦄ := by
  unfold x86.gcm.lengths
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
    { «end» := 8#usize } (by simp) as ⟨s, back, hs, hsl, hback⟩
  step*
  have hl : ∀ k < 16, (index_mut_back1 s5).val[k]! = if k < 8 then a.val[k]! else a1.val[k - 8]! := by
    intro k hk
    rw [s3_post2, s5_post, s4_post]
    have hb : (back s2).val.length = 16 := by simp
    split
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hback, s2_post, s1_post,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by simp; omega⟩]
      simp [Std.Array.to_slice]
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by omega⟩]
      simp [Std.Array.to_slice]
  have hn8 : ∀ n, (numToBeBytes n 8).data.toList.length = 8 := by simp [numToBeBytes]
  rw [ByteArray.data_append, Array.toList_append]
  apply List.ext_getElem
  · simp [u8s, numToBeBytes]
  · intro k h1 h2
    have hk : k < 16 := by simpa [u8s] using h1
    apply UInt8.toNat_inj.mp
    simp only [u8s, List.getElem_map]
    rw [← getElem!_pos, hl k hk]
    split
    · rw [List.getElem_append_left (by rw [hn8]; omega), numToBe_byte _ _ (by omega),
        be8_byte i1 a a_post k (by omega), i1_post, i_post]
      simp
    · rw [List.getElem_append_right (by rw [hn8]; omega), numToBe_byte _ _ (by rw [hn8]; omega),
        be8_byte i3 a1 a1_post (k - 8) (by omega), i3_post, i2_post, hn8]
      simp

theorem tag_spec (g : x86.gcm.Gcm) (H : Block) (hk : KeyHolds g.hash H)
    (pad : Std.Array Std.U8 16#usize) (aad ct : Slice Std.U8) (hA : aad.length < 2 ^ 61)
    (hC : ct.length < 2 ^ 61) :
    x86.gcm.Gcm.tag g pad aad ct ⦃ tag => ∃ S, Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some S ∧
      blk tag = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄ := by
  unfold x86.gcm.Gcm.tag
  step with gcm_lengths_spec (Slice.len aad) (Slice.len ct) (by simpa using hA)
    (by simpa using hC) as ⟨l, hl⟩
  simp only [Slice.len_val] at hl
  step with hash_spec g.hash H hk aad ct l hl as ⟨h, hh⟩
  simp only [core.hint.black_box, core.num.U128.from_ne_bytes, core.num.U128.to_ne_bytes, bind_ok,
    lift]
  step*
  refine ⟨blk h, hh, ?_⟩
  apply Vector.ext
  intro k hk
  rw [Vector.getElem_zipWith, blk_getElem _ _ hk, blk_getElem _ _ hk, blk_getElem _ _ hk]
  have := le_xor_byte h pad k hk
  simp only [← getElem!_pos] at this ⊢
  exact congrArg UInt8.ofBitVec this

/-! ## Sealing and opening -/

open AesGcm.GcmForms
open AesGcm.GcmAead (j0_96_spec)
open AesGcm.GcmSeal hiding gctr_spec

theorem check_lengths_spec (text aad : Std.Usize) :
    x86.gcm.check_lengths text aad ⦃ r =>
      r = lengthsResult aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong text.val aad.val ⦄ := by
  unfold x86.gcm.check_lengths x86.gcm.P_MAX x86.gcm.A_MAX
  step*
  all_goals
    have ht : i.val = text.val := by rw [i_post]; simp
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, one_mul] at *
    norm_num at *
  · have : i.val > i1.val := by assumption
    exact (lengthsResult_text _ _ _ (by omega)).symm
  · have : i2.val > i3.val := by assumption
    have : i2.val = aad.val := by rw [i2_post]; simp
    exact (lengthsResult_aad _ _ (by omega) (by omega)).symm
  · have : i2.val = aad.val := by rw [i2_post]; simp
    exact (lengthsResult_ok _ _ (by omega) (by omega)).symm

theorem pre_counter_spec (H : Block) (nonce : Std.Array Std.U8 12#usize) :
    x86.gcm.Gcm.j0_96 nonce ⦃ r => j0 H (bytesOf nonce.val) = some (blk r) ⦄ := by
  have e : x86.gcm.Gcm.j0_96 = gcm.Gcm.j0_96 := by with_unfolding_all rfl
  rw [e]
  exact j0_96_spec H nonce

/-- A `Gcm` on either backend of each kind, with `CIPH_K = Aes.cipher · nr W` and the hash subkey
`H = CIPH_K(0^128)`. -/
def GcmHolds (g : x86.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  (nr = 10 ∨ nr = 12 ∨ nr = 14) ∧ AesHolds g.aes nr W ∧ KeyHolds g.hash (Aes.cipher (ofInt 0) nr W)

theorem gcm_seal_eq (g : x86.gcm.Gcm) (J : Std.Array Std.U8 16#usize) (aad buffer : Slice Std.U8) :
    x86.gcm.Gcm.seal g J aad buffer =
      sealForm buffer (x86.gcm.check_lengths buffer.len aad.len) (x86.gcm.Gcm.gctr g J buffer)
        (fun pad b => x86.gcm.Gcm.tag g pad aad b) := by
  unfold x86.gcm.Gcm.seal sealForm
  exact AeadCiphers.VecForms.bind_congr fun r => AeadCiphers.VecForms.bind_congr fun cf => by cases cf <;> rfl

theorem gcm_open_eq (g : x86.gcm.Gcm) (J : Std.Array Std.U8 16#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) (len : Std.Usize) :
    x86.gcm.Gcm.open g J aad buffer tag len =
      openForm aead_ciphers.error.Error.Unauthentic buffer tag len (x86.gcm.check_lengths buffer.len aad.len)
        (x86.gcm.Gcm.gctr g J (Std.Array.to_slice (Std.Array.empty Std.U8)))
        (x86.gcm.Gcm.gctr g J buffer) (fun pad b => x86.gcm.Gcm.tag g pad aad b) := by
  unfold x86.gcm.Gcm.open openForm
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  exact AeadCiphers.VecForms.bind_congr fun r => AeadCiphers.VecForms.bind_congr fun cf => by cases cf <;> rfl

/-- `Gcm::seal(j0_96(nonce), A, P)` is Algorithm 4, `GCM-AE_K(IV, P, A)`, with a 128-bit tag. -/
theorem seal_spec (g : x86.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hg : GcmHolds g nr W)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    (do let j ← x86.gcm.Gcm.j0_96 nonce; x86.gcm.Gcm.seal g j aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  obtain ⟨hnr, hc, hk⟩ := hg
  step with pre_counter_spec (Aes.cipher (ofInt 0) nr W) nonce as ⟨J, hJ⟩
  rw [gcm_seal_eq]
  exact seal_form _ _ (fun B => Aes.cipher B nr W) (bytesOf nonce.val) (blk J)
    (by rw [bytesOf_size]; simp) hJ aad buffer _ _ _
    (by simpa using check_lengths_spec buffer.len aad.len) (gctr_spec g nr W hc hnr J buffer)
    (fun pad ct hA hC => tag_spec g _ hk pad aad ct hA hC)

/-- `Gcm::open(j0_96(nonce), A, C, T, 16)` is Algorithm 5, `GCM-AD_K(IV, C, A, T)`, with a
128-bit tag. -/
theorem open_spec (g : x86.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hg : GcmHolds g nr W)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    (do let j ← x86.gcm.Gcm.j0_96 nonce; x86.gcm.Gcm.open g j aad buffer tag _root_.aead_ciphers.TAG_BYTES) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  obtain ⟨hnr, hc, hk⟩ := hg
  step with pre_counter_spec (Aes.cipher (ofInt 0) nr W) nonce as ⟨J, hJ⟩
  rw [gcm_open_eq]
  exact open_form _ _ _ (fun B => Aes.cipher B nr W) (bytesOf nonce.val) (blk J)
    (by rw [bytesOf_size]; simp) hJ aad buffer tag _root_.aead_ciphers.TAG_BYTES (by simp [_root_.aead_ciphers.TAG_BYTES]) _ _ _ _
    (by simpa using check_lengths_spec buffer.len aad.len)
    (WP.spec_mono (gctr_spec g nr W hc hnr J _) (fun _ h => h.1))
    (gctr_spec g nr W hc hnr J buffer) (fun pad ct hA hC => tag_spec g _ hk pad aad ct hA hC)

/-- `Gcm::new(key, cipher, hash)` keys AES with `KEYEXPANSION(key)` and GHASH with
`H = CIPH_K(0^128)` (Algorithm 4 step 1), on every backend the CPU has. -/
theorem new_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (cb : x86.aes.Backend)
    (hb : x86.ghash.Backend) (hcb : cb = .AesNi → x86.cpuHasAesNi = true)
    (hhb : hb = .Clmul → x86.cpuHasPclmulqdq = true) :
    x86.gcm.Gcm.new key cb hb ⦃ g => ∃ nk nr,
      Params key.length nk nr ∧ GcmHolds g nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold x86.gcm.Gcm.new
  step with aes_new_spec key h cb hcb as ⟨c, nk, nr, hp, hc⟩
  have hnr : nr = 10 ∨ nr = 12 ∨ nr = 14 := by unfold Params at hp; omega
  step with encrypt1_spec c nr _ hc hnr (Std.Array.repeat 16#usize 0#u8) as ⟨h1, hh1⟩
  step with key_new_spec h1 hb hhb as ⟨k, hk⟩
  step*
  refine ⟨nk, nr, hp, hnr, hc, ?_⟩
  have : blk h1 = Aes.cipher (ofInt 0) nr (Aes.keyExpansion nk nr (keyBytes key)) := by
    rw [← zero_block]; exact hh1
  rw [← this]; exact hk

/-- `Aes128Gcm::seal_in_place_detached` on either backend of each kind is `GCM-AE_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes128_seal_spec (g : x86.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    x86.gcm.Aes128Gcm.seal_in_place_detached g nonce aad buffer ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ :=
  seal_spec g.gcm nr W hg nonce aad buffer

/-- `Aes128Gcm::open_in_place_detached` on either backend of each kind is `GCM-AD_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes128_open_spec (g : x86.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    x86.gcm.Aes128Gcm.open_in_place_detached g nonce aad buffer tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  unfold x86.gcm.Aes128Gcm.open_in_place_detached
  simp only [aes_gcm.aead_ciphers.TAG_BYTES, bind_ok]
  exact open_spec g.gcm nr W hg nonce aad buffer tag

/-- `Aes256Gcm::seal_in_place_detached` on either backend of each kind is `GCM-AE_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes256_seal_spec (g : x86.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    x86.gcm.Aes256Gcm.seal_in_place_detached g nonce aad buffer ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ :=
  seal_spec g.gcm nr W hg nonce aad buffer

/-- `Aes256Gcm::open_in_place_detached` on either backend of each kind is `GCM-AD_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes256_open_spec (g : x86.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    x86.gcm.Aes256Gcm.open_in_place_detached g nonce aad buffer tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  unfold x86.gcm.Aes256Gcm.open_in_place_detached
  simp only [aes_gcm.aead_ciphers.TAG_BYTES, bind_ok]
  exact open_spec g.gcm nr W hg nonce aad buffer tag

/-! ## From the key -/

theorem aes128_new_spec (key : Std.Array Std.U8 16#usize) :
    x86.gcm.Aes128Gcm.new key ⦃ g => GcmHolds g.gcm 10 (Aes.keyExpansion 4 10 (toBytes (key128 key))) ⦄ := by
  unfold x86.gcm.Aes128Gcm.new
  simp only [lift, bind_ok]
  step with aes_detect_spec as ⟨cb, hcb⟩
  step with ghash_detect_spec as ⟨hb, hhb⟩
  have hl : (Std.Array.to_slice key).length = 16 := by simp
  step with new_spec (Std.Array.to_slice key) (Or.inl hl) cb hb hcb hhb as ⟨g, nk, nr, hp, hg⟩
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ : nk = 4 ∧ nr = 10 := by unfold Params at hp; omega
  rw [← keyBytes128]; exact hg

theorem aes256_new_spec (key : Std.Array Std.U8 32#usize) :
    x86.gcm.Aes256Gcm.new key ⦃ g => GcmHolds g.gcm 14 (Aes.keyExpansion 8 14 (toBytes (key256 key))) ⦄ := by
  unfold x86.gcm.Aes256Gcm.new
  simp only [lift, bind_ok]
  step with aes_detect_spec as ⟨cb, hcb⟩
  step with ghash_detect_spec as ⟨hb, hhb⟩
  have hl : (Std.Array.to_slice key).length = 32 := by simp
  step with new_spec (Std.Array.to_slice key) (Or.inr (Or.inr hl)) cb hb hcb hhb as ⟨g, nk, nr, hp, hg⟩
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ : nk = 8 ∧ nr = 14 := by unfold Params at hp; omega
  rw [← keyBytes256]; exact hg

/-- `Aes128Gcm::new(K)` and `seal_in_place_detached`, on the backends the CPU has, are `GCM-AE_K`
under AES-128. -/
theorem aes128_seal (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) :
    (do let g ← x86.gcm.Aes128Gcm.new key
        x86.gcm.Aes128Gcm.seal_in_place_detached g nonce aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes128 (key128 key)) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_seal_spec g 10 _ hg nonce aad buffer

/-- `Aes128Gcm::new(K)` and `open_in_place_detached`, on the backends the CPU has, are `GCM-AD_K`
under AES-128. -/
theorem aes128_open (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize) :
    (do let g ← x86.gcm.Aes128Gcm.new key
        x86.gcm.Aes128Gcm.open_in_place_detached g nonce aad buffer tag) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (aesCiph Aes.aes128 (key128 key)) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_open_spec g 10 _ hg nonce aad buffer tag

/-- `Aes256Gcm::new(K)` and `seal_in_place_detached`, on the backends the CPU has, are `GCM-AE_K`
under AES-256. -/
theorem aes256_seal (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) :
    (do let g ← x86.gcm.Aes256Gcm.new key
        x86.gcm.Aes256Gcm.seal_in_place_detached g nonce aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes256 (key256 key)) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_seal_spec g 14 _ hg nonce aad buffer

/-- `Aes256Gcm::new(K)` and `open_in_place_detached`, on the backends the CPU has, are `GCM-AD_K`
under AES-256. -/
theorem aes256_open (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize) :
    (do let g ← x86.gcm.Aes256Gcm.new key
        x86.gcm.Aes256Gcm.open_in_place_detached g nonce aad buffer tag) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (aesCiph Aes.aes256 (key256 key)) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_open_spec g 14 _ hg nonce aad buffer tag

/-! ## The vector forms -/

/-- `Aes128Gcm::seal` is Algorithm 4: the ciphertext followed by its tag. -/
theorem aes128_seal_vec_spec (g : x86.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    x86.gcm.Aes128Gcm.seal g nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  unfold x86.gcm.Aes128Gcm.seal
  exact seal_vec_of_sealed _ _ pt hpt (fun B => Aes.cipher B nr W) (bytesOf nonce.val)
    (bytesOf aad.val) (fun s => x86.gcm.Aes128Gcm.seal_in_place_detached g nonce aad s)
    (fun b => aes128_seal_spec g nr W hg nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem aes128_open_vec_eq (g : x86.gcm.Aes128Gcm) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    x86.gcm.Aes128Gcm.open g nonce aad sealed = AeadCiphers.VecForms.openVecForm aead_ciphers.error.Error.Unauthentic sealed
      (fun s t => x86.gcm.Aes128Gcm.open_in_place_detached g nonce aad s t) := by
  unfold x86.gcm.Aes128Gcm.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun cf => by
      cases cf <;> rfl

/-- `Aes128Gcm::open` is Algorithm 5 with the last 16 octets as the tag. -/
theorem aes128_open_vec_spec (g : x86.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    x86.gcm.Aes128Gcm.open g nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  rw [aes128_open_vec_eq]
  exact open_vec_of_opened _ _ _ aad sealed _ _
    (fun b t => aes128_open_spec g nr W hg nonce aad b t)

/-- `Aes128Gcm::new(K)` and `seal`, on the backends the CPU has, are `GCM-AE_K` under
AES-128. -/
theorem aes128_seal_vec (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    (do let g ← x86.gcm.Aes128Gcm.new key
        x86.gcm.Aes128Gcm.seal g nonce aad pt) ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes128 (key128 key)) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_seal_vec_spec g 10 _ hg nonce aad pt hpt

/-- `Aes128Gcm::new(K)` and `open`, on the backends the CPU has, are `GCM-AD_K` under
AES-128. -/
theorem aes128_open_vec (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    (do let g ← x86.gcm.Aes128Gcm.new key
        x86.gcm.Aes128Gcm.open g nonce aad sealed) ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (aesCiph Aes.aes128 (key128 key)) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_open_vec_spec g 10 _ hg nonce aad sealed

/-- `Aes256Gcm::seal` is Algorithm 4: the ciphertext followed by its tag. -/
theorem aes256_seal_vec_spec (g : x86.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    x86.gcm.Aes256Gcm.seal g nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  unfold x86.gcm.Aes256Gcm.seal
  exact seal_vec_of_sealed _ _ pt hpt (fun B => Aes.cipher B nr W) (bytesOf nonce.val)
    (bytesOf aad.val) (fun s => x86.gcm.Aes256Gcm.seal_in_place_detached g nonce aad s)
    (fun b => aes256_seal_spec g nr W hg nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem aes256_open_vec_eq (g : x86.gcm.Aes256Gcm) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    x86.gcm.Aes256Gcm.open g nonce aad sealed = AeadCiphers.VecForms.openVecForm aead_ciphers.error.Error.Unauthentic sealed
      (fun s t => x86.gcm.Aes256Gcm.open_in_place_detached g nonce aad s t) := by
  unfold x86.gcm.Aes256Gcm.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun cf => by
      cases cf <;> rfl

/-- `Aes256Gcm::open` is Algorithm 5 with the last 16 octets as the tag. -/
theorem aes256_open_vec_spec (g : x86.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    x86.gcm.Aes256Gcm.open g nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  rw [aes256_open_vec_eq]
  exact open_vec_of_opened _ _ _ aad sealed _ _
    (fun b t => aes256_open_spec g nr W hg nonce aad b t)

/-- `Aes256Gcm::new(K)` and `seal`, on the backends the CPU has, are `GCM-AE_K` under
AES-256. -/
theorem aes256_seal_vec (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    (do let g ← x86.gcm.Aes256Gcm.new key
        x86.gcm.Aes256Gcm.seal g nonce aad pt) ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes256 (key256 key)) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_seal_vec_spec g 14 _ hg nonce aad pt hpt

/-- `Aes256Gcm::new(K)` and `open`, on the backends the CPU has, are `GCM-AD_K` under
AES-256. -/
theorem aes256_open_vec (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    (do let g ← x86.gcm.Aes256Gcm.new key
        x86.gcm.Aes256Gcm.open g nonce aad sealed) ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (aesCiph Aes.aes256 (key256 key)) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_open_vec_spec g 14 _ hg nonce aad sealed

/-! ## Which backend a key holds -/

theorem aes_new_backend (key : Slice Std.U8) (b : x86.aes.Backend) (c : x86.aes.Aes)
    (h : x86.aes.Aes.new key b = ok c) : x86.aes.Aes.backend c = ok b := by
  unfold x86.aes.Aes.new at h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  cases b with
  | Portable =>
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    rw [← Result.ok_injective h]
    rfl
  | AesNi =>
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    rw [← Result.ok_injective h]
    rfl

theorem gcm_new_backend (key : Slice Std.U8) (cb : x86.aes.Backend) (hb : x86.ghash.Backend)
    (g : x86.gcm.Gcm) (h : x86.gcm.Gcm.new key cb hb = ok g) :
    x86.aes.Aes.backend g.aes = ok cb := by
  unfold x86.gcm.Gcm.new at h
  obtain ⟨c, hc, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  rw [← Result.ok_injective h]
  exact aes_new_backend key cb c hc

/-- A key for the backend `detect` names runs on the AES instructions when the CPU has them. -/
theorem detected_is_accelerated (cb : x86.aes.Backend) (h : x86.aes.Backend.detect = ok cb) :
    core.cmp.PartialEq.ne.trait_default x86.aes.Backend.Insts.CoreCmpPartialEqBackend cb
      x86.aes.Backend.Portable = ok x86.cpuHasAesNi := by
  unfold x86.aes.Backend.detect x86.aes.x86.available at h
  cases hcpu : x86.cpuHasAesNi <;> simp [hcpu] at h <;> rw [← h] <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      x86.aes.Backend.Insts.CoreCmpPartialEqBackend.eq, x86.aes.Backend.read_discriminant]

/-- `Aes128Gcm::is_accelerated` reports whether the CPU has the AES instructions. -/
theorem aes128_is_accelerated (key : Std.Array Std.U8 16#usize) :
    (do let g ← x86.gcm.Aes128Gcm.new key
        x86.gcm.Aes128Gcm.is_accelerated g) ⦃ b => b = x86.cpuHasAesNi ⦄ := by
  obtain ⟨g, hg, -⟩ := AeadCiphers.VecForms.exists_ok (aes128_new_spec key)
  rw [hg, bind_ok]
  unfold x86.gcm.Aes128Gcm.new at hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨cb, hcb, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, hn, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  rw [← Result.ok_injective hg]
  unfold x86.gcm.Aes128Gcm.is_accelerated
  rw [gcm_new_backend _ _ _ _ hn, bind_ok, detected_is_accelerated cb hcb]
  simp

/-- `Aes256Gcm::is_accelerated` reports whether the CPU has the AES instructions. -/
theorem aes256_is_accelerated (key : Std.Array Std.U8 32#usize) :
    (do let g ← x86.gcm.Aes256Gcm.new key
        x86.gcm.Aes256Gcm.is_accelerated g) ⦃ b => b = x86.cpuHasAesNi ⦄ := by
  obtain ⟨g, hg, -⟩ := AeadCiphers.VecForms.exists_ok (aes256_new_spec key)
  rw [hg, bind_ok]
  unfold x86.gcm.Aes256Gcm.new at hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨cb, hcb, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, hn, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  rw [← Result.ok_injective hg]
  unfold x86.gcm.Aes256Gcm.is_accelerated
  rw [gcm_new_backend _ _ _ _ hn, bind_ok, detected_is_accelerated cb hcb]
  simp

end AesGcm.X86
