import AesGcm.Proofs.Armv8Lanes

/-!
# The AES key schedule through `AESE`

`expand128_aes` and `expand256_aes` (`src/aes/armv8.rs`) write Algorithm 2's schedule a round key
at a time, each register a round key in lanes (`Lw`), so the round keys they store are the
schedule `KEYEXPANSION(key)` (FIPS 197 section 5.2) that the portable `key_expansion` computes.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Armv8

open Aead.Spec ArmA64 AesGcm.Bitsliced AesGcm.AesKey

/-! ## The word intrinsics -/

@[step] theorem vdupq_n_u32_step (v : Std.U32) :
    core.core_arch.arm_shared.neon.generated.vdupq_n_u32 v ⦃ r => r = lanes32 v.bv v.bv v.bv v.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vdupq_n_u32, ArmA64.vdupq_n_u32, DUP32]

@[step] theorem veorq_u32_step (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.veorq_u32 a b ⦃ r => r = EOR a b ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.veorq_u32, ArmA64.veorq]

@[step] theorem vdupq_laneq_u32_3 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32 3#i32 a ⦃ r => r = DUPElement 32 3 a ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32, ArmA64.vdupq_laneq_u32]

@[step] theorem vextq_u32_3 (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vextq_u32 3#i32 a b ⦃ r => r = EXT a b 12 ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vextq_u32, ArmA64.vextq_u32]

@[step] theorem vextq_u32_2 (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vextq_u32 2#i32 a b ⦃ r => r = EXT a b 8 ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vextq_u32, ArmA64.vextq_u32]

@[step] theorem vshlq_n_u32_24 (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vshlq_n_u32 24#i32 a ⦃ r => r = SHL 32 24 a ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vshlq_n_u32, ArmA64.vshlq_n_u32]

@[step] theorem vsriq_n_u32_8 (a b : BitVec 128) :
    core.core_arch.aarch64.neon.generated.vsriq_n_u32 8#i32 a b ⦃ r => r = SRI 32 8 a b ⦄ := by
  simp [core.core_arch.aarch64.neon.generated.vsriq_n_u32, ArmA64.vsriq_n_u32]

/-! ## The word helpers -/

/-- `sub_last_word`: `SUBWORD()` of lane 3 in every lane. -/
@[step] theorem sub_last_word_spec (v : BitVec 128) :
    aes.armv8.sub_last_word v ⦃ r => ∀ a b c (d : Aes.Word), v = lanes32 a b c (wb d) →
      r = lanes32 (wb (Aes.subWord d)) (wb (Aes.subWord d)) (wb (Aes.subWord d))
        (wb (Aes.subWord d)) ⦄ := by
  unfold aes.armv8.sub_last_word
  step*
  subst_vars
  rw [DUPElement32_3]
  exact AESE_splat d

/-- `rot_word`: `ROTWORD()` in every lane. -/
@[step] theorem rot_word_spec (v : BitVec 128) :
    aes.armv8.rot_word v ⦃ r => ∀ a b c (d : Aes.Word), v = lanes32 (wb a) (wb b) (wb c) (wb d) →
      r = lanes32 (wb (Aes.rotWord a)) (wb (Aes.rotWord b)) (wb (Aes.rotWord c))
        (wb (Aes.rotWord d)) ⦄ := by
  unfold aes.armv8.rot_word
  step*
  subst_vars
  rw [SHL32_24, SRI32_8, rot_lane, rot_lane, rot_lane, rot_lane]

/-- `prefix_xor`: lane `j` is the exclusive-or of lanes 0 to `j`. -/
@[step] theorem prefix_xor_spec (v : BitVec 128) :
    aes.armv8.prefix_xor v ⦃ r => ∀ a b c d, v = lanes32 a b c d →
      r = lanes32 a (b ^^^ a) (c ^^^ b ^^^ a) (d ^^^ c ^^^ b ^^^ a) ⦄ := by
  unfold aes.armv8.prefix_xor
  step*
  subst_vars
  have hz : lanes32 (0#u32 : Std.U32).bv (0#u32 : Std.U32).bv (0#u32 : Std.U32).bv
      (0#u32 : Std.U32).bv = lanes32 0 0 0 0 := rfl
  rw [hz, EXT_zero_12, EOR_lanes32, EXT_zero_8, EOR_lanes32]
  congr 1 <;> simp [BitVec.xor_assoc]

/-- `LD1` of four words of the schedule from the key. -/
theorem ld1_key (key : Slice Std.U8) (nk nr r : Nat) (h : 4 * r + 4 ≤ nk)
    (hl : 4 * nk ≤ key.length) (hn : nk ≤ 4 * nr + 4) :
    vs (ld1Octets key.val (16 * r)) = roundKey (Aes.keyExpansion nk nr (keyBytes key)) r := by
  apply Vector.ext
  intro i hi
  rw [vs_ld1_getElem _ _ _ hi]
  simp only [roundKey, Aes.ofColumns, Vector.getElem_ofFn]
  rw [W_base nk nr _ hn (4 * r + i / 4) (by omega), w0_getD nk key _ (by omega) hl,
    Vector.getElem_ofFn]
  have hj : 16 * r + i < key.val.length := by simp [Slice.length] at hl; omega
  rw [show 4 * (4 * r + i / 4) + i % 4 = 16 * r + i by omega]
  have hg : key.val[16 * r + i]! = key.val[16 * r + i] := getElem!_pos key.val _ hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hg]

@[step] theorem load_words_step (octets : Slice Std.U8) (at_ : Std.Usize)
    (h : at_.val + 16 ≤ octets.length) :
    aes.armv8.load_words octets at_ ⦃ r => r = ld1Octets octets.val at_.val ⦄ := by
  simp [aes.armv8.load_words, h]

theorem rcon_lane (j : Nat) (hj : j < 10) :
    (core.convert.num.FromU32U8.from (aes.RCON.val[j]!)).bv = wb (Aes.rcon (j + 1)) := by
  have h := rcon_getElem j hj
  have h' : (aes.RCON.val[j]!).bv = (Aes.rconByte (j + 1)).toBitVec := by rw [← h]
  rw [core.convert.num.FromU32U8.from_bv_eq, h']
  simp only [wb, Aes.rcon, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, UInt8.toBitVec_zero]
  bits

/-! ## Round keys from round keys -/

/-- Words `4r` to `4r + 3` of the schedule from words `4s` to `4s + 3` and the temp word `T`. -/
def Next (w : Nat → Aes.Word) (r s : Nat) (T : Aes.Word) : Prop :=
  w (4 * r) = Aes.xorWord (w (4 * s)) T ∧
    w (4 * r + 1) = Aes.xorWord (w (4 * s + 1)) (w (4 * r)) ∧
    w (4 * r + 2) = Aes.xorWord (w (4 * s + 2)) (w (4 * r + 1)) ∧
    w (4 * r + 3) = Aes.xorWord (w (4 * s + 3)) (w (4 * r + 2))

/-- The temp word of round key `r` of a 256-bit key, from the word `d` before it. -/
def temp256 (r : Nat) (d : Aes.Word) : Aes.Word :=
  if r % 2 = 0 then Aes.xorWord (Aes.subWord (Aes.rotWord d)) (Aes.rcon (r / 2))
  else Aes.subWord d

/-- Algorithm 2 at word `4r` for a 128-bit key. -/
theorem rec128 (key : ByteArray) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10) :
    Next (fun m => (Aes.keyExpansion 4 10 key).getD m zw) r (r - 1)
      (Aes.xorWord (Aes.subWord (Aes.rotWord
        ((Aes.keyExpansion 4 10 key).getD (4 * (r - 1) + 3) zw))) (Aes.rcon r)) := by
  simp only [Next]
  have hr := W_rec 4 10 key (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr (4 * r) (by omega) (by omega)]
    simp only [tempSpec, show 4 * r % 4 = 0 by omega, ↓reduceIte, show 4 * r / 4 = r by omega]
    rw [show 4 * r - 4 = 4 * (r - 1) by omega, show 4 * r - 1 = 4 * (r - 1) + 3 by omega]
  · rw [hr (4 * r + 1) (by omega) (by omega)]
    simp only [tempSpec, show ¬ (4 * r + 1) % 4 = 0 by omega, ↓reduceIte, show ¬ (4 > 6) by omega,
      false_and]
    rw [show 4 * r + 1 - 4 = 4 * (r - 1) + 1 by omega, show 4 * r + 1 - 1 = 4 * r by omega]
  · rw [hr (4 * r + 2) (by omega) (by omega)]
    simp only [tempSpec, show ¬ (4 * r + 2) % 4 = 0 by omega, ↓reduceIte, show ¬ (4 > 6) by omega,
      false_and]
    rw [show 4 * r + 2 - 4 = 4 * (r - 1) + 2 by omega, show 4 * r + 2 - 1 = 4 * r + 1 by omega]
  · rw [hr (4 * r + 3) (by omega) (by omega)]
    simp only [tempSpec, show ¬ (4 * r + 3) % 4 = 0 by omega, ↓reduceIte, show ¬ (4 > 6) by omega,
      false_and]
    rw [show 4 * r + 3 - 4 = 4 * (r - 1) + 3 by omega, show 4 * r + 3 - 1 = 4 * r + 2 by omega]

/-- Algorithm 2 at word `4r` for a 256-bit key. -/
theorem rec256 (key : ByteArray) (r : Nat) (h1 : 2 ≤ r) (h2 : r ≤ 14) :
    Next (fun m => (Aes.keyExpansion 8 14 key).getD m zw) r (r - 2)
      (temp256 r ((Aes.keyExpansion 8 14 key).getD (4 * (r - 1) + 3) zw)) := by
  simp only [Next]
  have hr := W_rec 8 14 key (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr (4 * r) (by omega) (by omega)]
    simp only [temp256, tempSpec]
    rw [show 4 * r - 8 = 4 * (r - 2) by omega, show 4 * r - 1 = 4 * (r - 1) + 3 by omega]
    by_cases he : r % 2 = 0
    · simp only [he, show 4 * r % 8 = 0 by omega, ↓reduceIte, show 4 * r / 8 = r / 2 by omega]
    · simp only [he, ↓reduceIte, show 4 * r % 8 = 4 by omega, show (8 > 6) = True by simp,
        true_and, show ¬ (4 : Nat) = 0 by omega]
  · rw [hr (4 * r + 1) (by omega) (by omega)]
    simp only [tempSpec, show ¬ (4 * r + 1) % 8 = 0 by omega, ↓reduceIte,
      show ¬ (4 * r + 1) % 8 = 4 by omega, and_false]
    rw [show 4 * r + 1 - 8 = 4 * (r - 2) + 1 by omega, show 4 * r + 1 - 1 = 4 * r by omega]
  · rw [hr (4 * r + 2) (by omega) (by omega)]
    simp only [tempSpec, show ¬ (4 * r + 2) % 8 = 0 by omega, ↓reduceIte,
      show ¬ (4 * r + 2) % 8 = 4 by omega, and_false]
    rw [show 4 * r + 2 - 8 = 4 * (r - 2) + 2 by omega, show 4 * r + 2 - 1 = 4 * r + 1 by omega]
  · rw [hr (4 * r + 3) (by omega) (by omega)]
    simp only [tempSpec, show ¬ (4 * r + 3) % 8 = 0 by omega, ↓reduceIte,
      show ¬ (4 * r + 3) % 8 = 4 by omega, and_false]
    rw [show 4 * r + 3 - 8 = 4 * (r - 2) + 3 by omega, show 4 * r + 3 - 1 = 4 * r + 2 by omega]

/-- The register `next` is round key `r`, from round key `s`'s prefix exclusive-or `p` and the
temp word in every lane. -/
theorem next_key (W : _root_.Array Aes.Word) (r s : Nat) (T : Aes.Word) (b p t : BitVec 128)
    (hn : Next (fun m => W.getD m zw) r s T) (hb : vs b = roundKey W s)
    (hp : ∀ a b' c d, b = lanes32 a b' c d →
      p = lanes32 a (b' ^^^ a) (c ^^^ b' ^^^ a) (d ^^^ c ^^^ b' ^^^ a))
    (ht : t = lanes32 (wb T) (wb T) (wb T) (wb T)) : vs (EOR p t) = roundKey W r := by
  obtain ⟨e0, e1, e2, e3⟩ := hn
  have := Lw_next (fun m => W.getD m zw) r s T e0 e1 e2 e3
  rw [hp _ _ _ _ (Lw_of_vs W s b hb), ht, EOR_lanes32, this, vs_Lw]

/-- Lane 3 of a round key's register. -/
theorem last_lane (W : _root_.Array Aes.Word) (s : Nat) (v : BitVec 128)
    (h : vs v = roundKey W s) :
    ∃ a b c, v = lanes32 a b c (wb (W.getD (4 * s + 3) zw)) :=
  ⟨_, _, _, Lw_of_vs W s v h⟩

theorem keys_set (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (r : Std.Usize) (a : Array Std.U8 16#usize) (v : BitVec 128) (hr : r.val < 15)
    (ha : sv a = vs v) (hv : vs v = roundKey W r.val)
    (h : ∀ j < r.val, sv (keys.val[j]!) = roundKey W j) :
    ∀ j < r.val + 1, sv ((keys.set r a).val[j]!) = roundKey W j := by
  intro j hj
  rw [set_getElem! _ _ _ _ (by simpa using hr)]
  split
  · rename_i hjr; rw [hjr, ha, hv]
  · exact h j (by omega)

/-! ## `expand128_aes` -/

theorem expand128_loop_spec (W : _root_.Array Aes.Word)
    (hW : ∀ r, 1 ≤ r → r ≤ 10 → Next (fun m => W.getD m zw) r (r - 1)
      (Aes.xorWord (Aes.subWord (Aes.rotWord (W.getD (4 * (r - 1) + 3) zw))) (Aes.rcon r)))
    (keys : Array (Array Std.U8 16#usize) 15#usize) (k : BitVec 128) (r : Std.Usize)
    (h1 : 1 ≤ r.val) (h2 : r.val ≤ 11) (hk : vs k = roundKey W (r.val - 1))
    (hs : ∀ j < r.val, sv (keys.val[j]!) = roundKey W j) :
    aes.armv8.expand128_aes_loop keys k r ⦃ ks => KeysOk ks W 10 ⦄ := by
  unfold aes.armv8.expand128_aes_loop
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 16#usize) 15#usize × BitVec 128 × Std.Usize) => 11 - x.2.2.val)
    (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ 11 ∧ vs x.2.1 = roundKey W (x.2.2.val - 1) ∧
      ∀ j < x.2.2.val, sv (x.1.val[j]!) = roundKey W j)
  · rintro ⟨t, k, r⟩ ⟨h1, h2, hk, hs⟩
    simp only at h1 h2 hk hs ⊢
    unfold aes.armv8.expand128_aes_loop.body
    split
    · rename_i hle
      have hr10 : r.val ≤ 10 := by scalar_tac
      step as ⟨i, hi⟩
      have hi10 : i.val < 10 := by scalar_tac
      have hRl : aes.RCON.val.length = 10 := by simp
      step as ⟨c, hc⟩
      simp only [lift, bind_ok]
      step as ⟨rc, hrc⟩
      step with sub_last_word_spec k as ⟨u, hu⟩
      step with rot_word_spec u as ⟨u1, hu1⟩
      step as ⟨t1, ht1⟩
      step with prefix_xor_spec k as ⟨p, hp⟩
      step as ⟨k1, hk1⟩
      step as ⟨a, back, ha, hback⟩
      step as ⟨v, hv⟩
      step as ⟨a1, ha1⟩
      step as ⟨r1, hr1⟩
      obtain ⟨la, lb, lc, hkl⟩ := last_lane W _ k hk
      have hrc' : (core.convert.num.FromU32U8.from c).bv = wb (Aes.rcon r.val) := by
        rw [hc, ← getElem!_pos, rcon_lane i.val hi10, hi, Nat.sub_add_cancel h1]
      have hvk : vs k1 = roundKey W r.val := by
        rw [hk1]
        refine next_key W r.val (r.val - 1) _ k p t1 (hW r.val h1 hr10) hk hp ?_
        rw [ht1, hu1 _ _ _ _ (hu _ _ _ _ hkl), hrc, hrc', EOR_lanes32, ← wb_xor, rotWord_subWord]
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hr1]; exact hvk
      · rw [hr1, hback]
        exact keys_set t W r a1 v (by scalar_tac) ha1 (by rw [hv]; exact hvk) hs
    · simp only [WP.spec_ok]
      intro j hj
      exact hs j (by scalar_tac)
  · exact ⟨h1, h2, hk, hs⟩

theorem expand128_spec (key : Slice Std.U8) (hkey : key.length = 16) :
    aes.armv8.expand128_aes key ⦃ ks =>
      KeysOk ks (Aes.keyExpansion 4 10 (keyBytes key)) 10 ⦄ := by
  unfold aes.armv8.expand128_aes
  step with load_words_step key 0#usize (by rw [hkey]; decide) as ⟨k, hk⟩
  step as ⟨a, back, ha, hback⟩
  step as ⟨v, hv⟩
  step as ⟨a1, ha1⟩
  have hk0 : vs k = roundKey (Aes.keyExpansion 4 10 (keyBytes key)) 0 := by
    rw [hk]
    exact ld1_key key 4 10 0 (by omega) (by rw [hkey]) (by omega)
  have s0 := keys_set (Array.repeat 15#usize (Array.repeat 16#usize 0#u8))
    _ 0#usize a1 v (by simp) ha1 (by rw [hv]; exact hk0) (by simp)
  apply expand128_loop_spec _ (rec128 (keyBytes key)) _ k 1#usize (by simp) (by simp)
  · exact hk0
  · rw [hback]; exact s0

/-! ## `expand256_aes` -/

theorem temp256_spec (last : BitVec 128) (r i : Std.Usize) (hi : i.val = r.val % 2)
    (h1 : 2 ≤ r.val) (h2 : r.val ≤ 14) (a b c : BitVec 32) (d : Aes.Word)
    (hl : last = lanes32 a b c (wb d)) :
    (if i = 0#usize then do
      let i1 ← r / 2#usize
      let i2 ← i1 - 1#usize
      let i3 ← Array.index_usize aes.RCON i2
      let i4 ← lift (core.convert.num.FromU32U8.from i3)
      let rcon ← core.core_arch.arm_shared.neon.generated.vdupq_n_u32 i4
      let uxt ← aes.armv8.sub_last_word last
      let uxt1 ← aes.armv8.rot_word uxt
      core.core_arch.arm_shared.neon.generated.veorq_u32 uxt1 rcon
    else aes.armv8.sub_last_word last) ⦃ t =>
      t = lanes32 (wb (temp256 r.val d)) (wb (temp256 r.val d)) (wb (temp256 r.val d))
        (wb (temp256 r.val d)) ⦄ := by
  split
  · rename_i h0
    have he : r.val % 2 = 0 := by rw [← hi, h0]; rfl
    have hRl : aes.RCON.val.length = 10 := by simp
    step as ⟨i1, hi1⟩
    have hi1p : 1 ≤ i1.val := by rw [hi1]; omega
    step as ⟨i2, hi2⟩
    have hi2v : i2.val < 10 := by rw [hi2, hi1]; omega
    step as ⟨c, hc⟩
    simp only [lift, bind_ok]
    step as ⟨rc, hrc⟩
    step with sub_last_word_spec last as ⟨u, hu⟩
    step with rot_word_spec u as ⟨u1, hu1⟩
    step as ⟨t1, ht1⟩
    have hrc' : (core.convert.num.FromU32U8.from c).bv = wb (Aes.rcon (r.val / 2)) := by
      rw [hc, ← getElem!_pos, rcon_lane i2.val hi2v, show i2.val + 1 = r.val / 2 by
        rw [hi2, hi1]; omega]
    simp only [temp256, he, ↓reduceIte]
    rw [ht1, hu1 _ _ _ _ (hu _ _ _ _ hl), hrc, hrc', EOR_lanes32, ← wb_xor, rotWord_subWord]
  · rename_i h0
    have he : ¬ r.val % 2 = 0 := by
      rw [← hi]; intro h; exact h0 (UScalar.eq_of_val_eq (by simpa using h))
    step with sub_last_word_spec last as ⟨u, hu⟩
    simp only [temp256, he, ↓reduceIte]
    exact hu _ _ _ _ hl

theorem expand256_loop_spec (W : _root_.Array Aes.Word)
    (hW : ∀ r, 2 ≤ r → r ≤ 14 → Next (fun m => W.getD m zw) r (r - 2)
      (temp256 r (W.getD (4 * (r - 1) + 3) zw)))
    (keys : Array (Array Std.U8 16#usize) 15#usize) (before last : BitVec 128) (r : Std.Usize)
    (h1 : 2 ≤ r.val) (h2 : r.val ≤ 15) (hb : vs before = roundKey W (r.val - 2))
    (hl : vs last = roundKey W (r.val - 1))
    (hs : ∀ j < r.val, sv (keys.val[j]!) = roundKey W j) :
    aes.armv8.expand256_aes_loop keys before last r ⦃ ks => KeysOk ks W 14 ⦄ := by
  unfold aes.armv8.expand256_aes_loop
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 16#usize) 15#usize × BitVec 128 × BitVec 128 × Std.Usize) =>
      15 - x.2.2.2.val)
    (fun x => 2 ≤ x.2.2.2.val ∧ x.2.2.2.val ≤ 15 ∧ vs x.2.1 = roundKey W (x.2.2.2.val - 2) ∧
      vs x.2.2.1 = roundKey W (x.2.2.2.val - 1) ∧
      ∀ j < x.2.2.2.val, sv (x.1.val[j]!) = roundKey W j)
  · rintro ⟨t, before, last, r⟩ ⟨h1, h2, hb, hl, hs⟩
    simp only at h1 h2 hb hl hs ⊢
    unfold aes.armv8.expand256_aes_loop.body
    have hM : aes.MAX_ROUND_KEYS.val = 15 := max_round_keys_val
    split
    · rename_i hlt
      have hr14 : r.val ≤ 14 := by scalar_tac
      obtain ⟨la, lb, lc, hll⟩ := last_lane W _ last hl
      step as ⟨i, hi⟩
      step with temp256_spec last r i hi h1 hr14 la lb lc _ hll as ⟨t1, ht1⟩
      step with prefix_xor_spec before as ⟨p, hp⟩
      step as ⟨k1, hk1⟩
      step as ⟨a, back, ha, hback⟩
      step as ⟨v, hv⟩
      step as ⟨a1, ha1⟩
      step as ⟨r1, hr1⟩
      have hvk : vs k1 = roundKey W r.val := by
        rw [hk1]
        exact next_key W r.val (r.val - 2) _ before p t1 (hW r.val h1 hr14) hb hp ht1
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hr1, show r.val + 1 - 2 = r.val - 1 by omega]; exact hl
      · rw [hr1]; exact hvk
      · rw [hr1, hback]
        exact keys_set t W r a1 v (by scalar_tac) ha1 (by rw [hv]; exact hvk) hs
    · simp only [WP.spec_ok]
      intro j hj
      exact hs j (by scalar_tac)
  · exact ⟨h1, h2, hb, hl, hs⟩

theorem expand256_spec (key : Slice Std.U8) (hkey : key.length = 32) :
    aes.armv8.expand256_aes key ⦃ ks =>
      KeysOk ks (Aes.keyExpansion 8 14 (keyBytes key)) 14 ⦄ := by
  unfold aes.armv8.expand256_aes
  step with load_words_step key 0#usize (by rw [hkey]; decide) as ⟨k0, hk0⟩
  step with load_words_step key 16#usize (by rw [hkey]; decide) as ⟨k1, hk1⟩
  step as ⟨a, back, ha, hback⟩
  step as ⟨v, hv⟩
  step as ⟨a1, ha1⟩
  step as ⟨b, back1, hb, hback1⟩
  step as ⟨v1, hv1⟩
  step as ⟨a2, ha2⟩
  have h0 : vs k0 = roundKey (Aes.keyExpansion 8 14 (keyBytes key)) 0 := by
    rw [hk0]; exact ld1_key key 8 14 0 (by omega) (by rw [hkey]) (by omega)
  have h1 : vs k1 = roundKey (Aes.keyExpansion 8 14 (keyBytes key)) 1 := by
    rw [hk1]; exact ld1_key key 8 14 1 (by omega) (by rw [hkey]) (by omega)
  have s0 := keys_set (Array.repeat 15#usize (Array.repeat 16#usize 0#u8))
    _ 0#usize a1 v (by simp) ha1 (by rw [hv]; exact h0) (by simp)
  have s1 := keys_set _ _ 1#usize a2 v1 (by simp) ha2 (by rw [hv1]; exact h1) s0
  apply expand256_loop_spec _ (rec256 (keyBytes key)) _ k0 k1 2#usize (by simp) (by simp)
  · exact h0
  · exact h1
  · rw [hback1, hback]; exact s1

end AesGcm.Armv8
