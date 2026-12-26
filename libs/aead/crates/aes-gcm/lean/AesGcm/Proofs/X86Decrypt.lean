import AesGcm.Proofs.Armv8Decrypt
import AesGcm.Proofs.X86Aes
import X86_64.AesInverse
import AesGcm.Proofs.GhashHash

/-!
# One block through `AESDEC` and `AESDECLAST` on x86_64

`AESDEC` is `INVMIXCOLUMNS(INVSUBBYTES(INVSHIFTROWS(s))) ⊕ k` and `AESDECLAST` the same without
`INVMIXCOLUMNS()`: the rounds of FIPS 197's equivalent inverse cipher (section 5.3.5,
Algorithm 4). `invert_aesni` (`src/aes/x86.rs`) gives that cipher's round keys in the order the
rounds use them (`eqKey`), and `decrypt_one_aesni` keeps Algorithm 3's state after the first key
addition and each middle round, so it returns `INVCIPHER()` (section 5.3). `Inverse::aes_ni`
(`src/block.rs`) keeps the first eleven keys for AES-128. The transformations are Arm's
(`Armv8DecryptRound`) octet for octet.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.DecX86

open Aead.Spec ArmA64 X86_64 AesGcm.Armv8 AesGcm.Armv8Dec AesGcm.Bitsliced AesGcm.AesKey
  AesGcm.X86

/-! ## The instructions as Arm's -/

theorem InvShiftRows_eq (s : BitVec 128) : X86_64.InvShiftRows s = AESInvShiftRows s := rfl

theorem InvSubBytes_eq (s : BitVec 128) : X86_64.InvSubBytes s = AESInvSubBytes s := rfl

theorem InvMixColumns_eq (s : BitVec 128) : X86_64.InvMixColumns s = AESInvMixColumns s := rfl

/-- `AESDEC` is a middle round of Algorithm 4 (sections 5.3.1 to 5.3.4). -/
theorem vs_aesdec (s k : BitVec 128) :
    vs (X86_64.AESDEC s k) = Vector.zipWith (· ^^^ ·)
      (Aes.invMixColumns (Aes.invSubBytes (Aes.invShiftRows (vs s)))) (vs k) := by
  rw [X86_64.AESDEC, Armv8Dec.vs_xor, InvMixColumns_eq, InvSubBytes_eq, InvShiftRows_eq,
    ← ArmA64.AESIMC, vs_aesimc, vs_invSubBytes, vs_invShiftRows]

/-- `AESDECLAST` is Algorithm 4's last round. -/
theorem vs_aesdeclast (s k : BitVec 128) :
    vs (X86_64.AESDECLAST s k) = Vector.zipWith (· ^^^ ·)
      (Aes.invSubBytes (Aes.invShiftRows (vs s))) (vs k) := by
  rw [X86_64.AESDECLAST, Armv8Dec.vs_xor, InvSubBytes_eq, InvShiftRows_eq, vs_invSubBytes,
    vs_invShiftRows]

/-- `AESIMC` is `INVMIXCOLUMNS()` (section 5.3.3). -/
theorem vs_aesimc_x86 (x : BitVec 128) : vs (X86_64.AESIMC x) = Aes.invMixColumns (vs x) := by
  rw [X86_64.AESIMC, InvMixColumns_eq, ← ArmA64.AESIMC, vs_aesimc]

@[step] theorem aesdec_step (s k : BitVec 128) :
    core.core_arch.x86.aes._mm_aesdec_si128 s k ⦃ r => r = X86_64.AESDEC s k ⦄ := by
  simp [core.core_arch.x86.aes._mm_aesdec_si128, X86_64._mm_aesdec_si128]

@[step] theorem aesdeclast_step (s k : BitVec 128) :
    core.core_arch.x86.aes._mm_aesdeclast_si128 s k ⦃ r => r = X86_64.AESDECLAST s k ⦄ := by
  simp [core.core_arch.x86.aes._mm_aesdeclast_si128, X86_64._mm_aesdeclast_si128]

@[step] theorem aesimc_step (s : BitVec 128) :
    core.core_arch.x86.aes._mm_aesimc_si128 s ⦃ r => r = X86_64.AESIMC s ⦄ := by
  simp [core.core_arch.x86.aes._mm_aesimc_si128, X86_64._mm_aesimc_si128]

theorem rounds_eq : x86.block.AES128_ROUNDS = 10#usize := by
  unfold x86.block.AES128_ROUNDS; rfl

theorem rounds_pre (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) :
    (if rounds = 10#usize then (ok () : Result Unit)
      else massert ((rounds = 12#usize) || (rounds = 14#usize))) = ok () := by
  split
  · rfl
  · rename_i h10
    have : rounds.val = 14 := by
      rcases hnr with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h10
      · exact h
    simp [massert, UScalar.eq_of_val_eq (by simpa using this : rounds.val = (14#usize).val)]

/-! ## `invert_aesni` -/

theorem invert_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hr : rounds.val ≤ 14)
    (hk : KeysOk keys W rounds.val) (inv : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (i : Std.Usize) (hi1 : 1 ≤ i.val) (hi : i.val ≤ rounds.val)
    (h : ∀ j < i.val, sv (inv.val[j]!) = eqKey W rounds.val j)
    (hl : sv (inv.val[rounds.val]!) = eqKey W rounds.val rounds.val) :
    x86.aes.x86.invert_aesni_loop keys rounds inv i ⦃ r => InvOk r W rounds.val ⦄ := by
  unfold x86.aes.x86.invert_aesni_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 15#usize × Std.Usize) => rounds.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ rounds.val ∧
      (∀ j < x.2.val, sv (x.1.val[j]!) = eqKey W rounds.val j) ∧
      sv (x.1.val[rounds.val]!) = eqKey W rounds.val rounds.val)
  · rintro ⟨t, j⟩ ⟨hj1, hj, ht, htl⟩
    simp only at hj1 hj ht htl ⊢
    unfold x86.aes.x86.invert_aesni_loop.body
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨i1, hi1'⟩
      step as ⟨a1, ha1⟩
      step as ⟨u, hu⟩
      step as ⟨u1, hu1⟩
      step as ⟨a2, ha2⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1'⟩
      have hv : sv a2 = eqKey W rounds.val j.val := by
        rw [ha2, hu1, vs_aesimc_x86, hu, ha1, ← getElem!_pos, hi1', hk _ (by omega),
          eqKey_mid W rounds.val j.val hj1 (by scalar_tac)]
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro m hm
        rw [ht1, set_getElem! _ _ _ _ (by simpa using hj15)]
        split
        · rename_i e; rw [e]; exact hv
        · exact ht m (by scalar_tac)
      · rw [ht1, set_getElem!_ne _ _ _ _ (by scalar_tac)]
        exact htl
    · simp only [WP.spec_ok]
      intro m hm
      by_cases e : m = rounds.val
      · rw [e]; exact htl
      · exact ht m (by scalar_tac)
  · exact ⟨hi1, hi, h, hl⟩

theorem invert_aesni_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hr1 : 1 ≤ rounds.val) (hr : rounds.val ≤ 14)
    (hk : KeysOk keys W rounds.val) :
    x86.aes.x86.invert_aesni keys rounds ⦃ r => InvOk r W rounds.val ⦄ := by
  unfold x86.aes.x86.invert_aesni
  step as ⟨a1, ha1⟩
  step as ⟨inv1, hinv1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  have h15 : rounds.val < (15#usize : Std.Usize).val := by simp; omega
  apply invert_loop_spec keys W rounds hr hk a3 1#usize (by simp) (by simp; omega)
  · intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    rw [ha3, set_getElem!_ne _ _ _ _ (by omega)]
    show sv (inv1.val[(0#usize : Std.Usize).val]!) = _
    rw [hinv1, set_getElem!_eq _ _ _ (by simp), ha1, ← getElem!_pos, hk _ le_rfl, eqKey_zero]
  · rw [ha3, set_getElem!_eq _ _ _ h15, ha2, ← getElem!_pos, hk _ (by omega), eqKey_last _ _ hr1]

theorem invert_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hcpu : x86.cpuHasAesNi = true)
    (hnr : rounds.val = 10 ∨ rounds.val = 14) (hk : KeysOk keys W rounds.val) :
    x86.aes.x86.invert keys rounds ⦃ r => InvOk r W rounds.val ⦄ := by
  unfold x86.aes.x86.invert x86.aes.x86.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  have hpre := rounds_pre rounds hnr
  simp only [massert] at hpre
  rw [hpre]
  simp only [bind_ok]
  exact invert_aesni_spec keys W rounds (by omega) (by omega) hk

/-! ## `first_keys` -/

theorem first_keys_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (kept : Std.Array (Std.Array Std.U8 16#usize) 11#usize) (i : Std.Usize) (hi : i.val ≤ 11)
    (h : ∀ j < i.val, kept.val[j]! = keys.val[j]!) :
    x86.block.first_keys_loop keys kept i ⦃ r => ∀ j ≤ 10, r.val[j]! = keys.val[j]! ⦄ := by
  unfold x86.block.first_keys_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 11#usize × Std.Usize) => 11 - x.2.val)
    (fun x => x.2.val ≤ 11 ∧ ∀ j < x.2.val, x.1.val[j]! = keys.val[j]!)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold x86.block.first_keys_loop.body
    simp only [rounds_eq]
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt
      have hj11 : j.val < 11 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro m hm
      rw [ht1, set_getElem! _ _ _ _ (by simpa using hj11)]
      split
      · rename_i e; rw [e, ha]; exact (getElem!_pos _ _ _).symm
      · exact ht m (by scalar_tac)
    · simp only [WP.spec_ok]
      intro m hm
      exact ht m (by scalar_tac)
  · exact ⟨hi, h⟩

theorem first_keys_spec (cp : core.marker.Copy Octets16) (df : core.default.Default Octets16)
    (hdf : ∃ x, df.default = ok x) (keys : Std.Array Octets16 15#usize) :
    x86.block.first_keys cp df keys ⦃ r => ∀ j ≤ 10, r.val[j]! = keys.val[j]! ⦄ := by
  obtain ⟨x, hx⟩ := hdf
  unfold x86.block.first_keys
  rw [hx]
  simp only [bind_ok]
  apply first_keys_loop_spec keys _ 0#usize
  · simp
  · intro j hj
    simp at hj

/-! ## `decrypt_one_aesni` -/

theorem decrypt_loop_spec (inverse : Slice (Std.Array Std.U8 16#usize)) (rounds : Std.Usize)
    (W : _root_.Array Aes.Word) (B : Aes.State) (hlen : rounds.val < inverse.length)
    (hinv : ∀ j ≤ rounds.val, sv (inverse.val[j]!) = eqKey W rounds.val j) (s : BitVec 128)
    (round : Std.Usize) (hr1 : 1 ≤ round.val) (hr : round.val ≤ rounds.val)
    (hs : vs s = aft W B rounds.val (round.val - 1)) :
    x86.aes.x86.decrypt_one_aesni_loop inverse rounds s round ⦃ r =>
      vs r = aft W B rounds.val (rounds.val - 1) ⦄ := by
  unfold x86.aes.x86.decrypt_one_aesni_loop
  apply loop.spec_decr_nat
    (fun (x : BitVec 128 × Std.Usize) => rounds.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ rounds.val ∧ vs x.1 = aft W B rounds.val (x.2.val - 1))
  · rintro ⟨t, j⟩ ⟨hj1, hj, ht⟩
    simp only at hj1 hj ht ⊢
    unfold x86.aes.x86.decrypt_one_aesni_loop.body
    split
    · rename_i hlt
      step as ⟨a, ha⟩
      step as ⟨k, hk⟩
      step as ⟨s1, hs1⟩
      step as ⟨j1, hj1'⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hkey : vs k = eqKey W rounds.val j.val := by
        rw [hk, ha, ← getElem!_pos, hinv j.val (by scalar_tac)]
      have hjr : j.val < rounds.val := by scalar_tac
      rw [hj1', hs1, vs_aesdec, hkey, show j.val + 1 - 1 = j.val by omega]
      have e : j.val = (j.val - 1) + 1 := by omega
      rw [e]
      exact aft_succ W B rounds.val (j.val - 1) (by omega) _ ht
    · simp only [WP.spec_ok]
      have : j.val = rounds.val := by scalar_tac
      rw [show rounds.val - 1 = j.val - 1 by omega]
      exact ht
  · exact ⟨hr1, hr, hs⟩

/-- `decrypt_one_aesni` runs `INVCIPHER()` (FIPS 197 section 5.3) on one block, through the
equivalent inverse cipher of section 5.3.5. -/
theorem decrypt_one_aesni_spec (inverse : Slice (Std.Array Std.U8 16#usize)) (rounds : Std.Usize)
    (W : _root_.Array Aes.Word) (hr1 : 1 ≤ rounds.val) (hlen : rounds.val < inverse.length)
    (hinv : ∀ j ≤ rounds.val, sv (inverse.val[j]!) = eqKey W rounds.val j)
    (block : Std.Array Std.U8 16#usize) :
    x86.aes.x86.decrypt_one_aesni inverse rounds block ⦃ r =>
      sv r = Aes.invCipher (sv block) rounds.val W ⦄ := by
  unfold x86.aes.x86.decrypt_one_aesni
  step as ⟨b, hb⟩
  step as ⟨a, ha⟩
  step as ⟨k0, hk0⟩
  step as ⟨s, hs⟩
  have hs0 : vs s = aft W (sv block) rounds.val ((1#usize : Std.Usize).val - 1) := by
    rw [hs, Armv8Dec.vs_xor, hb, hk0, ha, ← getElem!_pos, hinv 0 (by omega)]
    exact aft_zero W _ _
  have hloop := decrypt_loop_spec inverse rounds W (sv block) hlen hinv s 1#usize (by simp)
    (by simp; omega) hs0
  step with hloop as ⟨s1, hs1⟩
  step as ⟨a1, ha1⟩
  step as ⟨k, hk⟩
  step as ⟨u, hu⟩
  step as ⟨r, hr⟩
  rw [hr, hu, vs_aesdeclast, hk, ha1, ← getElem!_pos, hinv _ le_rfl]
  exact aft_last W _ rounds.val hr1 _ hs1

theorem decrypt_one_spec (inverse : Slice (Std.Array Std.U8 16#usize)) (rounds : Std.Usize)
    (W : _root_.Array Aes.Word) (hcpu : x86.cpuHasAesNi = true)
    (hnr : rounds.val = 10 ∨ rounds.val = 14) (hlen : rounds.val < inverse.length)
    (hinv : ∀ j ≤ rounds.val, sv (inverse.val[j]!) = eqKey W rounds.val j)
    (block : Std.Array Std.U8 16#usize) :
    x86.aes.x86.decrypt_one inverse rounds block ⦃ r =>
      sv r = Aes.invCipher (sv block) rounds.val W ⦄ := by
  unfold x86.aes.x86.decrypt_one x86.aes.x86.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  have hpre := rounds_pre rounds hnr
  have hpre2 : massert (Slice.len inverse > rounds) = ok () := by
    have : rounds < Slice.len inverse := by scalar_tac
    simp [massert, this]
  simp only [massert] at hpre hpre2
  rw [hpre]
  simp only [bind_ok]
  rw [hpre2]
  simp only [bind_ok]
  exact decrypt_one_aesni_spec inverse rounds W (by omega) hlen hinv block

/-! ## `Inverse::aes_ni` and `decrypt` -/

/-- `a` holds the inverse cipher's eleven round keys of AES-128 for the key `K`, on a CPU that
has AES-NI. -/
def AesNiDecKeyed (a : Std.Array (Std.Array Std.U8 16#usize) 11#usize) (K : Vector UInt8 16) :
    Prop :=
  x86.cpuHasAesNi = true ∧
    ∀ j ≤ 10, sv (a.val[j]!) = eqKey (Aes.keyExpansion 4 10 (toBytes K)) 10 j

theorem keyBytes_blk (key : Std.Array Std.U8 16#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (GhashHash.blk key) := by
  apply ByteArray.ext
  simp [keyBytes, GhashHash.blk, Std.Array.to_slice]
  rfl

/-- `Inverse::aes_ni(key)` keeps the inverse cipher's round keys of AES-128 for `key`, on a CPU
that has AES-NI (`invert` asserts it). -/
theorem inverse_aes_ni_spec (hcpu : x86.cpuHasAesNi = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.x86.block.Inverse.aes_ni key ⦃ d =>
      ∃ a, d = aes_gcm.x86.block.Inverse.AesNi a ∧ AesNiDecKeyed a (GhashHash.blk key) ⦄ := by
  unfold x86.block.Inverse.aes_ni
  simp only [lift, bind_ok]
  have hl : (Std.Array.to_slice key).length = 16 := by simp [Std.Array.to_slice]
  step with key_expansion_spec (Std.Array.to_slice key) (Or.inl hl) as ⟨w, nk, nr, hp, hw⟩
  rw [hl] at hp
  have e : nk = 4 ∧ nr = 10 := by simp only [Params] at hp; omega
  obtain ⟨rfl, rfl⟩ := e
  step with round_keys_spec w as ⟨fw, hfw⟩
  have hk : KeysOk fw (Aes.keyExpansion 4 10 (keyBytes (Std.Array.to_slice key))) 10 :=
    fun i hi => sv_roundKey w fw _ 10 (by omega) hw hfw i hi
  step
  rw [rounds_eq]
  step with invert_spec fw _ 10#usize hcpu (Or.inl rfl) hk as ⟨inv, hinv⟩
  step
  step with first_keys_spec _ _ default_ok inv as ⟨a, ha⟩
  step
  refine ⟨a, rfl, hcpu, fun j hj => ?_⟩
  rw [ha j hj, ← keyBytes_blk]
  exact hinv j hj

/-- FIPS 197 equation 5.1's inverse through AES-NI: `decrypt(octets)` returns
`INVCIPHER(octets, 10, KEYEXPANSION(K))`. -/
theorem aesni_decrypt_spec (a : Std.Array (Std.Array Std.U8 16#usize) 11#usize)
    (K : Vector UInt8 16) (h : AesNiDecKeyed a K) (octets : Std.Array Std.U8 16#usize) :
    aes_gcm.x86.block.Aes128Dec.decrypt (aes_gcm.x86.block.Inverse.AesNi a) octets ⦃ r =>
      GhashHash.blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (GhashHash.blk octets) ⦄ := by
  obtain ⟨hcpu, ha⟩ := h
  unfold x86.block.Aes128Dec.decrypt
  simp only [lift, bind_ok, rounds_eq]
  have hl : (10#usize : Std.Usize).val < (Std.Array.to_slice a).length := by
    simp [Std.Array.to_slice]
  step with decrypt_one_spec (Std.Array.to_slice a) 10#usize
    (Aes.keyExpansion 4 10 (toBytes K)) hcpu (Or.inl rfl) hl
    (fun j hj => by simpa [Std.Array.to_slice] using ha j hj) octets as ⟨r, hr⟩
  exact hr

end AesGcm.DecX86
