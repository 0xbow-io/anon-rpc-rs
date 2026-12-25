import AesGcm.Proofs.Armv8DecryptRound
import AesGcm.Proofs.Armv8Encrypt
import AesGcm.Proofs.Armv8Key
import AesGcm.Proofs.Wipe

/-!
# One block through `AESD` and `AESIMC`

`invert_aes` (`src/aes/armv8.rs`) turns the forward schedule into the equivalent inverse
cipher's round keys of FIPS 197 section 5.3.5 in the order the rounds use them (`eqKey`): round
key `Nr` first, `AESIMC` of round keys `Nr - 1` down to `1`, and round key `0` last.
`decrypt_one_aes` then keeps each state `s` so that `s ⊕ eqKey j` is Algorithm 3's state after
`j` middle rounds, and its last `AESD` and `EOR` give `INVCIPHER()` (section 5.3).
`Inverse::armv8` (`src/block.rs`) keeps the first eleven of those keys for AES-128.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Armv8Dec

open Aead.Spec ArmA64 AesGcm.Armv8 AesGcm.Bitsliced AesGcm.AesKey

/-! ## The intrinsics -/

@[step] theorem vaesdq_step (d k : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vaesdq_u8 d k ⦃ r => r = AESD d k ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vaesdq_u8, ArmA64.vaesdq_u8]

@[step] theorem vaesimcq_step (d : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vaesimcq_u8 d ⦃ r => r = AESIMC d ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vaesimcq_u8, ArmA64.vaesimcq_u8]

theorem rounds_eq : block.AES128_ROUNDS = 10#usize := by
  unfold block.AES128_ROUNDS; rfl

/-! ## `invert_aes` -/

/-- The octet arrays hold the inverse cipher's round keys `0` to `n` for the schedule `W`. -/
def InvOk (inv : Std.Array (Std.Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (n : Nat) : Prop :=
  ∀ j ≤ n, sv (inv.val[j]!) = eqKey W n j

theorem invert_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hr : rounds.val ≤ 14)
    (hk : KeysOk keys W rounds.val) (inv : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (i : Std.Usize) (hi1 : 1 ≤ i.val) (hi : i.val ≤ rounds.val)
    (h : ∀ j < i.val, sv (inv.val[j]!) = eqKey W rounds.val j)
    (hl : sv (inv.val[rounds.val]!) = eqKey W rounds.val rounds.val) :
    aes.armv8.invert_aes_loop keys rounds inv i ⦃ r => InvOk r W rounds.val ⦄ := by
  unfold aes.armv8.invert_aes_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 15#usize × Std.Usize) => rounds.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ rounds.val ∧
      (∀ j < x.2.val, sv (x.1.val[j]!) = eqKey W rounds.val j) ∧
      sv (x.1.val[rounds.val]!) = eqKey W rounds.val rounds.val)
  · rintro ⟨t, j⟩ ⟨hj1, hj, ht, htl⟩
    simp only at hj1 hj ht htl ⊢
    unfold aes.armv8.invert_aes_loop.body
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨a, back, ha, hback⟩
      step as ⟨i1, hi1'⟩
      step as ⟨a1, ha1⟩
      step as ⟨u, _, hu⟩
      step as ⟨u1, hu1⟩
      step as ⟨a2, ha2⟩
      step as ⟨j1, hj1'⟩
      have hv : sv a2 = eqKey W rounds.val j.val := by
        rw [ha2, hu1, vs_aesimc, hu, ha1, ← getElem!_pos, hi1', hk _ (by omega),
          eqKey_mid W rounds.val j.val hj1 (by scalar_tac)]
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro m hm
        rw [hback, set_getElem! _ _ _ _ (by simpa using hj15)]
        split
        · rename_i e; rw [e]; exact hv
        · exact ht m (by scalar_tac)
      · rw [hback, set_getElem!_ne _ _ _ _ (by scalar_tac)]
        exact htl
    · simp only [WP.spec_ok]
      intro m hm
      by_cases e : m = rounds.val
      · rw [e]; exact htl
      · exact ht m (by scalar_tac)
  · exact ⟨hi1, hi, h, hl⟩

/-- `invert_aes` returns the inverse cipher's round keys (section 5.3.5, Algorithm 5 in the
order Algorithm 4 reads them). -/
theorem invert_aes_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hr1 : 1 ≤ rounds.val) (hr : rounds.val ≤ 14)
    (hk : KeysOk keys W rounds.val) :
    aes.armv8.invert_aes keys rounds ⦃ r => InvOk r W rounds.val ⦄ := by
  unfold aes.armv8.invert_aes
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
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hcpu : cpuHasAes = true)
    (hnr : rounds.val = 10 ∨ rounds.val = 14) (hk : KeysOk keys W rounds.val) :
    aes.armv8.invert keys rounds ⦃ r => InvOk r W rounds.val ⦄ := by
  unfold aes.armv8.invert aes.armv8.available
  have hpre : massert ((rounds = 10#usize) || (rounds = 14#usize)) = ok () := by
    simp only [massert]
    rcases hnr with h | h
    · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (10#usize).val)]
    · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (14#usize).val)]
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  simp only [massert] at hpre
  rw [hpre]
  simp only [bind_ok]
  exact invert_aes_spec keys W rounds (by omega) (by omega) hk

/-! ## `first_keys` -/

theorem first_keys_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (kept : Std.Array (Std.Array Std.U8 16#usize) 11#usize) (i : Std.Usize) (hi : i.val ≤ 11)
    (h : ∀ j < i.val, kept.val[j]! = keys.val[j]!) :
    block.first_keys_loop keys kept i ⦃ r => ∀ j ≤ 10, r.val[j]! = keys.val[j]! ⦄ := by
  unfold block.first_keys_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 11#usize × Std.Usize) => 11 - x.2.val)
    (fun x => x.2.val ≤ 11 ∧ ∀ j < x.2.val, x.1.val[j]! = keys.val[j]!)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold block.first_keys_loop.body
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

/-- An AES block or round key as octets. -/
abbrev Octets16 := Std.Array Std.U8 16#usize

/-- `first_keys` keeps round keys `0` to `10`. -/
theorem first_keys_spec (cp : core.marker.Copy Octets16) (df : core.default.Default Octets16)
    (hdf : ∃ x, df.default = ok x) (keys : Std.Array Octets16 15#usize) :
    block.first_keys cp df keys ⦃ r => ∀ j ≤ 10, r.val[j]! = keys.val[j]! ⦄ := by
  obtain ⟨x, hx⟩ := hdf
  unfold block.first_keys
  rw [hx]
  simp only [bind_ok]
  apply first_keys_loop_spec keys _ 0#usize
  · simp
  · intro j hj
    simp at hj

theorem default_ok : ∃ x : Octets16,
    (core.default.DefaultArray 16#usize core.default.DefaultU8).default = ok x := by
  refine ⟨Std.Array.repeat 16#usize core.default.DefaultU8.default, ?_⟩
  simp only [core.default.DefaultArray.default, bind_tc_ok]

/-! ## `decrypt_one_aes` -/

theorem decrypt_loop_spec (NR : Std.Usize) (inverse : Slice (Std.Array Std.U8 16#usize))
    (W : _root_.Array Aes.Word) (B : Aes.State) (hlen : NR.val < inverse.length)
    (hinv : ∀ j ≤ NR.val, sv (inverse.val[j]!) = eqKey W NR.val j) (s : BitVec 128)
    (round : Std.Usize) (hr : round.val + 1 ≤ NR.val)
    (hs : Vector.zipWith (· ^^^ ·) (vs s) (eqKey W NR.val round.val) = aft W B NR.val round.val) :
    aes.armv8.decrypt_one_aes_loop NR inverse s round ⦃ r =>
      Vector.zipWith (· ^^^ ·) (vs r) (eqKey W NR.val (NR.val - 1)) =
        aft W B NR.val (NR.val - 1) ⦄ := by
  unfold aes.armv8.decrypt_one_aes_loop
  apply loop.spec_decr_nat
    (fun (x : BitVec 128 × Std.Usize) => NR.val - x.2.val)
    (fun x => x.2.val + 1 ≤ NR.val ∧
      Vector.zipWith (· ^^^ ·) (vs x.1) (eqKey W NR.val x.2.val) = aft W B NR.val x.2.val)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.armv8.decrypt_one_aes_loop.body
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      step as ⟨a, ha⟩
      step as ⟨k, _, hk⟩
      step as ⟨u, hu⟩
      step as ⟨s1, hs1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi, hs1, hu]
      apply dec_step _ _ W B NR.val j.val (by scalar_tac)
      rw [hk, ha, ← getElem!_pos, hinv j.val (by scalar_tac)]
      exact ht
    · simp only [WP.spec_ok]
      have : j.val = NR.val - 1 := by scalar_tac
      rw [← this]
      exact ht
  · exact ⟨hr, hs⟩

/-- `decrypt_one_aes` runs `INVCIPHER()` (FIPS 197 section 5.3) on one block, through the
equivalent inverse cipher of section 5.3.5. -/
theorem decrypt_one_aes_spec (NR : Std.Usize) (inverse : Slice (Std.Array Std.U8 16#usize))
    (W : _root_.Array Aes.Word) (hnr : NR.val = 10 ∨ NR.val = 14)
    (hlen : NR.val < inverse.length)
    (hinv : ∀ j ≤ NR.val, sv (inverse.val[j]!) = eqKey W NR.val j)
    (block : Std.Array Std.U8 16#usize) :
    aes.armv8.decrypt_one_aes NR inverse block ⦃ r =>
      sv r = Aes.invCipher (sv block) NR.val W ⦄ := by
  unfold aes.armv8.decrypt_one_aes
  have hpre : massert ((NR = 10#usize) || (NR = 14#usize)) = ok () := by
    simp only [massert]
    rcases hnr with h | h
    · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (10#usize).val)]
    · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (14#usize).val)]
  have hpre2 : massert (Slice.len inverse > NR) = ok () := by
    have : NR < Slice.len inverse := by scalar_tac
    simp [massert, this]
  rw [hpre]
  simp only [bind_ok]
  rw [hpre2]
  simp only [bind_ok]
  step as ⟨s, _, hs⟩
  have hloop := decrypt_loop_spec NR inverse W (sv block) hlen hinv s 0#usize
    (by simp; omega) (by rw [hs]; exact aft_zero W _ _)
  step with hloop as ⟨s1, hs1⟩
  have h1N : 1 ≤ NR.val := by omega
  step as ⟨i1, hi1⟩
  step as ⟨a, ha⟩
  step as ⟨k, _, hk⟩
  step as ⟨u, hu⟩
  step as ⟨a1, ha1⟩
  step as ⟨k', _, hk'⟩
  step as ⟨u3, hu3⟩
  step as ⟨r, hr⟩
  rw [hr, hu3, hu]
  apply dec_final _ _ _ W _ NR.val (by omega)
  · rw [hk, ha, ← getElem!_pos, hi1, hinv _ (by omega)]
    exact hs1
  · rw [hk', ha1, ← getElem!_pos, hinv _ le_rfl]

/-- `decrypt_one` runs `INVCIPHER()` on one block, on a CPU that has the AES instructions. -/
theorem decrypt_one_spec (inverse : Slice (Std.Array Std.U8 16#usize)) (rounds : Std.Usize)
    (W : _root_.Array Aes.Word) (hcpu : cpuHasAes = true)
    (hnr : rounds.val = 10 ∨ rounds.val = 14) (hlen : rounds.val < inverse.length)
    (hinv : ∀ j ≤ rounds.val, sv (inverse.val[j]!) = eqKey W rounds.val j)
    (block : Std.Array Std.U8 16#usize) :
    aes.armv8.decrypt_one inverse rounds block ⦃ r =>
      sv r = Aes.invCipher (sv block) rounds.val W ⦄ := by
  unfold aes.armv8.decrypt_one aes.armv8.available
  have hpre : massert ((rounds = 10#usize) || (rounds = 14#usize)) = ok () := by
    simp only [massert]
    rcases hnr with h | h
    · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (10#usize).val)]
    · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (14#usize).val)]
  have hpre2 : massert (Slice.len inverse > rounds) = ok () := by
    have : rounds < Slice.len inverse := by scalar_tac
    simp [massert, this]
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  simp only [massert] at hpre hpre2
  rw [hpre]
  simp only [bind_ok]
  rw [hpre2]
  simp only [bind_ok]
  rcases hnr with h | h
  · rw [h]
    have e : rounds = 10#usize := UScalar.eq_of_val_eq (by simpa using h)
    subst e
    exact decrypt_one_aes_spec 10#usize inverse W (Or.inl rfl) hlen hinv block
  · rw [h]
    have e : rounds = 14#usize := UScalar.eq_of_val_eq (by simpa using h)
    subst e
    exact decrypt_one_aes_spec 14#usize inverse W (Or.inr rfl) hlen hinv block

/-! ## `Inverse::armv8` -/

/-- `Inverse::armv8` keeps the inverse cipher's eleven round keys of AES-128 for the key, on a
CPU that has the AES instructions. -/
theorem inverse_armv8_spec (key : Std.Array Std.U8 16#usize) (hcpu : cpuHasAes = true) :
    block.Inverse.armv8 key ⦃ d => ∃ a, d = block.Inverse.Armv8 a ∧
      ∀ j ≤ 10, sv (a.val[j]!) =
        eqKey (Aes.keyExpansion 4 10 (keyBytes (Std.Array.to_slice key))) 10 j ⦄ := by
  unfold block.Inverse.armv8
  simp only [lift, bind_ok]
  have hl : (Std.Array.to_slice key).length = 16 := by simp [Std.Array.to_slice]
  have hl' : (Slice.len (Std.Array.to_slice key)).val = (Std.Array.to_slice key).length := by simp
  have hq : ∀ c : Std.Usize, Slice.len (Std.Array.to_slice key) = c ↔
      (Std.Array.to_slice key).length = c.val := fun c => by
    rw [← hl']; exact UScalar.eq_equiv _ c
  unfold aes.armv8.expand aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte, hq, hl]
  simp only [show ((16#usize : Std.Usize).val) = 16 from rfl, decide_true, Bool.true_or,
    ↓reduceIte, bind_ok]
  step with expand128_spec (Std.Array.to_slice key) hl as ⟨fw, hfw⟩
  rw [rounds_eq]
  step with invert_spec fw _ 10#usize hcpu (Or.inl rfl) hfw as ⟨inv, hinv⟩
  step
  step with first_keys_spec _ _ default_ok inv as ⟨a, ha⟩
  step
  exact ⟨a, rfl, fun j hj => by rw [ha j hj]; exact hinv j hj⟩

end AesGcm.Armv8Dec
