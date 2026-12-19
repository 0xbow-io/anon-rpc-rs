import AesGcm.Proofs.Armv8Round
import AesGcm.Proofs.AesKey
import AesGcm.FunsExternal

/-!
# Four blocks through `AESE` and `AESMC`

`encrypt4_aes` and `encrypt_block` (`src/aes/armv8.rs`) keep each state `s` so that
`s ⊕ roundKey r` is Algorithm 1's state before round `r + 1`: the instructions add the round key
first, so the state between two of them is Algorithm 1's with its round key taken out (`Mid`).
On round keys that hold the schedule, both compute `CIPHER()` (FIPS 197 section 5.1).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Armv8

open Aead.Spec ArmA64 AesGcm.Bitsliced AesGcm.AesKey AeadCiphers.Lanes

/-! ## The intrinsics, the loads and the stores -/

@[step] theorem vaeseq_step (d k : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vaeseq_u8 d k ⦃ r => r = AESE d k ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vaeseq_u8, ArmA64.vaeseq_u8]

@[step] theorem vaesmcq_step (d : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vaesmcq_u8 d ⦃ r => r = AESMC d ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vaesmcq_u8, ArmA64.vaesmcq_u8]

@[step] theorem veorq_u8_step (a b : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.veorq_u8 a b ⦃ r => r = EOR a b ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.veorq_u8, ArmA64.veorq]

@[step] theorem vdupq_n_u8_step (v : Std.U8) :
    core.core_arch.arm_shared.neon.generated.vdupq_n_u8 v ⦃ r => r = DUP 8 v.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vdupq_n_u8, ArmA64.vdupq_n_u8]

@[step] theorem vreinterpretq_u32_u8_step (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8 a ⦃ r => r = a ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8, ArmA64.vreinterpretq]

@[step] theorem vreinterpretq_u8_u32_step (a : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32 a ⦃ r => r = a ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32, ArmA64.vreinterpretq]

/-- Octet `i` of `LD1` from `at` is octet `at + i` of the list. -/
theorem vs_ld1_getElem (l : List Std.U8) (at_ i : Nat) (hi : i < 16) :
    (vs (ld1Octets l at_))[i] = UInt8.ofBitVec (l.getD (at_ + i) 0#u8).bv := by
  rw [vs_getElem _ _ hi, ld1Octets, ArmA64.vld1q_u8, elem_LD1 _ _ hi]

@[step] theorem load_step (a : Array Std.U8 16#usize) :
    aes.armv8.load a ⦃ r => r = ld1Octets a.val 0 ∧ vs r = sv a ⦄ := by
  simp only [aes.armv8.load, WP.spec_ok, true_and]
  apply Vector.ext
  intro i hi
  rw [vs_ld1_getElem _ _ _ hi, sv_getElem _ _ hi]
  have hl : i < a.val.length := by simp; exact hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem st1Into_getElem! (l : List Std.U8) (at_ : Nat) (v : BitVec 128) (h : at_ + 16 ≤ l.length)
    (j : Nat) (hj : j < l.length) :
    (st1Into l at_ v)[j]! = if at_ ≤ j ∧ j < at_ + 16 then ⟨elem v (j - at_) 8⟩ else l[j]! := by
  rw [getElem!_pos _ _ (by rw [st1Into_length _ _ _ h]; exact hj), getElem!_pos l j hj]
  simp only [st1Into, st1Octets]
  split
  · rename_i hc
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp
    congr 2
    simp; omega
  · rename_i hc
    by_cases h1 : j < at_
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1
      simp; omega

@[step] theorem store_step (b : Array Std.U8 16#usize) (v : BitVec 128) :
    aes.armv8.store b v ⦃ r => sv r = vs v ⦄ := by
  simp only [aes.armv8.store, WP.spec_ok]
  have hb : b.val.length = 16 := by simp
  apply Vector.ext
  intro i hi
  rw [sv_getElem _ _ hi, vs_getElem _ _ hi]
  have := st1Into_getElem! b.val 0 v (by omega) i (by omega)
  simp only [Nat.zero_le, zero_add, true_and, hi, ↓reduceIte, Nat.sub_zero] at this
  simp only [← getElem!_pos, Array.from_val, this]

/-! ## The states between the instructions -/

/-- The state register `v` holds is Algorithm 1's state before round `r + 1` with round key `r`
taken out, for the input `B`. -/
def Mid (v : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (r : Nat) : Prop :=
  Vector.zipWith (· ^^^ ·) (vs v) (roundKey W r) = before W B (r + 1)

theorem mid_init (v : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (h : vs v = B) :
    Mid v W B 0 := by
  rw [Mid, h, ← addRoundKey_eq]; rfl

/-- `AESMC(AESE(s, k))` runs one middle round. -/
theorem mid_step (v k : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (r : Nat)
    (h : Mid v W B r) (hk : vs k = roundKey W r) : Mid (AESMC (AESE v k)) W B (r + 1) := by
  rw [Mid, ← addRoundKey_eq, vs_aesmc, vs_aese, hk, h]
  exact (before_succ W B (r + 1) (by omega)).symm

/-- `EOR(AESE(s, k), k')` runs the last round: the result is `CIPHER(B)`. -/
theorem mid_final (v k k' : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (n : Nat)
    (hn : 1 ≤ n) (h : Mid v W B (n - 1)) (hk : vs k = roundKey W (n - 1))
    (hk' : vs k' = roundKey W n) : vs (EOR (AESE v k) k') = Aes.cipher B n W := by
  rw [cipher_eq, vs_eor, vs_aese, hk, hk', ← addRoundKey_eq, h, show n - 1 + 1 = n by omega]

/-- The round keys as octets hold the schedule `W` up to round `n`. -/
def KeysOk (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word) (n : Nat) :
    Prop :=
  ∀ i ≤ n, sv (keys.val[i]!) = roundKey W i

/-- The registers hold the schedule `W` up to round `n`. -/
def RegsOk (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (n : Nat) : Prop :=
  ∀ i ≤ n, vs (rk.val[i]!) = roundKey W i

theorem regs_update (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (i : Std.Usize)
    (v : BitVec 128) (hi : i.val < 15) (hv : vs v = roundKey W i.val)
    (h : ∀ j < i.val, vs (rk.val[j]!) = roundKey W j) :
    ∀ j < i.val + 1, vs ((rk.set i v).val[j]!) = roundKey W j := by
  intro j hj
  by_cases hji : j = i.val
  · subst hji
    rw [set_getElem!_eq _ _ _ (by simpa using hi)]
    exact hv
  · rw [set_getElem!_ne _ _ _ _ hji]
    exact h j (by omega)

/-! ## `encrypt4_aes` -/

theorem encrypt4_loop0_spec (keys : Array (Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hr : rounds.val ≤ 14)
    (hk : KeysOk keys W rounds.val) (rk : Array (BitVec 128) 15#usize) (i : Std.Usize)
    (hi : i.val ≤ rounds.val + 1) (h : ∀ j < i.val, vs (rk.val[j]!) = roundKey W j) :
    aes.armv8.encrypt4_aes_loop0 keys rounds rk i ⦃ r => RegsOk r W rounds.val ⦄ := by
  unfold aes.armv8.encrypt4_aes_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 15#usize × Std.Usize) => rounds.val + 1 - x.2.val)
    (fun x => x.2.val ≤ rounds.val + 1 ∧ ∀ j < x.2.val, vs (x.1.val[j]!) = roundKey W j)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.armv8.encrypt4_aes_loop0.body
    split
    · rename_i hle
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨v, _, hv⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj1, ht1]
      apply regs_update t W j v hj15 _ ht
      rw [hv, ha, ← getElem!_pos]
      exact hk j.val (by scalar_tac)
    · simp only [WP.spec_ok]
      intro j' hj'
      exact ht j' (by scalar_tac)
  · exact ⟨hi, h⟩

theorem encrypt4_loop1_spec (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word)
    (rounds : Std.Usize) (hr : rounds.val ≤ 14) (hr1 : 1 ≤ rounds.val) (hk : RegsOk rk W rounds.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) 4#usize) (round : Std.Usize)
    (hround : round.val < rounds.val) (hs : ∀ k < 4, Mid (s.val[k]!) W (B k) round.val) :
    aes.armv8.encrypt4_aes_loop1 rounds rk s round ⦃ r =>
      ∀ k < 4, Mid (r.val[k]!) W (B k) (rounds.val - 1) ⦄ := by
  unfold aes.armv8.encrypt4_aes_loop1
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 4#usize × Std.Usize) => rounds.val - x.2.val)
    (fun x => x.2.val < rounds.val ∧ ∀ k < 4, Mid (x.1.val[k]!) W (B k) x.2.val)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.armv8.encrypt4_aes_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨a0, ha0⟩
      step as ⟨k0, hk0⟩
      have hkey : vs k0 = roundKey W j.val := by
        rw [hk0, ← getElem!_pos]; exact hk j.val (by scalar_tac)
      step as ⟨e0, he0⟩
      step as ⟨m0, hm0⟩
      step as ⟨s1, hs1⟩
      step as ⟨a1, ha1⟩
      step as ⟨e1, he1⟩
      step as ⟨m1, hm1⟩
      step as ⟨s2, hs2⟩
      step as ⟨a2, ha2⟩
      step as ⟨e2, he2⟩
      step as ⟨m2, hm2⟩
      step as ⟨s3, hs3⟩
      step as ⟨a3, ha3⟩
      step as ⟨e3, he3⟩
      step as ⟨m3, hm3⟩
      step as ⟨s4, hs4⟩
      have hl : t.val.length = 4 := by simp
      have e : s4.val = [m0, m1, m2, m3] := by
        rw [hs4, hs3, hs2, hs1]
        simp only [Std.Array.set_val_eq]
        have : t.val = [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!] := by
          apply List.ext_getElem!
          · simp
          · intro n
            by_cases hn : n < 4
            · interval_cases n <;> rfl
            · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rw [this]
        rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk4
      rw [hi, e]
      have h0 := ht 0 (by omega)
      have h1 := ht 1 (by omega)
      have h2 := ht 2 (by omega)
      have h3 := ht 3 (by omega)
      rw [show j.val + 1 = j.val + 1 from rfl]
      interval_cases k
      · show Mid m0 W (B 0) (j.val + 1)
        rw [hm0, he0, ha0, ← getElem!_pos]
        exact mid_step _ _ W _ _ h0 hkey
      · show Mid m1 W (B 1) (j.val + 1)
        rw [hm1, he1, ha1, hs1, ← getElem!_pos, set_getElem!_ne _ _ _ _ (by simp)]
        exact mid_step _ _ W _ _ h1 hkey
      · show Mid m2 W (B 2) (j.val + 1)
        rw [hm2, he2, ha2, hs2, ← getElem!_pos, set_getElem!_ne _ _ _ _ (by simp), hs1,
          set_getElem!_ne _ _ _ _ (by simp)]
        exact mid_step _ _ W _ _ h2 hkey
      · show Mid m3 W (B 3) (j.val + 1)
        rw [hm3, he3, ha3, hs3, ← getElem!_pos, set_getElem!_ne _ _ _ _ (by simp), hs2,
          set_getElem!_ne _ _ _ _ (by simp), hs1, set_getElem!_ne _ _ _ _ (by simp)]
        exact mid_step _ _ W _ _ h3 hkey
    · simp only [WP.spec_ok]
      have : j.val = rounds.val - 1 := by scalar_tac
      rw [← this]
      exact ht
  · exact ⟨hround, hs⟩

/-- `encrypt4_aes` runs `CIPHER()` on each of four blocks. -/
theorem encrypt4_aes_spec (keys : Array (Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize)
    (hnr : rounds.val = 10 ∨ rounds.val = 12 ∨ rounds.val = 14) (hk : KeysOk keys W rounds.val)
    (blocks : Array (Array Std.U8 16#usize) 4#usize) :
    aes.armv8.encrypt4_aes keys rounds blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) rounds.val W ⦄ := by
  unfold aes.armv8.encrypt4_aes
  have hpre : (if rounds = 10#usize then (ok () : Result Unit)
      else massert ((rounds = 12#usize) || (rounds = 14#usize))) = ok () := by
    split
    · rfl
    · rename_i h10
      have : rounds.val = 12 ∨ rounds.val = 14 := by
        rcases hnr with h | h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h10
        · exact Or.inl h
        · exact Or.inr h
      simp only [massert]
      rcases this with h | h
      · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (12#usize).val)]
      · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (14#usize).val)]
  rw [hpre]
  simp only [bind_ok]
  step as ⟨z, _⟩
  step with encrypt4_loop0_spec keys W rounds (by omega) hk (Array.repeat 15#usize z) 0#usize
    (by simp) (by simp) as ⟨rk, hrk⟩
  step as ⟨b0, hb0⟩
  step as ⟨l0, _, hl0⟩
  step as ⟨b1, hb1⟩
  step as ⟨l1, _, hl1⟩
  step as ⟨b2, hb2⟩
  step as ⟨l2, _, hl2⟩
  step as ⟨b3, hb3⟩
  step as ⟨l3, _, hl3⟩
  step with encrypt4_loop1_spec rk W rounds (by omega) (by omega) hrk (blocksOf blocks)
    (Array.make 4#usize [l0, l1, l2, l3]) 0#usize (by simp; omega) (by
      intro k hk4
      have : sv (blocks.val[k]!) = blocksOf blocks k := rfl
      interval_cases k
      · exact mid_init _ _ _ (by rw [← this, getElem!_pos blocks.val 0 (by simp), ← hb0]; exact hl0)
      · exact mid_init _ _ _ (by rw [← this, getElem!_pos blocks.val 1 (by simp), ← hb1]; exact hl1)
      · exact mid_init _ _ _ (by rw [← this, getElem!_pos blocks.val 2 (by simp), ← hb2]; exact hl2)
      · exact mid_init _ _ _ (by rw [← this, getElem!_pos blocks.val 3 (by simp), ← hb3]; exact hl3)) as ⟨s, hs⟩
  have h1r : 1 ≤ rounds.val := by omega
  have h14 : rounds.val ≤ 14 := by omega
  step as ⟨i, hi⟩
  step as ⟨last, hlast⟩
  step as ⟨key, hkey⟩
  have hl : vs last = roundKey W (rounds.val - 1) := by
    rw [hlast, ← getElem!_pos, ← hi]; exact hrk i.val (by omega)
  have hk' : vs key = roundKey W rounds.val := by
    rw [hkey, ← getElem!_pos]; exact hrk rounds.val (by omega)
  have fin : ∀ (k : Nat) (v : BitVec 128), k < 4 → v = s.val[k]! →
      vs (EOR (AESE v last) key) = Aes.cipher (blocksOf blocks k) rounds.val W := by
    intro k v hk4 hv
    rw [hv]
    exact mid_final _ _ _ W _ _ (by omega) (hs k hk4) hl hk'
  step*
  have e0 : sv a5 = Aes.cipher (blocksOf blocks 0) rounds.val W := by
    rw [a5_post, uxt7_post, uxt6_post]
    exact fin 0 _ (by omega) (by rw [uxt5_post, getElem!_pos])
  have e1 : sv a7 = Aes.cipher (blocksOf blocks 1) rounds.val W := by
    rw [a7_post, uxt10_post, uxt9_post]
    exact fin 1 _ (by omega) (by rw [uxt8_post, getElem!_pos])
  have e2 : sv a9 = Aes.cipher (blocksOf blocks 2) rounds.val W := by
    rw [a9_post, uxt13_post, uxt12_post]
    exact fin 2 _ (by omega) (by rw [uxt11_post, getElem!_pos])
  have e3 : sv a11 = Aes.cipher (blocksOf blocks 3) rounds.val W := by
    rw [a11_post, uxt16_post, uxt15_post]
    exact fin 3 _ (by omega) (by rw [uxt14_post, getElem!_pos])
  intro k hk4
  show sv ((index_mut_back3 a11).val[k]!) = _
  rw [index_mut_back3_post, index_mut_back2_post, index_mut_back1_post, index_mut_back_post]
  simp only [set_getElem! _ _ _ _ (show (0#usize : Std.Usize).val < (4#usize : Std.Usize).val by simp),
    set_getElem! _ _ _ _ (show (1#usize : Std.Usize).val < (4#usize : Std.Usize).val by simp),
    set_getElem! _ _ _ _ (show (2#usize : Std.Usize).val < (4#usize : Std.Usize).val by simp),
    set_getElem! _ _ _ _ (show (3#usize : Std.Usize).val < (4#usize : Std.Usize).val by simp)]
  interval_cases k <;> simp <;> assumption

/-- FIPS 197 section 5.1 through the AES instructions: `encrypt4` runs `CIPHER()` on each of four
blocks, on a CPU that has them. -/
theorem encrypt4_spec (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (rounds : Std.Usize) (hcpu : cpuHasAes = true)
    (hnr : rounds.val = 10 ∨ rounds.val = 12 ∨ rounds.val = 14) (hk : KeysOk keys W rounds.val)
    (blocks : Array (Array Std.U8 16#usize) 4#usize) :
    aes.armv8.encrypt4 keys rounds blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) rounds.val W ⦄ := by
  unfold aes.armv8.encrypt4 aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  exact encrypt4_aes_spec keys W rounds hnr hk blocks

end AesGcm.Armv8
