import AesGcm.Proofs.X86Sse

/-!
# AES on x86_64

The x86_64 extraction's `Aes` (`src/aes/mod.rs`) holds the bitsliced schedule or the round keys
that `encrypt4_aesni` (`src/aes/x86.rs`) loads. `AESENC` is one middle round of FIPS 197's
Algorithm 1 and `AESENCLAST` its last round, so `encrypt4` runs `CIPHER()` (section 5.1) on each
of four blocks on either backend (`encrypt4_spec`), and `Aes::new` expands the key with
Algorithm 2 (`aes_new_spec`). The bitsliced code and the key expansion are the host extraction's,
whose proofs this module uses.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.X86

open Aead.Spec ArmA64 X86_64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Armv8

/-! ## ct-wipe's wipes return, for this extraction's traits -/

theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : x86.ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) (a : Std.Array T N) :
    ∃ r, x86.Array.Insts.Ct_wipeWipeWipe.wipe W a = ok r := by
  unfold x86.Array.Insts.Ct_wipeWipeWipe.wipe
  rw [Wipe.mapM_ok _ g hW]
  simp

@[step] theorem wipe_u8s {N : Std.Usize} (a : Std.Array Std.U8 N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U8.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq (x86.ct_wipe.wipe.Wipe.Blanket x86.U8.Insts.Ct_wipeWipePlain)
    (fun _ => 0#u8) (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u64s {N : Std.Usize} (a : Std.Array Std.U64 N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain)
    (fun _ => 0#u64) (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u8s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U8 M) N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U8.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U8 M, ∃ r, (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U8.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => array_wipe_eq _ (fun _ => 0#u8) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

/-! ## The intrinsics, the loads and the stores -/

@[step] theorem aesenc_step (s k : BitVec 128) :
    core.core_arch.x86.aes._mm_aesenc_si128 s k ⦃ r => r = AESENC s k ⦄ := by
  simp [core.core_arch.x86.aes._mm_aesenc_si128, X86_64._mm_aesenc_si128]

@[step] theorem aesenclast_step (s k : BitVec 128) :
    core.core_arch.x86.aes._mm_aesenclast_si128 s k ⦃ r => r = AESENCLAST s k ⦄ := by
  simp [core.core_arch.x86.aes._mm_aesenclast_si128, X86_64._mm_aesenclast_si128]

@[step] theorem xor_step (a b : BitVec 128) :
    core.core_arch.x86.sse2._mm_xor_si128 a b ⦃ r => r = a ^^^ b ⦄ := by
  simp [core.core_arch.x86.sse2._mm_xor_si128, X86_64._mm_xor_si128, PXOR]

@[step] theorem setzero_step :
    core.core_arch.x86.sse2._mm_setzero_si128 ⦃ _ => True ⦄ := by
  simp [core.core_arch.x86.sse2._mm_setzero_si128]

@[step] theorem load_step (a : Std.Array Std.U8 16#usize) :
    x86.aes.x86.load a ⦃ r => vs r = sv a ⦄ := by
  step with load_bv a as ⟨r, hr⟩
  rw [hr]
  apply Vector.ext
  intro i hi
  have hl : i < a.val.length := by simp; exact hi
  rw [vs_ld1_getElem _ _ _ hi, sv_getElem _ _ hi, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl]
  rfl

@[step] theorem octets_step (v : BitVec 128) :
    x86.aes.x86.octets v ⦃ r => sv r = vs v ⦄ := by
  step with octets_val v as ⟨r, hr⟩
  apply Vector.ext
  intro i hi
  rw [sv_getElem _ _ hi, vs_getElem _ _ hi]
  simp only [hr, st1Octets, List.getElem_map, List.getElem_range]

/-! ## The rounds -/

theorem vs_xor (a b : BitVec 128) :
    vs (a ^^^ b) = Vector.zipWith (· ^^^ ·) (vs a) (vs b) := by
  rw [← vs_eor, EOR_eq]

/-- `AESENC` on Algorithm 1's state and a round key is one middle round (section 5.1). -/
theorem vs_aesenc (s k : BitVec 128) :
    vs (AESENC s k) = Vector.zipWith (· ^^^ ·)
      (Aes.mixColumns (Aes.shiftRows (Aes.subBytes (vs s)))) (vs k) := by
  have h := vs_aesmc (AESSubBytes (AESShiftRows s))
  rw [AESMC] at h
  rw [AESENC_eq, vs_xor, h, vs_subBytes, vs_shiftRows, subBytes_shiftRows]

/-- `AESENCLAST` is the last round, which has no `MIXCOLUMNS()`. -/
theorem vs_aesenclast (s k : BitVec 128) :
    vs (AESENCLAST s k) = Vector.zipWith (· ^^^ ·) (Aes.shiftRows (Aes.subBytes (vs s))) (vs k) := by
  rw [AESENCLAST_eq, vs_xor, vs_subBytes, vs_shiftRows, subBytes_shiftRows]

theorem round_init (v k : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (h : vs v = B)
    (hk : vs k = roundKey W 0) : vs (v ^^^ k) = before W B 1 := by
  rw [vs_xor, h, hk, ← addRoundKey_eq]; rfl

theorem round_step (v k : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (r : Nat)
    (hr : 1 ≤ r) (h : vs v = before W B r) (hk : vs k = roundKey W r) :
    vs (AESENC v k) = before W B (r + 1) := by
  rw [vs_aesenc, h, hk, ← addRoundKey_eq, before_succ W B r hr]; rfl

theorem round_last (v k : BitVec 128) (W : _root_.Array Aes.Word) (B : Aes.State) (n : Nat)
    (h : vs v = before W B n) (hk : vs k = roundKey W n) :
    vs (AESENCLAST v k) = Aes.cipher B n W := by
  rw [vs_aesenclast, h, hk, ← addRoundKey_eq, cipher_eq]

/-! ## `encrypt4_aesni` -/

theorem loop0_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize) (hr : rounds.val ≤ 14)
    (hk : KeysOk keys W rounds.val) (rk : Std.Array (BitVec 128) 15#usize) (i : Std.Usize)
    (hi : i.val ≤ rounds.val + 1) (h : ∀ j < i.val, vs (rk.val[j]!) = roundKey W j) :
    x86.aes.x86.encrypt4_aesni_loop0 keys rounds rk i ⦃ r => RegsOk r W rounds.val ⦄ := by
  unfold x86.aes.x86.encrypt4_aesni_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (BitVec 128) 15#usize × Std.Usize) => rounds.val + 1 - x.2.val)
    (fun x => x.2.val ≤ rounds.val + 1 ∧ ∀ j < x.2.val, vs (x.1.val[j]!) = roundKey W j)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold x86.aes.x86.encrypt4_aesni_loop0.body
    split
    · rename_i hle
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨v, hv⟩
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

theorem four_eta (t : Std.Array (BitVec 128) 4#usize) :
    t.val = [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!] := by
  apply List.ext_getElem!
  · simp
  · intro n
    by_cases hn : n < 4
    · interval_cases n <;> rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]

theorem loop1_spec (rk : Std.Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word)
    (rounds : Std.Usize) (hr : rounds.val ≤ 14) (hk : RegsOk rk W rounds.val)
    (B : Nat → Aes.State) (s : Std.Array (BitVec 128) 4#usize) (round : Std.Usize)
    (h1 : 1 ≤ round.val) (hround : round.val ≤ rounds.val)
    (hs : ∀ k < 4, vs (s.val[k]!) = before W (B k) round.val) :
    x86.aes.x86.encrypt4_aesni_loop1 rounds rk s round ⦃ r =>
      ∀ k < 4, vs (r.val[k]!) = before W (B k) rounds.val ⦄ := by
  unfold x86.aes.x86.encrypt4_aesni_loop1
  apply loop.spec_decr_nat
    (fun (x : Std.Array (BitVec 128) 4#usize × Std.Usize) => rounds.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ rounds.val ∧
      ∀ k < 4, vs (x.1.val[k]!) = before W (B k) x.2.val)
  · rintro ⟨t, j⟩ ⟨hj1, hj, ht⟩
    simp only at hj1 hj ht ⊢
    unfold x86.aes.x86.encrypt4_aesni_loop1.body
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨a0, ha0⟩
      step as ⟨k0, hk0⟩
      have hkey : vs k0 = roundKey W j.val := by
        rw [hk0, ← getElem!_pos]; exact hk j.val (by scalar_tac)
      step as ⟨m0, hm0⟩
      step as ⟨s1, hs1⟩
      step as ⟨a1, ha1⟩
      step as ⟨m1, hm1⟩
      step as ⟨s2, hs2⟩
      step as ⟨a2, ha2⟩
      step as ⟨m2, hm2⟩
      step as ⟨s3, hs3⟩
      step as ⟨a3, ha3⟩
      step as ⟨m3, hm3⟩
      step as ⟨s4, hs4⟩
      step as ⟨i, hi⟩
      have e : s4.val = [m0, m1, m2, m3] := by
        rw [hs4, hs3, hs2, hs1]
        simp only [Std.Array.set_val_eq]
        rw [four_eta t]
        rfl
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro k hk4
      rw [hi, e]
      have t0 := ht 0 (by omega)
      have t1 := ht 1 (by omega)
      have t2 := ht 2 (by omega)
      have t3 := ht 3 (by omega)
      interval_cases k
      · show vs m0 = _
        rw [hm0, ha0, ← getElem!_pos]
        exact round_step _ _ W _ _ hj1 t0 hkey
      · show vs m1 = _
        rw [hm1, ha1, hs1, ← getElem!_pos, set_getElem!_ne _ _ _ _ (by simp)]
        exact round_step _ _ W _ _ hj1 t1 hkey
      · show vs m2 = _
        rw [hm2, ha2, hs2, ← getElem!_pos, set_getElem!_ne _ _ _ _ (by simp), hs1,
          set_getElem!_ne _ _ _ _ (by simp)]
        exact round_step _ _ W _ _ hj1 t2 hkey
      · show vs m3 = _
        rw [hm3, ha3, hs3, ← getElem!_pos, set_getElem!_ne _ _ _ _ (by simp), hs2,
          set_getElem!_ne _ _ _ _ (by simp), hs1, set_getElem!_ne _ _ _ _ (by simp)]
        exact round_step _ _ W _ _ hj1 t3 hkey
    · simp only [WP.spec_ok]
      have : j.val = rounds.val := by scalar_tac
      rw [← this]
      exact ht
  · exact ⟨h1, hround, hs⟩

theorem loop2_spec (rk : Std.Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word)
    (rounds : Std.Usize) (hr : rounds.val ≤ 14) (hk : RegsOk rk W rounds.val)
    (B : Nat → Aes.State) (s : Std.Array (BitVec 128) 4#usize)
    (hs : ∀ k < 4, vs (s.val[k]!) = before W (B k) rounds.val)
    (out : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.aes.x86.encrypt4_aesni_loop2 rounds rk s out 0#usize ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (B k) rounds.val W ⦄ := by
  unfold x86.aes.x86.encrypt4_aesni_loop2
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 4#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ ∀ k < x.2.val, blocksOf x.1 k = Aes.cipher (B k) rounds.val W)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold x86.aes.x86.encrypt4_aesni_loop2.body
    split
    · rename_i hlt
      have hj4 : j.val < 4 := by scalar_tac
      step as ⟨v, hv⟩
      step as ⟨k0, hk0⟩
      step as ⟨l, hl⟩
      step as ⟨a, ha⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk'
      have h4 : j.val < (4#usize : Std.Usize).val := hj4
      simp only [blocksOf]
      rw [ht1, set_getElem! _ _ _ _ h4]
      split
      · subst k
        rw [ha, hl]
        apply round_last
        · rw [hv, ← getElem!_pos]; exact hs j.val hj4
        · rw [hk0, ← getElem!_pos]; exact hk rounds.val (by omega)
      · exact ht k (by scalar_tac)
    · simp only [WP.spec_ok]
      intro k hk4
      exact ht k (by scalar_tac)
  · exact ⟨by simp, by simp⟩

/-- `encrypt4_aesni` runs `CIPHER()` on each of four blocks. -/
theorem encrypt4_aesni_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (rounds : Std.Usize)
    (hnr : rounds.val = 10 ∨ rounds.val = 12 ∨ rounds.val = 14) (hk : KeysOk keys W rounds.val)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.aes.x86.encrypt4_aesni keys rounds blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) rounds.val W ⦄ := by
  unfold x86.aes.x86.encrypt4_aesni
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
  step as ⟨z⟩
  step with loop0_spec keys W rounds (by omega) hk (Std.Array.repeat 15#usize z) 0#usize
    (by simp) (by simp) as ⟨rk, hrk⟩
  step as ⟨b0, hb0⟩
  step as ⟨l0, hl0⟩
  step as ⟨k0, hk0⟩
  have hkey : vs k0 = roundKey W 0 := by rw [hk0, ← getElem!_pos]; exact hrk 0 (by omega)
  step as ⟨x0, hx0⟩
  step as ⟨b1, hb1⟩
  step as ⟨l1, hl1⟩
  step as ⟨x1, hx1⟩
  step as ⟨b2, hb2⟩
  step as ⟨l2, hl2⟩
  step as ⟨x2, hx2⟩
  step as ⟨b3, hb3⟩
  step as ⟨l3, hl3⟩
  step as ⟨x3, hx3⟩
  step with loop1_spec rk W rounds (by omega) hrk (blocksOf blocks)
    (Std.Array.make 4#usize [x0, x1, x2, x3]) 1#usize (by simp) (by simp; omega) (by
      intro k hk4
      have : sv (blocks.val[k]!) = blocksOf blocks k := rfl
      interval_cases k
      · show vs x0 = _
        rw [hx0]; exact round_init _ _ _ _ (by
          rw [← this, getElem!_pos blocks.val 0 (by simp), ← hb0]; exact hl0) hkey
      · show vs x1 = _
        rw [hx1]; exact round_init _ _ _ _ (by
          rw [← this, getElem!_pos blocks.val 1 (by simp), ← hb1]; exact hl1) hkey
      · show vs x2 = _
        rw [hx2]; exact round_init _ _ _ _ (by
          rw [← this, getElem!_pos blocks.val 2 (by simp), ← hb2]; exact hl2) hkey
      · show vs x3 = _
        rw [hx3]; exact round_init _ _ _ _ (by
          rw [← this, getElem!_pos blocks.val 3 (by simp), ← hb3]; exact hl3) hkey) as ⟨s, hs⟩
  exact loop2_spec rk W rounds (by omega) hrk (blocksOf blocks) s hs _

/-! ## Either backend -/

/-- `c` holds the schedule `W` for `nr` rounds, on either backend. AES-NI also needs a CPU that
has the instructions, because `encrypt4` panics otherwise. -/
def AesHolds (c : x86.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  c.rounds.val = nr ∧ ((∃ s, c.schedule = x86.aes.Schedule.Portable s ∧ KeysHold s W nr) ∨
    x86.cpuHasAesNi = true ∧ ∃ keys, c.schedule = x86.aes.Schedule.AesNi keys ∧ KeysOk keys W nr)

/-- FIPS 197 section 5.1 on either backend: `encrypt4` runs `CIPHER()` on each of four blocks. -/
theorem encrypt4_spec (c : x86.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    x86.aes.Aes.encrypt4 c blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) nr W ⦄ := by
  obtain ⟨hr, hc⟩ := hc
  subst hr
  unfold x86.aes.Aes.encrypt4
  rcases hc with ⟨s, hs, hk⟩ | ⟨hcpu, keys, hs, hk⟩
  · rw [hs]
    simp only
    step with pack_spec blocks as ⟨q, hq⟩
    step with encrypt_spec s W c.rounds hnr hk q _ hq as ⟨q1, hq1⟩
    step with unpack_spec q1 _ hq1 as ⟨r, hr'⟩
    step*
  · rw [hs]
    simp only [x86.aes.x86.encrypt4, x86.aes.x86.available, hcpu, bind_ok, massert, ↓reduceIte]
    exact encrypt4_aesni_spec keys W c.rounds hnr hk blocks

/-- FIPS 197 section 5.1 on either backend: `encrypt1` runs `CIPHER()` on one block. -/
theorem encrypt1_spec (c : x86.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (block : Std.Array Std.U8 16#usize) :
    x86.aes.Aes.encrypt1 c block ⦃ r => sv r = Aes.cipher (sv block) nr W ⦄ := by
  unfold x86.aes.Aes.encrypt1
  simp only
  step with encrypt4_spec c nr W hc hnr as ⟨r, hr'⟩
  step as ⟨b, hb⟩
  step*
  have := hr' 0 (by omega)
  simp only [blocksOf] at this
  rw [hb, ← getElem!_pos, this]
  rfl

/-- `Aes::new` expands a 16-, 24- or 32-octet key with FIPS 197's Algorithm 2, on either
backend. -/
theorem aes_new_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (b : x86.aes.Backend)
    (hb : b = .AesNi → x86.cpuHasAesNi = true) :
    x86.aes.Aes.new key b ⦃ c => ∃ nk nr, Params key.length nk nr ∧
      AesHolds c nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold x86.aes.Aes.new
  step with parameters_spec (Slice.len key) (by simpa using h) as ⟨nk, nr, hp⟩
  have hl : (Slice.len key).val = key.length := by simp
  rw [hl] at hp
  cases b with
  | Portable =>
    simp only
    step with sliced_schedule_spec key nk.val nr.val hp nr rfl as ⟨s, hs⟩
    exact ⟨nk.val, nr.val, hp, rfl, Or.inl ⟨s, rfl, hs⟩⟩
  | AesNi =>
    simp only
    step with key_expansion_spec key h as ⟨w, nk', nr', hp', hw⟩
    obtain ⟨rfl, rfl⟩ := params_unique _ _ _ _ _ hp hp'
    have hnr : nr.val ≤ 14 := by simp only [Params] at hp; omega
    step with round_keys_spec w as ⟨keys, hk⟩
    step*
    exact ⟨nk.val, nr.val, hp, rfl, Or.inr ⟨hb rfl, keys, rfl,
      fun i hi => sv_roundKey w keys _ nr.val hnr hw hk i hi⟩⟩

theorem aes_detect_spec :
    x86.aes.Backend.detect ⦃ b => b = .AesNi → x86.cpuHasAesNi = true ⦄ := by
  unfold x86.aes.Backend.detect x86.aes.x86.available
  cases h : x86.cpuHasAesNi <;> simp

end AesGcm.X86
