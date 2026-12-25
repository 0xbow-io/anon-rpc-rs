import AesGcm.Proofs.Armv8Ctr

/-!
# `encrypt_one` and `ctr_xor` through `AESE` and `AESMC`

`encrypt_one` (`src/aes/armv8.rs`) runs `CIPHER()` on one block. `ctr_xor` encrypts two to four
counter blocks from `counter`, incrementing its low 32 bits as `inc_32` does, side by side, and
XORs them into the data.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Armv8

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop

theorem rounds_massert (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14) :
    massert ((NR = 10#usize) || (NR = 14#usize)) = ok () := by
  simp only [massert]
  rcases hnr with h | h
  · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (10#usize).val)]
  · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (14#usize).val)]

/-! ## `encrypt_one` -/

theorem encrypt_one_aes_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W NR.val) (block : Array Std.U8 16#usize) :
    aes.armv8.encrypt_one_aes NR keys block ⦃ r => sv r = Aes.cipher (sv block) NR.val W ⦄ := by
  unfold aes.armv8.encrypt_one_aes
  rw [rounds_massert NR hnr]
  simp only [bind_ok]
  step as ⟨z, _⟩
  have h0 : aes.armv8.encrypt_one_aes_loop NR keys (Array.repeat 15#usize z) 0#usize ⦃ r =>
      RegsOk r W NR.val ⦄ :=
    encrypt4_loop0_spec keys W NR (by omega) hk (Array.repeat 15#usize z) 0#usize (by simp) (by simp)
  step with h0 as ⟨rk, hrk⟩
  step as ⟨l, _, hl⟩
  step with encrypt_block_spec NR (by omega) (by omega) rk W hrk l as ⟨e, he⟩
  step as ⟨r, hr⟩
  rw [hr, he, hl]

/-- FIPS 197 section 5.1 through the AES instructions, on a CPU that has them: `encrypt_one`
runs `CIPHER()` on one block. -/
theorem encrypt_one_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (block : Array Std.U8 16#usize) :
    aes.armv8.encrypt_one keys rounds block ⦃ r =>
      sv r = Aes.cipher (sv block) rounds.val W ⦄ := by
  unfold aes.armv8.encrypt_one aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  rcases hnr with h | h
  · obtain rfl : rounds = 10#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.true_or, ↓reduceIte, bind_ok]
    exact encrypt_one_aes_spec 10#usize (by simp) keys W hk block
  · obtain rfl : rounds = 14#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.or_true, ↓reduceIte, bind_ok]
    exact encrypt_one_aes_spec 14#usize (by simp) keys W hk block

/-! ## `ctr_xor` -/

theorem ctr_group_fill_spec {N : Std.Usize} (hN : N.val ≤ 8) (X : Block) (base : BitVec 128)
    (first n : Std.U32) (hb : vs base = X) (hf : first.val = int X % 2 ^ 32)
    (s : Array (BitVec 128) N) :
    aes.armv8.ctr_group_loop0 base first n s 0#usize 0#u32 ⦃ r =>
      ∀ k < N.val, vs (r.1.val[k]!) = ofInt (incN (incN (int X) n.val) k) ⦄ := by
  unfold aes.armv8.ctr_group_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) N × Std.Usize × Std.U32) => N.val - x.2.1.val)
    (fun x => x.2.1.val ≤ N.val ∧ x.2.2.val = x.2.1.val ∧
      ∀ k < x.2.1.val, vs (x.1.val[k]!) = ofInt (incN (incN (int X) n.val) k))
  · rintro ⟨t, k, step⟩ ⟨hk, hst, ht⟩
    simp only at hk hst ht ⊢
    unfold aes.armv8.ctr_group_loop0.body
    split
    · rename_i hlt
      have hkN : k.val < N.val := by scalar_tac
      step as ⟨m, hm⟩
      step with counter_block_armv8 X base first m hb hf as ⟨v, hv⟩
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      step as ⟨s1, hs1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro j hj
      rw [ht1, set_getElem! _ _ _ _ (by simpa using hkN)]
      split
      · rename_i hjk
        have hmv : m.val = (n.val + k.val) % 2 ^ 32 := by
          rw [hm, ← hst]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
        rw [hjk, hv, hmv, incN_mod, incN_incN]
      · exact ht j (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < N.val := by scalar_tac
      intro j hj
      exact ht j (by omega)
  · exact ⟨by simp, by simp, by simp⟩

theorem ctr_group_round_spec {N : Std.Usize} (rk : Array (BitVec 128) 15#usize)
    (W : _root_.Array Aes.Word) (round : Std.Usize) (hr15 : round.val < 15)
    (hk : vs (rk.val[round.val]!) = roundKey W round.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) N)
    (hs : ∀ k < N.val, Mid (s.val[k]!) W (B k) round.val) :
    aes.armv8.ctr_group_loop1_loop0 rk s 0#usize round ⦃ r =>
      ∀ k < N.val, Mid (r.1.val[k]!) W (B k) (round.val + 1) ⦄ := by
  unfold aes.armv8.ctr_group_loop1_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) N × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ (∀ k < x.2.val, Mid (x.1.val[k]!) W (B k) (round.val + 1)) ∧
      ∀ k < N.val, x.2.val ≤ k → Mid (x.1.val[k]!) W (B k) round.val)
  · rintro ⟨t, k⟩ ⟨hkN, hd, hn⟩
    simp only at hkN hd hn ⊢
    unfold aes.armv8.ctr_group_loop1_loop0.body
    split
    · rename_i hlt
      have hkN' : k.val < N.val := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨key, hkey⟩
      step as ⟨e, he⟩
      step as ⟨m, hm⟩
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      have hmid : Mid m W (B k.val) (round.val + 1) := by
        rw [hm, he]
        refine mid_step _ _ W _ _ ?_ (by rw [hkey, ← getElem!_pos]; exact hk)
        rw [ha, ← getElem!_pos]
        exact hn k.val hkN' le_rfl
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [ht1, set_getElem! _ _ _ _ (by simpa using hkN')]
        split
        · rename_i hjk; rw [hjk]; exact hmid
        · exact hd j (by omega)
      · intro j hj hj'
        rw [ht1, set_getElem!_ne _ _ _ _ (by omega)]
        exact hn j hj (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < N.val := by scalar_tac
      intro j hj
      exact hd j (by omega)
  · exact ⟨by simp, by simp, fun k hk _ => hs k hk⟩

theorem ctr_group_rounds_spec {N : Std.Usize} (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) N) (k : Std.Usize)
    (hs : ∀ k < N.val, vs (s.val[k]!) = B k) :
    aes.armv8.ctr_group_loop1 NR rk s k 0#usize ⦃ r =>
      ∀ k < N.val, Mid (r.val[k]!) W (B k) (NR.val - 1) ⦄ := by
  unfold aes.armv8.ctr_group_loop1
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) N × Std.Usize × Std.Usize) => NR.val - x.2.2.val)
    (fun x => x.2.2.val < NR.val ∧ ∀ k < N.val, Mid (x.1.val[k]!) W (B k) x.2.2.val)
  · rintro ⟨t, k, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.armv8.ctr_group_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      step with ctr_group_round_spec rk W j (by omega) (hk j.val (by omega)) B t ht as ⟨s1, k1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj1]; exact hs1
    · simp only [WP.spec_ok]
      rw [show NR.val - 1 = j.val by scalar_tac]
      exact ht
  · exact ⟨by simp; omega, fun k hk => mid_init _ _ _ (hs k hk)⟩

theorem ctr_group_apply_spec {N : Std.Usize} (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (c : Nat) (s : Array (BitVec 128) N)
    (hs : ∀ k < N.val, Mid (s.val[k]!) W (ofInt (incN c k)) (NR.val - 1))
    (b0 : Slice Std.U8) (hl : b0.length = 16 * N.val) :
    aes.armv8.ctr_group_loop2 NR rk b0 s 0#usize ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) c b0 r b0.length ⦄ := by
  unfold aes.armv8.ctr_group_loop2
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧
      CtrDone (fun B => Aes.cipher B NR.val W) c b0 x.1 (16 * x.2.val))
  · rintro ⟨t, k⟩ ⟨hkN, ht⟩
    simp only at hkN ht ⊢
    unfold aes.armv8.ctr_group_loop2.body
    split
    · rename_i hlt
      have hkN' : k.val < N.val := by scalar_tac
      have htl : t.length = b0.length := ht.1
      step as ⟨a, ha⟩
      step as ⟨i, hi⟩
      step as ⟨key, hkey⟩
      step as ⟨e, he⟩
      step as ⟨key', hkey'⟩
      step as ⟨pad, hpad⟩
      step as ⟨at_, hat⟩
      step with load_at_step t at_ (by omega) as ⟨v, hv⟩
      step as ⟨x, hx⟩
      step with store_at_step t at_ x (by omega) as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      have hatv : at_.val = 16 * k.val := by omega
      have := ctr_store (fun B => Aes.cipher B NR.val W) c b0 t t1 at_.val pad
        (by rw [hatv]; exact ht) (by omega) (by omega) (by
          rw [hpad, he]
          have := mid_final a key key' W _ NR.val h1
            (by rw [ha, ← getElem!_pos]; exact hs k.val hkN')
            (by rw [hkey, ← getElem!_pos, ← hi]; exact hk i.val (by omega))
            (by rw [hkey', ← getElem!_pos]; exact hk NR.val le_rfl)
          rw [this, show at_.val / 16 = k.val by omega]) (by rw [ht1, hx, hv])
      rw [show 16 * k1.val = at_.val + 16 by omega]
      exact this
    · simp only [WP.spec_ok]
      have : ¬ k.val < N.val := by scalar_tac
      rw [hl, show 16 * N.val = 16 * k.val by omega]
      exact ht
  · exact ⟨by simp, by simp [CtrDone]⟩

/-- `ctr_group` XORs `N` whole blocks with the keystream from `inc_32^n(X)`. -/
theorem ctr_group_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14) (N : Std.Usize)
    (hN1 : 1 ≤ N.val) (hN8 : N.val ≤ 8) (rk : Array (BitVec 128) 15#usize)
    (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val) (X : Block) (base : BitVec 128)
    (first n : Std.U32) (hb : vs base = X) (hf : first.val = int X % 2 ^ 32)
    (lanes : Slice Std.U8) (hl : lanes.length = 16 * N.val) :
    aes.armv8.ctr_group NR N rk base first n lanes ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (int X) n.val) lanes r lanes.length ⦄ := by
  unfold aes.armv8.ctr_group
  rw [rounds_massert NR hnr]
  have h1 : 1 ≤ NR.val := by omega
  have h14 : NR.val ≤ 14 := by omega
  have hC : aes.armv8.CTR_LANES = 8#usize := by unfold aes.armv8.CTR_LANES; rfl
  have hN1' : (1#usize).val ≤ N.val := hN1
  have hN8' : N.val ≤ (8#usize).val := hN8
  simp only [hC, bind_ok, core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdUsize.le, liftFun2, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true hN1', decide_eq_true hN8', Bool.and_self, massert]
  step as ⟨i1, hi1⟩
  have hlen : Slice.len lanes = i1 := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; rw [hi1]; exact hl
  simp only [hlen, ↓reduceIte, bind_ok]
  step as ⟨z, _⟩
  step with ctr_group_fill_spec hN8 X base first n hb hf (Array.repeat N z) as ⟨s1, k, hs1⟩
  step with ctr_group_rounds_spec NR h1 h14 rk W hk (fun k => ofInt (incN (incN (int X) n.val) k))
    s1 k hs1 as ⟨s2, hs2⟩
  exact ctr_group_apply_spec NR h1 h14 rk W hk (incN (int X) n.val) s2 hs2 lanes hl

theorem ctr_xor_aes_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14) (N : Std.Usize)
    (hN2 : 2 ≤ N.val) (hN4 : N.val ≤ 4) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W NR.val) (counter : Array Std.U8 16#usize)
    (data : Slice Std.U8) (hl : data.length = 16 * N.val) :
    aes.armv8.ctr_xor_aes NR N keys counter data ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) (int (blk counter)) data r data.length ⦄ := by
  unfold aes.armv8.ctr_xor_aes
  rw [rounds_massert NR hnr]
  have h14 : NR.val ≤ 14 := by omega
  have hN2' : (2#usize).val ≤ N.val := hN2
  have hN4' : N.val ≤ (4#usize).val := hN4
  simp only [bind_ok, core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdUsize.le, liftFun2, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true hN2', decide_eq_true hN4', Bool.and_self, massert]
  step as ⟨i1, hi1⟩
  have hlen : Slice.len data = i1 := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; rw [hi1]; exact hl
  simp only [hlen, ↓reduceIte, bind_ok]
  step as ⟨z, _⟩
  have h0 : aes.armv8.ctr_xor_aes_loop NR keys (Array.repeat 15#usize z) 0#usize ⦃ r =>
      RegsOk r W NR.val ⦄ :=
    encrypt4_loop0_spec keys W NR h14 hk (Array.repeat 15#usize z) 0#usize (by simp) (by simp)
  step with h0 as ⟨rk, hrk⟩
  step as ⟨l, _, hl'⟩
  step as ⟨base, hbase⟩
  step as ⟨i, hi⟩
  step as ⟨i1', hi1'⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨first, hfirst⟩
  have hb : vs base = blk counter := by rw [hbase]; exact hl'
  have hdrop : (blk counter).toList.drop 12 = u8s [i, i1', i2, i3] := by
    apply List.ext_getElem
    · simp [blk, u8s]
    · intro m h1 h2
      simp only [u8s, List.length_map, List.length_cons, List.length_nil] at h2
      simp only [List.getElem_drop, blk, Vector.toList, List.getElem_map, u8s]
      interval_cases m <;> simp [*]
  have hf : first.val = int (blk counter) % 2 ^ 32 := by
    rw [int_mod_eq, hdrop, ← fromBE_toNat _ (by simp)]
    show first.bv.toNat = _
    rw [hfirst]
    rfl
  have := ctr_group_spec NR hnr N (by omega) (by omega) rk W hrk (blk counter) base first 0#u32
    hb hf data hl
  simpa [incN_zero] using this

theorem ctr_xor_rounds_spec' (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W NR.val) (counter : Array Std.U8 16#usize) (data : Slice Std.U8)
    (h16 : data.length % 16 = 0) (h2 : 32 ≤ data.length) (h4 : data.length ≤ 64) :
    aes.armv8.ctr_xor_rounds NR keys counter data ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) (int (blk counter)) data r data.length ⦄ := by
  unfold aes.armv8.ctr_xor_rounds
  have h32 : (32#usize).val ≤ data.length := by simpa using h2
  have h64 : data.length ≤ (64#usize).val := by simpa using h4
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, Slice.len_val,
    show (16#usize).val = 16 from rfl, h16, beq_self_eq_true, bind_ok, massert, ↓reduceIte,
    core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdUsize.le, liftFun2, Bool.false_eq_true, decide_eq_true h32,
    decide_eq_true h64, Bool.and_self]
  step as ⟨q, hq⟩
  have hlv : (Slice.len data).val = data.length := by simp
  have hqv : q.val = data.length / 16 := by rw [hq, hlv]
  have hcases : q.val = 2 ∨ q.val = 3 ∨ q.val = 4 := by omega
  rcases hcases with e | e | e
  · rw [e]
    exact ctr_xor_aes_spec NR hnr 2#usize (by decide) (by decide) keys W hk counter data
      (by rw [show (2#usize).val = 2 from rfl]; omega)
  · rw [e]
    exact ctr_xor_aes_spec NR hnr 3#usize (by decide) (by decide) keys W hk counter data
      (by rw [show (3#usize).val = 3 from rfl]; omega)
  · rw [e]
    exact ctr_xor_aes_spec NR hnr 4#usize (by decide) (by decide) keys W hk counter data
      (by rw [show (4#usize).val = 4 from rfl]; omega)

/-- SP 800-38D section 6.5's `GCTR` without the leading block, through the AES instructions, on
a CPU that has them: `ctr_xor` XORs two to four blocks with the keystream from `counter`, whose low
32 bits increment as `inc_32` does. -/
theorem ctr_xor_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (counter : Array Std.U8 16#usize) (data : Slice Std.U8)
    (h16 : data.length % 16 = 0) (h2 : 32 ≤ data.length) (h4 : data.length ≤ 64) :
    aes.armv8.ctr_xor keys rounds counter data ⦃ r =>
      CtrDone (fun B => Aes.cipher B rounds.val W) (int (blk counter)) data r data.length ⦄ := by
  unfold aes.armv8.ctr_xor aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  rcases hnr with h | h
  · obtain rfl : rounds = 10#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.true_or, ↓reduceIte, bind_ok]
    exact ctr_xor_rounds_spec' 10#usize (by simp) keys W hk counter data h16 h2 h4
  · obtain rfl : rounds = 14#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.or_true, ↓reduceIte, bind_ok]
    exact ctr_xor_rounds_spec' 14#usize (by simp) keys W hk counter data h16 h2 h4

end AesGcm.Armv8
