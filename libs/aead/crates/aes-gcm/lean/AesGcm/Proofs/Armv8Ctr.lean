import AesGcm.Proofs.Armv8Encrypt
import AesGcm.Proofs.GcmSeal
import AesGcm.Proofs.Wipe

/-!
# Counter mode through `AESE` and `AESMC`

`gctr_aes` (`src/aes/armv8.rs`) encrypts eight counter blocks at a time, then one at a time, then
the last partial block through `xor_partial`, and XORs the keystream into the buffer. On round keys that hold the
schedule it returns `CIPH_K(J_0)` and leaves `GCTR_K(inc_32(J_0), X)` in the buffer (SP 800-38D
section 6.5), like the portable `Gcm::gctr`.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Armv8

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop

/-! ## The loads and stores of the buffer -/

@[step] theorem load_at_step (b : Slice Std.U8) (at_ : Std.Usize) (h : at_.val + 16 ≤ b.length) :
    aes.armv8.load_at b at_ ⦃ r => r = ld1Octets b.val at_.val ⦄ := by
  simp [aes.armv8.load_at, h]

@[step] theorem store_at_step (b : Slice Std.U8) (at_ : Std.Usize) (v : BitVec 128)
    (h : at_.val + 16 ≤ b.length) :
    aes.armv8.store_at b at_ v ⦃ r => r.val = st1Into b.val at_.val v ⦄ := by
  simp [aes.armv8.store_at, h]

/-- XORing the keystream block at `at_` extends the octets done by 16. -/
theorem ctr_store (ciph : Block → Block) (c : Nat) (b0 b r : Slice Std.U8) (at_ : Nat)
    (pad : BitVec 128) (hd : CtrDone ciph c b0 b at_) (h16 : at_ % 16 = 0)
    (hat : at_ + 16 ≤ b0.length) (hpad : vs pad = ciph (ofInt (incN c (at_ / 16))))
    (hr : r.val = st1Into b.val at_ (EOR (ld1Octets b.val at_) pad)) :
    CtrDone ciph c b0 r (at_ + 16) := by
  obtain ⟨hl, hx, hs⟩ := hd
  have hlv : b.val.length = b0.val.length := by simpa [Slice.length] using hl
  have hatv : at_ + 16 ≤ b0.val.length := by simpa [Slice.length] using hat
  have hrl : r.val.length = b0.val.length := by rw [hr, st1Into_length _ _ _ (by omega), hlv]
  refine ⟨by simpa [Slice.length] using hrl, ?_, ?_⟩
  · intro j hj
    rw [hr, st1Into_getElem! _ _ _ (by omega) _ (by omega)]
    split
    · rename_i hc
      have hk : j - at_ < 16 := by omega
      have e : toU8 (⟨elem (EOR (ld1Octets b.val at_) pad) (j - at_) 8⟩ : Std.U8) =
          (vs (EOR (ld1Octets b.val at_) pad))[j - at_] := by
        rw [vs_getElem _ _ hk]; rfl
      rw [e, vs_eor, Vector.getElem_zipWith, vs_ld1_getElem _ _ _ hk, hpad,
        show at_ + (j - at_) = j by omega]
      have hg : b.val.getD j 0#u8 = b.val[j]! := by
        rw [getElem!_pos b.val j (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < b.val.length by omega)]
      rw [hg, hs j (by omega)]
      unfold ksByte
      have hv : ∀ v : Block, v[j % 16]'(by omega) = v[j - at_]'hk := fun v => by congr 1; omega
      rw [hv, show j / 16 = at_ / 16 by omega]
      rfl
    · rename_i hc
      exact hx j (by omega)
  · intro j hj
    by_cases hjl : j < b.val.length
    · rw [hr, st1Into_getElem! _ _ _ (by omega) _ hjl, ite_eq_right (by omega)]
      exact hs j (by omega)
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

/-- A run of `w` octets done in a slice of the buffer, written back, extends the octets done by
`w` and leaves the rest of the buffer as it was. -/
theorem ctr_splice_w (w : Nat) (ciph : Block → Block) (c : Nat) (b0 t run0 run1 r : Slice Std.U8)
    (o : Nat) (hd : CtrDone ciph c b0 t o) (h16 : o % 16 = 0) (ho : o + w ≤ b0.length)
    (hrun0 : run0.val = t.val.slice o (o + w)) (hr : CtrDone ciph (incN c (o / 16)) run0 run1 w)
    (hrv : r.val = t.val.setSlice! o run1.val) :
    CtrDone ciph c b0 r (o + w) := by
  obtain ⟨hl, hx, hs⟩ := hd
  obtain ⟨hl1, hx1, hs1⟩ := hr
  have htl : t.val.length = b0.val.length := by simpa [Slice.length] using hl
  have hr0l : run0.val.length = w := by
    rw [hrun0, List.slice_length]; simp [Slice.length] at ho; omega
  have hr1l : run1.val.length = w := by simpa [Slice.length, hr0l] using hl1
  have hb0 : o + w ≤ b0.val.length := by simpa [Slice.length] using ho
  have hrl : r.val.length = b0.val.length := by rw [hrv]; simp [htl]
  have hmid : ∀ j, o ≤ j → j < o + w → r.val[j]! = run1.val[j - o]! := by
    intro j hj1 hj2
    rw [hrv, List.getElem!_setSlice!_middle _ _ _ _ ⟨hj1, by omega, by omega⟩]
  have hrun : ∀ i < w, run0.val[i]! = b0.val[o + i]! := by
    intro i hi
    rw [hrun0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, hs (o + i) (by omega)]
  refine ⟨by simpa [Slice.length] using hrl, ?_, ?_⟩
  · intro j hj
    by_cases hjo : j < o
    · rw [hrv, List.getElem!_setSlice!_prefix _ _ _ _ hjo]
      exact hx j hjo
    · rw [hmid j (by omega) hj, hx1 (j - o) (by omega), hrun (j - o) (by omega),
        show o + (j - o) = j by omega]
      unfold ksByte
      have hv : ∀ v : Block, v[(j - o) % 16]'(by omega) = v[j % 16]'(by omega) :=
        fun v => by congr 1; omega
      rw [incN_incN, show o / 16 + (j - o) / 16 = j / 16 by omega, hv]
  · intro j hj
    rw [hrv, List.getElem!_setSlice!_suffix _ _ _ _ (by rw [hr1l]; omega)]
    exact hs j (by omega)

/-! ## The counter blocks -/

theorem INS32_3 (v : BitVec 128) (x : BitVec 8) (y : BitVec 8) (z : BitVec 8) (w : BitVec 8) :
    INS 32 3 v (w ++ z ++ y ++ x) = lanes8 (elem v 0 8) (elem v 1 8) (elem v 2 8) (elem v 3 8)
      (elem v 4 8) (elem v 5 8) (elem v 6 8) (elem v 7 8) (elem v 8 8) (elem v 9 8) (elem v 10 8)
      (elem v 11 8) x y z w := by
  simp only [INS]
  bits

/-- The octets of a 32-bit word, the most significant first. -/
theorem be_digits (x : BitVec 32) :
    x = be32 (BitVec.ofNat 8 (x.toNat / 256 ^ 3)) (BitVec.ofNat 8 (x.toNat / 256 ^ 2))
      (BitVec.ofNat 8 (x.toNat / 256)) (BitVec.ofNat 8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [be32, BitVec.toNat_append, BitVec.toNat_ofNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq]
  omega

@[step] theorem vsetq_lane_u32_3 (a : Std.U32) (v : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vsetq_lane_u32 3#i32 a v ⦃ r => r = INS 32 3 v a.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vsetq_lane_u32, ArmA64.vsetq_lane_u32]

/-- Section 6.2: `counter_block(base, first, n)` is `inc_32^n(X)` for the block `X` in `base`. -/
@[step] theorem counter_block_armv8 (X : Block) (base : BitVec 128) (first n : Std.U32)
    (hb : vs base = X) (hf : first.val = int X % 2 ^ 32) :
    aes.armv8.counter_block base first n ⦃ r => vs r = ofInt (incN (int X) n.val) ⦄ := by
  unfold aes.armv8.counter_block
  step as ⟨i, hi⟩
  have hiv : i.val = (int X % 2 ^ 32 + n.val) % 2 ^ 32 := by
    rw [hi, ← hf]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
  simp only [core.num.U32.swap_bytes, bind_ok]
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  have hrev : Reverse (N := 32) i.bv 8 = BitVec.ofNat 8 i.val ++ BitVec.ofNat 8 (i.val / 256) ++
      BitVec.ofNat 8 (i.val / 256 ^ 2) ++ BitVec.ofNat 8 (i.val / 256 ^ 3) := by
    conv_lhs => rw [be_digits i.bv, be32, Reverse_32_8]
    rfl
  rw [hr, hv, hrev, INS32_3]
  have hx := int_lt X
  have hd := fun j (hj : j < 16) => int_digit X j hj
  have hbe : ∀ j (hj : j < 16), (elem base j 8).toNat = int X / 256 ^ (15 - j) % 256 := by
    intro j hj
    rw [hd j hj, ← hb, vs_getElem _ _ hj]
    rfl
  apply Vector.ext
  intro k hk
  rw [vs_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
  apply UInt8.toNat_inj.mp
  rw [ofInt_getElem _ k hk]
  unfold incN
  interval_cases k <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, UInt8.toNat_ofBitVec,
      BitVec.toNat_ofNat, hiv, hbe _ (show 0 < 16 by omega), hbe _ (show 1 < 16 by omega),
      hbe _ (show 2 < 16 by omega), hbe _ (show 3 < 16 by omega), hbe _ (show 4 < 16 by omega),
      hbe _ (show 5 < 16 by omega), hbe _ (show 6 < 16 by omega), hbe _ (show 7 < 16 by omega),
      hbe _ (show 8 < 16 by omega), hbe _ (show 9 < 16 by omega), hbe _ (show 10 < 16 by omega),
      hbe _ (show 11 < 16 by omega)] <;> norm_num <;> omega

/-- Block `m` of the keystream from `inc_32(X)`, through a counter that wraps. -/
theorem counter_at (X : Block) (base : BitVec 128) (first n : Std.U32) (m : Nat)
    (hb : vs base = X) (hf : first.val = int X % 2 ^ 32) (hn : n.val = (1 + m) % 2 ^ 32) :
    aes.armv8.counter_block base first n ⦃ r => vs r = ofInt (incN (incN (int X) 1) m) ⦄ := by
  apply WP.spec_mono (counter_block_armv8 X base first n hb hf)
  intro r hr
  rw [hr, hn, incN_mod, incN_incN]

/-! ## `encrypt_block` -/

@[step] theorem encrypt_block_spec (NR : Std.Usize) (hnr : 1 ≤ NR.val) (hnr' : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (block : BitVec 128) :
    aes.armv8.encrypt_block NR rk block ⦃ r => vs r = Aes.cipher (vs block) NR.val W ⦄ := by
  unfold aes.armv8.encrypt_block
  apply WP.spec_bind (Pₘ := fun s : BitVec 128 => Mid s W (vs block) (NR.val - 1))
  · unfold aes.armv8.encrypt_block_loop
    apply loop.spec_decr_nat
      (fun (x : BitVec 128 × Std.Usize) => NR.val - x.2.val)
      (fun x => x.2.val < NR.val ∧ Mid x.1 W (vs block) x.2.val)
    · rintro ⟨t, j⟩ ⟨hj, ht⟩
      simp only at hj ht ⊢
      unfold aes.armv8.encrypt_block_loop.body
      step as ⟨i, hi⟩
      split
      · rename_i hlt
        step as ⟨k, hkj⟩
        step as ⟨e, he⟩
        step as ⟨m, hm⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi, hm, he]
        exact mid_step _ _ W _ _ ht (by rw [hkj, ← getElem!_pos]; exact hk j.val (by scalar_tac))
      · simp only [WP.spec_ok]
        rw [show NR.val - 1 = j.val by scalar_tac]
        exact ht
    · exact ⟨by simp; omega, mid_init _ _ _ rfl⟩
  intro s hs
  step as ⟨i, hi⟩
  step as ⟨k, hkj⟩
  step as ⟨e, he⟩
  step as ⟨k', hk'⟩
  step as ⟨r, hr⟩
  rw [hr, he]
  exact mid_final _ _ _ W _ _ hnr hs
    (by rw [hkj, ← getElem!_pos, ← hi]; exact hk i.val (by omega))
    (by rw [hk', ← getElem!_pos]; exact hk NR.val le_rfl)

/-! ## The loops of `gctr_aes` -/

theorem gctr_loop0_spec (keys : Array (Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (NR : Std.Usize) (hr : NR.val ≤ 14) (hk : KeysOk keys W NR.val)
    (rk : Array (BitVec 128) 15#usize) (i : Std.Usize) (hi : i.val ≤ NR.val + 1)
    (h : ∀ j < i.val, vs (rk.val[j]!) = roundKey W j) :
    aes.armv8.gctr_aes_loop0 NR keys rk i ⦃ r => RegsOk r W NR.val ⦄ :=
  encrypt4_loop0_spec keys W NR hr hk rk i hi h

theorem gctr_fill_spec (X : Block) (base : BitVec 128) (first n : Std.U32) (q : Nat)
    (hb : vs base = X) (hf : first.val = int X % 2 ^ 32) (hn : n.val = (1 + q) % 2 ^ 32)
    (s : Array (BitVec 128) 8#usize) :
    aes.armv8.gctr_aes_loop1_loop0 base first n s 0#usize 0#u32 ⦃ r =>
      ∀ k < 8, vs (r.1.val[k]!) = ofInt (incN (incN (int X) 1) (q + k)) ⦄ := by
  unfold aes.armv8.gctr_aes_loop1_loop0
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 8#usize × Std.Usize × Std.U32) => 8 - x.2.1.val)
    (fun x => x.2.1.val ≤ 8 ∧ x.2.2.val = x.2.1.val ∧
      ∀ k < x.2.1.val, vs (x.1.val[k]!) = ofInt (incN (incN (int X) 1) (q + k)))
  · rintro ⟨t, k, step⟩ ⟨hk, hst, ht⟩
    simp only at hk hst ht ⊢
    unfold aes.armv8.gctr_aes_loop1_loop0.body
    split
    · rename_i hlt
      have hk8 : k.val < 8 := by rw [← hC]; scalar_tac
      step as ⟨i, hi⟩
      have hiv : i.val = (1 + (q + k.val)) % 2 ^ 32 := by
        have : i.val = (n.val + step.val) % 2 ^ 32 := by
          rw [hi]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
        rw [this, hn, hst]; omega
      step with counter_at X base first i (q + k.val) hb hf hiv as ⟨v, hv⟩
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      step as ⟨s1, hs1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro j hj
      rw [ht1, set_getElem! _ _ _ _ (by simpa using hk8)]
      split
      · rename_i hjk; rw [hjk]; exact hv
      · exact ht j (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < aes.armv8.CTR_LANES.val := by scalar_tac
      intro j hj
      exact ht j (by omega)
  · exact ⟨by simp, by simp, by simp⟩

theorem gctr_round_spec (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word)
    (round : Std.Usize) (hr15 : round.val < 15) (hk : vs (rk.val[round.val]!) = roundKey W round.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) 8#usize)
    (hs : ∀ k < 8, Mid (s.val[k]!) W (B k) round.val) :
    aes.armv8.gctr_aes_loop1_loop1_loop0 rk s 0#usize round ⦃ r =>
      ∀ k < 8, Mid (r.1.val[k]!) W (B k) (round.val + 1) ⦄ := by
  unfold aes.armv8.gctr_aes_loop1_loop1_loop0
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ (∀ k < x.2.val, Mid (x.1.val[k]!) W (B k) (round.val + 1)) ∧
      ∀ k < 8, x.2.val ≤ k → Mid (x.1.val[k]!) W (B k) round.val)
  · rintro ⟨t, k⟩ ⟨hk8, hd, hn⟩
    simp only at hk8 hd hn ⊢
    unfold aes.armv8.gctr_aes_loop1_loop1_loop0.body
    split
    · rename_i hlt
      have hk8' : k.val < 8 := by rw [← hC]; scalar_tac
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
        exact hn k.val hk8' le_rfl
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [ht1, set_getElem! _ _ _ _ (by simpa using hk8')]
        split
        · rename_i hjk; rw [hjk]; exact hmid
        · exact hd j (by omega)
      · intro j hj hj'
        rw [ht1, set_getElem!_ne _ _ _ _ (by omega)]
        exact hn j hj (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < aes.armv8.CTR_LANES.val := by scalar_tac
      intro j hj
      exact hd j (by omega)
  · exact ⟨by simp, by simp, fun k hk _ => hs k hk⟩

theorem gctr_rounds_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) 8#usize) (k : Std.Usize)
    (hs : ∀ k < 8, vs (s.val[k]!) = B k) :
    aes.armv8.gctr_aes_loop1_loop1 NR rk s k 0#usize ⦃ r =>
      ∀ k < 8, Mid (r.val[k]!) W (B k) (NR.val - 1) ⦄ := by
  unfold aes.armv8.gctr_aes_loop1_loop1
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 8#usize × Std.Usize × Std.Usize) => NR.val - x.2.2.val)
    (fun x => x.2.2.val < NR.val ∧ ∀ k < 8, Mid (x.1.val[k]!) W (B k) x.2.2.val)
  · rintro ⟨t, k, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.armv8.gctr_aes_loop1_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      step with gctr_round_spec rk W j (by omega) (hk j.val (by omega)) B t ht as ⟨s1, k1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj1]; exact hs1
    · simp only [WP.spec_ok]
      rw [show NR.val - 1 = j.val by scalar_tac]
      exact ht
  · exact ⟨by simp; omega, fun k hk => mid_init _ _ _ (hs k hk)⟩

theorem gctr_apply_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (c q : Nat) (s : Array (BitVec 128) 8#usize)
    (hs : ∀ k < 8, Mid (s.val[k]!) W (ofInt (incN c (q + k))) (NR.val - 1))
    (b0 b : Slice Std.U8) (offset : Std.Usize) (ho : offset.val = 16 * q)
    (hl : offset.val + 128 ≤ b0.length)
    (hd : CtrDone (fun B => Aes.cipher B NR.val W) c b0 b offset.val) :
    aes.armv8.gctr_aes_loop1_loop2 NR b rk offset s 0#usize ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) c b0 r (offset.val + 128) ⦄ := by
  unfold aes.armv8.gctr_aes_loop1_loop2
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      CtrDone (fun B => Aes.cipher B NR.val W) c b0 x.1 (offset.val + 16 * x.2.val))
  · rintro ⟨t, k⟩ ⟨hk8, ht⟩
    simp only at hk8 ht ⊢
    unfold aes.armv8.gctr_aes_loop1_loop2.body
    split
    · rename_i hlt
      have hk8' : k.val < 8 := by rw [← hC]; scalar_tac
      have htl : t.length = b0.length := ht.1
      step as ⟨a, ha⟩
      step as ⟨i, hi⟩
      step as ⟨key, hkey⟩
      step as ⟨e, he⟩
      step as ⟨key', hkey'⟩
      step as ⟨pad, hpad⟩
      step as ⟨i1, hi1⟩
      step as ⟨at_, hat⟩
      step with load_at_step t at_ (by omega) as ⟨v, hv⟩
      step as ⟨x, hx⟩
      step with store_at_step t at_ x (by omega) as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      have hatv : at_.val = offset.val + 16 * k.val := by omega
      have := ctr_store (fun B => Aes.cipher B NR.val W) c b0 t t1 at_.val pad
        (by rw [hatv]; exact ht) (by omega) (by omega) (by
          rw [hpad, he]
          have := mid_final a key key' W _ NR.val h1
            (by rw [ha, ← getElem!_pos]; exact hs k.val hk8')
            (by rw [hkey, ← getElem!_pos, ← hi]; exact hk i.val (by omega))
            (by rw [hkey', ← getElem!_pos]; exact hk NR.val le_rfl)
          rw [this, show at_.val / 16 = q + k.val by omega]) (by rw [ht1, hx, hv])
      rw [show offset.val + 16 * k1.val = at_.val + 16 by omega]
      exact this
    · simp only [WP.spec_ok]
      have : ¬ k.val < aes.armv8.CTR_LANES.val := by scalar_tac
      rw [show offset.val + 128 = offset.val + 16 * k.val by omega]
      exact ht
  · exact ⟨by simp, by simpa using hd⟩

/-- The state of `gctr_aes`'s block loops: `offset` whole blocks are done and `n` is the next
block's counter. -/
def CtrInv (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8) (offset : Std.Usize)
    (n : Std.U32) : Prop :=
  ∃ q, offset.val = 16 * q ∧ offset.val ≤ b0.length ∧ n.val = (1 + q) % 2 ^ 32 ∧
    CtrDone ciph c b0 b offset.val

theorem gctr_loop1_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base z : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (b0 b : Slice Std.U8) (len offset : Std.Usize) (n : Std.U32)
    (hlen : len.val = b0.length)
    (h : CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b offset n) :
    aes.armv8.gctr_aes_loop1 NR z b rk base first len offset n ⦃ r =>
      CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 r.1 r.2.1 r.2.2 ⦄ := by
  unfold aes.armv8.gctr_aes_loop1
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  have hS : aes.armv8.CTR_STEP.val = 8 := by unfold aes.armv8.CTR_STEP; rfl
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 x.1 x.2.1 x.2.2)
  · rintro ⟨t, o, n⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hn, hd⟩ := ht
    unfold aes.armv8.gctr_aes_loop1.body
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · rename_i hge
      have h128 : o.val + 128 ≤ len.val := by
        have : i1.val ≤ i.val := hge
        omega
      step with gctr_fill_spec X base first n q hb hf hn (Array.repeat 8#usize z) as ⟨s1, k, hs1⟩
      step with gctr_rounds_spec NR h1 h14 rk W hk
        (fun k => ofInt (incN (incN (int X) 1) (q + k))) s1 k hs1 as ⟨s2, hs2⟩
      step with gctr_apply_spec NR h1 h14 rk W hk (incN (int X) 1) q s2 hs2 b0 t o hq (by omega) hd
        as ⟨t1, ht1⟩
      step as ⟨n1, hn1⟩
      step as ⟨o1, ho1⟩
      have ho1v : o1.val = o.val + 128 := by omega
      have hn1v : n1.val = (n.val + 8) % 2 ^ 32 := by
        rw [hn1]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits, hS]
      refine ⟨⟨q + 8, by omega, by omega, by rw [hn1v, hn]; omega, ?_⟩, by omega⟩
      rw [ho1v]; exact ht1
    · simp only [WP.spec_ok]
      exact ht'
  · exact h

theorem gctr_loop2_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (b0 b : Slice Std.U8) (len offset : Std.Usize) (n : Std.U32)
    (hlen : len.val = b0.length)
    (h : CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b offset n) :
    aes.armv8.gctr_aes_loop2 NR b rk base first len offset n ⦃ r =>
      CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 r.1 r.2.1 r.2.2 ∧
        len.val < r.2.1.val + 16 ⦄ := by
  unfold aes.armv8.gctr_aes_loop2
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 x.1 x.2.1 x.2.2)
  · rintro ⟨t, o, n⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hn, hd⟩ := ht
    have htl : t.length = b0.length := hd.1
    unfold aes.armv8.gctr_aes_loop2.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ len.val := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      step with counter_at X base first n q hb hf hn as ⟨cb, hcb⟩
      step with encrypt_block_spec NR h1 h14 rk W hk cb as ⟨pad, hpad⟩
      step with load_at_step t o (by omega) as ⟨v, hv⟩
      step as ⟨x, hx⟩
      step with store_at_step t o x (by omega) as ⟨t1, ht1⟩
      step as ⟨n1, hn1⟩
      step as ⟨o1, ho1⟩
      have hn1v : n1.val = (n.val + 1) % 2 ^ 32 := by
        rw [hn1]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
      refine ⟨⟨q + 1, by omega, by omega, by rw [hn1v, hn]; omega, ?_⟩, by omega⟩
      rw [ho1]
      exact ctr_store _ _ b0 t t1 o.val pad hd (by omega) (by omega)
        (by rw [hpad, hcb, show o.val / 16 = q by omega]) (by rw [ht1, hx, hv])
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨ht', ?_⟩
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      omega
  · exact h

theorem gctr_tail_spec (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8)
    (len offset : Std.Usize) (pad : Array Std.U8 16#usize) (hlen : len.val = b0.length)
    (h16 : offset.val % 16 = 0) (hlt : len.val < offset.val + 16) (hol : offset.val ≤ len.val)
    (hpad : sv pad = ciph (ofInt (incN c (offset.val / 16))))
    (hd : CtrDone ciph c b0 b offset.val) :
    aes.armv8.xor_tail_loop b offset pad len 0#usize ⦃ r => CtrDone ciph c b0 r b0.length ⦄ := by
  unfold aes.armv8.xor_tail_loop
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => len.val - offset.val - x.2.val)
    (fun x => offset.val + x.2.val ≤ len.val ∧ CtrDone ciph c b0 x.1 (offset.val + x.2.val))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold aes.armv8.xor_tail_loop.body
    have htl : t.length = b0.length := ht.1
    have htlv : t.val.length = b0.val.length := by simpa [Slice.length] using htl
    step as ⟨i1, hi1⟩
    split
    · rename_i hc
      have hc' : i1.val < len.val := by scalar_tac
      have hi16 : i.val < 16 := by omega
      step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      step as ⟨t1, ht1⟩
      step as ⟨i2, hi2⟩
      have hlv : i1.val < t.val.length := by simp only [Slice.length] at htl hlen; omega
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
          rw [hv, show i1.val / 16 = offset.val / 16 by omega, ← hpad, sv_getElem _ _ hi16, hp]
          rfl
        · rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
          exact ht.2.1 j (by omega)
      · intro j hj
        rw [ht1, Slice.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
        exact ht.2.2 j (by omega)
    · rename_i hc
      simp only [WP.spec_ok]
      rw [← hlen, show len.val = offset.val + i.val by scalar_tac]
      exact ht
  · exact ⟨by simpa using hol, by simpa using hd⟩

/-- `xor_tail` XORs the keystream block at `offset` into the octets after it. -/
theorem xor_tail_spec (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8) (offset : Std.Usize)
    (pad : Array Std.U8 16#usize) (h16 : offset.val % 16 = 0) (hlt : b0.length < offset.val + 16)
    (hol : offset.val ≤ b0.length) (hpad : sv pad = ciph (ofInt (incN c (offset.val / 16))))
    (hd : CtrDone ciph c b0 b offset.val) :
    aes.armv8.xor_tail b offset pad ⦃ r => CtrDone ciph c b0 r b0.length ⦄ := by
  unfold aes.armv8.xor_tail
  have hl' : (Slice.len b).val = b0.length := by simp [hd.1]
  exact gctr_tail_spec ciph c b0 b (Slice.len b) offset pad hl' h16 (by omega) (by omega) hpad hd

/-- `xor_partial` XORs the keystream into the last partial block, if one is left. -/
theorem xor_partial_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (b0 b : Slice Std.U8) (offset : Std.Usize) (n : Std.U32)
    (h : CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b offset n)
    (hlt : b0.length < offset.val + 16) :
    aes.armv8.xor_partial NR rk base first n b offset ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 r b0.length ⦄ := by
  unfold aes.armv8.xor_partial
  obtain ⟨q, hq, hol, hn, hd⟩ := h
  have hl' : (Slice.len b).val = b0.length := by simp [hd.1]
  simp only []
  split
  · rename_i hc
    step with counter_at X base first n q hb hf hn as ⟨cb1, hcb1⟩
    step with encrypt_block_spec NR h1 h14 rk W hk cb1 as ⟨p, hp⟩
    step as ⟨pad, hpad⟩
    step with xor_tail_spec (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b offset pad
      (by omega) (by omega) (by omega)
      (by rw [hpad, hp, hcb1, show offset.val / 16 = q by omega]) hd as ⟨b3, hb3⟩
    step*
  · rename_i hc
    simp only [WP.spec_ok]
    have : ¬ offset.val < (Slice.len b).val := by scalar_tac
    rw [show b0.length = offset.val by omega]
    exact hd

/-! ## `gctr_rest` -/

theorem gctr_rest_loop0_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (b0 b : Slice Std.U8) (len offset : Std.Usize) (n : Std.U32)
    (hlen : len.val = b0.length)
    (h : CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b offset n) :
    aes.armv8.gctr_rest_loop0 NR rk base first b len n offset ⦃ r =>
      CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 r.1 r.2.2 r.2.1 ∧
        len.val < r.2.2.val + 16 ⦄ := by
  unfold aes.armv8.gctr_rest_loop0
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.U32 × Std.Usize) => len.val - x.2.2.val)
    (fun x => CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 x.1 x.2.2 x.2.1)
  · rintro ⟨t, n, o⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hn, hd⟩ := ht
    have htl : t.length = b0.length := hd.1
    unfold aes.armv8.gctr_rest_loop0.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ len.val := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      step with counter_at X base first n q hb hf hn as ⟨cb, hcb⟩
      step with encrypt_block_spec NR h1 h14 rk W hk cb as ⟨pad, hpad⟩
      step with load_at_step t o (by omega) as ⟨v, hv⟩
      step as ⟨x, hx⟩
      step with store_at_step t o x (by omega) as ⟨t1, ht1⟩
      step as ⟨n1, hn1⟩
      step as ⟨o1, ho1⟩
      have hn1v : n1.val = (n.val + 1) % 2 ^ 32 := by
        rw [hn1]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
      refine ⟨⟨q + 1, by omega, by omega, by rw [hn1v, hn]; omega, ?_⟩, by omega⟩
      rw [ho1]
      exact ctr_store _ _ b0 t t1 o.val pad hd (by omega) (by omega)
        (by rw [hpad, hcb, show o.val / 16 = q by omega]) (by rw [ht1, hx, hv])
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨ht', ?_⟩
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      omega
  · exact h

theorem gctr_rest_loop1_spec (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8)
    (len offset : Std.Usize) (pad : Array Std.U8 16#usize) (hlen : len.val = b0.length)
    (h16 : offset.val % 16 = 0) (hlt : len.val < offset.val + 16) (hol : offset.val ≤ len.val)
    (hpad : sv pad = ciph (ofInt (incN c (offset.val / 16))))
    (hd : CtrDone ciph c b0 b offset.val) :
    aes.armv8.gctr_rest_loop1 b len offset pad 0#usize ⦃ r => CtrDone ciph c b0 r b0.length ⦄ := by
  unfold aes.armv8.gctr_rest_loop1
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => len.val - offset.val - x.2.val)
    (fun x => offset.val + x.2.val ≤ len.val ∧ CtrDone ciph c b0 x.1 (offset.val + x.2.val))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold aes.armv8.gctr_rest_loop1.body
    have htl : t.length = b0.length := ht.1
    have htlv : t.val.length = b0.val.length := by simpa [Slice.length] using htl
    step as ⟨i1, hi1⟩
    split
    · rename_i hc
      have hc' : i1.val < len.val := by scalar_tac
      have hi16 : i.val < 16 := by omega
      step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      step as ⟨t1, ht1⟩
      step as ⟨i2, hi2⟩
      have hlv : i1.val < t.val.length := by simp only [Slice.length] at htl hlen; omega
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
          rw [hv, show i1.val / 16 = offset.val / 16 by omega, ← hpad, sv_getElem _ _ hi16, hp]
          rfl
        · rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
          exact ht.2.1 j (by omega)
      · intro j hj
        rw [ht1, Slice.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
        exact ht.2.2 j (by omega)
    · rename_i hc
      simp only [WP.spec_ok]
      rw [← hlen, show len.val = offset.val + i.val by scalar_tac]
      exact ht
  · exact ⟨by simpa using hol, by simpa using hd⟩

/-- `gctr_rest` finishes the counter mode from a block boundary: the whole blocks one at a time,
then the last partial block. -/
theorem gctr_rest_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (b0 b : Slice Std.U8) (offset : Std.Usize) (n : Std.U32)
    (hlen : b.length = b0.length)
    (h : CtrInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b offset n) :
    aes.armv8.gctr_rest NR rk base first n b offset ⦃ r =>
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 r b0.length ⦄ := by
  unfold aes.armv8.gctr_rest
  have hl' : (Slice.len b).val = b0.length := by simp [hlen]
  step with gctr_rest_loop0_spec NR h1 h14 rk W hk X base first hb hf b0 b (Slice.len b) offset n hl' h
    as ⟨b2, n1, o1, hinv1, hlt⟩
  obtain ⟨q, hq, hol, hn, hd⟩ := hinv1
  split
  · rename_i hc
    step with counter_at X base first n1 q hb hf hn as ⟨cb1, hcb1⟩
    step with encrypt_block_spec NR h1 h14 rk W hk cb1 as ⟨p, hp⟩
    step as ⟨pad, hpad⟩
    step with gctr_rest_loop1_spec (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 b2
      (Slice.len b) o1 pad hl' (by omega) hlt (by omega)
      (by rw [hpad, hp, hcb1, show o1.val / 16 = q by omega]) hd as ⟨b3, hb3⟩
    step*
  · rename_i hc
    simp only [WP.spec_ok]
    have : ¬ o1.val < (Slice.len b).val := by scalar_tac
    rw [show b0.length = o1.val by omega]
    exact hd

/-! ## `gctr_aes` -/

/-- SP 800-38D section 6.5 through the AES instructions: `gctr_aes` returns `CIPH_K(J_0)` and
`GCTR_K(inc_32(J_0), X)`, octet by octet. -/
theorem gctr_aes_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W NR.val) (j0 : Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    aes.armv8.gctr_aes NR keys j0 buffer ⦃ p => blk p.1 = Aes.cipher (blk j0) NR.val W ∧
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (int (blk j0)) 1) buffer p.2
        buffer.length ⦄ := by
  unfold aes.armv8.gctr_aes
  have hpre : massert ((NR = 10#usize) || (NR = 14#usize)) = ok () := by
    simp only [massert]
    rcases hnr with h | h
    · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (10#usize).val)]
    · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (14#usize).val)]
  rw [hpre]
  simp only [bind_ok]
  have h1 : 1 ≤ NR.val := by omega
  have h14 : NR.val ≤ 14 := by omega
  step as ⟨z, _⟩
  step with gctr_loop0_spec keys W NR h14 hk (Array.repeat 15#usize z) 0#usize (by simp) (by simp)
    as ⟨rk, hrk⟩
  step as ⟨l, _, hl⟩
  step as ⟨base, hbase⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨first, hfirst⟩
  have hb : vs base = blk j0 := by rw [hbase]; exact hl
  have hdrop : (blk j0).toList.drop 12 = u8s [i, i1, i2, i3] := by
    apply List.ext_getElem
    · simp [blk, u8s]
    · intro m h1 h2
      simp only [u8s, List.length_map, List.length_cons, List.length_nil] at h2
      simp only [List.getElem_drop, blk, Vector.toList, List.getElem_map, u8s]
      interval_cases m <;> simp [*]
  have hf : first.val = int (blk j0) % 2 ^ 32 := by
    rw [int_mod_eq, hdrop, ← fromBE_toNat _ (by simp)]
    show first.bv.toNat = _
    rw [hfirst]
    rfl
  step with counter_block_armv8 (blk j0) base first 0#u32 hb hf as ⟨cb, hcb⟩
  step with encrypt_block_spec NR h1 h14 rk W hrk cb as ⟨tp, htp⟩
  step as ⟨tag, htag⟩
  have hl' : (Slice.len buffer).val = buffer.length := by simp
  have htagv : blk tag = Aes.cipher (blk j0) NR.val W := by
    show sv tag = _
    rw [htag, htp, hcb]
    simp [incN_zero, ofInt_int]
  step with gctr_loop1_spec NR h1 h14 rk W hrk (blk j0) base z first hb hf buffer buffer
    (Slice.len buffer) 0#usize 1#u32 hl'
    ⟨0, by simp, by simp, by simp, by simp [CtrDone]⟩ as ⟨b1, o, n, hinv⟩
  step with gctr_loop2_spec NR h1 h14 rk W hrk (blk j0) base first hb hf buffer b1
    (Slice.len buffer) o n hl' hinv as ⟨b2, o1, n1, hinv1, hlt⟩
  step with xor_partial_spec NR h1 h14 rk W hrk (blk j0) base first hb hf buffer b2 o1 n1 hinv1
    (by simp only [Slice.len_val] at hlt; omega) as ⟨b3, hb3⟩
  step*

/-- SP 800-38D section 6.5 through the AES instructions, on a CPU that has them: `gctr` returns
`CIPH_K(J_0)` and `GCTR_K(inc_32(J_0), X)`. -/
theorem gctr_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W rounds.val) (j0 : Array Std.U8 16#usize)
    (buffer : Slice Std.U8) :
    aes.armv8.gctr keys rounds j0 buffer ⦃ p => blk p.1 = Aes.cipher (blk j0) rounds.val W ∧
      CtrDone (fun B => Aes.cipher B rounds.val W) (incN (int (blk j0)) 1) buffer p.2
        buffer.length ⦄ := by
  unfold aes.armv8.gctr aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  rcases hnr with h | h
  · obtain rfl : rounds = 10#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.true_or, ↓reduceIte, bind_ok]
    exact gctr_aes_spec 10#usize (by simp) keys W hk j0 buffer
  · obtain rfl : rounds = 14#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.or_true, ↓reduceIte, bind_ok]
    exact gctr_aes_spec 14#usize (by simp) keys W hk j0 buffer

end AesGcm.Armv8
