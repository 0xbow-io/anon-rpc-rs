import AesGcm.Proofs.SivCtr
import AesGcm.Proofs.Armv8Ctr

/-!
# RFC 8452's counter mode through `AESE` and `AESMC`

`siv_ctr_aes` (`src/aes/armv8.rs`) writes the little-endian counter into lane 0 of the initial
block, encrypts eight counter blocks at a time, then one at a time, then the last partial block,
and XORs the keystream into the buffer (`siv_ctr_aes_spec`). `Aes256Enc::siv_ctr` takes this path
on the Armv8 backend and `siv_ctr_with` on the portable one (`siv_ctr_spec`): on either, the buffer
ends as RFC 8452 section 4's `AES_CTR` of it.

The Armv8 path rests on the named externals of `AesGcm/FunsExternal.lean`: the feature check
`cpuHasAes`, the models of `load`, `store`, `load_at` and `store_at` as LD1 and ST1, and the
`AESE`, `AESMC` and NEON models of `lean/arm-a64`. The portable path rests on none.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.SivArmv8

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop AesGcm.PolyvalSpec AesGcm.Armv8
  AesGcm.SivCtr

/-! ## The counter blocks -/

theorem INS32_0 (v : BitVec 128) (x : BitVec 8) (y : BitVec 8) (z : BitVec 8) (w : BitVec 8) :
    INS 32 0 v (w ++ z ++ y ++ x) = lanes8 x y z w (elem v 4 8) (elem v 5 8) (elem v 6 8)
      (elem v 7 8) (elem v 8 8) (elem v 9 8) (elem v 10 8) (elem v 11 8) (elem v 12 8)
      (elem v 13 8) (elem v 14 8) (elem v 15 8) := by
  simp only [INS]
  bits

@[step] theorem vsetq_lane_u32_0 (a : Std.U32) (v : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vsetq_lane_u32 0#i32 a v ⦃ r => r = INS 32 0 v a.bv ⦄ := by
  simp [core.core_arch.arm_shared.neon.generated.vsetq_lane_u32, ArmA64.vsetq_lane_u32]

/-- Section 4: `siv_counter_block(base, first, n)` is counter block `n` from the block `T` in
`base`. -/
@[step] theorem siv_counter_block_spec (T : Block) (base : BitVec 128) (first n : Std.U32)
    (hb : vs base = T) (hf : first.val = int (rev T) % 2 ^ 32) :
    aes.armv8.siv_counter_block base first n ⦃ r => vs r = sivBlock T n.val ⦄ := by
  unfold aes.armv8.siv_counter_block
  step as ⟨i, hi⟩
  have hiv : i.val = (int (rev T) % 2 ^ 32 + n.val) % 2 ^ 32 := by
    rw [hi, ← hf]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  have hdig : i.bv = BitVec.ofNat 8 (i.val / 256 ^ 3) ++ BitVec.ofNat 8 (i.val / 256 ^ 2) ++
      BitVec.ofNat 8 (i.val / 256) ++ BitVec.ofNat 8 i.val := by
    conv_lhs => rw [be_digits i.bv, be32]
    rfl
  rw [hr, hv, hdig, INS32_0]
  have hbe : ∀ j (hj : j < 16), (elem base j 8).toNat = (T[j]).toNat := by
    intro j hj
    rw [← hb, vs_getElem _ _ hj]
    rfl
  apply Vector.ext
  intro k hk
  rw [vs_lanes8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
  apply UInt8.toNat_inj.mp
  rw [sivBlock_getElem _ _ _ hk]
  interval_cases k <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, UInt8.toNat_ofBitVec,
      BitVec.toNat_ofNat, hiv, hbe _ (show 4 < 16 by omega), hbe _ (show 5 < 16 by omega),
      hbe _ (show 6 < 16 by omega), hbe _ (show 7 < 16 by omega), hbe _ (show 8 < 16 by omega),
      hbe _ (show 9 < 16 by omega), hbe _ (show 10 < 16 by omega),
      hbe _ (show 11 < 16 by omega), hbe _ (show 12 < 16 by omega),
      hbe _ (show 13 < 16 by omega), hbe _ (show 14 < 16 by omega),
      hbe _ (show 15 < 16 by omega)] <;> norm_num <;> omega

theorem sivBlock_mod (T : Block) (m : Nat) : sivBlock T (m % 2 ^ 32) = sivBlock T m := by
  unfold sivBlock; rw [incN_mod]

/-- The keystream function of RFC 8452's counter mode, on GCM's reversed counter blocks. -/
abbrev sivCiph (NR : Nat) (W : _root_.Array Aes.Word) : Block → Block :=
  fun B => Aes.cipher (rev B) NR W

/-! ## The loops of `siv_ctr_aes` -/

theorem siv_loop0_spec (keys : Array (Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (NR : Std.Usize) (hr : NR.val ≤ 14) (hk : KeysOk keys W NR.val)
    (rk : Array (BitVec 128) 15#usize) (i : Std.Usize) (hi : i.val ≤ NR.val + 1)
    (h : ∀ j < i.val, vs (rk.val[j]!) = roundKey W j) :
    aes.armv8.siv_ctr_aes_loop0 NR keys rk i ⦃ r => RegsOk r W NR.val ⦄ :=
  encrypt4_loop0_spec keys W NR hr hk rk i hi h

theorem siv_fill_spec (T : Block) (base : BitVec 128) (first n : Std.U32) (q : Nat)
    (hb : vs base = T) (hf : first.val = int (rev T) % 2 ^ 32) (hn : n.val = q % 2 ^ 32)
    (s : Array (BitVec 128) 8#usize) :
    aes.armv8.siv_ctr_aes_loop1_loop0 base first n s 0#usize 0#u32 ⦃ r =>
      ∀ k < 8, vs (r.val[k]!) = sivBlock T (q + k) ⦄ := by
  unfold aes.armv8.siv_ctr_aes_loop1_loop0
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 8#usize × Std.Usize × Std.U32) => 8 - x.2.1.val)
    (fun x => x.2.1.val ≤ 8 ∧ x.2.2.val = x.2.1.val ∧
      ∀ k < x.2.1.val, vs (x.1.val[k]!) = sivBlock T (q + k))
  · rintro ⟨t, k, step⟩ ⟨hk, hst, ht⟩
    simp only at hk hst ht ⊢
    unfold aes.armv8.siv_ctr_aes_loop1_loop0.body
    split
    · rename_i hlt
      have hk8 : k.val < 8 := by have := hC; scalar_tac
      step as ⟨i, hi⟩
      have hiv : i.val = (q + k.val) % 2 ^ 32 := by
        rw [hi, wrapping_add_val, hn, hst]; omega
      step with siv_counter_block_spec T base first i hb hf as ⟨v, hv⟩
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      step as ⟨s1, hs1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro j hj
      rw [ht1, set_getElem! _ _ _ _ (by simpa using hk8)]
      split
      · rename_i hjk; rw [hjk, hv, hiv, sivBlock_mod]
      · exact ht j (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < aes.armv8.CTR_LANES.val := by scalar_tac
      intro j hj
      exact ht j (by omega)
  · exact ⟨by simp, by simp, by simp⟩

theorem siv_round_spec (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word)
    (round : Std.Usize) (hr15 : round.val < 15) (hk : vs (rk.val[round.val]!) = roundKey W round.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) 8#usize)
    (hs : ∀ k < 8, Mid (s.val[k]!) W (B k) round.val) :
    aes.armv8.siv_middle_rounds_loop0_loop0 rk s round 0#usize ⦃ r =>
      ∀ k < 8, Mid (r.val[k]!) W (B k) (round.val + 1) ⦄ := by
  unfold aes.armv8.siv_middle_rounds_loop0_loop0
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ (∀ k < x.2.val, Mid (x.1.val[k]!) W (B k) (round.val + 1)) ∧
      ∀ k < 8, x.2.val ≤ k → Mid (x.1.val[k]!) W (B k) round.val)
  · rintro ⟨t, k⟩ ⟨hk8, hd, hn⟩
    simp only at hk8 hd hn ⊢
    unfold aes.armv8.siv_middle_rounds_loop0_loop0.body
    split
    · rename_i hlt
      have hk8' : k.val < 8 := by have := hC; scalar_tac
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

theorem siv_rounds_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (B : Nat → Aes.State) (s : Array (BitVec 128) 8#usize)
    (hs : ∀ k < 8, vs (s.val[k]!) = B k) :
    aes.armv8.siv_middle_rounds NR rk s ⦃ r =>
      ∀ k < 8, Mid (r.val[k]!) W (B k) (NR.val - 1) ⦄ := by
  unfold aes.armv8.siv_middle_rounds aes.armv8.siv_middle_rounds_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 8#usize × Std.Usize) => NR.val - x.2.val)
    (fun x => x.2.val < NR.val ∧ ∀ k < 8, Mid (x.1.val[k]!) W (B k) x.2.val)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.armv8.siv_middle_rounds_loop0.body
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      step with siv_round_spec rk W j (by omega) (hk j.val (by omega)) B t ht as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj1]; exact hs1
    · simp only [WP.spec_ok]
      rw [show NR.val - 1 = j.val by scalar_tac]
      exact ht
  · exact ⟨by simp; omega, fun k hk => mid_init _ _ _ (hs k hk)⟩

theorem siv_apply_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (c q : Nat) (s : Array (BitVec 128) 8#usize)
    (hs : ∀ k < 8, Mid (s.val[k]!) W (rev (ofInt (incN c (q + k)))) (NR.val - 1))
    (b0 b : Slice Std.U8) (offset : Std.Usize) (ho : offset.val = 16 * q)
    (hl : offset.val + 128 ≤ b0.length)
    (hd : CtrDone (sivCiph NR.val W) c b0 b offset.val) :
    aes.armv8.siv_ctr_aes_loop1_loop1 NR b rk offset s 0#usize ⦃ r =>
      CtrDone (sivCiph NR.val W) c b0 r (offset.val + 128) ⦄ := by
  unfold aes.armv8.siv_ctr_aes_loop1_loop1
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      CtrDone (sivCiph NR.val W) c b0 x.1 (offset.val + 16 * x.2.val))
  · rintro ⟨t, k⟩ ⟨hk8, ht⟩
    simp only at hk8 ht ⊢
    unfold aes.armv8.siv_ctr_aes_loop1_loop1.body
    split
    · rename_i hlt
      have hk8' : k.val < 8 := by have := hC; scalar_tac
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
      have := ctr_store (sivCiph NR.val W) c b0 t t1 at_.val pad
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

/-- The state of `siv_ctr_aes`'s block loops: `offset` whole blocks are done and `n` is the next
block's counter. -/
def SivInv (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8) (offset : Std.Usize)
    (n : Std.U32) : Prop :=
  ∃ q, offset.val = 16 * q ∧ offset.val ≤ b0.length ∧ n.val = q % 2 ^ 32 ∧
    CtrDone ciph c b0 b offset.val

theorem siv_loop1_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (T : Block) (base z : BitVec 128) (first : Std.U32) (hb : vs base = T)
    (hf : first.val = int (rev T) % 2 ^ 32) (b0 b : Slice Std.U8) (len offset : Std.Usize)
    (n : Std.U32) (hlen : len.val = b0.length)
    (h : SivInv (sivCiph NR.val W) (int (rev T)) b0 b offset n) :
    aes.armv8.siv_ctr_aes_loop1 NR z b rk base first len offset n ⦃ r =>
      SivInv (sivCiph NR.val W) (int (rev T)) b0 r.1 r.2.1 r.2.2 ⦄ := by
  unfold aes.armv8.siv_ctr_aes_loop1
  have hC : aes.armv8.CTR_LANES.val = 8 := by unfold aes.armv8.CTR_LANES; rfl
  have hS : aes.armv8.CTR_STEP.val = 8 := by unfold aes.armv8.CTR_STEP; rfl
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => SivInv (sivCiph NR.val W) (int (rev T)) b0 x.1 x.2.1 x.2.2)
  · rintro ⟨t, o, n⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hn, hd⟩ := ht
    unfold aes.armv8.siv_ctr_aes_loop1.body
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · rename_i hge
      have h128 : o.val + 128 ≤ len.val := by
        have : i1.val ≤ i.val := hge
        omega
      step with siv_fill_spec T base first n q hb hf hn (Array.repeat 8#usize z) as ⟨s1, hs1⟩
      step with siv_rounds_spec NR h1 h14 rk W hk
        (fun k => sivBlock T (q + k)) s1 hs1 as ⟨s2, hs2⟩
      step with siv_apply_spec NR h1 h14 rk W hk (int (rev T)) q s2 hs2 b0 t o hq (by omega) hd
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

theorem siv_loop2_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (T : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = T)
    (hf : first.val = int (rev T) % 2 ^ 32) (b0 b : Slice Std.U8) (len offset : Std.Usize)
    (n : Std.U32) (hlen : len.val = b0.length)
    (h : SivInv (sivCiph NR.val W) (int (rev T)) b0 b offset n) :
    aes.armv8.siv_ctr_aes_loop2 NR b rk base first len offset n ⦃ r =>
      SivInv (sivCiph NR.val W) (int (rev T)) b0 r.1 r.2.1 r.2.2 ∧
        len.val < r.2.1.val + 16 ⦄ := by
  unfold aes.armv8.siv_ctr_aes_loop2
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => SivInv (sivCiph NR.val W) (int (rev T)) b0 x.1 x.2.1 x.2.2)
  · rintro ⟨t, o, n⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hn, hd⟩ := ht
    have htl : t.length = b0.length := hd.1
    unfold aes.armv8.siv_ctr_aes_loop2.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ len.val := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      step with siv_counter_block_spec T base first n hb hf as ⟨cb, hcb⟩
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
        (by rw [hpad, hcb, hn, sivBlock_mod, show o.val / 16 = q by omega]; rfl)
        (by rw [ht1, hx, hv])
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨ht', ?_⟩
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      omega
  · exact h

/-! ## `siv_ctr_aes` -/

/-- RFC 8452 section 4 through the AES instructions: `siv_ctr_aes` XORs octet `j` of the buffer
with octet `j mod 16` of `CIPHER()` of counter block `j / 16`. -/
theorem siv_ctr_aes_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W NR.val) (initial : Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    aes.armv8.siv_ctr_aes NR keys initial buffer ⦃ r =>
      CtrDone (sivCiph NR.val W) (int (rev (blk initial))) buffer r buffer.length ⦄ := by
  unfold aes.armv8.siv_ctr_aes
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
  step with siv_loop0_spec keys W NR h14 hk (Array.repeat 15#usize z) 0#usize (by simp) (by simp)
    as ⟨rk, hrk⟩
  step as ⟨l, _, hl⟩
  step as ⟨base, hbase⟩
  step as ⟨i0, h0⟩
  step as ⟨i1, h1'⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  simp only [lift, bind_ok]
  have hf := from_le4_val initial i0 i1 i2 i3 (by rw [h0, getElem!_pos]) (by rw [h1', getElem!_pos])
    (by rw [h2, getElem!_pos]) (by rw [h3, getElem!_pos])
  generalize core.num.U32.from_le_bytes (Std.Array.make 4#usize [i0, i1, i2, i3]) = first at hf
  have hb : vs base = blk initial := by rw [hbase]; exact hl
  have hl' : (Slice.len buffer).val = buffer.length := by simp
  step with siv_loop1_spec NR h1 h14 rk W hrk (blk initial) base z first hb hf buffer buffer
    (Slice.len buffer) 0#usize 0#u32 hl'
    ⟨0, by simp, by simp, by simp, by simp [CtrDone]⟩ as ⟨b1, o, n, hinv⟩
  step with siv_loop2_spec NR h1 h14 rk W hrk (blk initial) base first hb hf buffer b1
    (Slice.len buffer) o n hl' hinv as ⟨b2, o1, n1, hinv1, hlt⟩
  obtain ⟨q, hq, hol, hn, hd⟩ := hinv1
  split
  · rename_i hc
    step with siv_counter_block_spec (blk initial) base first n1 hb hf as ⟨cb1, hcb1⟩
    step with encrypt_block_spec NR h1 h14 rk W hrk cb1 as ⟨p, hp⟩
    step as ⟨pad, hpad⟩
    step with xor_tail_spec (sivCiph NR.val W) (int (rev (blk initial))) buffer b2 o1 pad
      (by omega) (by simp only [Slice.len_val] at hlt; omega) (by omega)
      (by rw [hpad, hp, hcb1, hn, sivBlock_mod, show o1.val / 16 = q by omega]; rfl) hd
      as ⟨b3, hb3⟩
    step*
  · rename_i hc
    simp only [WP.spec_ok]
    have : ¬ o1.val < (Slice.len buffer).val := by scalar_tac
    rw [show buffer.length = o1.val by simp only [Slice.len_val] at hlt this; omega]
    exact hd

/-- RFC 8452 section 4 through the AES instructions, on a CPU that has them. -/
theorem siv_ctr_armv8_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W rounds.val) (initial : Array Std.U8 16#usize)
    (buffer : Slice Std.U8) :
    aes.armv8.siv_ctr keys rounds initial buffer ⦃ r =>
      CtrDone (sivCiph rounds.val W) (int (rev (blk initial))) buffer r buffer.length ⦄ := by
  unfold aes.armv8.siv_ctr aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  rcases hnr with h | h
  · obtain rfl : rounds = 10#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.true_or, ↓reduceIte, bind_ok]
    exact siv_ctr_aes_spec 10#usize (by simp) keys W hk initial buffer
  · obtain rfl : rounds = 14#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.or_true, ↓reduceIte, bind_ok]
    exact siv_ctr_aes_spec 14#usize (by simp) keys W hk initial buffer

/-! ## `Aes256Enc::siv_ctr` -/

/-- RFC 8452 section 4's `AES_CTR` on either backend: `siv_ctr(initial, buffer)` leaves
`AES_CTR(key, initial, buffer)` in the buffer. -/
theorem siv_ctr_spec (e : block.Aes256Enc) (W : _root_.Array Aes.Word) (he : SivBlock.Keyed e W)
    (initial : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    block.Aes256Enc.siv_ctr e initial buffer ⦃ r =>
      bytesOf r.val = GcmSiv.ctr (fun B => Aes.cipher B 14 W) (blk initial) (bytesOf buffer.val) ⦄ := by
  obtain ⟨hk, hcpu⟩ := he
  unfold block.Aes256Enc.siv_ctr
  cases hb : e.backend with
  | Portable =>
    simp only
    step with SivBlock.sliced_keys_spec e.keys W hk as ⟨s, hs⟩
    step with siv_ctr_with_spec W s hs initial buffer hroom as ⟨r, hr⟩
    step*
    exact ctrDone_siv (fun B => Aes.cipher B 14 W) (blk initial) buffer r hr
  | Armv8 =>
    simp only
    rw [← SivBlock.rounds_val] at hk
    apply WP.spec_mono (siv_ctr_armv8_spec (hcpu hb) e.keys block.AES256_ROUNDS
      (by rw [SivBlock.rounds_val]; omega) W hk initial buffer)
    intro r hr
    rw [SivBlock.rounds_val] at hr
    exact ctrDone_siv (fun B => Aes.cipher B 14 W) (blk initial) buffer r hr

end AesGcm.SivArmv8
