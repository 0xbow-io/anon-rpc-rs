import AesGcm.Proofs.Armv8CtrXor

/-!
# `ctr_run` through `AESE` and `AESMC`

`ctr_run` (`src/aes/armv8.rs`) XORs a buffer with the keystream from a counter block. Its whole
blocks go through `ctr_blocks`: eight at a time, then four, then one at a time, each group through
`ctr_group` on a slice of the buffer, which `ctr_splice_w` writes back. The last partial block goes
through `xor_tail`, and `ctr_run` returns that block's keystream.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Armv8

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop

/-- The state of `ctr_blocks`'s groups from counter `n0`: `q` whole blocks are done and `n` is
`n0 + q`. -/
def RunInv (ciph : Block → Block) (X : Block) (n0 : Nat) (b0 b : Slice Std.U8)
    (offset : Std.Usize) (n : Std.U32) : Prop :=
  ∃ q, offset.val = 16 * q ∧ offset.val ≤ b0.length ∧ n.val = (n0 + q) % 2 ^ 32 ∧
    CtrDone ciph (incN (int X) n0) b0 b offset.val

/-- A group of `w` octets done on the slice at `o`, from counter `n0 + q`, extends the octets
done. -/
theorem run_splice (ciph : Block → Block) (X : Block) (n0 : Nat) (b0 t run run1 : Slice Std.U8)
    (o q w : Nat) (m : Std.U32) (hq : o = 16 * q) (hd : CtrDone ciph (incN (int X) n0) b0 t o)
    (hw : o + w ≤ b0.length) (hrun : run.val = t.val.slice o (o + w)) (hrl : run.length = w)
    (hm : m.val = (n0 + q) % 2 ^ 32) (hd1 : CtrDone ciph (incN (int X) m.val) run run1 run.length) :
    CtrDone ciph (incN (int X) n0) b0 (t.setSlice! o run1.val) (o + w) := by
  refine ctr_splice_w w ciph _ b0 t run run1 _ o hd (by omega) hw hrun ?_
    (Slice.setSlice!_val _ _ _)
  rw [show o / 16 = q by omega, incN_incN, ← incN_mod (int X) (n0 + q), ← hm, ← hrl]
  exact hd1

theorem wrapping_u32 (a b : Std.U32) :
    (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by
  simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]

theorem ctr_blocks_loop0_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (n0 : Std.U32) (b0 b : Slice Std.U8) (len offset : Std.Usize)
    (n : Std.U32)
    (hlen : len.val = b0.length)
    (h : RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 b offset n) :
    aes.armv8.ctr_blocks_loop0 NR rk base first b len offset n ⦃ r =>
      RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 r.1 r.2.1 r.2.2 ∧
        len.val < r.2.1.val + 128 ⦄ := by
  unfold aes.armv8.ctr_blocks_loop0
  have hC : aes.armv8.CTR_LANES = 8#usize := by unfold aes.armv8.CTR_LANES; rfl
  have hS : aes.armv8.CTR_STEP.val = 8 := by unfold aes.armv8.CTR_STEP; rfl
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 x.1 x.2.1 x.2.2)
  · rintro ⟨t, o, m⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hm, hd⟩ := ht
    unfold aes.armv8.ctr_blocks_loop0.body
    simp only [hC]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · rename_i hge
      have h128 : o.val + 128 ≤ len.val := by
        have : i1.val ≤ i.val := hge
        omega
      step as ⟨i2, hi2⟩
      step as ⟨run, back, hrun, hrunl, hback⟩
      have hrl : run.length = 128 := by rw [hrunl, hi2, hi1]; omega
      step with ctr_group_spec NR hnr 8#usize (by decide) (by decide) rk W hk X base first m hb hf
        run (by rw [hrl]; rfl) as ⟨run1, hd1⟩
      step as ⟨m1, hm1⟩
      step as ⟨o1, ho1⟩
      have hm1v : m1.val = (m.val + 8) % 2 ^ 32 := by rw [hm1, wrapping_u32, hS]
      refine ⟨⟨q + 8, by omega, by omega, by rw [hm1v, hm]; omega, ?_⟩, by omega⟩
      rw [hback, show o1.val = o.val + 128 by omega]
      exact run_splice _ X n0.val b0 t run run1 o.val q 128 m hq hd (by omega)
        (by rw [hrun, hi2, hi1]) hrl hm hd1
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨ht', ?_⟩
      have : ¬ i1.val ≤ i.val := hlt
      omega
  · exact h

theorem ctr_blocks_loop1_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (n0 : Std.U32) (b0 b : Slice Std.U8) (len offset : Std.Usize)
    (n : Std.U32)
    (hlen : len.val = b0.length)
    (h : RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 b offset n) :
    aes.armv8.ctr_blocks_loop1 NR rk base first b len offset n ⦃ r =>
      RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 r.1 r.2.1 r.2.2 ∧
        len.val < r.2.1.val + 16 ⦄ := by
  unfold aes.armv8.ctr_blocks_loop1
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 x.1 x.2.1 x.2.2)
  · rintro ⟨t, o, m⟩ ht
    simp only at ht ⊢
    have ht' := ht
    obtain ⟨q, hq, hol, hm, hd⟩ := ht
    unfold aes.armv8.ctr_blocks_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ len.val := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      step as ⟨i1, hi1⟩
      step as ⟨run, back, hrun, hrunl, hback⟩
      have hrl : run.length = 16 := by rw [hrunl, hi1]; omega
      step with ctr_group_spec NR hnr 1#usize (by decide) (by decide) rk W hk X base first m hb hf
        run (by rw [hrl]; rfl) as ⟨run1, hd1⟩
      step as ⟨m1, hm1⟩
      have hm1v : m1.val = (m.val + 1) % 2 ^ 32 := by rw [hm1, wrapping_u32]; rfl
      refine ⟨⟨q + 1, by omega, by omega, by rw [hm1v, hm]; omega, ?_⟩, by omega⟩
      rw [hback, show i1.val = o.val + 16 by omega]
      exact run_splice _ X n0.val b0 t run run1 o.val q 16 m hq hd (by omega)
        (by rw [hrun, hi1]) hrl hm hd1
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨ht', ?_⟩
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      omega
  · exact h

/-- `ctr_half` runs one group of four blocks if four are left. -/
theorem ctr_half_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (n0 : Std.U32) (b0 b : Slice Std.U8) (offset : Std.Usize)
    (n : Std.U32)
    (h : RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 b offset n)
    (hlt : b0.length < offset.val + 128) :
    aes.armv8.ctr_half NR rk base first n b offset ⦃ r =>
      RunInv (fun B => Aes.cipher B NR.val W) X n0.val b0 r.2 r.1.1 r.1.2 ∧
        b0.length < r.1.1.val + 64 ⦄ := by
  unfold aes.armv8.ctr_half
  obtain ⟨q, hq, hol, hn, hd⟩ := h
  have htl : b.length = b0.length := hd.1
  have hH : aes.armv8.HALF_LANES = ok 4#usize := by
    unfold aes.armv8.HALF_LANES aes.armv8.CTR_LANES; rfl
  have hHS : aes.armv8.HALF_STEP = ok 4#u32 := by
    unfold aes.armv8.HALF_STEP aes.armv8.CTR_STEP; rfl
  simp only [hH, hHS, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  split
  · rename_i hge
    have h64 : offset.val + 64 ≤ b0.length := by
      have : i3.val ≤ i1.val := hge
      simp only [Slice.len_val] at hi1
      omega
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨run, back, hrun, hrunl, hback⟩
    have hrl : run.length = 64 := by rw [hrunl, hi5, hi4]; omega
    step with ctr_group_spec NR hnr 4#usize (by decide) (by decide) rk W hk X base first n hb hf
      run (by rw [hrl]; rfl) as ⟨run1, hd1⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i9, hi9⟩
    have hi9v : i9.val = (n.val + 4) % 2 ^ 32 := by rw [hi9, wrapping_u32]; rfl
    refine ⟨⟨q + 4, by omega, by omega, by rw [hi9v, hn]; omega, ?_⟩, by omega⟩
    rw [hback, show i7.val = offset.val + 64 by omega]
    exact run_splice _ X n0.val b0 b run run1 offset.val q 64 n hq hd (by omega)
      (by rw [hrun, hi5, hi4]) hrl hn hd1
  · rename_i hlt'
    simp only [WP.spec_ok]
    refine ⟨⟨q, hq, hol, hn, hd⟩, ?_⟩
    have : ¬ i3.val ≤ i1.val := hlt'
    simp only [Slice.len_val] at hi1
    omega

/-- `ctr_blocks` XORs the whole blocks of the buffer with the keystream from `inc_32^n0(X)` and
returns where the whole blocks end and the next counter. -/
theorem ctr_blocks_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (n0 : Std.U32) (buffer : Slice Std.U8) :
    aes.armv8.ctr_blocks NR rk base first n0 buffer ⦃ r =>
      RunInv (fun B => Aes.cipher B NR.val W) X n0.val buffer r.2 r.1.1 r.1.2 ∧
        buffer.length < r.1.1.val + 16 ⦄ := by
  unfold aes.armv8.ctr_blocks
  have hl' : (Slice.len buffer).val = buffer.length := by simp
  step with ctr_blocks_loop0_spec NR hnr rk W hk X base first hb hf n0 buffer buffer
    (Slice.len buffer) 0#usize n0 hl'
    ⟨0, by simp, by simp, by simp, by simp [CtrDone]⟩ as ⟨b1, o, n, hinv, hlt⟩
  step with ctr_half_spec NR hnr rk W hk X base first hb hf n0 buffer b1 o n hinv
    (by simp only [Slice.len_val] at hlt; omega) as ⟨o1, n1, b2, hinv2, hlt2⟩
  step with ctr_blocks_loop1_spec NR hnr rk W hk X base first hb hf n0 buffer b2
    (Slice.len buffer) o1 n1 hl' hinv2 as ⟨b3, o2, n2, hinv3, hlt3⟩
  exact ⟨hinv3, by simp only [Slice.len_val] at hlt3; omega⟩

/-- `ctr_run_aes` XORs the buffer with the keystream from `counter` and returns the keystream
block of its last partial block. -/
theorem ctr_run_aes_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 14)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W NR.val) (counter : Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    aes.armv8.ctr_run_aes NR keys counter buffer ⦃ p =>
      CtrDone (fun B => Aes.cipher B NR.val W) (int (blk counter)) buffer p.2 buffer.length ∧
      (buffer.length % 16 ≠ 0 →
        sv p.1 = Aes.cipher (ofInt (incN (int (blk counter)) (buffer.length / 16))) NR.val W) ⦄ := by
  unfold aes.armv8.ctr_run_aes
  rw [rounds_massert NR hnr]
  simp only [bind_ok]
  have h1 : 1 ≤ NR.val := by omega
  have h14 : NR.val ≤ 14 := by omega
  step as ⟨z, _⟩
  have h0 : aes.armv8.ctr_run_aes_loop NR keys (Array.repeat 15#usize z) 0#usize ⦃ r =>
      RegsOk r W NR.val ⦄ :=
    encrypt4_loop0_spec keys W NR h14 hk (Array.repeat 15#usize z) 0#usize (by simp) (by simp)
  step with h0 as ⟨rk, hrk⟩
  step as ⟨l, _, hl⟩
  step as ⟨base, hbase⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨first, hfirst⟩
  have hb : vs base = blk counter := by rw [hbase]; exact hl
  have hdrop : (blk counter).toList.drop 12 = u8s [i, i1, i2, i3] := by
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
  step with ctr_blocks_spec NR hnr rk W hrk (blk counter) base first hb hf 0#u32 buffer
    as ⟨o2, n2, b3, hinv3, hlt3⟩
  obtain ⟨q3, hq3, hol3, hn3, hd3⟩ := hinv3
  rw [incN_zero] at hd3
  rw [Nat.zero_add] at hn3
  have hl3 : b3.length = buffer.length := hd3.1
  split
  · rename_i hc
    have hcv : o2.val < buffer.length := by
      have hc' : o2.val < (Slice.len b3).val := hc
      simp only [Slice.len_val] at hc'; omega
    step with counter_block_armv8 (blk counter) base first n2 hb hf as ⟨cb, hcb⟩
    step with encrypt_block_spec NR h1 h14 rk W hrk cb as ⟨p, hp⟩
    step as ⟨pad, hpad⟩
    have hpadv : sv pad = Aes.cipher (ofInt (incN (int (blk counter)) (o2.val / 16))) NR.val W := by
      rw [hpad, hp, hcb, hn3, incN_mod, show o2.val / 16 = q3 by omega]
    step with xor_tail_spec (fun B => Aes.cipher B NR.val W) (int (blk counter)) buffer b3 o2 pad
      (by omega) (by omega) (by omega) hpadv hd3 as ⟨b4, hb4⟩
    refine ⟨hb4, fun _ => ?_⟩
    rw [hpadv, show o2.val / 16 = buffer.length / 16 by omega]
  · rename_i hc
    simp only [WP.spec_ok]
    have hcv : ¬ o2.val < buffer.length := by
      have hc' : ¬ o2.val < (Slice.len b3).val := hc
      simp only [Slice.len_val] at hc'; omega
    have ho2 : o2.val = buffer.length := by omega
    refine ⟨by rw [← ho2]; exact hd3, fun h16 => absurd h16 (by omega)⟩

/-- Counter mode through the AES instructions, on a CPU that has them: `ctr_run` XORs the buffer
with the keystream from `counter`, whose low 32 bits increment as `inc_32` does, and returns the
keystream block of the last partial block. -/
theorem ctr_run_spec (hcpu : cpuHasAes = true) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (rounds : Std.Usize) (hnr : rounds.val = 10 ∨ rounds.val = 14)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W rounds.val) (counter : Array Std.U8 16#usize)
    (buffer : Slice Std.U8) :
    aes.armv8.ctr_run keys rounds counter buffer ⦃ p =>
      CtrDone (fun B => Aes.cipher B rounds.val W) (int (blk counter)) buffer p.2
        buffer.length ∧
      (buffer.length % 16 ≠ 0 → sv p.1 =
        Aes.cipher (ofInt (incN (int (blk counter)) (buffer.length / 16))) rounds.val W) ⦄ := by
  unfold aes.armv8.ctr_run aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  rcases hnr with h | h
  · obtain rfl : rounds = 10#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.true_or, ↓reduceIte, bind_ok]
    exact ctr_run_aes_spec 10#usize (by simp) keys W hk counter buffer
  · obtain rfl : rounds = 14#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.or_true, ↓reduceIte, bind_ok]
    exact ctr_run_aes_spec 14#usize (by simp) keys W hk counter buffer

end AesGcm.Armv8
