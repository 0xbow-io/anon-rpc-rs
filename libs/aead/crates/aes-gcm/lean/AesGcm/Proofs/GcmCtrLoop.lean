import AesGcm.Proofs.GcmXor
import AesGcm.Proofs.AesKey

/-!
# The portable counter mode against SP 800-38D section 6.5

`Gcm::ctr(icb, buffer)` (`src/gcm.rs`) encrypts four counter blocks at a time and XORs them into
the buffer, 16 octets per block: octet `j` of the result is octet `j` of the buffer XOR octet
`j mod 16` of `CIPH_K(inc_32^(j/16)(ICB))` (`ctr_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmCtrLoop

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmXor AesGcm.AesKey

/-- Four extracted blocks. -/
abbrev Blocks4 := Std.Array (Std.Array Std.U8 16#usize) 4#usize

/-- Octet `j` of the GCTR keystream from the initial counter block `int(ICB) = c`. -/
def ksByte (ciph : Block → Block) (c j : Nat) : UInt8 :=
  (ciph (ofInt (incN c (j / 16))))[j % 16]'(by omega)

/-- The first `off` octets of `b` are those of `b0` XOR the keystream, and the rest are `b0`'s. -/
def CtrDone (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8) (off : Nat) : Prop :=
  b.length = b0.length ∧
    (∀ j < off, toU8 (b.val[j]!) = toU8 (b0.val[j]!) ^^^ ksByte ciph c j) ∧
    ∀ j, off ≤ j → b.val[j]! = b0.val[j]!

theorem inner_spec (ciph : Block → Block) (c : Nat) (b0 : Slice Std.U8) (len : Std.Usize)
    (blocks : Blocks4) (hlen : len.val = b0.length) (q : Nat)
    (hb : ∀ m < 4, blk (blocks.val[m]!) = ciph (ofInt (incN c (4 * q + m))))
    (buffer : Slice Std.U8) (offset k : Std.Usize) (hk : k.val ≤ 4)
    (hoff : offset.val = min (64 * q + 16 * k.val) len.val)
    (hd : CtrDone ciph c b0 buffer offset.val) :
    gcm.Gcm.ctr_loop0_loop0 buffer len offset blocks k ⦃ r =>
      r.2.val = min (64 * q + 64) len.val ∧ CtrDone ciph c b0 r.1 r.2.val ⦄ := by
  unfold gcm.Gcm.ctr_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧ x.2.1.val = min (64 * q + 16 * x.2.2.val) len.val ∧
      CtrDone ciph c b0 x.1 x.2.1.val)
  · rintro ⟨t, o, j⟩ ⟨hj, ho, ht⟩
    simp only at hj ho ht ⊢
    unfold gcm.Gcm.ctr_loop0_loop0.body
    have hB : gcm.BATCH.val = 4 := by unfold gcm.BATCH; rfl
    have hBB : gcm.BLOCK_BYTES.val = 16 := by unfold gcm.BLOCK_BYTES; rfl
    split
    · rename_i hj4
      have hj4' : j.val < 4 := by rw [← hB]; scalar_tac
      split
      · rename_i hol
        have hol' : o.val < len.val := by scalar_tac
        have hoq : o.val = 64 * q + 16 * j.val := by omega
        step as ⟨i, hi⟩
        apply WP.spec_bind (Pₘ := fun e : Std.Usize => e.val = min (o.val + 16) len.val)
        · split
          · rename_i hge
            have : i.val ≥ 16 := by have h' : gcm.BLOCK_BYTES.val ≤ i.val := hge; omega
            step as ⟨e, he⟩
            rw [he, hBB]; omega
          · rename_i hlt
            have : i.val < 16 := by
              have h' : ¬ gcm.BLOCK_BYTES.val ≤ i.val := hlt
              omega
            simp only [WP.spec_ok]
            omega
        intro e he
        have htl := ht.1
        have htlv : t.val.length = len.val := by simp only [Slice.length] at htl hlen; omega
        step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := o, «end» := e } t (by simp; omega) (by simp [Slice.length]; omega) as ⟨sl, back, hsl, hsll, hback⟩
        step as ⟨a, ha⟩
        have hsl16 : sl.length ≤ 16 := by
          rw [hsll]
          omega
        step with xor_into_spec sl a hsl16 as ⟨s1, hx⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by rw [he, hj1]; omega, ?_, by omega⟩
        have hs1 := hx.1
        have hslv : sl.val.length = e.val - o.val := by
          have := hsll; simp only [Slice.length] at this; exact this
        have hs1v : s1.val.length = e.val - o.val := by
          have := hs1; simp only [Slice.length] at this; rw [this, hslv]
        refine ⟨?_, ?_, ?_⟩
        · rw [hback]; simp [htl]
        · intro idx hidx
          rw [hback, Slice.setSlice!_val]
          by_cases hio : idx < o.val
          · rw [List.getElem!_setSlice!_prefix _ _ _ _ hio]
            exact ht.2.1 idx hio
          · have hmid : idx - o.val < sl.length := by
              simp only [Slice.length]; rw [hslv]; omega
            rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hs1v]; omega,
              by omega⟩]
            have hxb := hx.2 (idx - o.val) hmid
            have hsli : sl.val[idx - o.val]! = t.val[idx]! := by
              rw [hsl, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
              congr 1; omega
            rw [hsli, ht.2.2 idx (by omega)] at hxb
            have hq : idx / 16 = 4 * q + j.val := by omega
            have ha' : blocks.val[j.val]! = a := by rw [ha, getElem!_pos]
            have hka : toU8 (a.val[idx - o.val]!) = ksByte ciph c idx := by
              unfold ksByte
              have hv : ∀ v : Block, v[idx % 16]'(by omega) = v[idx - o.val]'(by omega) :=
                fun v => by congr 1; omega
              rw [hv, hq, ← hb j.val hj4', ha', blk_getElem _ _ (by omega), getElem!_pos]
            rw [← hka]
            simp only [toU8]
            rw [hxb]
            rfl
        · intro idx hidx
          rw [hback, Slice.setSlice!_val, List.getElem!_setSlice!_suffix _ _ _ _ (by
            rw [hs1v]; omega)]
          exact ht.2.2 idx (by omega)
      · simp only [WP.spec_ok]
        have : o.val = len.val := by scalar_tac
        exact ⟨by omega, ht⟩
    · simp only [WP.spec_ok]
      have : j.val = 4 := by
        have : ¬ j.val < gcm.BATCH.val := by scalar_tac
        omega
      rw [this] at ho
      exact ⟨ho, ht⟩
  · exact ⟨hk, hoff, hd⟩

theorem incN_mod (x m : Nat) : incN x (m % 2 ^ 32) = incN x m := by unfold incN; omega

theorem counter_k (icb : Std.Array Std.U8 16#usize) (n : Std.U32) (q k : Nat) (hn : n.val = 4 * q % 2 ^ 32)
    (m : Std.U32) (hm : m.val = (n.val + k) % 2 ^ 32) :
    gcm.counter_block icb m ⦃ r => blk r = ofInt (incN (int (blk icb)) (4 * q + k)) ⦄ := by
  apply WP.spec_mono (counter_block_spec icb m)
  intro r hr
  rw [hr, hm, hn, ← incN_mod _ (4 * q + k)]
  have : (4 * q % 2 ^ 32 + k) % 2 ^ 32 = (4 * q + k) % 2 ^ 32 := by omega
  rw [this]

/-- SP 800-38D section 6.5: with a portable cipher running `CIPH_K`, `Gcm::ctr(icb, buffer)` XORs
octet `j` of the buffer with octet `j mod 16` of `CIPH_K(inc_32^(j/16)(ICB))`. -/
theorem ctr_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hc : PortableAes g.aes nr W)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (icb : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    gcm.Gcm.ctr g icb buffer ⦃ r =>
      CtrDone (fun B => Aes.cipher B nr W) (int (blk icb)) buffer r buffer.length ⦄ := by
  unfold gcm.Gcm.ctr gcm.Gcm.ctr_loop0
  have hl : (Slice.len buffer).val = buffer.length := by simp
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => buffer.length - x.2.1.val)
    (fun x => ∃ q : Nat, x.2.2.val = 4 * q % 2 ^ 32 ∧ x.2.1.val = min (64 * q) buffer.length ∧
      CtrDone (fun B => Aes.cipher B nr W) (int (blk icb)) buffer x.1 x.2.1.val)
  · rintro ⟨t, o, n⟩ ⟨q, hn, ho, ht⟩
    simp only at hn ho ht ⊢
    unfold gcm.Gcm.ctr_loop0.body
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
      step with encrypt4_portable_spec g.aes nr W hc hnr (Std.Array.make 4#usize [a, a1, a2, a3])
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

end AesGcm.GcmCtrLoop
