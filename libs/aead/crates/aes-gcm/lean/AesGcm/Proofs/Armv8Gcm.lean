import AesGcm.Proofs.Armv8Ctr
import AesGcm.Proofs.PmullFused

/-!
# Counter mode and GHASH in one pass

`gcm_aes` (`src/aes/armv8.rs`) runs counter mode eight blocks at a time and hashes each run of
eight ciphertext blocks with `pmull::run`. Sealing hashes a run one run behind the encryption,
after its blocks are stored; opening hashes a run before decrypting it. The rest of the buffer
goes through `gctr_rest` and the queue of PmullHash. On round keys that hold the schedule and the
powers `[H, ..., H^8]`, `gcm_aes` leaves `GCTR_K(inc_32(J_0), X)` in the buffer and returns
`GHASH_H(A, C, lengths) ⊕ CIPH_K(J_0)` with `C` the ciphertext (`gcm_aes_spec`, SP 800-38D
sections 6.4, 6.5 and 7.1).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.Armv8

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Bitsliced AesGcm.AesKey AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop AesGcm.Pmull

@[step] theorem run_bytes_spec : aes.armv8.RUN_BYTES ⦃ r => r.val = 128 ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold aes.armv8.RUN_BYTES
  step*

/-! ## Lists of octets -/

theorem toU8_inj (a b : Std.U8) (h : toU8 a = toU8 b) : a = b := by
  have hb : a.bv = b.bv := congrArg UInt8.toBitVec h
  cases a; cases b
  cases hb; rfl

theorem getD_eq_getElem! (l : List Std.U8) (j : Nat) : l.getD j 0#u8 = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos l j hj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- Blocks read from octets that agree. -/
theorem firstBlocks_congr (l l' : List Std.U8) (n : Nat)
    (h : ∀ j < 16 * n, l[j]! = l'[j]!) : firstBlocks l n = firstBlocks l' n := by
  unfold firstBlocks
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply Vector.ext
  intro j hj
  simp only [chunk, Vector.getElem_ofFn, ← toU8_getD, getD_eq_getElem!]
  rw [h _ (by omega)]

/-! ## A run of eight blocks of counter mode -/

/-- The inner loop of `gcm_aes`: the eight blocks of one run, from block `q0` of the buffer. -/
theorem gcm_inner_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (run0 : Slice Std.U8) (hr0 : run0.length = 128) (q0 : Nat)
    (n : Std.U32) (hn : n.val = (1 + q0) % 2 ^ 32) :
    aes.armv8.gcm_aes_loop1_loop0 NR rk base first n run0 0#usize ⦃ r =>
      r.1.val = (1 + (q0 + 8)) % 2 ^ 32 ∧
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (incN (int X) 1) q0) run0 r.2 128 ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold aes.armv8.gcm_aes_loop1_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.U32 × Slice Std.U8 × Std.Usize) => 8 - x.2.2.val)
    (fun x => x.2.2.val ≤ 8 ∧ x.1.val = (1 + (q0 + x.2.2.val)) % 2 ^ 32 ∧
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (incN (int X) 1) q0) run0 x.2.1
        (16 * x.2.2.val))
  · rintro ⟨m, t, k⟩ ⟨hk8, hm, hd⟩
    simp only at hk8 hm hd ⊢
    have htl : t.length = 128 := by rw [hd.1, hr0]
    unfold aes.armv8.gcm_aes_loop1_loop0.body
    split
    · rename_i hlt
      have hk8' : k.val < 8 := by rw [← hA]; scalar_tac
      step with counter_at X base first m (q0 + k.val) hb hf hm as ⟨cb, hcb⟩
      step with encrypt_block_spec NR h1 h14 rk W hk cb as ⟨pad, hpad⟩
      step as ⟨o, ho⟩
      step with load_at_step t o (by omega) as ⟨v, hv⟩
      step as ⟨x, hx⟩
      step with store_at_step t o x (by omega) as ⟨t1, ht1⟩
      step as ⟨m1, hm1⟩
      step as ⟨k1, hk1⟩
      have hm1v : m1.val = (m.val + 1) % 2 ^ 32 := by
        rw [hm1]; simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [show 16 * k1.val = o.val + 16 by omega]
      exact ctr_store _ _ run0 t t1 o.val pad (by rw [ho]; exact hd) (by omega) (by omega)
        (by rw [hpad, hcb, show o.val / 16 = k.val by omega, incN_incN (incN (int X) 1) q0 k.val])
        (by rw [ht1, hx, hv])
    · simp only [WP.spec_ok]
      have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
      have hk : k.val = 8 := by omega
      rw [hk] at hm hd
      exact ⟨hm, hd⟩
  · refine ⟨by simp, by simp [hn], ?_⟩
    exact ⟨rfl, by simp, fun j _ => rfl⟩

/-- A run done in a slice of the buffer extends the octets done by 128. -/
theorem ctr_splice (ciph : Block → Block) (c : Nat) (b0 t run0 run1 r : Slice Std.U8) (o : Nat)
    (hd : CtrDone ciph c b0 t o) (h16 : o % 16 = 0) (ho : o + 128 ≤ b0.length)
    (hrun0 : run0.val = t.val.slice o (o + 128)) (hr : CtrDone ciph (incN c (o / 16)) run0 run1 128)
    (hrv : r.val = t.val.setSlice! o run1.val) :
    CtrDone ciph c b0 r (o + 128) := by
  obtain ⟨hl, hx, hs⟩ := hd
  obtain ⟨hl1, hx1, hs1⟩ := hr
  have htl : t.val.length = b0.val.length := by simpa [Slice.length] using hl
  have hr0l : run0.val.length = 128 := by
    rw [hrun0, List.slice_length]; simp [Slice.length] at ho; omega
  have hr1l : run1.val.length = 128 := by simpa [Slice.length, hr0l] using hl1
  have hb0 : o + 128 ≤ b0.val.length := by simpa [Slice.length] using ho
  have hrl : r.val.length = b0.val.length := by rw [hrv]; simp [htl]
  have hmid : ∀ j, o ≤ j → j < o + 128 → r.val[j]! = run1.val[j - o]! := by
    intro j hj1 hj2
    rw [hrv, List.getElem!_setSlice!_middle _ _ _ _ ⟨hj1, by omega, by omega⟩]
  have hrun : ∀ i < 128, run0.val[i]! = b0.val[o + i]! := by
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

/-! ## The runs -/

/-- Opening hashes the run at `o` before decrypting it. -/
theorem open_step (h y0 Y : F) (b0 run : List Std.U8) (o : Nat)
    (hY : Y = horner h y0 (firstBlocks b0 (o / 16))) (ho : o % 16 = 0) (hl : o + 128 ≤ b0.length)
    (hrun : ∀ j < 128, run[j]! = b0[o + j]!) :
    horner h Y (firstBlocks run 8) = horner h y0 (firstBlocks b0 ((o + 128) / 16)) := by
  subst hY
  rw [show (o + 128) / 16 = o / 16 + 8 by omega,
    ← firstBlocks_slice h y0 b0 (o / 16) 8 (by omega)]
  congr 1
  apply firstBlocks_congr
  intro j hj
  rw [hrun j (by omega), List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
    show 16 * (o / 16) = o by omega]

/-- Sealing hashes the run before `o`, which is done, after storing the run at `o`. -/
theorem seal_step (h y0 Y : F) (t r s : List Std.U8) (o : Nat)
    (hY : Y = horner h y0 (firstBlocks t (o / 16 - 8))) (ho : o % 16 = 0) (h8 : 128 ≤ o)
    (hl : o ≤ r.length) (hkeep : ∀ j < o, r[j]! = t[j]!) (hs : s = r.slice (o - 128) o) :
    horner h Y (firstBlocks s 8) = horner h y0 (firstBlocks r ((o + 128) / 16 - 8)) := by
  rw [hY, hs]
  have e := firstBlocks_slice h y0 r (o / 16 - 8) 8 (by omega)
  have e1 : 16 * (o / 16 - 8) = o - 128 := by omega
  have e2 : o - 128 + 16 * 8 = o := by omega
  have e3 : (o + 128) / 16 - 8 = o / 16 - 8 + 8 := by omega
  rw [e1, e2] at e
  rw [e3, ← e, firstBlocks_congr t r (o / 16 - 8) (fun j hj => (hkeep j (by omega)).symm)]

/-- The state of `gcm_aes`'s runs: counter mode done to `o`, a whole number of runs, and `y` the
hash of the ciphertext blocks hashed so far, all of them when opening and all but the last run
when sealing. -/
def GcmInv (ciph : Block → Block) (c : Nat) (h y0 : F) (op : Bool) (b0 b : Slice Std.U8)
    (y : BitVec 128) (o : Std.Usize) (n : Std.U32) : Prop :=
  CtrInv ciph c b0 b o n ∧ o.val % 128 = 0 ∧
    φ (vi y) = horner h y0
      (if op then firstBlocks b0.val (o.val / 16) else firstBlocks b.val (o.val / 16 - 8))

theorem done_agree (ciph : Block → Block) (c : Nat) (b0 b b' : Slice Std.U8) (o o' : Nat)
    (hd : CtrDone ciph c b0 b o) (hd' : CtrDone ciph c b0 b' o') (j : Nat) (hj : j < o)
    (hj' : j < o') : b.val[j]! = b'.val[j]! := by
  have := (hd.2.1 j hj).trans (hd'.2.1 j hj').symm
  exact toU8_inj _ _ this

theorem gcm_loop_spec (NR : Std.Usize) (h1 : 1 ≤ NR.val) (h14 : NR.val ≤ 14)
    (rk : Array (BitVec 128) 15#usize) (W : _root_.Array Aes.Word) (hk : RegsOk rk W NR.val)
    (X : Block) (base : BitVec 128) (first : Std.U32) (hb : vs base = X)
    (hf : first.val = int X % 2 ^ 32) (h y0 : F) (tw : ghash.pmull.Twisted) (htw : TwistedOk tw h)
    (op : Bool) (b0 b : Slice Std.U8) (y : BitVec 128) (len offset : Std.Usize) (n : Std.U32)
    (hlen : len.val = b0.length)
    (hI : GcmInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) h y0 op b0 b y offset n) :
    aes.armv8.gcm_aes_loop1 NR b op rk base first tw y len offset n ⦃ r =>
      GcmInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) h y0 op b0 r.1 r.2.1 r.2.2.1
        r.2.2.2 ∧ len.val < r.2.2.1.val + 128 ⦄ := by
  unfold aes.armv8.gcm_aes_loop1
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × BitVec 128 × Std.Usize × Std.U32) => len.val - x.2.2.1.val)
    (fun x => GcmInv (fun B => Aes.cipher B NR.val W) (incN (int X) 1) h y0 op b0 x.1 x.2.1
      x.2.2.1 x.2.2.2)
  · rintro ⟨t, y, o, n⟩ hI
    simp only at hI ⊢
    have hI' := hI
    obtain ⟨⟨q, hq, hol, hn, hd⟩, h128, hy⟩ := hI
    have htl : t.length = b0.length := hd.1
    unfold aes.armv8.gcm_aes_loop1.body
    step as ⟨i, hi⟩
    step as ⟨R, hR⟩
    split
    · rename_i hge
      have hge' : o.val + 128 ≤ len.val := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨run, back, hrun, hrunl, hback⟩
      have hrunv : run.val = t.val.slice o.val (o.val + 128) := by rw [hrun, hi2, hR]
      have hrl : run.length = 128 := by rw [hrunl, hi2, hR]; omega
      have hagree : ∀ j < 128, run.val[j]! = b0.val[o.val + j]! := by
        intro j hj
        have htv : t.val.length = b0.val.length := by simpa [Slice.length] using htl
        have hlv : len.val = b0.val.length := by simpa [Slice.length] using hlen
        rw [hrunv, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, hd.2.2 _ (by omega)]
      cases op with
      | true =>
        simp only [↓reduceIte]
        step with run_spec h tw htw y run hrl as ⟨y1, hy1⟩
        step with gcm_inner_spec NR h1 h14 rk W hk X base first hb hf run hrl q n hn
          as ⟨n1, run1, hn1, hrd⟩
        step as ⟨o1, ho1⟩
        refine ⟨⟨⟨q + 8, by omega, by omega, by omega, ?_⟩, by omega, ?_⟩, by omega⟩
        · rw [ho1, hR, hback]
          refine ctr_splice _ _ b0 t run run1 _ o.val hd (by omega) (by omega) hrunv
            (by rw [show o.val / 16 = q by omega]; exact hrd) ?_
          exact Slice.setSlice!_val _ _ _
        · simp only [↓reduceIte] at hy ⊢
          have hlv : len.val = b0.val.length := by simpa [Slice.length] using hlen
          rw [hy1, ho1, hR]
          exact open_step h y0 _ b0.val run.val o.val hy (by omega) (by omega) hagree
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step with gcm_inner_spec NR h1 h14 rk W hk X base first hb hf run hrl q n hn
          as ⟨n1, run1, hn1, hrd⟩
        have hdone : CtrDone (fun B => Aes.cipher B NR.val W) (incN (int X) 1) b0 (back run1)
            (o.val + 128) := by
          rw [hback]
          refine ctr_splice _ _ b0 t run run1 _ o.val hd (by omega) (by omega) hrunv
            (by rw [show o.val / 16 = q by omega]; exact hrd) ?_
          exact Slice.setSlice!_val _ _ _
        have hbl : (back run1).length = b0.length := hdone.1
        have hkeep : ∀ j < o.val, (back run1).val[j]! = t.val[j]! :=
          fun j hj => done_agree _ _ b0 (back run1) t _ _ hdone hd j (by omega) hj
        split
        · rename_i hpos
          have hpos' : 0 < o.val := by scalar_tac
          step as ⟨i3, hi3⟩
          step as ⟨s, hs, hsl⟩
          have hsl' : s.length = 128 := by rw [hsl]; omega
          step with run_spec h tw htw y s hsl' as ⟨y3, hy3⟩
          step as ⟨o1, ho1⟩
          refine ⟨⟨⟨q + 8, by omega, by omega, by omega, ?_⟩, by omega, ?_⟩, by omega⟩
          · rw [ho1, hR]; exact hdone
          · simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
            have hbv : (back run1).val.length = b0.val.length := by simpa [Slice.length] using hbl
            have hlv : len.val = b0.val.length := by simpa [Slice.length] using hlen
            rw [hy3, ho1, hR]
            exact seal_step h y0 _ t.val (back run1).val s.val o.val hy (by omega) (by omega)
              (by omega) hkeep (by rw [hs, hi3, hR])
        · rename_i hz
          have hz' : o.val = 0 := by scalar_tac
          step as ⟨o1, ho1⟩
          refine ⟨⟨⟨q + 8, by omega, by omega, by omega, ?_⟩, by omega, ?_⟩, by omega⟩
          · rw [ho1, hR]; exact hdone
          · simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
            rw [hy, ho1, hR, hz']
            simp [firstBlocks]
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨hI', ?_⟩
      have : ¬ (R.val ≤ i.val) := hlt
      omega
  · exact hI

/-- The last run when sealing, hashed after the loop. -/
theorem seal_last (h y0 Y : F) (r s : List Std.U8) (o : Nat)
    (hY : Y = horner h y0 (firstBlocks r (o / 16 - 8))) (ho : o % 16 = 0) (h8 : 128 ≤ o)
    (hl : o ≤ r.length) (hs : s = r.slice (o - 128) o) :
    horner h Y (firstBlocks s 8) = horner h y0 (firstBlocks r (o / 16)) := by
  rw [hY, hs]
  have e := firstBlocks_slice h y0 r (o / 16 - 8) 8 (by omega)
  have e1 : 16 * (o / 16 - 8) = o - 128 := by omega
  have e2 : o - 128 + 16 * 8 = o := by omega
  have e3 : o / 16 = o / 16 - 8 + 8 := by omega
  rw [e1, e2] at e
  conv_rhs => rw [e3]
  rw [← e]

/-- `y_absorb` sets the running value of an empty queue and absorbs `data`. -/
theorem y_absorb_spec (h : F) (p : ghash.pmull.Pending) (ha : FactorsOk p.h h)
    (hc : p.count.val = 0) (y : BitVec 128) (data : Slice Std.U8) :
    ghash.pmull.Pending.y_absorb p y data ⦃ r => FactorsOk r.h h ∧ r.count.val < 8 ∧
      pval h r = horner h (φ (vi y)) (padBlocks (u8s data.val)) ⦄ := by
  unfold ghash.pmull.Pending.y_absorb
  apply WP.spec_mono (absorb_fused_spec h { p with y } ha (by simp [hc]) data)
  rintro r ⟨hrh, hrc, hr⟩
  refine ⟨by rw [hrh]; exact ha, hrc, ?_⟩
  rw [hr]
  simp [pval, queue, hc]

theorem drop_agree (b0 b : Slice Std.U8) (o : Nat) (hl : b.length = b0.length)
    (h : ∀ j, o ≤ j → b.val[j]! = b0.val[j]!) : b.val.drop o = b0.val.drop o := by
  have hlv : b.val.length = b0.val.length := by simpa [Slice.length] using hl
  apply List.ext_getElem
  · simp [hlv]
  · intro i h1 h2
    rw [List.getElem_drop, List.getElem_drop, ← getElem!_pos, ← getElem!_pos, h _ (by omega)]

/-- Sealing hashes the last run after the loop, if there was one. -/
theorem seal_y_spec (h y0 : F) (tw : ghash.pmull.Twisted) (htw : TwistedOk tw h)
    (y1 : BitVec 128) (b1 : Slice Std.U8) (o : Std.Usize)
    (hyI : φ (vi y1) = horner h y0 (firstBlocks b1.val (o.val / 16 - 8)))
    (h128 : o.val % 128 = 0) (hol : o.val ≤ b1.length) :
    (if o > 0#usize then do
        let i4 ← aes.armv8.RUN_BYTES
        let i5 ← o - i4
        let s ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := i5, «end» := o } b1
        ghash.pmull.run tw y1 s
      else ok y1) ⦃ y2 => φ (vi y2) = horner h y0 (firstBlocks b1.val (o.val / 16)) ⦄ := by
  split
  · rename_i hpos
    have hpos' : 0 < o.val := by scalar_tac
    have hhv : (b1.val.length) = b1.length := rfl
    step as ⟨R, hR⟩
    step as ⟨i5, hi5⟩
    step as ⟨s, hs, hsl⟩
    have hsl' : s.length = 128 := by rw [hsl]; omega
    apply WP.spec_mono (run_spec h tw htw y1 s hsl')
    intro y2 hy2'
    rw [hy2']
    exact seal_last _ _ _ b1.val _ o.val hyI (by omega) (by omega) (by omega) (by rw [hs, hi5, hR])
  · rename_i hz
    have hz' : o.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    rw [hyI, hz']

/-- The tag from the hash and the pad. -/
theorem tag_xor (H : Block) (Xs : List Block) (s : Std.U128) (hs : φ s.val = horner (ψ H) 0 Xs)
    (pad : Std.Array Std.U8 16#usize) (i4 : Std.U128) (hi4 : i4.val = int (blk pad)) :
    blk (core.num.U128.to_be_bytes (s ^^^ i4)) =
      Vector.zipWith (· ^^^ ·) (ghashBlocks H Xs) (blk pad) := by
  have hG : s.val = int (ghashBlocks H Xs) := by
    apply φ_inj (by scalar_tac) (int_lt _)
    rw [hs, ghashBlocks_eq]
    show _ = ψ _
    rw [ψ_gstep, ψ_zero]
  rw [blk_to_be_bytes, UScalar.val_xor, hG, hi4, ← int_xor, ofInt_int]

set_option maxHeartbeats 1000000 in
/-- SP 800-38D sections 6.4, 6.5 and 7.1 through the AES and `PMULL` instructions in one pass:
`gcm_aes` leaves `GCTR_K(inc_32(J_0), X)` in the buffer and returns
`GHASH_H(A || 0^v || C || 0^u || lengths) ⊕ CIPH_K(J_0)`, with `C` the buffer it was given when
opening and the one it returns when sealing. -/
theorem gcm_aes_spec (NR : Std.Usize) (hnr : NR.val = 10 ∨ NR.val = 12 ∨ NR.val = 14)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W NR.val) (H : Block) (ps : Array Std.U128 8#usize)
    (hp : PowersOk ps (ψ H)) (j0 : Array Std.U8 16#usize) (aad buffer : Slice Std.U8)
    (lengths : Array Std.U8 16#usize) (op : Bool) :
    aes.armv8.gcm_aes NR keys ps j0 aad buffer lengths op ⦃ p =>
      CtrDone (fun B => Aes.cipher B NR.val W) (incN (int (blk j0)) 1) buffer p.2
        buffer.length ∧
      blk p.1 = Vector.zipWith (· ^^^ ·)
        (ghashBlocks H (padBlocks (u8s aad.val) ++
          padBlocks (u8s (if op then buffer.val else p.2.val)) ++ [blk lengths]))
        (Aes.cipher (blk j0) NR.val W) ⦄ := by
  unfold aes.armv8.gcm_aes ghash.pmull.state
  have hpre : (if NR = 10#usize then (ok () : Result Unit)
      else massert ((NR = 12#usize) || (NR = 14#usize))) = ok () := by
    split
    · rfl
    · rename_i h10
      simp only [massert]
      rcases hnr with h | h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h10
      · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (12#usize).val)]
      · simp [UScalar.eq_of_val_eq (by simpa using h : NR.val = (14#usize).val)]
  rw [hpre]
  simp only [bind_ok]
  have h1 : 1 ≤ NR.val := by omega
  have h14 : NR.val ≤ 14 := by omega
  step as ⟨z, _⟩
  have hl0 : aes.armv8.gcm_aes_loop0 NR keys (Array.repeat 15#usize z) 0#usize ⦃ r =>
      RegsOk r W NR.val ⦄ :=
    encrypt4_loop0_spec keys W NR h14 hk _ 0#usize (by simp) (by simp)
  step with hl0 as ⟨rk, hrk⟩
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
  clear hpre hl0 hfirst hdrop hi hi1 hi2 hi3 hbase hl
  step with twisted_spec (ψ H) ps hp as ⟨tw, htw⟩
  step with start_spec (ψ H) ps hp tw htw aad as ⟨pend, hfac, hcnt, hy0⟩
  have hl' : (Slice.len buffer).val = buffer.length := by simp
  step with gcm_loop_spec NR h1 h14 rk W hrk (blk j0) base first hb hf (ψ H)
    (horner (ψ H) 0 (padBlocks (u8s aad.val))) tw htw op buffer buffer pend.y (Slice.len buffer)
    0#usize 1#u32 hl' ⟨⟨0, by simp, by simp, by simp, by simp [CtrDone]⟩, by simp,
      by cases op <;> simp [hy0, firstBlocks, horner]⟩ as ⟨b1, y1, o, n, hI, hlt⟩
  obtain ⟨⟨q, hq, hol, hn, hd⟩, h128, hyI⟩ := hI
  have hb1l : b1.length = buffer.length := hd.1
  have hbl : buffer.val.length = buffer.length := rfl
  have hb1v : b1.val.length = buffer.length := hb1l
  have hpad : ∀ (pad1 : Std.Array Std.U8 16#usize) (cb tp : BitVec 128),
      vs cb = ofInt (incN (int (blk j0)) (0#u32 : Std.U32).val) →
      vs tp = Aes.cipher (vs cb) NR.val W → sv pad1 = vs tp →
      blk pad1 = Aes.cipher (blk j0) NR.val W := by
    intro pad1 cb tp hcb htp hpad1
    show sv pad1 = _
    rw [hpad1, htp, hcb]
    simp [incN_zero, ofInt_int]
  cases op with
  | true =>
    simp only [↓reduceIte] at hyI
    simp only [ite_true, bind_ok]
    have hob : o ≤ b1.length := by
      omega
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := o } b1 hob
      as ⟨s, hs, hsl⟩
    step with y_absorb_spec (ψ H) pend hfac hcnt y1 s as ⟨p1, hp1h, hp1c, hp1v⟩
    step with gctr_rest_spec NR h1 h14 rk W hrk (blk j0) base first hb hf buffer b1 o n hb1l
      ⟨q, hq, hol, hn, hd⟩ as ⟨b2, hb2⟩
    step with finish_spec (ψ H) p1 hp1h hp1c lengths as ⟨sv1, p2, hsv⟩
    step with counter_block_armv8 (blk j0) base first 0#u32 hb hf as ⟨cb, hcb⟩
    step with encrypt_block_spec NR h1 h14 rk W hrk cb as ⟨tp, htp⟩
    step as ⟨pad1, hpad1⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = int (blk pad1) := by
      rw [← fromBEBytes_toNat pad1 (by simp), ← hi4]; rfl
    have hS : φ sv1.val = horner (ψ H) 0
        (padBlocks (u8s aad.val) ++ padBlocks (u8s buffer.val) ++ [blk lengths]) := by
      have hq16 : o.val / 16 = q := by omega
      rw [hsv, hp1v, hyI, hs, drop_agree buffer b1 o.val hb1l hd.2.2, hq16, hq,
        horner_drop _ _ _ _ (by omega), horner_append, horner_append]
    simp only [lift, bind_ok]
    step as ⟨w⟩
    refine ⟨hb2, ?_⟩
    rw [tag_xor H _ sv1 hS pad1 i4 hi4v, hpad pad1 cb tp hcb htp hpad1]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hyI
    have hft : (false = true) = False := by simp
    simp only [hft, ite_false]
    step with seal_y_spec (ψ H) (horner (ψ H) 0 (padBlocks (u8s aad.val))) tw htw y1 b1 o hyI
      h128 (by omega) as ⟨y2, hy2v⟩
    step with gctr_rest_spec NR h1 h14 rk W hrk (blk j0) base first hb hf buffer b1 o n hb1l
      ⟨q, hq, hol, hn, hd⟩ as ⟨b2, hb2⟩
    have hb2l : b2.length = buffer.length := hb2.1
    have hob : o.val ≤ b2.length := by omega
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := o } b2 hob
      as ⟨s, hs, hsl⟩
    step with y_absorb_spec (ψ H) pend hfac hcnt y2 s as ⟨p1, hp1h, hp1c, hp1v⟩
    step with finish_spec (ψ H) p1 hp1h hp1c lengths as ⟨sv1, p2, hsv⟩
    step with counter_block_armv8 (blk j0) base first 0#u32 hb hf as ⟨cb, hcb⟩
    step with encrypt_block_spec NR h1 h14 rk W hrk cb as ⟨tp, htp⟩
    step as ⟨pad1, hpad1⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = int (blk pad1) := by
      rw [← fromBEBytes_toNat pad1 (by simp), ← hi4]; rfl
    have hkeep : ∀ j < o.val, b1.val[j]! = b2.val[j]! :=
      fun j hj => done_agree _ _ buffer b1 b2 _ _ hd hb2 j hj (by omega)
    have hS : φ sv1.val = horner (ψ H) 0
        (padBlocks (u8s aad.val) ++ padBlocks (u8s b2.val) ++ [blk lengths]) := by
      have hq16 : o.val / 16 = q := by omega
      have hb2v : b2.val.length = buffer.length := hb2l
      rw [hsv, hp1v, hy2v, hs, firstBlocks_congr b1.val b2.val (o.val / 16)
        (fun j hj => hkeep j (by omega)), hq16, hq,
        horner_drop _ _ _ _ (by omega), horner_append, horner_append]
    simp only [lift, bind_ok]
    step as ⟨w⟩
    refine ⟨hb2, ?_⟩
    rw [tag_xor H _ sv1 hS pad1 i4 hi4v, hpad pad1 cb tp hcb htp hpad1]

/-- `gcm` on a CPU that has the AES and `PMULL` instructions. -/
theorem gcm_spec (hcpu : cpuHasAes = true) (hpm : cpuHasPmull = true)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (rounds : Std.Usize)
    (hnr : rounds.val = 10 ∨ rounds.val = 14) (W : _root_.Array Aes.Word)
    (hk : KeysOk keys W rounds.val) (H : Block) (ps : Array Std.U128 8#usize)
    (hp : PowersOk ps (ψ H)) (j0 : Array Std.U8 16#usize) (aad buffer : Slice Std.U8)
    (lengths : Array Std.U8 16#usize) (op : Bool) :
    aes.armv8.gcm keys rounds ps j0 aad buffer lengths op ⦃ p =>
      CtrDone (fun B => Aes.cipher B rounds.val W) (incN (int (blk j0)) 1) buffer p.2
        buffer.length ∧
      blk p.1 = Vector.zipWith (· ^^^ ·)
        (ghashBlocks H (padBlocks (u8s aad.val) ++
          padBlocks (u8s (if op then buffer.val else p.2.val)) ++ [blk lengths]))
        (Aes.cipher (blk j0) rounds.val W) ⦄ := by
  unfold aes.armv8.gcm aes.armv8.available ghash.pmull.available
  simp only [hcpu, hpm, bind_ok, massert, ↓reduceIte]
  rcases hnr with h | h
  · obtain rfl : rounds = 10#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.true_or, ↓reduceIte, bind_ok]
    exact gcm_aes_spec 10#usize (by simp) keys W hk H ps hp j0 aad buffer lengths op
  · obtain rfl : rounds = 14#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h)
    simp only [decide_true, Bool.or_true, ↓reduceIte, bind_ok]
    exact gcm_aes_spec 14#usize (by simp) keys W hk H ps hp j0 aad buffer lengths op

end AesGcm.Armv8
