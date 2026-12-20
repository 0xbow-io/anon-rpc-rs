import AesGcm.Proofs.GcmAead
import AesGcm.Wasm32.Funs

/-!
# AES-GCM on wasm32 against SP 800-38D

The only AES and GHASH backends that `src/aes` and `src/ghash` compile for wasm32, with or without
`+simd128`, are the bitsliced AES and the soft GHASH, which have no `#[cfg]` that wasm32 and the
host extraction tell apart. So the host's proofs cover them, and this module proves the code of the
wasm32 extraction around them: the dispatch, counter mode, the hash loop, `Gcm` and the public
types, in place (`aes128_seal` and the rest) and returning a vector (`aes128_seal_vec` and the
rest).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Wasm32Gcm

open Aead.Spec Aead.Spec.Gcm AesGcm.Bitsliced AesGcm.ClmulSoft AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmXor AesGcm.GcmCtrLoop
  AesGcm.GcmGctr AesGcm.AesKey

/-! ## ct-wipe's wipes return, for this extraction's traits -/

theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : wasm32.ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) (a : Std.Array T N) :
    ∃ r, wasm32.Array.Insts.Ct_wipeWipeWipe.wipe W a = ok r := by
  unfold wasm32.Array.Insts.Ct_wipeWipeWipe.wipe
  rw [Wipe.mapM_ok _ g hW]
  simp

@[step] theorem wipe_u8s {N : Std.Usize} (a : Std.Array Std.U8 N) :
    wasm32.Array.Insts.Ct_wipeWipeWipe.wipe
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U8.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U8.Insts.Ct_wipeWipePlain)
    (fun _ => 0#u8) (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u64s {N : Std.Usize} (a : Std.Array Std.U64 N) :
    wasm32.Array.Insts.Ct_wipeWipeWipe.wipe
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U64.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U64.Insts.Ct_wipeWipePlain)
    (fun _ => 0#u64) (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u8s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U8 M) N) :
    wasm32.Array.Insts.Ct_wipeWipeWipe.wipe (wasm32.Array.Insts.Ct_wipeWipeWipe M
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U8.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U8 M, ∃ r, (wasm32.Array.Insts.Ct_wipeWipeWipe M
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U8.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => array_wipe_eq _ (fun _ => 0#u8) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

/-! ## AES -/

/-- `c` holds the schedule `W` for `nr` rounds. -/
def AesHolds (c : wasm32.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  c.rounds.val = nr ∧ ∃ s, c.schedule = wasm32.aes.Schedule.Portable s ∧ KeysHold s W nr

/-- FIPS 197 section 5.1: `encrypt4` runs `CIPHER()` on each of four blocks. -/
theorem encrypt4_spec (c : wasm32.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    wasm32.aes.Aes.encrypt4 c blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) nr W ⦄ := by
  obtain ⟨hr, s, hs, hk⟩ := hc
  subst hr
  unfold wasm32.aes.Aes.encrypt4
  rw [hs]
  simp only
  step with pack_spec blocks as ⟨q, hq⟩
  step with encrypt_spec s W c.rounds hnr hk q _ hq as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨r, hr'⟩
  step*

/-- FIPS 197 section 5.1: `encrypt1` runs `CIPHER()` on one block. -/
theorem encrypt1_spec (c : wasm32.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (block : Std.Array Std.U8 16#usize) :
    wasm32.aes.Aes.encrypt1 c block ⦃ r => sv r = Aes.cipher (sv block) nr W ⦄ := by
  unfold wasm32.aes.Aes.encrypt1
  simp only
  step with encrypt4_spec c nr W hc hnr as ⟨r, hr'⟩
  step as ⟨b, hb⟩
  step*
  have := hr' 0 (by omega)
  simp only [Bitsliced.blocksOf] at this
  rw [hb, ← getElem!_pos, this]
  rfl

/-- `Aes::new` expands a 16-, 24- or 32-octet key with FIPS 197's Algorithm 2. -/
theorem aes_new_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (b : wasm32.aes.Backend) :
    wasm32.aes.Aes.new key b ⦃ c => ∃ nk nr, Params key.length nk nr ∧
      AesHolds c nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold wasm32.aes.Aes.new
  step with parameters_spec (Slice.len key) (by simpa using h) as ⟨nk, nr, hp⟩
  have hl : (Slice.len key).val = key.length := by simp
  rw [hl] at hp
  step with sliced_schedule_spec key nk.val nr.val hp nr rfl as ⟨s, hs⟩
  exact ⟨nk.val, nr.val, hp, rfl, s, rfl, hs⟩

/-! ## GHASH -/

/-- `k` multiplies by `H`. -/
def KeyHolds (k : wasm32.ghash.Key) (H : Block) : Prop :=
  ∀ (x : Std.U128) (X : Block), x.val = int X →
    wasm32.ghash.Key.mul k x ⦃ r => r.val = int (mul X H) ⦄

/-- `Key::new(h, backend)` keys GHASH with the subkey `H = h`. -/
theorem key_new_spec (hb : Std.Array Std.U8 16#usize) (b : wasm32.ghash.Backend) :
    wasm32.ghash.Key.new hb b ⦃ k => KeyHolds k (blk hb) ⦄ := by
  unfold wasm32.ghash.Key.new
  step as ⟨h1, hh1⟩
  have hv : h1.val = int (blk hb) := by
    rw [← fromBEBytes_toNat hb (by simp), ← hh1]; rfl
  step with GhashPortable.clmulSpec h1 as ⟨key, hkey⟩
  intro x X hx
  unfold wasm32.ghash.Key.mul
  simp only
  step with hkey x as ⟨high, low, hp⟩
  step with reduce_mul X (blk hb) high low (by rw [hp, hx, hv]) as ⟨r, hr⟩
  exact hr

/-! ## The running hash -/

/-- `Ghash::block(X_i)`: Algorithm 2's step. -/
theorem block_spec (g : wasm32.ghash.Ghash) (H Y : Block) (hk : KeyHolds g.key H)
    (hy : g.y.val = int Y) (b : Std.Array Std.U8 16#usize) :
    wasm32.ghash.Ghash.block g b ⦃ g' =>
      g'.key = g.key ∧ g'.y.val = int (gstep H Y (blk b)) ⦄ := by
  unfold wasm32.ghash.Ghash.block
  step as ⟨i, hi⟩
  have hiv : i.val = int (blk b) := by
    rw [← fromBEBytes_toNat b (by simp), ← hi]; rfl
  step as ⟨i1, hi1⟩
  have hx : i1.val = int (Vector.zipWith (· ^^^ ·) Y (blk b)) := by
    rw [hi1, UScalar.val_xor, hy, hiv, int_xor]
  step with hk i1 _ hx as ⟨i2, hi2⟩
  exact hi2

/-- What `padded`'s first loop keeps: the key, an aligned offset, and `Y` after the blocks before
the offset. -/
def Absorbed (k0 : wasm32.ghash.Key) (H Y0 : Block) (l : List Std.U8)
    (p : wasm32.ghash.Key × Std.U128 × Std.Usize) : Prop :=
  p.1 = k0 ∧ p.2.2.val % 16 = 0 ∧ p.2.2.val ≤ l.length ∧
    p.2.1.val = int (((List.range (p.2.2.val / 16)).map (chunk (u8s l))).foldl (gstep H) Y0)

theorem padded_loop0_spec (k0 : wasm32.ghash.Key) (H Y0 : Block) (hk : KeyHolds k0 H)
    (data : Slice Std.U8) (len : Std.Usize) (hlen : len.val = data.length)
    (y : Std.U128) (off : Std.Usize) (h : Absorbed k0 H Y0 data.val (k0, y, off)) :
    wasm32.ghash.Ghash.padded_loop0 k0 y data len off ⦃ p =>
      Absorbed k0 H Y0 data.val p ∧ data.length - p.2.2.val < 16 ⦄ := by
  unfold wasm32.ghash.Ghash.padded_loop0
  apply loop.spec_decr_nat
    (fun (p : wasm32.ghash.Key × Std.U128 × Std.Usize) => data.length - p.2.2.val)
    (fun p => Absorbed k0 H Y0 data.val p)
  · rintro ⟨k, yy, o⟩ ⟨hk0, hal, hle, hy⟩
    simp only at hk0 hal hle hy ⊢
    subst k
    unfold wasm32.ghash.Ghash.padded_loop0.body
    have hdl : data.val.length = data.length := rfl
    step as ⟨i1, hi1⟩
    split
    · rename_i hge
      have hat : o.val + 16 ≤ data.length := by scalar_tac
      step as ⟨s, back, hs, hback⟩
      step as ⟨i2, hi2⟩
      step as ⟨s1, hs1, hs1l⟩
      step as ⟨s2, hs2⟩
      have hb : (back s2).val = data.val.slice o.val (o.val + 16) := by
        have hl16 : s2.val.length = 16 := by
          rw [hs2]; have := hs1l; simp only [Slice.length] at this; omega
        rw [hback, Std.Array.from_slice_val _ _ (by rw [hl16]; rfl)]
        rw [hs2, hs1, hi2]
      have hchunk : blk (back s2) = chunk (u8s data.val) (o.val / 16) := by
        apply blk_eq_chunk
        intro j hj
        rw [show 16 * (o.val / 16) + j = o.val + j by omega, getD_u8s _ _ (by omega)]
        simp only [hb, List.slice, List.getElem_take, List.getElem_drop]
      step with block_spec { key := k0, y := yy } H _ hk hy (back s2) as ⟨g, hgk, hgy⟩
      refine ⟨⟨hgk, by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [hgy, hi2, show (o.val + 16) / 16 = o.val / 16 + 1 by omega, List.range_succ,
        List.map_append, List.foldl_append, hchunk]
      rfl
    · rename_i hlt
      simp only [WP.spec_ok]
      exact ⟨⟨rfl, hal, hle, hy⟩, by scalar_tac⟩
  · exact h

/-- The copy of the last octets mentions no type that differs from the host extraction's. -/
theorem padded_loop1_eq : wasm32.ghash.Ghash.padded_loop1 = ghash.Ghash.padded_loop1 := rfl

/-- `Ghash::padded(data)`: Algorithm 2's steps over `data` padded with zeros to whole blocks,
section 7.1 step 5's `A || 0^v` or `C || 0^u`. -/
theorem padded_spec (g : wasm32.ghash.Ghash) (H Y : Block) (hk : KeyHolds g.key H)
    (hy : g.y.val = int Y) (data : Slice Std.U8) :
    wasm32.ghash.Ghash.padded g data ⦃ g' => g'.key = g.key ∧
      g'.y.val = int ((padBlocks (u8s data.val)).foldl (gstep H) Y) ⦄ := by
  have hdl : data.val.length = data.length := rfl
  unfold wasm32.ghash.Ghash.padded
  rw [padded_loop1_eq]
  step with padded_loop0_spec g.key H Y hk data data.len (by simp) g.y 0#usize
    ⟨rfl, by simp, by simp, by simpa using hy⟩ as ⟨k1, y1, o1, hA, hlt⟩
  obtain ⟨hk1, hal, hle, hy1⟩ := hA
  simp only at hk1 hal hle hy1 hlt
  subst hk1
  have hnb : ∀ m, (data.length + 15) / 16 = m → padBlocks (u8s data.val) =
      (List.range m).map (chunk (u8s data.val)) := by
    intro m hm
    simp only [padBlocks, u8s, List.length_map, hdl, hm]
  split
  · rename_i hol
    have hol' : o1.val < data.length := by scalar_tac
    step with padded_loop1_spec data data.len (by simp) o1 (by simp; omega) (by simp; omega)
      (Std.Array.repeat 16#usize 0#u8) 0#usize (by simp) (by simp [Std.Array.repeat_val]) as ⟨b, hb⟩
    have hchunk : blk b = chunk (u8s data.val) (o1.val / 16) := by
      apply blk_eq_chunk
      intro j hj
      rw [show 16 * (o1.val / 16) + j = o1.val + j by omega]
      have hbl : b.val.length = 16 := by simp
      simp only [hb, Slice.len_val] at hbl ⊢
      by_cases hjl : o1.val + j < data.length
      · rw [getD_u8s _ _ (by omega), List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_drop]
      · rw [getD_u8s_ge _ _ (by omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_replicate]
        rfl
    step with block_spec { key := g.key, y := y1 } H _ hk hy1 b as ⟨g', hgk, hgy⟩
    refine ⟨hgk, ?_⟩
    rw [hgy, hnb (o1.val / 16 + 1) (by omega), List.range_succ, List.map_append, List.foldl_append,
      hchunk]
    rfl
  · rename_i hge
    have heq : o1.val = data.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by trivial, ?_⟩
    rw [hy1, hnb (o1.val / 16) (by omega)]

/-- `Key::hash(aad, ciphertext, lengths)`: Algorithm 2 over `A` and `C` each padded with zeros to
whole blocks, then the block `lengths`. -/
theorem hash_blocks_spec (k : wasm32.ghash.Key) (H : Block) (hk : KeyHolds k H)
    (aad ct : Slice Std.U8) (lengths : Std.Array Std.U8 16#usize) :
    wasm32.ghash.Key.hash k aad ct lengths ⦃ out =>
      blk out = ghashBlocks H (padBlocks (u8s aad.val) ++ padBlocks (u8s ct.val) ++ [blk lengths]) ⦄ := by
  unfold wasm32.ghash.Key.hash wasm32.ghash.Ghash.new wasm32.ghash.Ghash.finish
  simp only [bind_ok]
  step with padded_spec { key := k, y := 0#u128 } H (ofInt 0) hk (by simp [int_ofInt_zero]) aad as
    ⟨g1, hg1k, hg1y⟩
  step with padded_spec g1 H _ (by rw [hg1k]; exact hk) hg1y ct as ⟨g2, hg2k, hg2y⟩
  step with block_spec g2 H _ (by rw [hg2k, hg1k]; exact hk) hg2y lengths as ⟨g3, hg3k, hg3y⟩
  rw [blk_to_be_bytes, hg3y, ofInt_int, ghashBlocks_eq, List.foldl_append, List.foldl_append]
  rfl

/-- SP 800-38D section 7.1 step 5: with `lengths = [len(A)]_64 || [len(C)]_64`
in bits, `Key::hash(A, C, lengths)` returns
`S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)`. -/
theorem hash_spec (k : wasm32.ghash.Key) (H : Block) (hk : KeyHolds k H)
    (aad ct : Slice Std.U8) (lengths : Std.Array Std.U8 16#usize)
    (hlen : u8s lengths.val =
      (numToBeBytes (8 * aad.length) 8 ++ numToBeBytes (8 * ct.length) 8).data.toList) :
    wasm32.ghash.Key.hash k aad ct lengths ⦃ out =>
      Aead.Spec.Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some (blk out) ⦄ := by
  step with hash_blocks_spec k H hk aad ct lengths as ⟨out, hout⟩
  have hsz : ∀ l : List Std.U8, (bytesOf l).size = l.length := by
    intro l; show ((u8s l).toArray).size = l.length; simp [u8s]
  rw [S_eq H _ _ (blk lengths) (by rw [hsz, hsz]; exact hlen.symm.trans (by simp [blk, u8s])),
    hout]
  rfl

/-! ## Counter mode -/

/-- The loop over a batch's blocks is the host extraction's. -/
theorem ctr_inner_eq : wasm32.gcm.Gcm.ctr_loop0_loop0 = gcm.Gcm.ctr_loop0_loop0 := by
  with_unfolding_all rfl

/-- SP 800-38D section 6.5: with a cipher running `CIPH_K`, `Gcm::ctr(icb, buffer)` XORs
octet `j` of the buffer with octet `j mod 16` of `CIPH_K(inc_32^(j/16)(ICB))`. -/
theorem ctr_spec (g : wasm32.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hc : AesHolds g.aes nr W)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (icb : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    wasm32.gcm.Gcm.ctr g icb buffer ⦃ r =>
      CtrDone (fun B => Aes.cipher B nr W) (int (blk icb)) buffer r buffer.length ⦄ := by
  unfold wasm32.gcm.Gcm.ctr wasm32.gcm.Gcm.ctr_loop0
  have hl : (Slice.len buffer).val = buffer.length := by simp
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => buffer.length - x.2.1.val)
    (fun x => ∃ q : Nat, x.2.2.val = 4 * q % 2 ^ 32 ∧ x.2.1.val = min (64 * q) buffer.length ∧
      CtrDone (fun B => Aes.cipher B nr W) (int (blk icb)) buffer x.1 x.2.1.val)
  · rintro ⟨t, o, n⟩ ⟨q, hn, ho, ht⟩
    simp only at hn ho ht ⊢
    unfold wasm32.gcm.Gcm.ctr_loop0.body
    rw [ctr_inner_eq]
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
      step with encrypt4_spec g.aes nr W hc hnr (Std.Array.make 4#usize [a, a1, a2, a3])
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

/-- SP 800-38D sections 7.1 steps 3 and 6: `Gcm::gctr(J0, buffer)` returns
`CIPH_K(J0)` and `GCTR_K(inc_32(J0), buffer)`. -/
theorem gctr_spec (g : wasm32.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds g.aes nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (j0 : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    wasm32.gcm.Gcm.gctr g j0 buffer ⦃ p => blk p.1 = Aes.cipher (blk j0) nr W ∧
      bytesOf p.2.val = gctr (fun B => Aes.cipher B nr W) (inc32 (blk j0)) (bytesOf buffer.val) ⦄ := by
  unfold wasm32.gcm.Gcm.gctr wasm32.aes.Aes.gctr
  simp only [bind_ok]
  step with counter_block_spec j0 1#u32 as ⟨a, ha⟩
  step with ctr_spec g nr W hc hnr a buffer as ⟨b, hb⟩
  step with encrypt1_spec g.aes nr W hc hnr j0 as ⟨p, hp⟩
  step
  refine ⟨hp, ?_⟩
  rw [GcmSeal.ctrDone_gctr _ (blk a) buffer b hb, ha, ← inc32_eq]

/-! ## The tag -/

open AesGcm.GcmTag hiding tag_spec

/-- `lengths(a, c)` (`src/gcm.rs`) is `[8a]_64 || [8c]_64`. -/
theorem gcm_lengths_spec (na nc : Std.Usize) (hA : na.val < 2 ^ 61) (hC : nc.val < 2 ^ 61) :
    wasm32.gcm.lengths na nc ⦃ l => u8s l.val =
      (numToBeBytes (8 * na.val) 8 ++ numToBeBytes (8 * nc.val) 8).data.toList ⦄ := by
  unfold wasm32.gcm.lengths
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
    { «end» := 8#usize } (by simp) as ⟨s, back, hs, hsl, hback⟩
  step*
  have hl : ∀ k < 16, (index_mut_back1 s5).val[k]! = if k < 8 then a.val[k]! else a1.val[k - 8]! := by
    intro k hk
    rw [s3_post2, s5_post, s4_post]
    have hb : (back s2).val.length = 16 := by simp
    split
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hback, s2_post, s1_post,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by simp; omega⟩]
      simp [Std.Array.to_slice]
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by omega⟩]
      simp [Std.Array.to_slice]
  have hn8 : ∀ n, (numToBeBytes n 8).data.toList.length = 8 := by simp [numToBeBytes]
  rw [ByteArray.data_append, Array.toList_append]
  apply List.ext_getElem
  · simp [u8s, numToBeBytes]
  · intro k h1 h2
    have hk : k < 16 := by simpa [u8s] using h1
    apply UInt8.toNat_inj.mp
    simp only [u8s, List.getElem_map]
    rw [← getElem!_pos, hl k hk]
    split
    · rw [List.getElem_append_left (by rw [hn8]; omega), numToBe_byte _ _ (by omega),
        be8_byte i1 a a_post k (by omega), i1_post, i_post]
      simp
    · rw [List.getElem_append_right (by rw [hn8]; omega), numToBe_byte _ _ (by rw [hn8]; omega),
        be8_byte i3 a1 a1_post (k - 8) (by omega), i3_post, i2_post, hn8]
      simp

theorem tag_spec (g : wasm32.gcm.Gcm) (H : Block) (hk : KeyHolds g.hash H)
    (pad : Std.Array Std.U8 16#usize) (aad ct : Slice Std.U8) (hA : aad.length < 2 ^ 61)
    (hC : ct.length < 2 ^ 61) :
    wasm32.gcm.Gcm.tag g pad aad ct ⦃ tag => ∃ S, Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some S ∧
      blk tag = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄ := by
  unfold wasm32.gcm.Gcm.tag
  step with gcm_lengths_spec (Slice.len aad) (Slice.len ct) (by simpa using hA)
    (by simpa using hC) as ⟨l, hl⟩
  simp only [Slice.len_val] at hl
  step with hash_spec g.hash H hk aad ct l hl as ⟨h, hh⟩
  simp only [core.hint.black_box, core.num.U128.from_ne_bytes, core.num.U128.to_ne_bytes, bind_ok,
    lift]
  step*
  refine ⟨blk h, hh, ?_⟩
  apply Vector.ext
  intro k hk
  rw [Vector.getElem_zipWith, blk_getElem _ _ hk, blk_getElem _ _ hk, blk_getElem _ _ hk]
  have := le_xor_byte h pad k hk
  simp only [← getElem!_pos] at this ⊢
  exact congrArg UInt8.ofBitVec this

/-! ## Sealing and opening -/

open AesGcm.GcmForms
open AesGcm.GcmAead (j0_96_spec)
open AesGcm.GcmSeal hiding gctr_spec

theorem check_lengths_spec (text aad : Std.Usize) :
    wasm32.gcm.check_lengths text aad ⦃ r =>
      r = lengthsResult aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong text.val aad.val ⦄ := by
  unfold wasm32.gcm.check_lengths wasm32.gcm.P_MAX wasm32.gcm.A_MAX
  step*
  all_goals
    have ht : i.val = text.val := by rw [i_post]; simp
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, one_mul] at *
    norm_num at *
  · have : i.val > i1.val := by assumption
    exact (lengthsResult_text _ _ _ (by omega)).symm
  · have : i2.val > i3.val := by assumption
    have : i2.val = aad.val := by rw [i2_post]; simp
    exact (lengthsResult_aad _ _ (by omega) (by omega)).symm
  · have : i2.val = aad.val := by rw [i2_post]; simp
    exact (lengthsResult_ok _ _ (by omega) (by omega)).symm

theorem pre_counter_spec (H : Block) (nonce : Std.Array Std.U8 12#usize) :
    wasm32.gcm.Gcm.j0_96 nonce ⦃ r => j0 H (bytesOf nonce.val) = some (blk r) ⦄ := by
  have e : wasm32.gcm.Gcm.j0_96 = gcm.Gcm.j0_96 := by with_unfolding_all rfl
  rw [e]
  exact j0_96_spec H nonce

/-- A `Gcm`, with `CIPH_K = Aes.cipher · nr W` and the hash subkey
`H = CIPH_K(0^128)`. -/
def GcmHolds (g : wasm32.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  (nr = 10 ∨ nr = 12 ∨ nr = 14) ∧ AesHolds g.aes nr W ∧ KeyHolds g.hash (Aes.cipher (ofInt 0) nr W)

theorem gcm_seal_eq (g : wasm32.gcm.Gcm) (J : Std.Array Std.U8 16#usize) (aad buffer : Slice Std.U8) :
    wasm32.gcm.Gcm.seal g J aad buffer =
      sealForm buffer (wasm32.gcm.check_lengths buffer.len aad.len) (wasm32.gcm.Gcm.gctr g J buffer)
        (fun pad b => wasm32.gcm.Gcm.tag g pad aad b) := by
  unfold wasm32.gcm.Gcm.seal sealForm
  exact AeadCiphers.VecForms.bind_congr fun r => AeadCiphers.VecForms.bind_congr fun cf => by cases cf <;> rfl

theorem gcm_open_eq (g : wasm32.gcm.Gcm) (J : Std.Array Std.U8 16#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) (len : Std.Usize) :
    wasm32.gcm.Gcm.open g J aad buffer tag len =
      openForm aead_ciphers.error.Error.Unauthentic buffer tag len (wasm32.gcm.check_lengths buffer.len aad.len)
        (wasm32.gcm.Gcm.gctr g J (Std.Array.to_slice (Std.Array.empty Std.U8)))
        (wasm32.gcm.Gcm.gctr g J buffer) (fun pad b => wasm32.gcm.Gcm.tag g pad aad b) := by
  unfold wasm32.gcm.Gcm.open openForm
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  exact AeadCiphers.VecForms.bind_congr fun r => AeadCiphers.VecForms.bind_congr fun cf => by cases cf <;> rfl

/-- `Gcm::seal(j0_96(nonce), A, P)` is Algorithm 4, `GCM-AE_K(IV, P, A)`, with a 128-bit tag. -/
theorem seal_spec (g : wasm32.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hg : GcmHolds g nr W)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    (do let j ← wasm32.gcm.Gcm.j0_96 nonce; wasm32.gcm.Gcm.seal g j aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  obtain ⟨hnr, hc, hk⟩ := hg
  step with pre_counter_spec (Aes.cipher (ofInt 0) nr W) nonce as ⟨J, hJ⟩
  rw [gcm_seal_eq]
  exact seal_form _ _ (fun B => Aes.cipher B nr W) (bytesOf nonce.val) (blk J)
    (by rw [bytesOf_size]; simp) hJ aad buffer _ _ _
    (by simpa using check_lengths_spec buffer.len aad.len) (gctr_spec g nr W hc hnr J buffer)
    (fun pad ct hA hC => tag_spec g _ hk pad aad ct hA hC)

/-- `Gcm::open(j0_96(nonce), A, C, T, 16)` is Algorithm 5, `GCM-AD_K(IV, C, A, T)`, with a
128-bit tag. -/
theorem open_spec (g : wasm32.gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hg : GcmHolds g nr W)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    (do let j ← wasm32.gcm.Gcm.j0_96 nonce; wasm32.gcm.Gcm.open g j aad buffer tag _root_.aead_ciphers.TAG_BYTES) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  obtain ⟨hnr, hc, hk⟩ := hg
  step with pre_counter_spec (Aes.cipher (ofInt 0) nr W) nonce as ⟨J, hJ⟩
  rw [gcm_open_eq]
  exact open_form _ _ _ (fun B => Aes.cipher B nr W) (bytesOf nonce.val) (blk J)
    (by rw [bytesOf_size]; simp) hJ aad buffer tag _root_.aead_ciphers.TAG_BYTES (by simp [_root_.aead_ciphers.TAG_BYTES]) _ _ _ _
    (by simpa using check_lengths_spec buffer.len aad.len)
    (WP.spec_mono (gctr_spec g nr W hc hnr J _) (fun _ h => h.1))
    (gctr_spec g nr W hc hnr J buffer) (fun pad ct hA hC => tag_spec g _ hk pad aad ct hA hC)

/-- `Gcm::new(key, cipher, hash)` keys AES with `KEYEXPANSION(key)` and GHASH with
`H = CIPH_K(0^128)` (Algorithm 4 step 1). -/
theorem new_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (cb : wasm32.aes.Backend)
    (hb : wasm32.ghash.Backend) :
    wasm32.gcm.Gcm.new key cb hb ⦃ g => ∃ nk nr,
      Params key.length nk nr ∧ GcmHolds g nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold wasm32.gcm.Gcm.new
  step with aes_new_spec key h cb as ⟨c, nk, nr, hp, hc⟩
  have hnr : nr = 10 ∨ nr = 12 ∨ nr = 14 := by unfold Params at hp; omega
  step with encrypt1_spec c nr _ hc hnr (Std.Array.repeat 16#usize 0#u8) as ⟨h1, hh1⟩
  step with key_new_spec h1 hb as ⟨k, hk⟩
  step*
  refine ⟨nk, nr, hp, hnr, hc, ?_⟩
  have : blk h1 = Aes.cipher (ofInt 0) nr (Aes.keyExpansion nk nr (keyBytes key)) := by
    rw [← zero_block]; exact hh1
  rw [← this]; exact hk

/-- `Aes128Gcm::seal_in_place_detached` is `GCM-AE_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes128_seal_spec (g : wasm32.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    wasm32.gcm.Aes128Gcm.seal_in_place_detached g nonce aad buffer ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ :=
  seal_spec g.gcm nr W hg nonce aad buffer

/-- `Aes128Gcm::open_in_place_detached` is `GCM-AD_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes128_open_spec (g : wasm32.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    wasm32.gcm.Aes128Gcm.open_in_place_detached g nonce aad buffer tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  unfold wasm32.gcm.Aes128Gcm.open_in_place_detached
  simp only [aes_gcm.aead_ciphers.TAG_BYTES, bind_ok]
  exact open_spec g.gcm nr W hg nonce aad buffer tag

/-- `Aes256Gcm::seal_in_place_detached` is `GCM-AE_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes256_seal_spec (g : wasm32.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    wasm32.gcm.Aes256Gcm.seal_in_place_detached g nonce aad buffer ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ :=
  seal_spec g.gcm nr W hg nonce aad buffer

/-- `Aes256Gcm::open_in_place_detached` is `GCM-AD_K` with a 96-bit
IV and a 128-bit tag. -/
theorem aes256_open_spec (g : wasm32.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    wasm32.gcm.Aes256Gcm.open_in_place_detached g nonce aad buffer tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  unfold wasm32.gcm.Aes256Gcm.open_in_place_detached
  simp only [aes_gcm.aead_ciphers.TAG_BYTES, bind_ok]
  exact open_spec g.gcm nr W hg nonce aad buffer tag

/-! ## From the key -/

theorem aes128_new_spec (key : Std.Array Std.U8 16#usize) :
    wasm32.gcm.Aes128Gcm.new key ⦃ g => GcmHolds g.gcm 10 (Aes.keyExpansion 4 10 (toBytes (key128 key))) ⦄ := by
  unfold wasm32.gcm.Aes128Gcm.new
  simp only [lift, bind_ok]
  unfold wasm32.aes.Backend.detect wasm32.ghash.Backend.detect
  simp only [bind_ok]
  have hl : (Std.Array.to_slice key).length = 16 := by simp
  step with new_spec (Std.Array.to_slice key) (Or.inl hl) _ _ as ⟨g, nk, nr, hp, hg⟩
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ : nk = 4 ∧ nr = 10 := by unfold Params at hp; omega
  rw [← keyBytes128]; exact hg

theorem aes256_new_spec (key : Std.Array Std.U8 32#usize) :
    wasm32.gcm.Aes256Gcm.new key ⦃ g => GcmHolds g.gcm 14 (Aes.keyExpansion 8 14 (toBytes (key256 key))) ⦄ := by
  unfold wasm32.gcm.Aes256Gcm.new
  simp only [lift, bind_ok]
  unfold wasm32.aes.Backend.detect wasm32.ghash.Backend.detect
  simp only [bind_ok]
  have hl : (Std.Array.to_slice key).length = 32 := by simp
  step with new_spec (Std.Array.to_slice key) (Or.inr (Or.inr hl)) _ _ as ⟨g, nk, nr, hp, hg⟩
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ : nk = 8 ∧ nr = 14 := by unfold Params at hp; omega
  rw [← keyBytes256]; exact hg

/-- `Aes128Gcm::new(K)` and `seal_in_place_detached` are `GCM-AE_K`
under AES-128. -/
theorem aes128_seal (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) :
    (do let g ← wasm32.gcm.Aes128Gcm.new key
        wasm32.gcm.Aes128Gcm.seal_in_place_detached g nonce aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes128 (key128 key)) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_seal_spec g 10 _ hg nonce aad buffer

/-- `Aes128Gcm::new(K)` and `open_in_place_detached` are `GCM-AD_K`
under AES-128. -/
theorem aes128_open (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize) :
    (do let g ← wasm32.gcm.Aes128Gcm.new key
        wasm32.gcm.Aes128Gcm.open_in_place_detached g nonce aad buffer tag) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (aesCiph Aes.aes128 (key128 key)) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_open_spec g 10 _ hg nonce aad buffer tag

/-- `Aes256Gcm::new(K)` and `seal_in_place_detached` are `GCM-AE_K`
under AES-256. -/
theorem aes256_seal (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) :
    (do let g ← wasm32.gcm.Aes256Gcm.new key
        wasm32.gcm.Aes256Gcm.seal_in_place_detached g nonce aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes256 (key256 key)) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_seal_spec g 14 _ hg nonce aad buffer

/-- `Aes256Gcm::new(K)` and `open_in_place_detached` are `GCM-AD_K`
under AES-256. -/
theorem aes256_open (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize) :
    (do let g ← wasm32.gcm.Aes256Gcm.new key
        wasm32.gcm.Aes256Gcm.open_in_place_detached g nonce aad buffer tag) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (aesCiph Aes.aes256 (key256 key)) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_open_spec g 14 _ hg nonce aad buffer tag

/-! ## The vector forms -/

/-- `Aes128Gcm::seal` is Algorithm 4: the ciphertext followed by its tag. -/
theorem aes128_seal_vec_spec (g : wasm32.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    wasm32.gcm.Aes128Gcm.seal g nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  unfold wasm32.gcm.Aes128Gcm.seal
  exact seal_vec_of_sealed _ _ pt hpt (fun B => Aes.cipher B nr W) (bytesOf nonce.val)
    (bytesOf aad.val) (fun s => wasm32.gcm.Aes128Gcm.seal_in_place_detached g nonce aad s)
    (fun b => aes128_seal_spec g nr W hg nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem aes128_open_vec_eq (g : wasm32.gcm.Aes128Gcm) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    wasm32.gcm.Aes128Gcm.open g nonce aad sealed = AeadCiphers.VecForms.openVecForm aead_ciphers.error.Error.Unauthentic sealed
      (fun s t => wasm32.gcm.Aes128Gcm.open_in_place_detached g nonce aad s t) := by
  unfold wasm32.gcm.Aes128Gcm.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun cf => by
      cases cf <;> rfl

/-- `Aes128Gcm::open` is Algorithm 5 with the last 16 octets as the tag. -/
theorem aes128_open_vec_spec (g : wasm32.gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    wasm32.gcm.Aes128Gcm.open g nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  rw [aes128_open_vec_eq]
  exact open_vec_of_opened _ _ _ aad sealed _ _
    (fun b t => aes128_open_spec g nr W hg nonce aad b t)

/-- `Aes128Gcm::new(K)` and `seal` are `GCM-AE_K` under
AES-128. -/
theorem aes128_seal_vec (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    (do let g ← wasm32.gcm.Aes128Gcm.new key
        wasm32.gcm.Aes128Gcm.seal g nonce aad pt) ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes128 (key128 key)) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_seal_vec_spec g 10 _ hg nonce aad pt hpt

/-- `Aes128Gcm::new(K)` and `open` are `GCM-AD_K` under
AES-128. -/
theorem aes128_open_vec (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    (do let g ← wasm32.gcm.Aes128Gcm.new key
        wasm32.gcm.Aes128Gcm.open g nonce aad sealed) ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (aesCiph Aes.aes128 (key128 key)) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_open_vec_spec g 10 _ hg nonce aad sealed

/-- `Aes256Gcm::seal` is Algorithm 4: the ciphertext followed by its tag. -/
theorem aes256_seal_vec_spec (g : wasm32.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    wasm32.gcm.Aes256Gcm.seal g nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  unfold wasm32.gcm.Aes256Gcm.seal
  exact seal_vec_of_sealed _ _ pt hpt (fun B => Aes.cipher B nr W) (bytesOf nonce.val)
    (bytesOf aad.val) (fun s => wasm32.gcm.Aes256Gcm.seal_in_place_detached g nonce aad s)
    (fun b => aes256_seal_spec g nr W hg nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem aes256_open_vec_eq (g : wasm32.gcm.Aes256Gcm) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    wasm32.gcm.Aes256Gcm.open g nonce aad sealed = AeadCiphers.VecForms.openVecForm aead_ciphers.error.Error.Unauthentic sealed
      (fun s t => wasm32.gcm.Aes256Gcm.open_in_place_detached g nonce aad s t) := by
  unfold wasm32.gcm.Aes256Gcm.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun cf => by
      cases cf <;> rfl

/-- `Aes256Gcm::open` is Algorithm 5 with the last 16 octets as the tag. -/
theorem aes256_open_vec_spec (g : wasm32.gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    wasm32.gcm.Aes256Gcm.open g nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  rw [aes256_open_vec_eq]
  exact open_vec_of_opened _ _ _ aad sealed _ _
    (fun b t => aes256_open_spec g nr W hg nonce aad b t)

/-- `Aes256Gcm::new(K)` and `seal` are `GCM-AE_K` under
AES-256. -/
theorem aes256_seal_vec (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    (do let g ← wasm32.gcm.Aes256Gcm.new key
        wasm32.gcm.Aes256Gcm.seal g nonce aad pt) ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes256 (key256 key)) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_seal_vec_spec g 14 _ hg nonce aad pt hpt

/-- `Aes256Gcm::new(K)` and `open` are `GCM-AD_K` under
AES-256. -/
theorem aes256_open_vec (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    (do let g ← wasm32.gcm.Aes256Gcm.new key
        wasm32.gcm.Aes256Gcm.open g nonce aad sealed) ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (aesCiph Aes.aes256 (key256 key)) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_open_vec_spec g 14 _ hg nonce aad sealed

/-! ## Which backend a key holds -/

theorem aes_new_backend (key : Slice Std.U8) (b : wasm32.aes.Backend) (c : wasm32.aes.Aes)
    (h : wasm32.aes.Aes.new key b = ok c) : wasm32.aes.Aes.backend c = ok b := by
  unfold wasm32.aes.Aes.new at h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  cases b with
  | Portable =>
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    rw [← Result.ok_injective h]
    rfl

theorem gcm_new_backend (key : Slice Std.U8) (cb : wasm32.aes.Backend) (hb : wasm32.ghash.Backend)
    (g : wasm32.gcm.Gcm) (h : wasm32.gcm.Gcm.new key cb hb = ok g) :
    wasm32.aes.Aes.backend g.aes = ok cb := by
  unfold wasm32.gcm.Gcm.new at h
  obtain ⟨c, hc, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  rw [← Result.ok_injective h]
  exact aes_new_backend key cb c hc

/-- A key for the backend `detect` names runs on the AES instructions when the CPU has them. -/
theorem detected_is_accelerated (cb : wasm32.aes.Backend) (h : wasm32.aes.Backend.detect = ok cb) :
    core.cmp.PartialEq.ne.trait_default wasm32.aes.Backend.Insts.CoreCmpPartialEqBackend cb
      wasm32.aes.Backend.Portable = ok false := by
  cases cb
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    wasm32.aes.Backend.Insts.CoreCmpPartialEqBackend.eq]

/-- `Aes128Gcm::is_accelerated` is false: wasm32 has no AES instructions. -/
theorem aes128_is_accelerated (key : Std.Array Std.U8 16#usize) :
    (do let g ← wasm32.gcm.Aes128Gcm.new key
        wasm32.gcm.Aes128Gcm.is_accelerated g) ⦃ b => b = false ⦄ := by
  obtain ⟨g, hg, -⟩ := AeadCiphers.VecForms.exists_ok (aes128_new_spec key)
  rw [hg, bind_ok]
  unfold wasm32.gcm.Aes128Gcm.new at hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨cb, hcb, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, hn, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  rw [← Result.ok_injective hg]
  unfold wasm32.gcm.Aes128Gcm.is_accelerated
  rw [gcm_new_backend _ _ _ _ hn, bind_ok, detected_is_accelerated cb hcb]
  simp

/-- `Aes256Gcm::is_accelerated` is false: wasm32 has no AES instructions. -/
theorem aes256_is_accelerated (key : Std.Array Std.U8 32#usize) :
    (do let g ← wasm32.gcm.Aes256Gcm.new key
        wasm32.gcm.Aes256Gcm.is_accelerated g) ⦃ b => b = false ⦄ := by
  obtain ⟨g, hg, -⟩ := AeadCiphers.VecForms.exists_ok (aes256_new_spec key)
  rw [hg, bind_ok]
  unfold wasm32.gcm.Aes256Gcm.new at hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨cb, hcb, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, hn, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  rw [← Result.ok_injective hg]
  unfold wasm32.gcm.Aes256Gcm.is_accelerated
  rw [gcm_new_backend _ _ _ _ hn, bind_ok, detected_is_accelerated cb hcb]
  simp

end AesGcm.Wasm32Gcm
