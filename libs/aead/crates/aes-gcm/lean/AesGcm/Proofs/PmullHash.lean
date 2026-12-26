import AesGcm.Proofs.PmullSum

/-!
# GHASH through `PMULL`

`hash_pmull` (`src/ghash/pmull.rs`) absorbs up to eight blocks per reduction: block `k` of a run of
`n` is multiplied by `H^(n - k)`, so one reduced sum runs `n` steps of SP 800-38D section 6.4's
Algorithm 2. Here each step is `y ↦ (y + X) · H` in GF(2^128) (`horner`), and every loop keeps the
sums equal to the running value times the power of `H` the rest of the run still owes. So
`hash_pmull` returns section 7.1 step 5's `S` (`hash_pmull_spec`), like the portable hash.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Pmull

open Aead.Spec Aead.Spec.Gcm ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128
  AesGcm.GhashHash

/-! ## Algorithm 2 in the field -/

/-- Algorithm 2 from `y` over the blocks `Xs`, in the field: `Y_i = (Y_{i-1} ⊕ X_i) • H`. -/
noncomputable def horner (h y : F) (Xs : List Block) : F := Xs.foldl (fun y X => (y + ψ X) * h) y

theorem ψ_gstep (H Y : Block) (Xs : List Block) :
    ψ (Xs.foldl (gstep H) Y) = horner (ψ H) (ψ Y) Xs := by
  induction Xs generalizing Y with
  | nil => rfl
  | cons X Xs ih =>
    simp only [List.foldl_cons, horner]
    rw [ih, gstep, ψ_mul, ψ_xor]
    rfl

theorem horner_append (h y : F) (A B : List Block) :
    horner h y (A ++ B) = horner h (horner h y A) B := by
  simp [horner, List.foldl_append]

/-- The first `n` blocks of `l`, padded with zeros. -/
def firstBlocks (l : List Std.U8) (n : Nat) : List Block := (List.range n).map (chunk (u8s l))

theorem firstBlocks_succ (h y : F) (l : List Std.U8) (n : Nat) :
    horner h y (firstBlocks l (n + 1)) = (horner h y (firstBlocks l n) + ψ (chunk (u8s l) n)) * h := by
  simp [horner, firstBlocks, List.range_succ, List.foldl_append]

theorem firstBlocks_pad (l : List Std.U8) :
    firstBlocks l ((l.length + 15) / 16) = padBlocks (u8s l) := by
  simp [firstBlocks, padBlocks, u8s]

theorem toU8_getD (l : List Std.U8) (k : Nat) : toU8 (l.getD k 0#u8) = (u8s l).getD k 0 := by
  by_cases hk : k < l.length
  · rw [getD_u8s _ _ hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  · rw [getD_u8s_ge _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem octetsAt_chunk (l : List Std.U8) (at_ i : Nat) (h : at_ = 16 * i) :
    octetsAt l at_ = chunk (u8s l) i := by
  subst h
  apply Vector.ext
  intro j hj
  simp only [octetsAt, chunk, Vector.getElem_ofFn, toU8_getD]

/-- Octets `16i` and on of `l`, moved to the front of a zeroed block, are block `i`. -/
theorem octetsAt_tail (l b : List Std.U8) (i : Nat)
    (hb : ∀ j < 16, b.getD j 0#u8 = l.getD (16 * i + j) 0#u8) :
    octetsAt b 0 = chunk (u8s l) i := by
  apply Vector.ext
  intro j hj
  simp only [octetsAt, chunk, Vector.getElem_ofFn, Nat.zero_add]
  rw [hb j hj, toU8_getD]

theorem tail_octets (l : List Std.U8) (o : Nat) (b : List Std.U8) (hlt : l.length - o < 16)
    (hb : b = (List.replicate 16 0#u8).setSlice! 0 (l.drop o)) :
    ∀ j < 16, b.getD j 0#u8 = l.getD (o + j) 0#u8 := by
  intro j hj
  have hbl : b.length = 16 := by rw [hb]; simp
  have e : b.getD j 0#u8 = b[j]! := by
    rw [getElem!_pos b j (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < b.length by omega)]
  rw [e, hb]
  by_cases hjl : o + j < l.length
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp; omega, by simp; omega⟩]
    rw [getElem!_pos _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    interval_cases j <;> rfl

/-- The block `load_block` reads from the zeroed buffer holding `data`'s last octets. -/
theorem tail_chunk (data : Slice Std.U8) (o q : Nat) (hq : o = 16 * q)
    (hlt : data.length < o + 16) (b : Array Std.U8 16#usize)
    (hb : b.val = (Array.repeat 16#usize 0#u8).val.setSlice! 0 (data.val.drop o)) (v : BitVec 128)
    (hv : vi v = int (octetsAt (Array.to_slice b).val (0#usize : Std.Usize).val)) :
    vi v = int (chunk (u8s data.val) q) := by
  have hdl : data.val.length = data.length := rfl
  have e1 : (Array.to_slice b).val = b.val := by simp [Array.to_slice]
  have e2 : (0#usize : Std.Usize).val = 0 := by simp
  rw [hv, e1, e2, octetsAt_tail data.val b.val q]
  rw [← hq]
  apply tail_octets _ _ _ (by omega)
  rw [hb]
  simp [Array.repeat_val]

/-! ## Short inputs -/

theorem short_loop_spec (h y : F) (ps : Array Std.U128 8#usize) (hp : PowersOk ps h)
    (data : Slice Std.U8) (len blocks k0 : Std.Usize) (hlen : len.val = data.length)
    (hb8 : blocks.val ≤ 8) (hkb : k0.val + (data.length + 15) / 16 ≤ blocks.val)
    (s : Array (BitVec 128) 3#usize) (hs : sumVal s = y * h ^ (blocks.val - k0.val)) :
    ghash.pmull.accumulate_short_loop s ps data blocks len k0 0#usize ⦃ r =>
      ∃ q, r.2.2.val = 16 * q ∧ r.2.2.val ≤ len.val ∧ len.val < r.2.2.val + 16 ∧
        r.2.1.val = k0.val + q ∧
        sumVal r.1 = horner h y (firstBlocks data.val q) * h ^ (blocks.val - r.2.1.val) ⦄ := by
  unfold ghash.pmull.accumulate_short_loop
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 3#usize × Std.Usize × Std.Usize) => len.val - x.2.2.val)
    (fun x => ∃ q, x.2.2.val = 16 * q ∧ x.2.2.val ≤ len.val ∧ x.2.1.val = k0.val + q ∧
      sumVal x.1 = horner h y (firstBlocks data.val q) * h ^ (blocks.val - x.2.1.val))
  · rintro ⟨t, k, o⟩ ⟨q, hq, hol, hk, ht⟩
    simp only at hq hol hk ht ⊢
    unfold ghash.pmull.accumulate_short_loop.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ len.val := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      have hkb' : k.val + 1 ≤ blocks.val := by omega
      step with load_block_spec data o (by omega) as ⟨v, hv⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = blocks.val - (k.val + 1) := by omega
      step as ⟨p, hp'⟩
      step as ⟨u, hu⟩
      step with factor_spec u as ⟨f, hf1, hf⟩
      step with accumulate_spec t v f hf as ⟨t1, ht1⟩
      step as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨⟨q + 1, by omega, by omega, by omega, ?_⟩, by omega⟩
      have hpw : φ p.val = h ^ (blocks.val - (k.val + 1) + 1) := by
        rw [hp', ← getElem!_pos, ← hi2v]; exact hp i2.val (by omega)
      rw [ht1, hf1, hu, hpw, hv, octetsAt_chunk _ _ q hq, ht, hk1, firstBlocks_succ,
        show blocks.val - k.val = blocks.val - (k.val + 1) + 1 by omega]
      show _ + ψ _ * _ = _
      ring
    · rename_i hlt
      simp only [WP.spec_ok]
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      exact ⟨q, hq, hol, by omega, hk, ht⟩
  · exact ⟨0, by simp, by simp, by simp, by simpa [horner, firstBlocks] using hs⟩

/-- `accumulate_short` runs Algorithm 2 over `data` padded with zeros, from block `k0` of
`blocks`. -/
theorem accumulate_short_spec (h y : F) (ps : Array Std.U128 8#usize) (hp : PowersOk ps h)
    (data : Slice Std.U8) (blocks k0 : Std.Usize)
    (hb8 : blocks.val ≤ 8) (hkb : k0.val + (data.length + 15) / 16 ≤ blocks.val)
    (s : Array (BitVec 128) 3#usize) (hs : sumVal s = y * h ^ (blocks.val - k0.val)) :
    ghash.pmull.accumulate_short s ps data k0 blocks ⦃ r =>
      r.1.val = k0.val + (data.length + 15) / 16 ∧
        sumVal r.2 = horner h y (padBlocks (u8s data.val)) * h ^ (blocks.val - r.1.val) ⦄ := by
  unfold ghash.pmull.accumulate_short
  have hdl : data.val.length = data.length := rfl
  have hl : (Slice.len data).val = data.length := by simp
  step with short_loop_spec h y ps hp data (Slice.len data) blocks k0 hl hb8 hkb s hs as
    ⟨s1, k1, o, q, hq, hol, hlt, hk1, hs1⟩
  split
  · rename_i hc
    have hc' : o.val < data.length := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    step as ⟨sd, hsd, hsdl⟩
    step as ⟨s2, hs2⟩
    simp only [lift, bind_ok]
    step as ⟨v, hv⟩
    have hv' := tail_chunk data o.val q hq (by omega) (back s2) (by rw [hback, hs2, hsd]) v hv
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = blocks.val - (k1.val + 1) := by omega
    step as ⟨p, hp'⟩
    step as ⟨u, hu⟩
    step with factor_spec u as ⟨f, hf1, hf⟩
    step with accumulate_spec s1 v f hf as ⟨t1, ht1⟩
    step as ⟨k2, hk2⟩
    have hpw : φ p.val = h ^ (blocks.val - (k1.val + 1) + 1) := by
      rw [hp', ← getElem!_pos, ← hi2v]; exact hp i2.val (by omega)
    refine ⟨by omega, ?_⟩
    rw [ht1, hf1, hu, hpw, hv', hs1, hk2, ← firstBlocks_pad,
      show (data.val.length + 15) / 16 = q + 1 by omega, firstBlocks_succ,
      show blocks.val - k1.val = blocks.val - (k1.val + 1) + 1 by omega]
    show _ + ψ _ * _ = _
    ring
  · rename_i hc
    have hc' : o.val = data.length := by scalar_tac
    simp only [WP.spec_ok]
    have hqd : (data.val.length + 15) / 16 = q := by omega
    refine ⟨by omega, ?_⟩
    rw [hs1, ← firstBlocks_pad, hqd]

/-! ## Runs of eight blocks -/

/-- The factors of `H` to `H^8`. -/
def FactorsOk (a : Array (BitVec 128 × BitVec 128) 8#usize) (h : F) : Prop :=
  ∀ i < 8, IsFactor (a.val[i]!) ∧ φ (vi (a.val[i]!).1) = h ^ (i + 1)

theorem bulk_inner_spec (h y : F) (a : Array (BitVec 128 × BitVec 128) 8#usize)
    (ha : FactorsOk a h) (data : Slice Std.U8) (i7 offset : Std.Usize) (hi7 : i7.val = 7) (q : Nat)
    (hq : offset.val = 16 * q) (hl : offset.val + 128 ≤ data.length)
    (s : Array (BitVec 128) 3#usize)
    (hs : sumVal s = horner h y (firstBlocks data.val (q + 1)) * h ^ 7) :
    ghash.pmull.bulk_loop0_loop0 i7 data a offset s 1#usize ⦃ r =>
      sumVal r = horner h y (firstBlocks data.val (q + 8)) ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  have hmax : data.length ≤ Usize.max := data.property
  unfold ghash.pmull.bulk_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 3#usize × Std.Usize) => 8 - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 8 ∧
      sumVal x.1 = horner h y (firstBlocks data.val (q + x.2.val)) * h ^ (8 - x.2.val))
  · rintro ⟨t, k⟩ ⟨hk1, hk8, ht⟩
    simp only at hk1 hk8 ht ⊢
    unfold ghash.pmull.bulk_loop0_loop0.body
    split
    · rename_i hlt
      have hk : k.val < 8 := by rw [← hA]; scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with load_block_spec data i2 (by omega) as ⟨v, hv⟩
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = 7 - k.val := by omega
      step as ⟨p, hp⟩
      have hpa : p = a.val[i3.val]! := by rw [hp, getElem!_pos]
      obtain ⟨hf, hpw⟩ := ha i3.val (by omega)
      rw [← hpa] at hf hpw
      step with accumulate_spec t v p hf as ⟨t1, ht1⟩
      step as ⟨k1, hk1'⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ht1, hpw, hv, octetsAt_chunk _ _ (q + k.val) (by omega), ht, hk1', ← Nat.add_assoc,
        firstBlocks_succ, hi3v, show 8 - k.val = 7 - k.val + 1 by omega,
        show 8 - (k.val + 1) = 7 - k.val by omega]
      show _ + ψ _ * _ = _
      ring
    · simp only [WP.spec_ok]
      have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
      have hk : k.val = 8 := by omega
      rw [ht, hk]
      simp
  · exact ⟨by simp, by simp, by simpa using hs⟩

/-- `bulk` runs Algorithm 2 over whole runs of eight blocks. -/
theorem bulk_spec (h : F) (a : Array (BitVec 128 × BitVec 128) 8#usize) (ha : FactorsOk a h)
    (y : BitVec 128) (data : Slice Std.U8) (h128 : data.length % 128 = 0) :
    ghash.pmull.bulk a y data ⦃ r =>
      φ (vi r) = horner h (φ (vi y)) (firstBlocks data.val (data.length / 16)) ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  have hmax : data.length ≤ Usize.max := data.property
  have hl : (Slice.len data).val = data.length := by simp
  unfold ghash.pmull.bulk
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = 128 := by omega
  have hm : core.num.Usize.is_multiple_of (Slice.len data) i1 = ok true := by
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, hi1v, h128]
  rw [hm]
  simp only [bind_ok, massert, ↓reduceIte]
  step as ⟨z, hz⟩
  have hz' : z = 0 := by rw [hz]; rfl
  unfold ghash.pmull.bulk_loop0
  apply loop.spec_decr_nat
    (fun (x : BitVec 128 × Std.Usize) => data.length - x.2.val)
    (fun x => x.2.val % 128 = 0 ∧ x.2.val ≤ data.length ∧
      φ (vi x.1) = horner h (φ (vi y)) (firstBlocks data.val (x.2.val / 16)))
  · rintro ⟨w, o⟩ ⟨ho, hol, hw⟩
    simp only at ho hol hw ⊢
    unfold ghash.pmull.bulk_loop0.body
    split
    · rename_i hlt
      have hlt' : o.val < data.length := by scalar_tac
      step with load_block_spec data o (by omega) as ⟨v, hv⟩
      step as ⟨x, hx⟩
      step as ⟨i7, hi7⟩
      have hi7v : i7.val = 7 := by omega
      step as ⟨p, hp⟩
      have hpa : p = a.val[7]! := by
        rw [hp, ← getElem!_pos, hi7v]
      obtain ⟨hf, hpw⟩ := ha 7 (by omega)
      rw [← hpa] at hf hpw
      step with accumulate_spec (Array.repeat 3#usize z) x p hf as ⟨s1, hs1⟩
      have hs1' : sumVal s1 =
          horner h (φ (vi y)) (firstBlocks data.val (o.val / 16 + 1)) * h ^ 7 := by
        rw [hs1, sumVal_zero z hz', hpw, hx, vi_xor, φ_xor, hw, hv,
          octetsAt_chunk _ _ (o.val / 16) (by omega), firstBlocks_succ]
        show 0 + (ψ _ + _) * _ = _
        ring
      step with bulk_inner_spec h _ a ha data i7 o hi7v (o.val / 16) (by omega) (by omega) s1 hs1'
        as ⟨s2, hs2⟩
      step with reduce_sums_spec s2 as ⟨i2, hi2⟩
      step with split_spec i2 as ⟨w1, hw1⟩
      step as ⟨o1, ho1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hw1, hi2, hs2, show o1.val / 16 = o.val / 16 + 8 by omega]
    · rename_i hlt
      simp only [WP.spec_ok]
      have : o.val = data.length := by scalar_tac
      rw [hw, this]
  · exact ⟨by simp, by simp, by simp [horner, firstBlocks]⟩

/-! ## The queue -/

/-- The running value once the queue's first `n` blocks are absorbed. -/
noncomputable def queue (h : F) (b : Array (BitVec 128) 8#usize) (y : BitVec 128) (n : Nat) : F :=
  (List.range n).foldl (fun z j => (z + φ (vi (b.val[j]!))) * h) (φ (vi y))

theorem queue_succ (h : F) (b : Array (BitVec 128) 8#usize) (y : BitVec 128) (n : Nat) :
    queue h b y (n + 1) = (queue h b y n + φ (vi (b.val[n]!))) * h := by
  simp [queue, List.range_succ, List.foldl_append]

theorem queue_set (h : F) (b : Array (BitVec 128) 8#usize) (y v : BitVec 128) (i : Std.Usize)
    (n : Nat) (hn : n ≤ i.val) : queue h (b.set i v) y n = queue h b y n := by
  induction n with
  | zero => simp only [queue, List.range_zero, List.foldl_nil]
  | succ n ih => rw [queue_succ, queue_succ, ih (by omega), AesKey.set_getElem!_ne _ _ _ _ (by omega)]

/-- The value `Pending` holds: Algorithm 2's `Y` after every block pushed so far. -/
noncomputable def pval (h : F) (p : ghash.pmull.Pending) : F := queue h p.blocks p.y p.count.val

theorem flush_loop_spec (h : F) (a : Array (BitVec 128 × BitVec 128) 8#usize)
    (ha : FactorsOk a h) (b : Array (BitVec 128) 8#usize) (y : BitVec 128) (n : Std.Usize)
    (hn1 : 1 ≤ n.val) (hn : n.val ≤ 8) (s : Array (BitVec 128) 3#usize)
    (hs : sumVal s = queue h b y 1 * h ^ (n.val - 1)) :
    ghash.pmull.Pending.flush_loop a b n s 1#usize ⦃ r => sumVal r = queue h b y n.val ⦄ := by
  unfold ghash.pmull.Pending.flush_loop
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128) 3#usize × Std.Usize) => n.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ n.val ∧
      sumVal x.1 = queue h b y x.2.val * h ^ (n.val - x.2.val))
  · rintro ⟨t, k⟩ ⟨hk1, hkn, ht⟩
    simp only at hk1 hkn ht ⊢
    unfold ghash.pmull.Pending.flush_loop.body
    split
    · rename_i hlt
      have hk : k.val < n.val := by scalar_tac
      step as ⟨v, hv⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = n.val - (k.val + 1) := by omega
      step as ⟨p, hp⟩
      have hpa : p = a.val[i1.val]! := by rw [hp, getElem!_pos]
      obtain ⟨hf, hpw⟩ := ha i1.val (by omega)
      rw [← hpa] at hf hpw
      step with accumulate_spec t v p hf as ⟨t1, ht1⟩
      step as ⟨k1, hk1'⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ht1, hpw, hv, ← getElem!_pos, ht, hk1', queue_succ, hi1v,
        show n.val - k.val = n.val - (k.val + 1) + 1 by omega]
      ring
    · simp only [WP.spec_ok]
      have hk : k.val = n.val := by scalar_tac
      rw [ht, hk]
      simp
  · exact ⟨by simp, by simpa using hn1, by simpa using hs⟩

theorem flush_spec (h : F) (p : ghash.pmull.Pending) (ha : FactorsOk p.h h)
    (hc : p.count.val ≤ 8) :
    ghash.pmull.Pending.flush p ⦃ r => r.h = p.h ∧ r.count.val = 0 ∧ φ (vi r.y) = pval h p ⦄ := by
  unfold ghash.pmull.Pending.flush
  split
  · rename_i h0
    simp only [WP.spec_ok, pval, h0]
    exact ⟨trivial, by simp, by simp [queue]⟩
  · rename_i h0
    have hn1 : 1 ≤ p.count.val := by
      rcases Nat.eq_zero_or_pos p.count.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; simp)) h0
      · exact h
    step as ⟨z, hz⟩
    have hz' : z = 0 := by rw [hz]; rfl
    step as ⟨v, hv⟩
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    step as ⟨f, hf'⟩
    have hv0 : v = p.blocks.val[0]! := hv.trans (getElem!_pos p.blocks.val 0 (by simp)).symm
    have hfa : f = p.h.val[i.val]! := by rw [hf', getElem!_pos]
    obtain ⟨hf, hpw⟩ := ha i.val (by omega)
    rw [← hfa] at hf hpw
    step with accumulate_spec (Array.repeat 3#usize z) x f hf as ⟨s1, hs1⟩
    step with flush_loop_spec h p.h ha p.blocks p.y p.count hn1 hc s1 (by
      rw [hs1, sumVal_zero z hz', hpw, hx, vi_xor, φ_xor, hv0, queue_succ, hi]
      simp only [queue, List.range_zero, List.foldl_nil]
      ring) as ⟨s2, hs2⟩
    step with reduce_sums_spec s2 as ⟨i1, hi1⟩
    step with split_spec i1 as ⟨w, hw⟩
    refine ⟨by simp, ?_⟩
    rw [hw, hi1, hs2]
    rfl

theorem push_spec (h : F) (p : ghash.pmull.Pending) (ha : FactorsOk p.h h) (hc : p.count.val < 8)
    (v : BitVec 128) :
    ghash.pmull.Pending.push p v ⦃ r => r.h = p.h ∧ r.count.val < 8 ∧
      pval h r = (pval h p + φ (vi v)) * h ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold ghash.pmull.Pending.push
  step as ⟨x, back, hx, hback⟩
  step as ⟨i, hi⟩
  have hq : queue h (back v) p.y i.val = (pval h p + φ (vi v)) * h := by
    rw [hi, queue_succ, hback, queue_set _ _ _ _ _ _ le_rfl,
      AesKey.set_getElem!_eq _ _ _ (by simpa using hc)]
    rfl
  split
  · rename_i h8
    have hi8 : i.val = 8 := by rw [h8, hA]
    step with flush_spec h { p with blocks := back v, count := i } ha (by simp [hi8])
      as ⟨r, hrh, hrc, hry⟩
    refine ⟨hrh, by omega, ?_⟩
    rw [← hq]
    simp only [pval, hrc]
    simpa [queue, pval] using hry
  · rename_i h8
    simp only [WP.spec_ok]
    have hi8 : i.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq (by rw [e, hA]))
    exact ⟨trivial, by omega, hq⟩

/-! ## `absorb` -/

/-- The state of `absorb`'s loops: the queue holds Algorithm 2's value after the blocks before
`offset`. -/
def AbsorbInv (h : F) (p0 p : ghash.pmull.Pending) (data : Slice Std.U8) (offset : Nat) : Prop :=
  p.h = p0.h ∧ p.count.val < 8 ∧ offset % 16 = 0 ∧ offset ≤ data.length ∧
    pval h p = horner h (pval h p0) (firstBlocks data.val (offset / 16))

theorem absorb_push (h : F) (p0 p : ghash.pmull.Pending) (ha : FactorsOk p0.h h)
    (data : Slice Std.U8) (o : Std.Usize) (hI : AbsorbInv h p0 p data o.val)
    (h16 : o.val + 16 ≤ data.length) (v : BitVec 128) (hv : vi v = int (octetsAt data.val o.val)) :
    ghash.pmull.Pending.push p v ⦃ r => AbsorbInv h p0 r data (o.val + 16) ⦄ := by
  obtain ⟨hh, hc, ho, hol, hp⟩ := hI
  apply WP.spec_mono (push_spec h p (by rw [hh]; exact ha) hc v)
  rintro r ⟨hrh, hrc, hr⟩
  refine ⟨by rw [hrh, hh], hrc, by omega, by omega, ?_⟩
  rw [hr, hp, show (o.val + 16) / 16 = o.val / 16 + 1 by omega, firstBlocks_succ, hv,
    octetsAt_chunk _ _ (o.val / 16) (by omega)]
  rfl

theorem absorb_loop0_spec (h : F) (p0 : ghash.pmull.Pending) (ha : FactorsOk p0.h h)
    (data : Slice Std.U8) (len : Std.Usize) (hlen : len.val = data.length) (hc : p0.count.val < 8) :
    ghash.pmull.Pending.absorb_loop0 p0 data len 0#usize ⦃ r =>
      AbsorbInv h p0 ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩ data r.2.2.2.2.val ∧
        (r.2.2.1.val = 0 ∨ data.length < r.2.2.2.2.val + 16) ⦄ := by
  have hmax : data.length ≤ Usize.max := data.property
  unfold ghash.pmull.Pending.absorb_loop0
  apply loop.spec_decr_nat
    (fun (x : ghash.pmull.Pending × Std.Usize) => data.length - x.2.val)
    (fun x => AbsorbInv h p0 x.1 data x.2.val)
  · rintro ⟨p, o⟩ hI
    simp only at hI ⊢
    have hol := hI.2.2.2.1
    unfold ghash.pmull.Pending.absorb_loop0.body
    split
    · step as ⟨i, hi⟩
      split
      · rename_i hge
        have h16 : o.val + 16 ≤ data.length := by
          have : (16#usize : Std.Usize).val ≤ i.val := hge
          simp at this
          omega
        step with load_block_spec data o h16 as ⟨v, hv⟩
        step with absorb_push h p0 p ha data o hI h16 v hv as ⟨p1, hp1⟩
        step as ⟨o1, ho1⟩
        refine ⟨by rw [ho1]; exact hp1, by omega⟩
      · rename_i hlt
        simp only [WP.spec_ok]
        have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
        simp at this
        exact ⟨hI, Or.inr (by omega)⟩
    · rename_i h0
      simp only [WP.spec_ok]
      refine ⟨hI, Or.inl ?_⟩
      simpa using h0
  · exact ⟨rfl, hc, by simp, by simp, by simp [horner, firstBlocks]⟩

theorem absorb_loop1_spec (h : F) (p0 p : ghash.pmull.Pending) (ha : FactorsOk p0.h h)
    (data : Slice Std.U8) (len o : Std.Usize) (hlen : len.val = data.length)
    (hI : AbsorbInv h p0 p data o.val) :
    ghash.pmull.Pending.absorb_loop1 p data len o ⦃ r =>
      AbsorbInv h p0 r.1 data r.2.val ∧ data.length < r.2.val + 16 ⦄ := by
  have hmax : data.length ≤ Usize.max := data.property
  unfold ghash.pmull.Pending.absorb_loop1
  apply loop.spec_decr_nat
    (fun (x : ghash.pmull.Pending × Std.Usize) => data.length - x.2.val)
    (fun x => AbsorbInv h p0 x.1 data x.2.val)
  · rintro ⟨p, o⟩ hI
    simp only at hI ⊢
    have hol := hI.2.2.2.1
    unfold ghash.pmull.Pending.absorb_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have h16 : o.val + 16 ≤ data.length := by
        have : (16#usize : Std.Usize).val ≤ i.val := hge
        simp at this
        omega
      step with load_block_spec data o h16 as ⟨v, hv⟩
      step with absorb_push h p0 p ha data o hI h16 v hv as ⟨p1, hp1⟩
      step as ⟨o1, ho1⟩
      refine ⟨by rw [ho1]; exact hp1, by omega⟩
    · rename_i hlt
      simp only [WP.spec_ok]
      have : ¬ (16#usize : Std.Usize).val ≤ i.val := hlt
      simp at this
      exact ⟨hI, by omega⟩
  · exact hI

theorem firstBlocks_slice (h y : F) (l : List Std.U8) (q n : Nat) (hl : 16 * q + 16 * n ≤ l.length) :
    horner h (horner h y (firstBlocks l q)) (firstBlocks (l.slice (16 * q) (16 * q + 16 * n)) n) =
      horner h y (firstBlocks l (q + n)) := by
  rw [← horner_append]
  congr 1
  simp only [firstBlocks, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply Vector.ext
  intro j hj
  simp only [Function.comp, chunk, Vector.getElem_ofFn, ← toU8_getD]
  congr 1
  simp only [List.slice, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  congr 2
  ring

/-- `absorb` runs Algorithm 2 over `data` padded with zeros to whole blocks. -/
theorem absorb_spec (h : F) (p : ghash.pmull.Pending) (ha : FactorsOk p.h h)
    (hc : p.count.val < 8) (data : Slice Std.U8) :
    ghash.pmull.Pending.absorb p data ⦃ r => r.h = p.h ∧ r.count.val < 8 ∧
      pval h r = horner h (pval h p) (padBlocks (u8s data.val)) ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  have hmax : data.length ≤ Usize.max := data.property
  have hdl : data.val.length = data.length := rfl
  have hl : (Slice.len data).val = data.length := by simp
  unfold ghash.pmull.Pending.absorb
  step with absorb_loop0_spec h p ha data (Slice.len data) hl hc as ⟨a, b, c, y, o, hI, hor⟩
  have hol := hI.2.2.2.1
  have ho16 := hI.2.2.1
  have hah : a = p.h := hI.1
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = 128 := by omega
  step as ⟨i3, hi3⟩
  step as ⟨runs, hruns⟩
  have hrv : runs.val = (data.length - o.val) - (data.length - o.val) % 128 := by
    rw [hruns, hi3, hi1, hl, hi2v]
  apply WP.spec_bind (Pₘ := fun x : BitVec 128 × Std.Usize =>
    AbsorbInv h p ⟨a, b, c, x.1⟩ data x.2.val)
  · split
    · rename_i hr0
      have hr0' : 0 < runs.val := by scalar_tac
      have hc0 : c.val = 0 := by
        rcases hor with h0 | h0
        · exact h0
        · omega
      step as ⟨i4, hi4⟩
      step as ⟨s, hs, hsl⟩
      have hslen : s.length = runs.val := by rw [hsl]; omega
      step with bulk_spec h a (by rw [hah]; exact ha) y s (by omega) as ⟨y1, hy1⟩
      refine ⟨hI.1, hI.2.1, by omega, by omega, ?_⟩
      have hp := hI.2.2.2.2
      simp only [pval, hc0, queue, List.range_zero, List.foldl_nil] at hp ⊢
      rw [hy1, hp, hs, hslen, show i4.val = 16 * (o.val / 16) + 16 * (runs.val / 16) by omega]
      have := firstBlocks_slice h (pval h p) data.val (o.val / 16) (runs.val / 16) (by omega)
      rw [show 16 * (o.val / 16) = o.val by omega] at this ⊢
      rw [show (o.val + 16 * (runs.val / 16)) / 16 = o.val / 16 + runs.val / 16 by omega]
      exact this
    · simp only [WP.spec_ok]
      exact hI
  rintro ⟨y1, o1⟩ hI1
  simp only at hI1 ⊢
  step with absorb_loop1_spec h p ⟨a, b, c, y1⟩ ha data (Slice.len data) o1 hl hI1
    as ⟨p1, o2, hI2, hlt⟩
  obtain ⟨hh, hc2, ho2, hol2, hp2⟩ := hI2
  split
  · rename_i hlt2
    have hlt2' : o2.val < data.length := by scalar_tac
    step as ⟨i4, hi4⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    step as ⟨sd, hsd, hsdl⟩
    step as ⟨s2, hs2⟩
    simp only [lift, bind_ok]
    step as ⟨v, hv⟩
    have hv' := tail_chunk data o2.val (o2.val / 16) (by omega) (by omega) (back s2)
      (by rw [hback, hs2, hsd]) v hv
    step with push_spec h p1 (by rw [hh]; exact ha) hc2 v as ⟨r, hrh, hrc, hr⟩
    refine ⟨by rw [hrh, hh], hrc, ?_⟩
    rw [hr, hp2, hv', ← firstBlocks_pad,
      show (data.val.length + 15) / 16 = o2.val / 16 + 1 by omega, firstBlocks_succ]
    rfl
  · rename_i hlt2
    have hlt2' : o2.val = data.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hh, hc2, ?_⟩
    rw [hp2, ← firstBlocks_pad, show (data.val.length + 15) / 16 = o2.val / 16 by omega]

/-! ## `hash_pmull` -/

theorem factors_loop_spec (h : F) (ps : Array Std.U128 8#usize) (hp : PowersOk ps h)
    (blocks : Std.Usize) (hb : 8 < blocks.val) (a : Array (BitVec 128 × BitVec 128) 8#usize) :
    ghash.pmull.hash_pmull_loop ps blocks a 0#usize ⦃ r => FactorsOk r h ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  unfold ghash.pmull.hash_pmull_loop
  apply loop.spec_decr_nat
    (fun (x : Array (BitVec 128 × BitVec 128) 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      ∀ i < x.2.val, IsFactor (x.1.val[i]!) ∧ φ (vi (x.1.val[i]!).1) = h ^ (i + 1))
  · rintro ⟨t, k⟩ ⟨hk8, ht⟩
    simp only at hk8 ht ⊢
    unfold ghash.pmull.hash_pmull_loop.body
    split
    · rename_i hlt
      have hk : k.val < 8 := by rw [← hA]; scalar_tac
      split
      · step as ⟨p, hp'⟩
        step as ⟨u, hu⟩
        step with factor_spec u as ⟨f, hf1, hf⟩
        step as ⟨t1, ht1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        rw [ht1, AesKey.set_getElem! _ _ _ _ (by simpa using hk)]
        split
        · rename_i hjk
          refine ⟨hf, ?_⟩
          rw [hf1, hu, hp', ← getElem!_pos, hjk]
          exact hp k.val hk
        · exact ht j (by omega)
      · rename_i hn
        exact absurd hn (by scalar_tac)
    · simp only [WP.spec_ok]
      have : ¬ k.val < ghash.pmull.AGGREGATE.val := by scalar_tac
      intro j hj
      exact ht j (by omega)
  · exact ⟨by simp, by simp⟩

theorem blk_chunk (a : Array Std.U8 16#usize) : blk a = chunk (u8s a.val) 0 := by
  have hl : a.val.length = 16 := by simp
  apply blk_eq_chunk
  intro j hj
  rw [getD_u8s _ _ (by omega)]
  simp

theorem padBlocks_block (a : Array Std.U8 16#usize) : padBlocks (u8s (Array.to_slice a).val) = [blk a] := by
  have hl : a.val.length = 16 := by simp
  have e : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  rw [e, blk_chunk]
  simp [padBlocks, u8s, hl]

theorem vi_block (a : Array Std.U8 16#usize) (v : BitVec 128)
    (hv : vi v = int (octetsAt (Array.to_slice a).val (0#usize : Std.Usize).val)) :
    φ (vi v) = ψ (blk a) := by
  have e1 : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have e2 : (0#usize : Std.Usize).val = 0 := by simp
  rw [hv, e1, e2, octetsAt_chunk _ _ 0 (by omega), ← blk_chunk]
  rfl

/-- The block in a register whose halves are read back as an integer. -/
theorem join_vi (y : BitVec 128) (i5 i7 : Std.U64) (i9 : Std.U128) (h5 : i5.bv = elem y 1 64)
    (h7 : i7.bv = elem y 0 64)
    (h9 : i9.val = (core.convert.num.FromU128U64.from i7).val <<< 64 % U128.size) :
    (core.convert.num.FromU128U64.from i5 ||| i9).val = vi y := by
  have h0 := (elem y 0 64).isLt
  have h1 := (elem y 1 64).isLt
  have v5 : i5.val = (elem y 1 64).toNat := by rw [← h5]; rfl
  have v7 : i7.val = (elem y 0 64).toNat := by rw [← h7]; rfl
  rw [UScalar.val_or, h9, core.convert.num.FromU128U64.from_val_eq,
    core.convert.num.FromU128U64.from_val_eq, v5, v7, u128_size,
    Nat.mod_eq_of_lt (shl64_lt _ h0), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1,
    Nat.shiftLeft_eq, vi]

theorem pval_zero (h : F) (a : Array (BitVec 128 × BitVec 128) 8#usize)
    (b : Array (BitVec 128) 8#usize) : pval h ⟨a, b, 0#usize, 0⟩ = 0 := by
  have e : (0#usize : Std.Usize).val = 0 := by simp
  have e0 : vi 0 = 0 := by decide
  simp only [pval, e, queue, List.range_zero, List.foldl_nil, e0, φ_zero]

/-- SP 800-38D section 7.1 step 5 through `PMULL`: with `[H, ..., H^8]`, `hash_pmull` returns
`int(GHASH_H(...))` over `A` and `C`, each padded with zeros to whole blocks, and `lengths`. -/
theorem hash_pmull_spec (H : Block) (ps : Array Std.U128 8#usize) (hp : PowersOk ps (ψ H))
    (aad ct : Slice Std.U8) (lengths : Array Std.U8 16#usize)
    (hlen : (aad.length + 15) / 16 + (ct.length + 15) / 16 + 1 ≤ Usize.max) :
    ghash.pmull.hash_pmull ps aad ct lengths ⦃ r =>
      r.val = int (ghashBlocks H (padBlocks (u8s aad.val) ++ padBlocks (u8s ct.val) ++
        [blk lengths])) ⦄ := by
  have hA : ghash.pmull.AGGREGATE.val = 8 := by unfold ghash.pmull.AGGREGATE; rfl
  suffices hs : ghash.pmull.hash_pmull ps aad ct lengths ⦃ r =>
      φ r.val = horner (ψ H) (horner (ψ H) (horner (ψ H) 0 (padBlocks (u8s aad.val)))
        (padBlocks (u8s ct.val))) [blk lengths] ⦄ by
    apply WP.spec_mono hs
    intro r hr
    apply φ_inj (by scalar_tac) (int_lt _)
    rw [hr, ghashBlocks_eq]
    show _ = ψ _
    rw [ψ_gstep, ψ_zero, horner_append, horner_append]
  unfold ghash.pmull.hash_pmull
  step as ⟨z, hz⟩
  have hz' : z = 0 := by rw [hz]; rfl
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  have e1 : i1.val = (aad.length + 15) / 16 := by
    rw [hi1]; simp [Nat.ceilDiv_eq_add_pred_div]
  have e3 : i3.val = (ct.length + 15) / 16 := by
    rw [hi3]; simp [Nat.ceilDiv_eq_add_pred_div]
  step as ⟨i4, hi4⟩
  step as ⟨blocks, hb⟩
  have hsl : (Array.to_slice lengths).length = 16 := by simp
  have hlb := padBlocks_block lengths
  have hal : aad.val.length = aad.length := rfl
  have hcl : ct.val.length = ct.length := rfl
  have eu0 : (0#usize : Std.Usize).val = 0 := by simp
  split
  · rename_i hle
    have hb8 : blocks.val ≤ 8 := by rw [← hA]; scalar_tac
    step with accumulate_short_spec (ψ H) 0 ps hp aad blocks 0#usize hb8 (by simp; omega)
      (Array.repeat 3#usize z) (by rw [sumVal_zero z hz']; simp) as ⟨k, s1, hk, hs1⟩
    step with accumulate_short_spec (ψ H) _ ps hp ct blocks k hb8 (by simp at hk; omega) s1 hs1
      as ⟨k1, s2, hk1, hs2⟩
    simp only [lift, bind_ok]
    simp at hk
    step with accumulate_short_spec (ψ H) _ ps hp (Array.to_slice lengths) blocks k1 hb8
      (by omega) s2 hs2 as ⟨k2, s3, hk2, hs3⟩
    have hkb : k2 = blocks := UScalar.eq_of_val_eq (by omega)
    subst hkb
    simp only [massert, ↓reduceIte, bind_ok]
    step with reduce_sums_spec s3 as ⟨r, hr⟩
    rw [hr, hs3, hlb]
    simp
  · rename_i hgt
    have hb8 : 8 < blocks.val := by rw [← hA]; scalar_tac
    step with factors_loop_spec (ψ H) ps hp blocks hb8 (Array.repeat 8#usize (z, z)) as ⟨a2, ha2⟩
    step with absorb_spec (ψ H) ⟨a2, Array.repeat 8#usize z, 0#usize, z⟩ ha2 (by simp) aad
      as ⟨p, hph, hpc, hpv⟩
    step with absorb_spec (ψ H) p (by rw [hph]; exact ha2) hpc ct as ⟨p1, hp1h, hp1c, hp1v⟩
    simp only [lift, bind_ok]
    step with load_block_spec (Array.to_slice lengths) 0#usize (by simp) as ⟨v, hv⟩
    step with push_spec (ψ H) p1 (by rw [hp1h, hph]; exact ha2) hp1c v as ⟨p2, hp2h, hp2c, hp2v⟩
    step with flush_spec (ψ H) p2 (by rw [hp2h, hp1h, hph]; exact ha2) (by omega)
      as ⟨p3, hp3h, hp3c, hp3v⟩
    have hv' := vi_block lengths v hv
    subst hz'
    rw [pval_zero] at hpv
    step as ⟨i5, hi5⟩
    step as ⟨i7, hi7⟩
    step as ⟨i9, hi9⟩
    have hr := join_vi p3.y i5 i7 i9 hi5 hi7 hi9
    rw [hr, hp3v, hp2v, hp1v, hpv, hv']
    rfl

/-- The `PMULL` backend's hash, on a CPU that has the instruction. -/
theorem hash_spec (hcpu : cpuHasPmull = true) (H : Block) (ps : Array Std.U128 8#usize)
    (hp : PowersOk ps (ψ H)) (aad ct : Slice Std.U8) (lengths : Array Std.U8 16#usize)
    (hlen : (aad.length + 15) / 16 + (ct.length + 15) / 16 + 1 ≤ Usize.max) :
    ghash.pmull.hash ps aad ct lengths ⦃ r =>
      r.val = int (ghashBlocks H (padBlocks (u8s aad.val) ++ padBlocks (u8s ct.val) ++
        [blk lengths])) ⦄ := by
  unfold ghash.pmull.hash ghash.pmull.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  exact hash_pmull_spec H ps hp aad ct lengths hlen

/-- `powers`, on a CPU that has the instruction. -/
theorem powers_spec (hcpu : cpuHasPmull = true) (h : Std.U128) :
    ghash.pmull.powers h ⦃ ps => PowersOk ps (φ h.val) ∧ ps.val[0]! = h ⦄ := by
  unfold ghash.pmull.powers ghash.pmull.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte]
  exact powers_pmull_spec h

end AesGcm.Pmull
