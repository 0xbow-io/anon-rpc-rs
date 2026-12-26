import AesGcm.Proofs.PolyvalPmullAbsorb
import AesGcm.Proofs.PolyvalGhash
import AesGcm.Proofs.Wipe

/-!
# The PMULL POLYVAL kernel against RFC 8452

`hash(powers, lead, rest)` loads the factors of `H` to `H^(N/2)` (`hash_pmull_loop_spec`),
absorbs the lead blocks and the whole blocks of `rest`, then the last partial block padded with
zeros. With at least sixteen octets it reads the last sixteen and moves the partial block's
octets to the front with `TBL`, zeroing the rest (`tbl_blk`); with fewer it copies them over
sixteen zeros. Each step multiplies by `κ(H) = H · x^-128` in the field the POLYVAL integers
name, so the result is RFC 8452 section 3's POLYVAL of the padded blocks (`hash_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Into)

namespace AesGcm.PolyvalPmull

open ArmA64 AesGcm.Clmul AesGcm.ClmulSoft AesGcm.Gf128 Aead.Spec
open AesGcm.GhashHash (blk chunk u8s toU8 padBlocks bytesOf getD_u8s getD_u8s_ge)

/-! ## Octet registers -/

theorem TBL_LD1 (t idx : BitVec 128) :
    TBL t idx = LD1 8 (fun i => if (elem idx i 8).toNat < 16 then elem t (elem idx i 8).toNat 8
      else 0) := rfl

theorem ADD_LD1 (a b : BitVec 128) : ADD 8 a b = LD1 8 (fun i => elem a i 8 + elem b i 8) := rfl

theorem DUP_LD1 (v : BitVec 8) : DUP 8 v = LD1 8 (fun _ => v) := rfl

theorem elem_ld1 (l : List Std.U8) (i : Nat) (hi : i < 16) :
    elem (ld1Octets l 0) i 8 = (l.getD i 0#u8).bv := by
  simp only [ld1Octets, vld1q_u8]
  rw [AeadCiphers.Lanes.elem_LD1 _ i hi, Nat.zero_add]

theorem fv_regBytes (v : BitVec 128) : fv (regBytes v) = rv v := by
  simp only [fv, rv, toNat_regBytes]

theorem offsets_getD (j : Nat) (hj : j < 16) :
    (polyval.pmull.OFFSETS.val.getD j 0#u8).bv.toNat = j := by
  unfold polyval.pmull.OFFSETS
  interval_cases j <;> rfl

/-- The `TBL` of the last sixteen octets of `rest` at offsets `i + 16 - plen` is the partial
block over zeros. -/
theorem tbl_blk (rest : Slice Std.U8) (h16 : 16 ≤ rest.length) (hz : rest.length % 16 ≠ 0)
    (e : Std.Array Std.U8 16#usize) (he : e.val = rest.val.drop (rest.length - 16))
    (i2 : Std.U8) (hi2 : i2.val = 16 - rest.length % 16) :
    regBytes (TBL (ld1Octets e.val 0)
      (ADD 8 (ld1Octets polyval.pmull.OFFSETS.val 0) (DUP 8 i2.bv))) =
      chunk (u8s rest.val) (rest.length / 16) := by
  have hrl : rest.val.length = rest.length := rfl
  apply Vector.ext
  intro j hj
  simp only [regBytes, Vector.getElem_ofFn, chunk]
  have hidx : (elem (ADD 8 (ld1Octets polyval.pmull.OFFSETS.val 0) (DUP 8 i2.bv)) j 8).toNat =
      j + (16 - rest.length % 16) := by
    rw [ADD_LD1, AeadCiphers.Lanes.elem_LD1 _ j hj, elem_ld1 _ j hj, DUP_LD1,
      AeadCiphers.Lanes.elem_LD1 _ j hj, BitVec.toNat_add, offsets_getD j hj]
    have : i2.bv.toNat = i2.val := rfl
    rw [this, hi2]
    have : rest.length % 16 < 16 := Nat.mod_lt _ (by norm_num)
    omega
  rw [TBL_LD1, AeadCiphers.Lanes.elem_LD1 _ j hj, hidx]
  have hpl : 0 < rest.length % 16 := Nat.pos_of_ne_zero hz
  have hdm : 16 * (rest.length / 16) + rest.length % 16 = rest.length := Nat.div_add_mod _ _
  by_cases hjp : j < rest.length % 16
  · have hc : j + (16 - rest.length % 16) < 16 := by omega
    simp only [hc, ↓reduceIte]
    rw [elem_ld1 _ _ (by omega), getD_u8s _ _ (by omega)]
    have hk : j + (16 - rest.length % 16) < e.val.length := by simp; omega
    rw [List.getD_eq_getElem _ _ hk]
    simp only [toU8]
    congr 2
    simp only [he, List.getElem_drop]
    congr 1
    omega
  · have hc : ¬ j + (16 - rest.length % 16) < 16 := by omega
    simp only [hc, ↓reduceIte]
    rw [getD_u8s_ge _ _ (by omega)]
    rfl

/-! ## RFC 8452 padding -/

theorem padBlocks_bytesOf (l : List Std.U8) :
    Polyval.padBlocks (bytesOf l) = padBlocks (u8s l) := by
  have hs : (bytesOf l).size = l.length := by simp [bytesOf, u8s, ByteArray.size]
  have hu : (u8s l).length = l.length := by simp [u8s]
  unfold Polyval.padBlocks padBlocks
  rw [hs, hu]
  apply List.map_congr_left
  intro i _
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn, chunk]
  split
  · rename_i h
    rw [GhashHash.get!_eq_getD]
    rfl
  · rename_i h
    rw [getD_u8s_ge _ _ (by omega)]

/-! ## Loading the factors -/

theorem hash_pmull_loop_spec {N : Std.Usize} (powers : polyval.pmull.Powers N)
    (fs : Std.Array (BitVec 128) N) (i : Std.Usize) (hi : i.val ≤ N.val)
    (hf : ∀ j < i.val, fs.val[j]! = ld1Octets (powers.val[j]!).val 0) :
    polyval.pmull.hash_pmull_loop powers fs i ⦃ r =>
      ∀ j < N.val, r.val[j]! = ld1Octets (powers.val[j]!).val 0 ⦄ := by
  unfold polyval.pmull.hash_pmull_loop
  apply loop.spec_decr_nat
    (fun (x : polyval.pmull.Powers N × Std.Array (BitVec 128) N × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.1 = powers ∧ x.2.2.val ≤ N.val ∧
      ∀ j < x.2.2.val, x.2.1.val[j]! = ld1Octets (powers.val[j]!).val 0)
  · clear hi hf
    rintro ⟨pw, a, i⟩ ⟨hp, hi, ha⟩
    simp only at hp hi ha ⊢
    subst hp
    unfold polyval.pmull.hash_pmull_loop.body
    split
    · rename_i hlt
      step as ⟨b, hb⟩
      step as ⟨u, hu⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [ha1, Std.Array.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [getElem!_set' _ _ _ _ (by simp; scalar_tac)]
        simp only [↓reduceIte, hu, hb]
        rw [getElem!_pos pw.val i.val (by simp; scalar_tac)]
      · rw [getElem!_set' _ _ _ _ (by simp; scalar_tac)]
        simp only [Ne.symm hji, ↓reduceIte]
        exact ha j (by omega)
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      exact ha j (by scalar_tac)
  · exact ⟨rfl, hi, hf⟩

theorem factorsArr_of_powers {N : Std.Usize} (powers : polyval.pmull.Powers N)
    (H : Vector UInt8 16) (hp : PowersOk powers H) (fs : Std.Array (BitVec 128) N)
    (hf : ∀ j < N.val, fs.val[j]! = ld1Octets (powers.val[j]!).val 0) :
    FactorsArr fs.val H (N.val / 2) := by
  intro j hj
  rw [hf (2 * j) (by omega), hf (2 * j + 1) (by omega)]
  exact hp j hj

/-! ## `hash_pmull` -/

theorem get_mut_spec (s : Slice Std.U8) (e : Std.Usize) (h : e.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := e } ⦃ p =>
      (∃ t, p.1 = some t ∧ t.length = e.val) ∧
      ∀ t : Slice Std.U8, t.length = e.val → (p.2 (some t)).val = s.val.setSlice! 0 t.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  have h' : e ≤ s.length := h
  simp only [h', ↓reduceIte, WP.spec_ok]
  refine ⟨⟨_, rfl, ?_⟩, ?_⟩
  · simp [Slice.length]
    exact h
  · intro t ht
    simp only [ht, ↓reduceDIte, Slice.from_val]

theorem store_fv (z : F) (y2 : BitVec 128) (hy : rv y2 = z) :
    polyval.pmull.store y2 ⦃ out => fv (blk out) = z ⦄ := by
  apply WP.spec_mono (store_spec y2)
  intro out hout
  rw [blk_store y2 out hout, fv_regBytes, hy]

theorem hash_pmull_spec {N : Std.Usize} (hN : N.val = 2 ∨ N.val = 8)
    (powers : polyval.pmull.Powers N) (H : Vector UInt8 16) (hp : PowersOk powers H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (rest : Slice Std.U8) :
    polyval.pmull.hash_pmull powers lead rest ⦃ out =>
      fv (blk out) = horner (κ H) 0 ((lead.val.map blk ++ padBlocks (u8s rest.val)).map fv) ⦄ := by
  have hN0 : N ≥ 2#usize := by scalar_tac
  have hrl : rest.val.length = rest.length := rfl
  have hpl := PolyvalGhash.chunksRest_len rest
  unfold polyval.pmull.hash_pmull
  step with massert_spec _ hN0
  step with zero_reg_spec as ⟨z, hz⟩
  subst hz
  step with hash_pmull_loop_spec powers (Std.Array.repeat N 0) 0#usize (by simp)
    (by intro j hj; simp at hj) as ⟨fs, hfs⟩
  have hF := factorsArr_of_powers powers H hp fs hfs
  step with PolyvalGhash.as_chunks_spec rest as ⟨blocks, part, hb, hpart⟩
  subst hb hpart
  step with absorb_spec hN fs H hF 0 lead as ⟨y, hy⟩
  step with absorb_spec hN fs H hF y (chunksOf 16#usize rest) as ⟨y1, hy1⟩
  have hY1 : horner (κ H) 0 ((lead.val.map blk ++ padBlocks (u8s rest.val)).map fv) =
      horner (κ H) (rv y1) ((if rest.length % 16 = 0 then []
        else [chunk (u8s rest.val) (rest.length / 16)]).map fv) := by
    have hpad := PolyvalGhash.padBlocks_split (u8s rest.val)
    have hul : (u8s rest.val).length = rest.length := by simp [u8s, Slice.length]
    rw [hul] at hpad
    rw [hpad, ← PolyvalGhash.chunks_blk, hy1, hy, rv_zero]
    simp only [List.map_append, horner_append, List.map_map]
    rfl
  rw [hY1]
  have f1 := factorsArr_at _ _ _ hF 0 (by omega) (by simp; omega)
  simp only [core.slice.Slice.last_chunk, core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i h16
    simp only [bind_ok]
    split
    · rename_i hemp
      have hz : rest.length % 16 = 0 := by rw [← hpl]; simpa [Slice.length] using hemp
      simp only [bind_ok, hz, ↓reduceIte, List.map_nil]
      exact store_fv _ y1 rfl
    · rename_i hne
      have hne' : ¬ (chunksRest 16#usize rest).val.length = 0 := by
        simpa [Slice.length] using hne
      have hz : rest.length % 16 ≠ 0 := by omega
      have h16' : 16 ≤ rest.length := by simpa using h16
      have hlen : (chunksRest 16#usize rest).len.val = rest.length % 16 := by
        simp only [Slice.len_val]; exact hpl
      have hm : rest.length % 16 < 16 := Nat.mod_lt _ (by norm_num)
      step as ⟨u1, hu1⟩
      simp only [core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u64, bind_ok]
      step as ⟨i1, hi1⟩
      have hmax : i1.val ≤ UScalar.max .U8 := by scalar_tac
      simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
        hmax, ↓reduceIte, bind_ok, lift, core.result.Result.unwrap_or,
        core.core_arch.arm_shared.neon.generated.vdupq_n_u8,
        core.core_arch.arm_shared.neon.generated.vaddq_u8]
      step as ⟨u4, hu4⟩
      simp only [core.core_arch.aarch64.neon.generated.vqtbl1q_u8,
        core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8, bind_ok]
      step as ⟨u7, hu7⟩
      step as ⟨p1, hp1⟩
      step as ⟨q1, hq1⟩
      step with product1_spec u7 p1 q1 _ (by rw [hp1, hq1]; exact f1) as ⟨y2, hy2⟩
      apply store_fv _ y2
      have hc : (UScalar.cast .U8 i1).val = 16 - rest.length % 16 := by
        rw [UScalar.cast_val_eq]
        have : i1.val = 16 - rest.length % 16 := by rw [hi1, hlen]
        rw [this]
        apply Nat.mod_eq_of_lt
        simp
        omega
      rw [hy2, hu7, rv_xor, hu4, hu1]
      simp only [ArmA64.vqtbl1q_u8, ArmA64.vaddq_u8, ArmA64.vdupq_n_u8, ArmA64.vreinterpretq]
      rw [← fv_regBytes, tbl_blk rest h16' hz _ ?he _ hc]
      case he => simp
      simp only [hz, ↓reduceIte, List.map_cons, List.map_nil, horner, List.foldl_cons,
        List.foldl_nil]
      ring
  · rename_i h16
    simp only [bind_ok]
    split
    · rename_i hemp
      have hz : rest.length % 16 = 0 := by rw [← hpl]; simpa [Slice.length] using hemp
      simp only [bind_ok, hz, ↓reduceIte, List.map_nil]
      exact store_fv _ y1 rfl
    · rename_i hne
      have hne' : ¬ (chunksRest 16#usize rest).val.length = 0 := by
        simpa [Slice.length] using hne
      have hz : rest.length % 16 ≠ 0 := by omega
      step with Std.Array.to_slice_mut_spec as ⟨sl, hs, hback⟩
      obtain ⟨sl, back⟩ := sl
      simp only at hs hback
      have hsl : sl.length = 16 := by simp [Slice.length, hs]
      have hcl : (chunksRest 16#usize rest).len.val ≤ sl.length := by
        rw [hsl]; simp only [Slice.len_val]
        show (chunksRest 16#usize rest).val.length ≤ 16
        omega
      step with get_mut_spec sl _ hcl as ⟨pr, t, ho1, ht, hgb⟩
      obtain ⟨o1, gb⟩ := pr
      simp only at ho1 hgb
      subst ho1
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t
        (chunksRest 16#usize rest) (by rw [ht]; rfl) as ⟨h1, hh1⟩
      subst hh1
      have hlast : (back (gb (some (chunksRest 16#usize rest)))).val =
          (List.replicate 16 0#u8).setSlice! 0 (chunksRest 16#usize rest).val := by
        have hg := hgb (chunksRest 16#usize rest) rfl
        rw [hback, Std.Array.from_slice_val _ _ (by rw [hg]; simp [hs]), hg, hs]
        simp
      have hblk := PolyvalGhash.last_blk rest _ hlast
      generalize back (gb (some (chunksRest 16#usize rest))) = last at hblk ⊢
      simp only [core.array.from_ref, lift, bind_ok]
      step with absorb_spec hN fs H hF y1 _ as ⟨y3, hy3⟩
      step
      apply store_fv _ y3
      rw [hy3]
      simp only [Std.Array.to_slice, Slice.from_val, Std.Array.from_val, List.map_cons,
        List.map_nil, hz, ↓reduceIte, bf, hblk]

/-! ## `hash` -/

/-- RFC 8452 section 3 on a CPU with PMULL: for `N = 2` or `8` and powers that hold the factors
of `H`, `hash(powers, lead, rest)` is `POLYVAL(H, X_1, ..., X_s)` over the lead blocks, then
`rest` padded with zeros to whole blocks. -/
theorem hash_spec (hcpu : cpuHasPmull = true) {N : Std.Usize} (hN : N.val = 2 ∨ N.val = 8)
    (p : polyval.pmull.Powers N) (H : Vector UInt8 16) (hp : PowersOk p H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (rest : Slice Std.U8) :
    polyval.pmull.hash p lead rest ⦃ out =>
      GhashHash.blk out = Aead.Spec.Polyval.polyval H
        (lead.val.map GhashHash.blk ++ Aead.Spec.Polyval.padBlocks (GhashHash.bytesOf rest.val)) ⦄ := by
  unfold polyval.pmull.hash polyval.pmull.available
  simp only [hcpu, bind_ok]
  step with massert_spec _ trivial
  apply WP.spec_mono (hash_pmull_spec hN p H hp lead rest)
  intro out hout
  apply bv_inj
  rw [hout, ν_polyval, padBlocks_bytesOf]

end AesGcm.PolyvalPmull
