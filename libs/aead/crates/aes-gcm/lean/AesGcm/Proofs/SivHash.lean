import AesGcm.Proofs.CgoHost

/-!
# POLYVAL over RFC 8452's segments

`Uhf::hash_segments(aad, text, last)` (`src/polyval.rs`) is RFC 8452 section 3's
`POLYVAL(H, X_1, ..., X_n)` over the additional data padded with zeros to whole blocks, then the
text padded the same way, then the block `last` (`hash_segments_spec`). The GHASH form hashes the
reversed blocks with `mulX_GHASH(ByteReverse(H))` (`ghash_segments_spec`); the PMULL form absorbs
the blocks with the factors of `H` (`hash_segments_pmull_spec`).

The GHASH form rests on the named externals of `ghash.Key::new`'s backends (`cpuHasPmull` and the
PMULL models of `lean/arm-a64`) when it picks PMULL, and on none otherwise. The PMULL form rests on
`cpuHasPmull`, the models of `polyval::pmull::load` and `store`, and the NEON and PMULL models of
`lean/arm-a64`.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Into)

namespace AesGcm.SivHash

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.PolyvalSpec AesGcm.PolyvalGhash

/-! ## The GHASH form -/

/-- The blocks of `data` padded with zeros, reversed, through GHASH's step from `Y`. -/
theorem reversed_padded_spec (g : ghash.Ghash) (H Y : Block) (hk : MulBy g.key H)
    (hy : g.y.val = int Y) (data : Slice Std.U8) :
    polyval.reversed_padded g data ⦃ g' => g'.key = g.key ∧
      g'.y.val = int (((padBlocks (u8s data.val)).map rev).foldl (gstep H) Y) ⦄ := by
  unfold polyval.reversed_padded
  have hul : (u8s data.val).length = data.length := by simp [u8s]
  have hbl : (chunksOf 16#usize data).val.map (fun b => rev (blk b)) =
      ((List.range (data.length / 16)).map (chunk (u8s data.val))).map rev := by
    rw [← chunks_blk, List.map_map]
    rfl
  have hpad := padBlocks_split (u8s data.val)
  rw [hul] at hpad
  step with as_chunks_spec data as ⟨blocks, part, hb, hp⟩
  subst hb hp
  have hloop : polyval.reversed_padded_loop g.key g.y (chunksOf 16#usize data) 0#usize ⦃ p =>
      p.1 = g.key ∧ p.2.val = int ((chunksOf 16#usize data).val.foldl (rstep H) Y) ⦄ := by
    unfold polyval.reversed_padded_loop
    exact blocks_loop_spec g.key H Y hk (chunksOf 16#usize data)
      (fun s k y i => polyval.reversed_padded_loop.body s k y i) (fun k y i => rfl) g.y 0#usize
      (by simp) (by simpa using hy)
  step with hloop as ⟨k1, y1, hk1, hy1⟩
  subst hk1
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i hemp
    have hz : data.length % 16 = 0 := by
      rw [← chunksRest_len]
      simpa [Slice.length] using hemp
    simp only [WP.spec_ok, true_and]
    rw [hy1, fold_rstep, hpad, hz]
    simp only [↓reduceIte, List.append_nil]
    rw [hbl]
  · rename_i hne
    have hz : data.length % 16 ≠ 0 := by
      intro h0
      apply hne
      have : (chunksRest 16#usize data).val.length = 0 := by rw [chunksRest_len, h0]
      simpa [Slice.length] using this
    have hpl : (Slice.len (chunksRest 16#usize data)).val ≤ 16 := by
      simp only [Slice.len_val]
      show (chunksRest 16#usize data).val.length ≤ 16
      rw [chunksRest_len]; omega
    step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := Slice.len (chunksRest 16#usize data) } hpl as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
      (chunksRest 16#usize data) (by rw [hsl]; simp) as ⟨s1, hs1⟩
    have hlast : blk (back s1) = chunk (u8s data.val) (data.length / 16) := by
      apply last_blk data (back s1)
      rw [hback, hs1]
      rfl
    step with reversed_block_spec { key := g.key, y := y1 } H _ hk hy1 (back s1) as ⟨g2, hgk, hgy⟩
    step*
    refine ⟨hgk, ?_⟩
    rw [hgy, rstep, hlast, fold_rstep, hpad]
    simp only [hz, ↓reduceIte, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    rw [hbl]

/-- `ghash_segments(key, aad, text, last)` on a key that multiplies by `H`: `ByteReverse` of GHASH
over the reversed blocks of the padded additional data, the padded text and `last`. -/
theorem ghash_segments_spec (k : ghash.Key) (H : Block) (hk : MulBy k H) (aad text : Slice Std.U8)
    (last : Std.Array Std.U8 16#usize) :
    polyval.ghash_segments k aad text last ⦃ out =>
      blk out = rev (ghashBlocks H ((padBlocks (u8s aad.val) ++ padBlocks (u8s text.val) ++
        [blk last]).map rev)) ⦄ := by
  unfold polyval.ghash_segments
  step with GhashHash.new_spec k as ⟨g0, hg0k, hg0y⟩
  have hk0 : MulBy g0.key H := hg0k ▸ hk
  step with reversed_padded_spec g0 H _ hk0 hg0y aad as ⟨g1, hg1k, hg1y⟩
  step with reversed_padded_spec g1 H _ (hg1k ▸ hk0) hg1y text as ⟨g2, hg2k, hg2y⟩
  step with reversed_block_spec g2 H _ (hg2k ▸ hg1k ▸ hk0) hg2y last as ⟨g3, hg3k, hg3y⟩
  obtain ⟨k3, y3⟩ := g3
  apply WP.spec_mono (digest_spec k3 y3)
  intro out hout
  rw [hout]
  simp only at hg3y
  rw [hg3y, ofInt_int, rstep, ghashBlocks_eq]
  simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]

/-! ## The PMULL form -/

open ArmA64 AesGcm.PolyvalPmull in
/-- `absorb_padded(factors, y, data)` runs POLYVAL's step from `y` over the blocks of `data` padded
with zeros. -/
theorem absorb_padded_spec {N : Std.Usize} (hN : N.val = 2 ∨ N.val = 8)
    (fs : Std.Array (BitVec 128) N) (H : Vector UInt8 16) (hF : FactorsArr fs.val H (N.val / 2))
    (y : BitVec 128) (data : Slice Std.U8) :
    polyval.pmull.absorb_padded fs y data ⦃ r =>
      rv r = horner (κ H) (rv y) ((padBlocks (u8s data.val)).map fv) ⦄ := by
  have hpl := chunksRest_len data
  unfold polyval.pmull.absorb_padded
  step with as_chunks_spec data as ⟨blocks, part, hb, hpart⟩
  subst hb hpart
  step with absorb_spec hN fs H hF y (chunksOf 16#usize data) as ⟨y1, hy1⟩
  have hY : horner (κ H) (rv y) ((padBlocks (u8s data.val)).map fv) =
      horner (κ H) (rv y1) ((if data.length % 16 = 0 then []
        else [chunk (u8s data.val) (data.length / 16)]).map fv) := by
    have hpad := padBlocks_split (u8s data.val)
    have hul : (u8s data.val).length = data.length := by simp [u8s, Slice.length]
    rw [hul] at hpad
    rw [hpad, ← chunks_blk, hy1]
    simp only [List.map_append, horner_append, List.map_map]
    rfl
  rw [hY]
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i hemp
    have hz : data.length % 16 = 0 := by rw [← hpl]; simpa [Slice.length] using hemp
    simp only [WP.spec_ok, hz, ↓reduceIte, List.map_nil]
    rfl
  · rename_i hne
    have hne' : ¬ (chunksRest 16#usize data).val.length = 0 := by
      simpa [Slice.length] using hne
    have hz : data.length % 16 ≠ 0 := by omega
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hs, hback⟩
    have hsl : sl.length = 16 := by simp [Slice.length, hs]
    have hcl : (chunksRest 16#usize data).len.val ≤ sl.length := by
      rw [hsl]; simp only [Slice.len_val]
      show (chunksRest 16#usize data).val.length ≤ 16
      omega
    step with get_mut_spec sl _ hcl as ⟨o1, gb, t, ho1, ht, hgb⟩
    subst ho1
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t
      (chunksRest 16#usize data) (by rw [ht]; rfl) as ⟨h1, hh1⟩
    subst hh1
    have hlast : (back (gb (some (chunksRest 16#usize data)))).val =
        (List.replicate 16 0#u8).setSlice! 0 (chunksRest 16#usize data).val := by
      have hg := hgb (chunksRest 16#usize data) rfl
      rw [hback, Std.Array.from_slice_val _ _ (by rw [hg]; simp [hs]), hg, hs]
      simp
    have hblk := last_blk data _ hlast
    generalize back (gb (some (chunksRest 16#usize data))) = last at hblk ⊢
    simp only [core.array.from_ref, lift, bind_ok]
    step with absorb_spec hN fs H hF y1 _ as ⟨y3, hy3⟩
    step*
    rw [hy3]
    simp only [Std.Array.to_slice, Slice.from_val, Std.Array.from_val, List.map_cons,
      List.map_nil, hz, ↓reduceIte, bf, hblk]

theorem segments_loop_spec {N : Std.Usize} (powers : polyval.pmull.Powers N)
    (fs : Std.Array (BitVec 128) N) (i : Std.Usize) (hi : i.val ≤ N.val)
    (hf : ∀ j < i.val, fs.val[j]! = ld1Octets (powers.val[j]!).val 0) :
    polyval.pmull.hash_segments_pmull_loop powers fs i ⦃ r =>
      ∀ j < N.val, r.val[j]! = ld1Octets (powers.val[j]!).val 0 ⦄ :=
  PolyvalPmull.hash_pmull_loop_spec powers fs i hi hf

open ArmA64 AesGcm.PolyvalPmull in
/-- RFC 8452 section 3 through PMULL: `hash_segments_pmull(powers, aad, text, last)` is
`POLYVAL(H, ...)` over the padded additional data, the padded text and `last`. -/
theorem hash_segments_pmull_spec {N : Std.Usize} (hN : N.val = 2 ∨ N.val = 8)
    (powers : polyval.pmull.Powers N) (H : Vector UInt8 16) (hp : PowersOk powers H)
    (aad text : Slice Std.U8) (last : Std.Array Std.U8 16#usize) :
    polyval.pmull.hash_segments_pmull powers aad text last ⦃ out =>
      fv (blk out) = horner (κ H) 0 ((padBlocks (u8s aad.val) ++ padBlocks (u8s text.val) ++
        [blk last]).map fv) ⦄ := by
  have hN0 : N ≥ 2#usize := by scalar_tac
  unfold polyval.pmull.hash_segments_pmull
  step with massert_spec _ hN0
  step with zero_reg_spec as ⟨z, hz⟩
  subst hz
  step with segments_loop_spec powers (Std.Array.repeat N 0) 0#usize (by simp)
    (by intro j hj; simp at hj) as ⟨fs, hfs⟩
  have hF := factorsArr_of_powers powers H hp fs hfs
  step with absorb_padded_spec hN fs H hF 0 aad as ⟨y, hy⟩
  step with absorb_padded_spec hN fs H hF y text as ⟨y1, hy1⟩
  simp only [core.array.from_ref, lift, bind_ok]
  step with absorb_spec hN fs H hF y1 _ as ⟨y2, hy2⟩
  apply store_fv _ y2
  rw [hy2, hy1, hy, rv_zero]
  simp only [Std.Array.to_slice, Slice.from_val, Std.Array.from_val, List.map_append,
    horner_append, List.map_cons, List.map_nil, bf]

/-! ## `Uhf::hash_segments` -/

/-- RFC 8452 section 3 on either form: `hash_segments(aad, text, last)` is
`POLYVAL(H, X_1, ..., X_n)` over the additional data padded with zeros, the text padded with
zeros, and `last`. -/
theorem hash_segments_spec {N : Std.Usize} (u : polyval.Uhf N) (H : Vector UInt8 16)
    (hu : Cgo.Host.PolyvalKeyed u H) (aad text : Slice Std.U8) (last : Std.Array Std.U8 16#usize) :
    polyval.Uhf.hash_segments u aad text last ⦃ out =>
      blk out = Polyval.polyval H (Polyval.padBlocks (bytesOf aad.val) ++
        Polyval.padBlocks (bytesOf text.val) ++ [blk last]) ⦄ := by
  rcases hu with ⟨key, b, rfl, hk, hb⟩ | ⟨hc, hN, p, rfl, hp⟩
  · unfold polyval.Uhf.hash_segments
    simp only
    step with Dispatch.key_new_spec key b hb as ⟨k, hkh⟩
    step with ghash_segments_spec k (blk key) (mulBy_of_keyHolds k _ hkh) aad text last
      as ⟨out, hout⟩
    rw [hout, polyval_eq_ghash, ← hk, PolyvalPmull.padBlocks_bytesOf,
      PolyvalPmull.padBlocks_bytesOf]
  · unfold polyval.Uhf.hash_segments polyval.pmull.hash_segments polyval.pmull.available
    simp only [hc, bind_ok]
    step with massert_spec _ trivial
    apply WP.spec_mono (hash_segments_pmull_spec hN p H hp aad text last)
    intro out hout
    apply PolyvalPmull.bv_inj
    rw [hout, PolyvalPmull.ν_polyval, PolyvalPmull.padBlocks_bytesOf,
      PolyvalPmull.padBlocks_bytesOf]

end AesGcm.SivHash
