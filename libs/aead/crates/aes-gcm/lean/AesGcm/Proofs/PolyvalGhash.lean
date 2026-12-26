import AesGcm.Proofs.PolyvalSpec
import AesGcm.Proofs.Dispatch
import AesGcm.Proofs.CtrXor

/-!
# POLYVAL on the GHASH backends against RFC 8452

`src/polyval.rs` computes POLYVAL with GHASH the way RFC 8452's appendix A does. `Uhf::with` keys
GHASH with `mulX_GHASH(ByteReverse(H))`: `u128::from_le_bytes(h)` is the GHASH integer of the
reversed key, and the shift with the conditional `0xe1 << 120` is SP 800-38D's `V · x`
(`with_key`). `Ghash::reversed_block` runs Algorithm 2's step on the reversed block, since
`u128::from_le_bytes(b)` is the GHASH integer of `ByteReverse(b)` (`from_le_bytes_val`).
`ghash_padded` absorbs the lead blocks, the whole blocks of the rest and the rest's last partial
block padded with zeros, and byte-reverses the digest (`ghash_padded_spec`), which by
`PolyvalSpec.polyval_eq_ghash` is RFC 8452 section 3's POLYVAL of those blocks
(`ghash_padded_polyval`).

The proofs need only that `Key::mul` multiplies by the key (`MulBy`), which both GHASH backends
satisfy (`mulBy_of_keyHolds`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.PolyvalGhash

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.PolyvalSpec

/-! ## Octets -/

theorem fromLEBytes_toNat (a : Std.Array Std.U8 16#usize) (h : 8 * (a.val.map U8.bv).length = 128) :
    ((BitVec.fromLEBytes (a.val.map U8.bv)).cast h).toNat = int (rev (blk a)) := by
  have hl : a.val.length = 16 := by simp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BitVec.toNat_cast, ← BitVec.getElem!_eq_testBit_toNat, BitVec.fromLEBytes_getElem!]
  by_cases hj : j < 128
  · have hd := int_digit (rev (blk a)) (15 - j / 8) (by omega)
    rw [show 15 - (15 - j / 8) = j / 8 by omega] at hd
    rw [testBit_eq_digit (int _) j, hd]
    simp only [rev, Vector.getElem_reverse]
    rw [blk_getElem _ _ (by omega)]
    rw [List.getElem!_eq_getElem?_getD]
    simp only [List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some, show 16 - 1 - (15 - j / 8) = j / 8 by omega]
    rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (int_lt _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp

/-- `u128::from_le_bytes(b)` is the GHASH integer of `ByteReverse(b)`. -/
theorem from_le_bytes_val (a : Std.Array Std.U8 16#usize) :
    (core.num.U128.from_le_bytes a).val = int (rev (blk a)) :=
  fromLEBytes_toNat a (by simp)

/-- An array holding another's octets in reverse order is its `ByteReverse`. -/
theorem blk_reverse (a b : Std.Array Std.U8 16#usize) (h : b.val = a.val.reverse) :
    blk b = rev (blk a) := by
  apply Vector.ext
  intro k hk
  have hl : a.val.length = 16 := by simp
  rw [blk_getElem _ _ hk]
  simp only [rev, Vector.getElem_reverse]
  rw [blk_getElem _ _ (by omega)]
  congr 1
  simp only [h, List.getElem_reverse, hl]

/-! ## Multiplying by the key -/

/-- `Key::mul` multiplies by `H`. -/
def MulBy (k : ghash.Key) (H : Block) : Prop :=
  ∀ (x : Std.U128) (X : Block), x.val = int X → ghash.Key.mul k x ⦃ r => r.val = int (mul X H) ⦄

theorem mulBy_of_keyHolds (k : ghash.Key) (H : Block) (hk : Dispatch.KeyHolds k H) : MulBy k H := by
  rcases hk with hk | ⟨hcpu, ps, rfl, hp⟩
  · exact fun x X hx => key_mul_spec k H hk x X hx
  · intro x X hx
    have h0 : (ps.val[0]!).val = int H := by
      have := hp 0 (by norm_num)
      rw [zero_add, pow_one] at this
      exact φ_inj (by scalar_tac) (int_lt H) this
    unfold ghash.Key.mul
    simp only
    step as ⟨i, hi⟩
    unfold ghash.pmull.clmul ghash.pmull.available
    simp only [hcpu, bind_ok, massert, ↓reduceIte]
    step with ClmulSoft.clmul_pmull_spec x i as ⟨high, low, hh, hl⟩
    have hiv : i.val = int H := by
      rw [hi, ← h0]
      simp [getElem!_pos]
    step with reduce_mul X H high low (by rw [hh, hl, hx, hiv]; exact Nat.div_add_mod' _ _) as ⟨z, hz⟩
    exact hz

/-! ## The running hash on reversed blocks -/

/-- Algorithm 2's step on `ByteReverse(b)`. -/
def rstep (H : Block) (Y : Block) (b : Std.Array Std.U8 16#usize) : Block := gstep H Y (rev (blk b))

/-- `Ghash::reversed_block(b)`: Algorithm 2's step on `ByteReverse(b)`. -/
theorem reversed_block_spec (g : ghash.Ghash) (H Y : Block) (hk : MulBy g.key H)
    (hy : g.y.val = int Y) (b : Std.Array Std.U8 16#usize) :
    ghash.Ghash.reversed_block g b ⦃ g' => g'.key = g.key ∧ g'.y.val = int (rstep H Y b) ⦄ := by
  unfold ghash.Ghash.reversed_block
  step as ⟨i, hi⟩
  have hiv : i.val = int (rev (blk b)) := by
    rw [← fromLEBytes_toNat b (by simp), ← hi]; rfl
  step as ⟨i1, hi1⟩
  have hx : i1.val = int (Vector.zipWith (· ^^^ ·) Y (rev (blk b))) := by
    rw [hi1, UScalar.val_xor, hy, hiv, int_xor]
  step with hk i1 _ hx as ⟨i2, hi2⟩
  exact hi2

/-- One loop of `ghash_padded` over the blocks of `s` from `i`. -/
theorem blocks_loop_spec (k0 : ghash.Key) (H Y0 : Block) (hk : MulBy k0 H)
    (s : Slice (Std.Array Std.U8 16#usize))
    (body : Slice (Std.Array Std.U8 16#usize) → ghash.Key → Std.U128 → Std.Usize →
      Result (ControlFlow (ghash.Key × Std.U128 × Std.Usize) (ghash.Key × Std.U128)))
    (hbody : ∀ k y i, body s k y i = (do
      let i2 := Slice.len s
      if i < i2 then
        let a ← Slice.index_usize s i
        let hasher ← ghash.Ghash.reversed_block { key := k, y := y } a
        let i3 ← i + 1#usize
        ok (ControlFlow.cont (hasher.key, hasher.y, i3))
      else ok (ControlFlow.done (k, y))))
    (y : Std.U128) (i : Std.Usize) (hi : i.val ≤ s.length)
    (hy : y.val = int ((s.val.take i.val).foldl (rstep H) Y0)) :
    loop (fun (p : ghash.Key × Std.U128 × Std.Usize) => body s p.1 p.2.1 p.2.2) (k0, y, i) ⦃ p =>
      p.1 = k0 ∧ p.2.val = int (s.val.foldl (rstep H) Y0) ⦄ := by
  apply loop.spec_decr_nat (fun (p : ghash.Key × Std.U128 × Std.Usize) => s.length - p.2.2.val)
    (fun p => p.1 = k0 ∧ p.2.2.val ≤ s.length ∧
      p.2.1.val = int ((s.val.take p.2.2.val).foldl (rstep H) Y0))
  · rintro ⟨k, yy, j⟩ ⟨hk0, hj, hyy⟩
    simp only at hk0 hj hyy ⊢
    subst k
    rw [hbody]
    simp only [Slice.len]
    split
    · rename_i hlt
      have hlt' : j.val < s.length := by scalar_tac
      step as ⟨a, ha⟩
      step with reversed_block_spec { key := k0, y := yy } H _ hk hyy a as ⟨g, hgk, hgy⟩
      step as ⟨j1, hj1⟩
      refine ⟨hgk, by scalar_tac, ?_, by scalar_tac⟩
      rw [hgy, hj1, List.take_add_one, List.foldl_append,
        List.getElem?_eq_getElem (show j.val < s.val.length from hlt'), ha]
      simp only [Option.toList, List.foldl_cons, List.foldl_nil]
    · rename_i hge
      have hj' : j.val = s.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨trivial, ?_⟩
      rw [hyy, hj', List.take_of_length_le (le_refl _)]
  · exact ⟨rfl, hi, hy⟩

theorem loop0_spec (k0 : ghash.Key) (H Y0 : Block) (hk : MulBy k0 H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (y : Std.U128)
    (hy : y.val = int Y0) :
    polyval.ghash_padded_loop0 lead k0 y 0#usize ⦃ p =>
      p.1 = k0 ∧ p.2.val = int (lead.val.foldl (rstep H) Y0) ⦄ := by
  unfold polyval.ghash_padded_loop0
  exact blocks_loop_spec k0 H Y0 hk lead (fun s k y i => polyval.ghash_padded_loop0.body s k y i)
    (fun k y i => rfl) y 0#usize (by simp) (by simpa using hy)

theorem loop1_spec (k0 : ghash.Key) (H Y0 : Block) (hk : MulBy k0 H)
    (blocks : Slice (Std.Array Std.U8 16#usize)) (y : Std.U128)
    (hy : y.val = int Y0) :
    polyval.ghash_padded_loop1 k0 y blocks 0#usize ⦃ p =>
      p.1 = k0 ∧ p.2.val = int (blocks.val.foldl (rstep H) Y0) ⦄ := by
  unfold polyval.ghash_padded_loop1
  exact blocks_loop_spec k0 H Y0 hk blocks (fun s k y i => polyval.ghash_padded_loop1.body s k y i)
    (fun k y i => rfl) y 0#usize (by simp) (by simpa using hy)

/-! ## Padding the rest -/

theorem padBlocks_split (l : List UInt8) :
    padBlocks l = (List.range (l.length / 16)).map (chunk l) ++
      (if l.length % 16 = 0 then [] else [chunk l (l.length / 16)]) := by
  unfold padBlocks
  split
  · rename_i h
    rw [show (l.length + 15) / 16 = l.length / 16 by omega, List.append_nil]
  · rename_i h
    rw [show (l.length + 15) / 16 = l.length / 16 + 1 by omega, List.range_succ, List.map_append]
    rfl

theorem chunksOf_len (rest : Slice Std.U8) :
    (chunksOf 16#usize rest).val.length = rest.length / 16 :=
  CtrXor.chunksOf_val_length 16#usize rest

theorem chunksRest_len (rest : Slice Std.U8) :
    (chunksRest 16#usize rest).val.length = rest.length % 16 := by
  simp only [chunksRest, Slice.from_val, List.length_drop]
  show rest.val.length - rest.val.length / 16 * 16 = rest.val.length % 16
  omega

theorem as_chunks_spec (rest : Slice Std.U8) :
    core.slice.Slice.as_chunks 16#usize rest ⦃ p =>
      p.1 = chunksOf 16#usize rest ∧ p.2 = chunksRest 16#usize rest ⦄ := by
  unfold core.slice.Slice.as_chunks
  simp

theorem chunks_blk (rest : Slice Std.U8) :
    (chunksOf 16#usize rest).val.map blk =
      (List.range (rest.length / 16)).map (chunk (u8s rest.val)) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, List.length_range, chunksOf_len]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < rest.length / 16 := by rw [List.length_map, chunksOf_len] at h1; exact h1
    have hrl : i * 16 + 16 ≤ rest.val.length := by
      have : rest.val.length = rest.length := rfl
      omega
    apply blk_eq_chunk
    intro j hj
    have := CtrXor.chunksOf_getElem! 16#usize rest i j hi (by simpa using hj)
    rw [getElem!_pos _ i (by rw [chunksOf_len]; exact hi)] at this
    rw [show 16 * i + j = i * 16 + j by ring, getD_u8s _ _ (by omega)]
    rw [← getElem!_pos _ j (by simp; omega), this]
    rw [getElem!_pos _ _ (by simp only [show (16#usize).val = 16 from rfl]; omega)]
    rfl

/-- The last partial block, copied over sixteen zeros. -/
theorem last_blk (rest : Slice Std.U8) (last : Std.Array Std.U8 16#usize)
    (h : last.val = (List.replicate 16 0#u8).setSlice! 0 (chunksRest 16#usize rest).val) :
    blk last = chunk (u8s rest.val) (rest.length / 16) := by
  have hrl : rest.val.length = rest.length := rfl
  have hpl := chunksRest_len rest
  apply blk_eq_chunk
  intro j hj
  rw [← getElem!_pos last.val j (by simp; omega), h]
  by_cases hjp : j < rest.length % 16
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hpl]; omega, by simp; omega⟩,
      Nat.sub_zero, getD_u8s _ _ (by omega)]
    congr 1
    rw [getElem!_pos _ j (by rw [hpl]; omega)]
    simp only [chunksRest, Slice.from_val, List.getElem_drop]
    congr 1
    show rest.val.length / 16 * 16 + j = 16 * (rest.length / 16) + j
    rw [hrl]
    ring
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [hpl]; omega),
      getD_u8s_ge _ _ (by omega)]
    rw [getElem!_pos _ j (by simp; omega), List.getElem_replicate]
    rfl

/-- `finish`, then the digest's octets reversed. -/
theorem digest_spec (k : ghash.Key) (y : Std.U128) :
    (do
      let digest ← ghash.Ghash.finish { key := k, y := y }
      let (s, to_slice_mut_back) ← lift (Std.Array.to_slice_mut digest)
      let s1 ← lift (core.slice.Slice.reverse s)
      ok (to_slice_mut_back s1)) ⦃ out => blk out = rev (ofInt y.val) ⦄ := by
  simp only [ghash.Ghash.finish, bind_ok]
  step as ⟨s, back, hs, hback⟩
  simp only [lift, bind_ok, WP.spec_ok]
  rw [hback, blk_reverse (core.num.U128.to_be_bytes y), blk_to_be_bytes]
  rw [Std.Array.from_slice_val _ _ (by simp [core.slice.Slice.reverse, hs])]
  simp [core.slice.Slice.reverse, hs]

/-! ## The key -/

/-- The shift with the conditional `0xe1 << 120` of `Uhf::with` is SP 800-38D's `V · x`. -/
theorem key_val (v : Nat) :
    (v >>> 1) ^^^ ((2 ^ 128 - v % 2) % 2 ^ 128 &&& 0xe1 * 2 ^ 120) =
      if v % 2 = 0 then v >>> 1 else (v >>> 1) ^^^ Gcm.R := by
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · simp [h]
  · simp only [h, show (2 ^ 128 - 1) % 2 ^ 128 = 2 ^ 128 - 1 from rfl, one_ne_zero, ↓reduceIte]
    congr 1

/-- `Uhf::with(h, backend)` keys GHASH with `mulX_GHASH(ByteReverse(H))`, RFC 8452 appendix A. -/
theorem with_spec (N : Std.Usize) (h : Std.Array Std.U8 16#usize) (b : ghash.Backend) :
    polyval.Uhf.with N h b ⦃ u =>
      ∃ key, u = polyval.Form.Ghash key b ∧ blk key = mulX (rev (blk h)) ⦄ := by
  unfold polyval.Uhf.with polyval.GHASH_REDUCTION
  have hv := from_le_bytes_val h
  have hlt : (core.num.U128.from_le_bytes h).val < 2 ^ 128 := by scalar_tac
  simp only [lift, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  simp only [ct_wipe.wipe.Wipe.Blanket.wipe, bind_ok, WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [blk_to_be_bytes, mulX, ← hv]
  congr 1
  rw [← key_val]
  simp only [UScalar.val_xor, UScalar.val_and, hi1, hi2, core.num.U128.wrapping_sub_val_eq,
    Nat.shiftRight_eq_div_pow]
  have e0 : ((0#u128 : Std.U128) : Nat) = 0 := rfl
  have e1 : ((1#u128 : Std.U128) : Nat) = 1 := rfl
  have e2 : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have e3 : (225 <<< 120 % U128.size : Nat) = 0xe1 * 2 ^ 120 := by
    norm_num [U128.size, U128.numBits, Nat.shiftLeft_eq]
  rw [e0, e1, e2, e3, Nat.and_one_is_mod, zero_add]

/-! ## `ghash_padded` -/

theorem fold_rstep (H Y : Block) (l : List (Std.Array Std.U8 16#usize)) :
    l.foldl (rstep H) Y = (l.map (fun b => rev (blk b))).foldl (gstep H) Y := by
  rw [List.foldl_map]
  rfl

/-- `ghash_padded(key, lead, rest)` on a key that multiplies by `H`: `ByteReverse` of GHASH over
the reversed lead blocks and the reversed blocks of `rest` padded with zeros. -/
theorem ghash_padded_spec (k : ghash.Key) (H : Block) (hk : MulBy k H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (rest : Slice Std.U8) :
    polyval.ghash_padded k lead rest ⦃ out =>
      blk out = rev (ghashBlocks H ((lead.val.map blk ++ padBlocks (u8s rest.val)).map rev)) ⦄ := by
  unfold polyval.ghash_padded
  have hul : (u8s rest.val).length = rest.length := by simp [u8s]
  have hbl : (chunksOf 16#usize rest).val.map (fun b => rev (blk b)) =
      ((List.range (rest.length / 16)).map (chunk (u8s rest.val))).map rev := by
    rw [← chunks_blk, List.map_map]
    rfl
  have hpad := padBlocks_split (u8s rest.val)
  rw [hul] at hpad
  step with GhashHash.new_spec k as ⟨g0, hg0k, hg0y⟩
  have hk0 : MulBy g0.key H := hg0k ▸ hk
  step with loop0_spec g0.key H (ofInt 0) hk0 lead g0.y hg0y as ⟨k1, y1, hk1, hp0y⟩
  step with as_chunks_spec rest as ⟨blocks, part, hb, hp⟩
  subst hb hp hk1
  step with loop1_spec g0.key H _ hk0 (chunksOf 16#usize rest) y1 hp0y as ⟨k2, y2, hk2, hp1y⟩
  subst hk2
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i hemp
    have hz : rest.length % 16 = 0 := by
      rw [← chunksRest_len]
      simpa [Slice.length] using hemp
    simp only [bind_ok]
    apply WP.spec_mono (digest_spec g0.key y2)
    intro out hout
    rw [hout, hp1y, ofInt_int, fold_rstep, fold_rstep, ← List.foldl_append, ghashBlocks_eq, hpad,
      hz]
    simp only [↓reduceIte, List.append_nil, List.map_append, List.map_map]
    rw [hbl]
    simp [List.map_map, Function.comp_def]
  · rename_i hne
    have hz : rest.length % 16 ≠ 0 := by
      intro h0
      apply hne
      have : (chunksRest 16#usize rest).val.length = 0 := by rw [chunksRest_len, h0]
      simpa [Slice.length] using this
    have hpl : (Slice.len (chunksRest 16#usize rest)).val ≤ 16 := by
      simp only [Slice.len_val]
      show (chunksRest 16#usize rest).val.length ≤ 16
      rw [chunksRest_len]; omega
    step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := Slice.len (chunksRest 16#usize rest) } hpl as ⟨sb, hs, hsl, hback⟩
    obtain ⟨s, back⟩ := sb
    try simp only at hs hsl hback ⊢
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
      (chunksRest 16#usize rest) (by rw [hsl]; simp) as ⟨s1, hs1⟩
    have hlast : blk (back s1) = chunk (u8s rest.val) (rest.length / 16) := by
      apply last_blk rest (back s1)
      rw [hback, hs1]
      rfl
    step with reversed_block_spec { key := g0.key, y := y2 } H _ hk0 hp1y (back s1) as ⟨g, hgk, hgy⟩
    step
    try simp only at hgk
    apply WP.spec_mono (digest_spec g0.key g.y)
    intro out hout
    rw [hout, hgy, ofInt_int, rstep, hlast, fold_rstep, fold_rstep, ghashBlocks_eq, hpad]
    simp only [hz, ↓reduceIte, List.map_append, List.map_map, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.map_cons, List.map_nil]
    rw [hbl]
    simp [List.map_map, Function.comp_def]

end AesGcm.PolyvalGhash
