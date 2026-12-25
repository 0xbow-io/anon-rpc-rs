import AesGcm.Proofs.Wasm32Gcm
import AesGcm.Proofs.PolyvalPmull

/-!
# The wasm32 block cipher and POLYVAL against FIPS 197 and RFC 8452

`Aes128Enc::new(key)` keeps `KEYEXPANSION(key)` (`enc_new_spec`), and `encrypt` is FIPS 197
equation 5.1 (`encrypt_spec`). `Uhf::<N>::new(h)` keys GHASH with `mulX_GHASH(ByteReverse(H))`
(`polyval_new_spec`), RFC 8452 appendix A, and `hash_padded`, `hash` and `hash_one` return RFC 8452
section 3's `POLYVAL(H, X_1, ..., X_n)` of their blocks, the rest padded with zeros to a whole
block. The GHASH-path proofs are `PolyvalGhash`'s for this extraction's namespace.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Cgo.Wasm32

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey AesGcm.PolyvalSpec
open AesGcm.PolyvalGhash (fromLEBytes_toNat from_le_bytes_val blk_reverse rstep fold_rstep
  padBlocks_split chunksOf_len chunksRest_len as_chunks_spec chunks_blk last_blk key_val)

/-! ## `Aes128Enc` -/

/-- `e` encrypts under the AES-128 key `K`. -/
def EncKeyed (e : wasm32.block.Aes128Enc) (K : Vector UInt8 16) : Prop :=
  AesGcm.Wasm32Gcm.AesHolds e 10 (Aes.keyExpansion 4 10 (toBytes K))

theorem enc_keyBytes_blk (key : Std.Array Std.U8 16#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (blk key) := by
  apply ByteArray.ext
  simp [keyBytes, blk, Std.Array.to_slice]
  rfl

theorem enc_new_spec (key : Std.Array Std.U8 16#usize) :
    wasm32.block.Aes128Enc.new key ⦃ e => EncKeyed e (blk key) ⦄ := by
  unfold wasm32.block.Aes128Enc.new wasm32.aes.Backend.detect
  simp only [lift, bind_ok]
  step with AesGcm.Wasm32Gcm.aes_new_spec (Std.Array.to_slice key) (Or.inl (by simp)) _
    as ⟨c, nk, nr, hp, hc⟩
  have hl : (Std.Array.to_slice key).length = 16 := by simp
  have e : nk = 4 ∧ nr = 10 := by unfold Params at hp; omega
  obtain ⟨rfl, rfl⟩ := e
  unfold EncKeyed
  rw [← enc_keyBytes_blk]
  exact hc

/-- FIPS 197 equation 5.1: `AES(in, K) = CIPHER(in, 10, KEYEXPANSION(K))`. -/
theorem encrypt_spec (e : wasm32.block.Aes128Enc) (K : Vector UInt8 16) (h : EncKeyed e K)
    (octets : Std.Array Std.U8 16#usize) :
    wasm32.block.Aes128Enc.encrypt e octets ⦃ r => blk r = Aes.encrypt Aes.aes128 K (blk octets) ⦄ :=
  AesGcm.Wasm32Gcm.encrypt1_spec e 10 _ h (Or.inl rfl) octets

/-! ## POLYVAL on GHASH -/

/-- `Ghash::new(key)`: `Y_0 = 0^128`. -/
theorem ghash_new_spec (k : wasm32.ghash.Key) :
    wasm32.ghash.Ghash.new k ⦃ g => g.key = k ∧ g.y.val = int (ofInt 0) ⦄ := by
  unfold wasm32.ghash.Ghash.new
  simp [int_ofInt_zero]

/-- `Key::mul` multiplies by `H`. -/
def MulBy (k : wasm32.ghash.Key) (H : Block) : Prop :=
  ∀ (x : Std.U128) (X : Block), x.val = int X → wasm32.ghash.Key.mul k x ⦃ r => r.val = int (mul X H) ⦄

/-- `Ghash::reversed_block(b)`: Algorithm 2's step on `ByteReverse(b)`. -/
theorem reversed_block_spec (g : wasm32.ghash.Ghash) (H Y : Block) (hk : MulBy g.key H)
    (hy : g.y.val = int Y) (b : Std.Array Std.U8 16#usize) :
    wasm32.ghash.Ghash.reversed_block g b ⦃ g' => g'.key = g.key ∧ g'.y.val = int (rstep H Y b) ⦄ := by
  unfold wasm32.ghash.Ghash.reversed_block
  step as ⟨i, hi⟩
  have hiv : i.val = int (rev (blk b)) := by
    rw [← fromLEBytes_toNat b (by simp), ← hi]; rfl
  step as ⟨i1, hi1⟩
  have hx : i1.val = int (Vector.zipWith (· ^^^ ·) Y (rev (blk b))) := by
    rw [hi1, UScalar.val_xor, hy, hiv, int_xor]
  step with hk i1 _ hx as ⟨i2, hi2⟩
  exact hi2

/-- One loop of `ghash_padded` over the blocks of `s` from `i`. -/
theorem blocks_loop_spec (k0 : wasm32.ghash.Key) (H Y0 : Block) (hk : MulBy k0 H)
    (s : Slice (Std.Array Std.U8 16#usize))
    (body : Slice (Std.Array Std.U8 16#usize) → wasm32.ghash.Key → Std.U128 → Std.Usize →
      Result (ControlFlow (wasm32.ghash.Key × Std.U128 × Std.Usize) (wasm32.ghash.Key × Std.U128)))
    (hbody : ∀ k y i, body s k y i = (do
      let i2 := Slice.len s
      if i < i2 then
        let a ← Slice.index_usize s i
        let hasher ← wasm32.ghash.Ghash.reversed_block { key := k, y := y } a
        let i3 ← i + 1#usize
        ok (ControlFlow.cont (hasher.key, hasher.y, i3))
      else ok (ControlFlow.done (k, y))))
    (y : Std.U128) (i : Std.Usize) (hi : i.val ≤ s.length)
    (hy : y.val = int ((s.val.take i.val).foldl (rstep H) Y0)) :
    loop (fun (p : wasm32.ghash.Key × Std.U128 × Std.Usize) => body s p.1 p.2.1 p.2.2) (k0, y, i) ⦃ p =>
      p.1 = k0 ∧ p.2.val = int (s.val.foldl (rstep H) Y0) ⦄ := by
  apply loop.spec_decr_nat (fun (p : wasm32.ghash.Key × Std.U128 × Std.Usize) => s.length - p.2.2.val)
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

theorem loop0_spec (k0 : wasm32.ghash.Key) (H Y0 : Block) (hk : MulBy k0 H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (y : Std.U128)
    (hy : y.val = int Y0) :
    wasm32.polyval.ghash_padded_loop0 lead k0 y 0#usize ⦃ p =>
      p.1 = k0 ∧ p.2.val = int (lead.val.foldl (rstep H) Y0) ⦄ := by
  unfold wasm32.polyval.ghash_padded_loop0
  exact blocks_loop_spec k0 H Y0 hk lead (fun s k y i => wasm32.polyval.ghash_padded_loop0.body s k y i)
    (fun k y i => rfl) y 0#usize (by simp) (by simpa using hy)

theorem loop1_spec (k0 : wasm32.ghash.Key) (H Y0 : Block) (hk : MulBy k0 H)
    (blocks : Slice (Std.Array Std.U8 16#usize)) (y : Std.U128)
    (hy : y.val = int Y0) :
    wasm32.polyval.ghash_padded_loop1 k0 y blocks 0#usize ⦃ p =>
      p.1 = k0 ∧ p.2.val = int (blocks.val.foldl (rstep H) Y0) ⦄ := by
  unfold wasm32.polyval.ghash_padded_loop1
  exact blocks_loop_spec k0 H Y0 hk blocks (fun s k y i => wasm32.polyval.ghash_padded_loop1.body s k y i)
    (fun k y i => rfl) y 0#usize (by simp) (by simpa using hy)

/-- `finish`, then the digest's octets reversed. -/
theorem digest_spec (k : wasm32.ghash.Key) (y : Std.U128) :
    (do
      let digest ← wasm32.ghash.Ghash.finish { key := k, y := y }
      let (s, to_slice_mut_back) ← lift (Std.Array.to_slice_mut digest)
      let s1 ← lift (core.slice.Slice.reverse s)
      ok (to_slice_mut_back s1)) ⦃ out => blk out = rev (ofInt y.val) ⦄ := by
  simp only [wasm32.ghash.Ghash.finish, bind_ok]
  step as ⟨s, back, hs, hback⟩
  simp only [lift, bind_ok, WP.spec_ok]
  rw [hback, blk_reverse (core.num.U128.to_be_bytes y), blk_to_be_bytes]
  rw [Std.Array.from_slice_val _ _ (by simp [core.slice.Slice.reverse, hs])]
  simp [core.slice.Slice.reverse, hs]

/-- `ghash_padded(key, lead, rest)` on a key that multiplies by `H`: `ByteReverse` of GHASH over
the reversed lead blocks and the reversed blocks of `rest` padded with zeros. -/
theorem ghash_padded_spec (k : wasm32.ghash.Key) (H : Block) (hk : MulBy k H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (rest : Slice Std.U8) :
    wasm32.polyval.ghash_padded k lead rest ⦃ out =>
      blk out = rev (ghashBlocks H ((lead.val.map blk ++ padBlocks (u8s rest.val)).map rev)) ⦄ := by
  unfold wasm32.polyval.ghash_padded
  have hul : (u8s rest.val).length = rest.length := by simp [u8s]
  have hbl : (chunksOf 16#usize rest).val.map (fun b => rev (blk b)) =
      ((List.range (rest.length / 16)).map (chunk (u8s rest.val))).map rev := by
    rw [← chunks_blk, List.map_map]
    rfl
  have hpad := padBlocks_split (u8s rest.val)
  rw [hul] at hpad
  step with ghash_new_spec k as ⟨g0, hg0k, hg0y⟩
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

/-- `Uhf::with(h, backend)` keys GHASH with `mulX_GHASH(ByteReverse(H))`, RFC 8452 appendix A. -/
theorem with_spec (N : Std.Usize) (h : Std.Array Std.U8 16#usize) (b : wasm32.ghash.Backend) :
    wasm32.polyval.Uhf.with N h b ⦃ u =>
      ∃ key, u = wasm32.polyval.Form.Ghash key b ∧ blk key = mulX (rev (blk h)) ⦄ := by
  unfold wasm32.polyval.Uhf.with wasm32.polyval.GHASH_REDUCTION
  have hv := from_le_bytes_val h
  have hlt : (core.num.U128.from_le_bytes h).val < 2 ^ 128 := by scalar_tac
  simp only [lift, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  simp only [wasm32.ct_wipe.wipe.Wipe.Blanket.wipe, bind_ok, WP.spec_ok]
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

/-! ## The public POLYVAL theorems -/

/-- `u` computes POLYVAL keyed with `H`: GHASH keyed with `mulX_GHASH(ByteReverse(H))`. -/
def PolyvalKeyed {N : Std.Usize} (u : wasm32.polyval.Uhf N) (H : Vector UInt8 16) : Prop :=
  ∃ key b, u = wasm32.polyval.Form.Ghash key b ∧ blk key = mulX (rev H)

/-- `Uhf::<N>::new(h)`, for `Polyval` (`N = 8`) and `PolyvalBlock` (`N = 2`), keys POLYVAL with
`H = h`. -/
theorem polyval_new_spec (N : Std.Usize) (h : Std.Array Std.U8 16#usize) :
    wasm32.polyval.Uhf.new N h ⦃ u => PolyvalKeyed u (blk h) ⦄ := by
  unfold wasm32.polyval.Uhf.new wasm32.ghash.Backend.detect
  simp only [bind_ok]
  step with with_spec N h _ as ⟨u, key, hu, hk⟩
  exact ⟨key, _, hu, hk⟩

/-- RFC 8452 section 3: `hash_padded(lead, rest)` is `POLYVAL(H, X_1, ..., X_n)` of the lead
blocks and the blocks of `rest` padded with zeros. -/
theorem hash_padded_spec {N : Std.Usize} (u : wasm32.polyval.Uhf N) (H : Vector UInt8 16)
    (hu : PolyvalKeyed u H) (lead : Slice (Std.Array Std.U8 16#usize)) (rest : Slice Std.U8) :
    wasm32.polyval.Uhf.hash_padded u lead rest ⦃ out =>
      blk out = Polyval.polyval H (lead.val.map blk ++ Polyval.padBlocks (bytesOf rest.val)) ⦄ := by
  obtain ⟨key, b, rfl, hk⟩ := hu
  unfold wasm32.polyval.Uhf.hash_padded
  simp only
  step with AesGcm.Wasm32Gcm.key_new_spec key b as ⟨k, hkh⟩
  step with ghash_padded_spec k (blk key) hkh lead rest as ⟨out, hout⟩
  rw [hout, polyval_eq_ghash, ← hk, PolyvalPmull.padBlocks_bytesOf]

/-- RFC 8452 section 3 on `BLOCKS > 0` whole blocks. -/
theorem hash_spec {N BLOCKS : Std.Usize} (u : wasm32.polyval.Uhf N) (H : Vector UInt8 16)
    (hu : PolyvalKeyed u H) (blocks : Std.Array (Std.Array Std.U8 16#usize) BLOCKS)
    (hB : 0 < BLOCKS.val) :
    wasm32.polyval.Uhf.hash u blocks ⦃ out => blk out = Polyval.polyval H (blocks.val.map blk) ⦄ := by
  unfold wasm32.polyval.Uhf.hash
  have hB' : BLOCKS > 0#usize := by scalar_tac
  simp only [massert, hB', ↓reduceIte, lift, bind_ok]
  apply WP.spec_mono (hash_padded_spec u H hu _ _)
  intro out hout
  rw [hout]
  have he : Polyval.padBlocks (bytesOf (Std.Array.empty Std.U8).val) = [] := by
    simp [Polyval.padBlocks, bytesOf, u8s, ByteArray.size, Std.Array.empty]
  rw [show (Std.Array.to_slice blocks).val = blocks.val by simp [Std.Array.to_slice],
    show (Std.Array.to_slice (Std.Array.empty Std.U8)).val = (Std.Array.empty Std.U8).val by
      simp [Std.Array.to_slice],
    he, List.append_nil]

/-- RFC 8452 section 3 on one block: `POLYVAL(H, X_1)`. -/
theorem hash_one_spec {N : Std.Usize} (u : wasm32.polyval.Uhf N) (H : Vector UInt8 16)
    (hu : PolyvalKeyed u H) (block : Std.Array Std.U8 16#usize) :
    wasm32.polyval.Uhf.hash_one u block ⦃ out => blk out = Polyval.polyval H [blk block] ⦄ := by
  unfold wasm32.polyval.Uhf.hash_one core.array.from_ref
  simp only [bind_ok]
  apply WP.spec_mono (hash_spec u H hu _ (by simp))
  intro out hout
  rw [hout]
  rfl

end AesGcm.Cgo.Wasm32
