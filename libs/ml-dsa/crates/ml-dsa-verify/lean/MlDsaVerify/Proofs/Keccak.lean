/-
keccak-kmac's sponges as the sampling and hashing proofs use them, as corollaries of that crate's
own proofs (libs/keccak/lean/kmac). `Keccak.SpongeBytes.shake128_hash` and `stream_eq` make byte
`k` of SHAKE128 and SHAKE256 byte `k` of the sponge's output stream (`strm`, which is
`keccak_kmac.Multi.stream` with SHAKE's domain byte), and `keccak_kmac.Multi`'s
`squeeze_block_spec`, `x2_absorb_final_spec`, `x4_absorb_final_spec`, `x2_squeeze_blocks_spec`
and `x4_squeeze_blocks_spec` read that stream off the extracted single-, two- and four-state
sponges.
-/
import MlDsaVerify.Proofs.Encode
import KeccakKmac.Proofs.Multi
import MlDsa.Spec.Hash

open Aeneas Aeneas.Std Result
open MlDsa.Spec

namespace MlDsaVerify

theorem bytesOf_b8 (l : List Std.U8) : bytesOf l = l.map keccak_kmac.Sponge.b8 := by
  apply List.map_congr_left
  intro x _
  apply UInt8.toNat_inj.mp
  have hx : x.val < 256 := by scalar_tac
  simp only [keccak_kmac.Sponge.b8, UInt8.toNat_ofBitVec, UScalar.bv_toNat]
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx]

/-- The state keccak-kmac's sponge of rate `R` and domain byte `0x1f` (SHAKE) squeezes over `M`:
`M` absorbed, padded and permuted. -/
def padS (R : Nat) (M : List Std.U8) : Keccak.Lanes.Lanes :=
  keccak_kmac.Multi.padded R 0x1f (M.map keccak_kmac.Sponge.b8)

/-- Byte `k` of that sponge's output stream. -/
def strm (R : Nat) (M : List Std.U8) (k : Nat) : Nat :=
  (keccak_kmac.Multi.stream R 0x1f (M.map keccak_kmac.Sponge.b8) k).toNat

/-- The one-shot XOF `f` gives, for every output length `L`, `L` bytes, byte `k` being `g k`. -/
def XofIs (f : Bytes → Nat → Bytes) (B : Bytes) (g : Nat → Nat) : Prop :=
  ∀ L, (f B L).length = L ∧ ∀ k < L, ((f B L)[k]!).toNat = g k

theorem toByteArray_toList (B : Bytes) : (toByteArray B).data.toList = B := rfl

theorem stream_xof (R : Nat) (hR : 0 < R) (M : List Std.U8) (f : Bytes → Nat → Bytes)
    (hf : ∀ B L, f B L = Keccak.SpongeBytes.hash R 0x1f B L) : XofIs f (bytesOf M) (strm R M) := by
  intro L
  rw [hf, keccak_kmac.Sponge.stream_eq R hR, bytesOf_b8]
  refine ⟨by simp, fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simpa using hk), List.getElem_ofFn]
  rfl

/-- FIPS 202's SHAKE128 of `M` is keccak-kmac's rate-168 output stream. -/
theorem shake128_xof (M : List Std.U8) : XofIs SHAKE128 (bytesOf M) (strm 168 M) :=
  stream_xof 168 (by decide) M SHAKE128 fun B L => by
    rw [SHAKE128, Keccak.SpongeBytes.shake128_hash, toByteArray_toList]

/-- FIPS 202's SHAKE256 of `M` is keccak-kmac's rate-136 output stream. -/
theorem shake256_xof (M : List Std.U8) : XofIs SHAKE256 (bytesOf M) (strm 136 M) :=
  stream_xof 136 (by decide) M SHAKE256 fun B L => by
    rw [SHAKE256, Keccak.SpongeBytes.shake256_hash, toByteArray_toList]

/-- An incremental XOF context whose computed prefix is bytes of `g`. -/
def StreamOK (ctx : XofCtx) (g : Nat → Nat) : Prop :=
  ∀ k < ctx.stream.size, (ctx.stream[k]!).toNat = g k

theorem extract_toList_get! (a : Array UInt8) (s e t : Nat) (he : e ≤ a.size) (ht : t < e - s) :
    (a.extract s e).toList[t]! = a[s + t]! := by
  rw [getElem!_pos _ t (by simp; omega), getElem!_pos a (s + t) (by omega)]
  simp

theorem toArray_get! (l : List UInt8) (k : Nat) (hk : k < l.length) : l.toArray[k]! = l[k]! := by
  rw [getElem!_pos _ k (by simpa using hk), getElem!_pos l k hk]
  simp

/-- SP 800-185's Squeeze on a context over `g`: the next `ℓ` bytes of `g`. -/
theorem xof_squeeze (X : Xof) (ctx : XofCtx) (g : Nat → Nat) (hX : XofIs X.f ctx.input g)
    (hs : StreamOK ctx g) (ℓ : Nat) :
    (X.Squeeze ctx ℓ).1.input = ctx.input ∧ (X.Squeeze ctx ℓ).1.pos = ctx.pos + ℓ ∧
      StreamOK (X.Squeeze ctx ℓ).1 g ∧ (X.Squeeze ctx ℓ).2.length = ℓ ∧
      ∀ t < ℓ, ((X.Squeeze ctx ℓ).2[t]!).toNat = g (ctx.pos + t) := by
  unfold Xof.Squeeze
  by_cases hn : ctx.pos + ℓ ≤ ctx.stream.size
  · simp only [hn, ite_true]
    refine ⟨trivial, trivial, hs, by simp; omega, fun t ht => ?_⟩
    rw [extract_toList_get! _ _ _ _ hn (by omega)]
    exact hs _ (by omega)
  · simp only [hn, ite_false]
    obtain ⟨h1, h2⟩ := hX (max (ctx.pos + ℓ) (max (2 * ctx.stream.size) X.ahead))
    have hL : ctx.pos + ℓ ≤ max (ctx.pos + ℓ) (max (2 * ctx.stream.size) X.ahead) :=
      Nat.le_max_left _ _
    refine ⟨trivial, trivial, fun k hk => ?_, by simp [h1]; omega, fun t ht => ?_⟩
    · simp only [List.size_toArray, h1] at hk
      rw [toArray_get! _ _ (by rw [h1]; exact hk)]
      exact h2 k hk
    · rw [extract_toList_get! _ _ _ _ (by simp only [List.size_toArray, h1]; omega) (by omega),
        toArray_get! _ _ (by rw [h1]; omega)]
      exact h2 _ (by omega)

/-! ## Blocks of the extracted sponges -/

theorem b8_toNat (x : Std.U8) : (keccak_kmac.Sponge.b8 x).toNat = x.val := by
  simp only [keccak_kmac.Sponge.b8, UInt8.toNat_ofBitVec, UScalar.bv_toNat]

/-- A SHAKE128 reader over `M` that has read `r` whole blocks. -/
def ReaderAt (M : List Std.U8) (r : Nat) (s : keccak_kmac.sponge.Squeezing 168#usize) : Prop :=
  keccak_kmac.Sponge.Squeezed s (padS 168 M) (168 * r)

/-- `Squeezing::squeeze_block` reads the reader's next block of SHAKE128 output
(`keccak_kmac.Multi.squeeze_block_spec` at rate 168). -/
theorem squeeze_block_spec (M : List Std.U8) (r : Nat) (s : keccak_kmac.sponge.Squeezing 168#usize)
    (hs : ReaderAt M r s) (block : Array Std.U8 168#usize) :
    keccak_kmac.sponge.Squeezing.squeeze_block s block ⦃ p =>
      ReaderAt M (r + 1) p.1 ∧ ∀ i < 168, (p.2.val[i]!).val = strm 168 M (168 * r + i) ⦄ := by
  obtain ⟨q', out', e, hq, hb⟩ :=
    keccak_kmac.Multi.squeeze_block_spec (R := 168#usize) (by decide) (by decide) s _ r hs block
  rw [e, WP.spec_ok]
  exact ⟨hq, fun i hi => by rw [← b8_toNat, hb i hi]; rfl⟩

/-- `fips202::Shake128`'s `new`, `update` and `finalize` over `data` give a reader at block 0. -/
theorem shake128_start (data : Slice Std.U8) :
    ∃ a a1 q, keccak_kmac.fips202.Shake128.new = ok a ∧
      keccak_kmac.fips202.Shake128.update a data = ok a1 ∧
      keccak_kmac.fips202.Shake128.finalize a1 = ok q ∧ ReaderAt data.val 0 q := by
  obtain ⟨a, ha, hA⟩ := keccak_kmac.Sponge.new_spec 168#usize (by decide)
    (keccak_kmac.Sponge.rate_valid _ (by decide) (by decide) (by decide))
  obtain ⟨a1, ha1, hA1⟩ := keccak_kmac.Sponge.absorb_api a [] data (by decide) hA
  obtain ⟨q, hq, hQ⟩ := keccak_kmac.Sponge.finalize_api a1 _ keccak_kmac.sponge.Domain.SHAKE
    (by decide) hA1
  refine ⟨a, a1, q, ?_, ?_, ?_, ?_⟩
  · simp only [keccak_kmac.fips202.Shake128.new, ha, bind_ok]
  · simp only [keccak_kmac.fips202.Shake128.update, ha1, bind_ok]
  · simp only [keccak_kmac.fips202.Shake128.finalize, hq]
  · rw [ReaderAt, Nat.mul_zero, padS, keccak_kmac.Multi.padded, ← keccak_kmac.Sponge.b8_shake,
      List.nil_append] at *
    exact hQ

/-- A lane of keccak-kmac's two- and four-state sponges over `M`, before its permutation for
block `r`. -/
def PendingAt (M : List Std.U8) (r : Nat) (a : Array Std.U64 25#usize) : Prop :=
  keccak_kmac.Multi.Pending 168 0x1f (M.map keccak_kmac.Sponge.b8) r a

/-- `SpongeX4::absorb_final` over four short inputs: four lanes before block 0
(`keccak_kmac.Multi.x4_absorb_final_spec` at rate 168 with SHAKE's domain). -/
theorem x4_absorb_spec (a b c d : Slice Std.U8) (ha : a.val.length < 168) (hb : b.val.length < 168)
    (hc : c.val.length < 168) (hd : d.val.length < 168) :
    ∃ s : keccak_kmac.x4.SpongeX4 168#usize,
      keccak_kmac.x4.SpongeX4.absorb_final 168#usize (Array.make 4#usize [a, b, c, d])
        keccak_kmac.sponge.Domain.SHAKE = ok s ∧
      PendingAt a.val 0 (s.states.val[0]!) ∧ PendingAt b.val 0 (s.states.val[1]!) ∧
      PendingAt c.val 0 (s.states.val[2]!) ∧ PendingAt d.val 0 (s.states.val[3]!) := by
  obtain ⟨s, e, h⟩ := keccak_kmac.Multi.x4_absorb_final_spec 168#usize a b c d
    keccak_kmac.sponge.Domain.SHAKE (by decide) ha hb hc hd
  rw [keccak_kmac.Sponge.b8_shake] at h
  exact ⟨s, e, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

/-- `SpongeX2::absorb_final` over two short inputs: two lanes before block 0
(`keccak_kmac.Multi.x2_absorb_final_spec` at rate 168 with SHAKE's domain). -/
theorem x2_absorb_spec (a b : Slice Std.U8) (ha : a.val.length < 168) (hb : b.val.length < 168) :
    ∃ s : keccak_kmac.x2.SpongeX2 168#usize,
      keccak_kmac.x2.SpongeX2.absorb_final 168#usize (Array.make 2#usize [a, b])
        keccak_kmac.sponge.Domain.SHAKE = ok s ∧ PendingAt a.val 0 s.a ∧ PendingAt b.val 0 s.b := by
  obtain ⟨s, e, h0, h1⟩ := keccak_kmac.Multi.x2_absorb_final_spec 168#usize a b
    keccak_kmac.sponge.Domain.SHAKE (by decide) ha hb
  rw [keccak_kmac.Sponge.b8_shake] at h0 h1
  exact ⟨s, e, h0, h1⟩

/-- `SpongeX2::squeeze_blocks` permutes both lanes and reads block `r` of each
(`keccak_kmac.Multi.x2_squeeze_blocks_spec` at rate 168). -/
theorem x2_squeeze_spec (Ma Mb : List Std.U8) (r : Nat) (s : keccak_kmac.x2.SpongeX2 168#usize)
    (ha : PendingAt Ma r s.a) (hb : PendingAt Mb r s.b) (oa ob : Array Std.U8 168#usize) :
    keccak_kmac.x2.SpongeX2.squeeze_blocks s oa ob ⦃ p =>
      PendingAt Ma (r + 1) p.1.a ∧ PendingAt Mb (r + 1) p.1.b ∧
      (∀ i < 168, (p.2.1.val[i]!).val = strm 168 Ma (168 * r + i)) ∧
      (∀ i < 168, (p.2.2.val[i]!).val = strm 168 Mb (168 * r + i)) ⦄ := by
  obtain ⟨s', oa', ob', e, pa, pb, ba, bb⟩ :=
    keccak_kmac.Multi.x2_squeeze_blocks_spec 168#usize (by decide) 0x1f _ _ r s ha hb oa ob
  rw [e, WP.spec_ok]
  exact ⟨pa, pb, fun i hi => by rw [← b8_toNat, ba i hi]; rfl,
    fun i hi => by rw [← b8_toNat, bb i hi]; rfl⟩

/-- `SpongeX4::squeeze_blocks` permutes the four lanes and reads block `r` of each
(`keccak_kmac.Multi.x4_squeeze_blocks_spec` at rate 168). -/
theorem x4_squeeze_spec (Ms : Nat → List Std.U8) (r : Nat) (s : keccak_kmac.x4.SpongeX4 168#usize)
    (hs : ∀ l < 4, PendingAt (Ms l) r (s.states.val[l]!))
    (out : Array (Array Std.U8 168#usize) 4#usize) :
    keccak_kmac.x4.SpongeX4.squeeze_blocks s out ⦃ p =>
      (∀ l < 4, PendingAt (Ms l) (r + 1) (p.1.states.val[l]!)) ∧
      ∀ l < 4, ∀ i < 168, ((p.2.val[l]!).val[i]!).val = strm 168 (Ms l) (168 * r + i) ⦄ := by
  obtain ⟨s', out', e, ps, bs⟩ := keccak_kmac.Multi.x4_squeeze_blocks_spec 168#usize (by decide)
    0x1f (fun l => (Ms l).map keccak_kmac.Sponge.b8) r s hs out
  rw [e, WP.spec_ok]
  exact ⟨ps, fun l hl i hi => by rw [← b8_toNat, bs l hl i hi]; rfl⟩

/-! ## SHAKE256 readers -/

/-- A SHAKE256 reader over `M` that has read `r` whole blocks. -/
def Reader136 (M : List Std.U8) (r : Nat) (s : keccak_kmac.sponge.Squeezing 136#usize) : Prop :=
  keccak_kmac.Sponge.Squeezed s (padS 136 M) (136 * r)

/-- `Squeezing::squeeze_block` reads the reader's next block of SHAKE256 output
(`keccak_kmac.Multi.squeeze_block_spec` at rate 136). -/
theorem squeeze_block136_spec (M : List Std.U8) (r : Nat)
    (s : keccak_kmac.sponge.Squeezing 136#usize)
    (hs : Reader136 M r s) (block : Array Std.U8 136#usize) :
    keccak_kmac.sponge.Squeezing.squeeze_block s block ⦃ p =>
      Reader136 M (r + 1) p.1 ∧ ∀ i < 136, (p.2.val[i]!).val = strm 136 M (136 * r + i) ⦄ := by
  obtain ⟨q', out', e, hq, hb⟩ :=
    keccak_kmac.Multi.squeeze_block_spec (R := 136#usize) (by decide) (by decide) s _ r hs block
  rw [e, WP.spec_ok]
  exact ⟨hq, fun i hi => by rw [← b8_toNat, hb i hi]; rfl⟩

/-- `fips202::Shake256`'s `new`, `update` and `finalize` over `data` give a reader at block 0. -/
theorem shake256_start (data : Slice Std.U8) :
    ∃ a a1 q, keccak_kmac.fips202.Shake256.new = ok a ∧
      keccak_kmac.fips202.Shake256.update a data = ok a1 ∧
      keccak_kmac.fips202.Shake256.finalize a1 = ok q ∧ Reader136 data.val 0 q := by
  obtain ⟨a, ha, hA⟩ := keccak_kmac.Sponge.new_spec 136#usize (by decide)
    (keccak_kmac.Sponge.rate_valid _ (by decide) (by decide) (by decide))
  obtain ⟨a1, ha1, hA1⟩ := keccak_kmac.Sponge.absorb_api a [] data (by decide) hA
  obtain ⟨q, hq, hQ⟩ := keccak_kmac.Sponge.finalize_api a1 _ keccak_kmac.sponge.Domain.SHAKE
    (by decide) hA1
  refine ⟨a, a1, q, ?_, ?_, ?_, ?_⟩
  · simp only [keccak_kmac.fips202.Shake256.new, ha, bind_ok]
  · simp only [keccak_kmac.fips202.Shake256.update, ha1, bind_ok]
  · simp only [keccak_kmac.fips202.Shake256.finalize, hq]
  · rw [Reader136, Nat.mul_zero, padS, keccak_kmac.Multi.padded, ← keccak_kmac.Sponge.b8_shake,
      List.nil_append] at *
    exact hQ

end MlDsaVerify
