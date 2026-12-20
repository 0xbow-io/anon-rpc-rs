/-
keccak-kmac's hashes and sponges as the proofs read them. Each state of keccak-kmac's extraction
stands for the bytes it has absorbed (`Abs`) or for the input whose SHAKE output it reads and how
many bytes it has given (`Reads`, and `Reads2` for the two lanes of `SpongeX2`). The `step` lemmas
below are keccak-kmac's theorems about its sponge (`KeccakKmac.Proofs.Sponge`,
`KeccakKmac.Proofs.Multi`) on these terms: a hash returns FIPS 202's digest, and a SHAKE reader
returns the next bytes of its output.

`keccakSponge rate d M ℓ` is the first `ℓ` bytes of the sponge at `rate` bytes and domain byte `d`
over `M`. The bridges at the end rewrite it at the crate's rates and domain bytes into FIPS 202's
SHAKE128, SHAKE256, SHA3-256 and SHA3-512.
-/
import MlKemCrate.Proofs.Common
import XwingMlkem.Spec.Keccak
import KeccakKmac.Proofs.Multi

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec

namespace MlKemCrate

/-- The first `ℓ` output bytes of keccak-kmac's sponge at `rate` bytes and domain byte `d` over
`M` (FIPS 202 Algorithm 8 on bytes, `Keccak.SpongeBytes.hash`). -/
def keccakSponge (rate : Nat) (d : Std.U8) (M : List Std.U8) (ℓ : Nat) : List Std.U8 :=
  rustBytes (Keccak.SpongeBytes.hash rate (specByte d) (specBytes M) ℓ)

/-- keccak-kmac's SHAKE domain byte and SHA-3 domain byte (`src/sponge.rs`). -/
def SHAKE_DOMAIN : Std.U8 := 0x1f#u8
def SHA3_DOMAIN : Std.U8 := 0x06#u8

theorem keccakSponge_length (rate : Nat) (hr : 0 < rate) (d : Std.U8) (M : List Std.U8) (ℓ : Nat) :
    (keccakSponge rate d M ℓ).length = ℓ := by
  rw [keccakSponge, rustBytes, List.length_map, keccak_kmac.Sponge.hash_len rate hr]

/-- The hash state `s` has absorbed the bytes `M`. -/
def Abs {R : Std.Usize} (s : keccak_kmac.sponge.Absorbing R) (M : List Std.U8) : Prop :=
  keccak_kmac.Sponge.Absorbed s (specBytes M)

/-- The reader `q` gives SHAKE's output for the input `M` and has given its first `k` bytes. -/
def Reads {R : Std.Usize} (q : keccak_kmac.sponge.Squeezing R) (M : List Std.U8) (k : Nat) :
    Prop :=
  keccak_kmac.Sponge.Squeezed q (keccak_kmac.Multi.padded R.val (specByte SHAKE_DOMAIN)
    (specBytes M)) k

/-- The two lanes of `s` give SHAKE's output for `Ma` and `Mb` and have each given `r` blocks. -/
def Reads2 {R : Std.Usize} (s : keccak_kmac.x2.SpongeX2 R) (Ma Mb : List Std.U8) (r : Nat) :
    Prop :=
  keccak_kmac.Multi.Pending R.val (specByte SHAKE_DOMAIN) (specBytes Ma) r s.a ∧
  keccak_kmac.Multi.Pending R.val (specByte SHAKE_DOMAIN) (specBytes Mb) r s.b

theorem specBytes_append (a b : List Std.U8) : specBytes (a ++ b) = specBytes a ++ specBytes b :=
  List.map_append

theorem spec_of_ok {α : Type} {m : Result α} {P : α → Prop} (h : ∃ x, m = ok x ∧ P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx, hP⟩ := h
  rw [hx]; exact (WP.spec_ok x).mpr hP

/-! ### Absorbing -/

theorem new_abs (R : Std.Usize) (h0 : 0 < R.val) (h1 : R.val < 200) (h8 : R.val % 8 = 0) :
    keccak_kmac.sponge.Absorbing.new R ⦃ s => Abs s [] ⦄ :=
  spec_of_ok (keccak_kmac.Sponge.new_spec R h0 (keccak_kmac.Sponge.rate_valid R h0 h1 h8))

theorem absorb_abs {R : Std.Usize} (s : keccak_kmac.sponge.Absorbing R) (d : Slice Std.U8)
    (M : List Std.U8) (hR : R.val ≤ 200) (h : Abs s M) :
    keccak_kmac.sponge.Absorbing.absorb s d ⦃ s' => Abs s' (M ++ d.val) ⦄ := by
  refine spec_of_ok ?_
  obtain ⟨s', e, h'⟩ := keccak_kmac.Sponge.absorb_api s _ d hR h
  exact ⟨s', e, by rw [Abs, specBytes_append]; exact h'⟩

@[step]
theorem sha3_256_new_spec : keccak_kmac.fips202.Sha3_256.new ⦃ s => Abs s [] ⦄ := by
  unfold keccak_kmac.fips202.Sha3_256.new
  step with new_abs 136#usize (by decide) (by decide) (by decide) as ⟨s, hs⟩
  exact hs

@[step]
theorem sha3_256_update_spec (s : keccak_kmac.fips202.Sha3_256) (d : Slice Std.U8)
    (M : List Std.U8) (h : Abs s M) :
    keccak_kmac.fips202.Sha3_256.update s d ⦃ s' => Abs s' (M ++ d.val) ⦄ := by
  unfold keccak_kmac.fips202.Sha3_256.update
  step with absorb_abs s d M (by decide) h as ⟨s', hs⟩
  exact hs

@[step]
theorem sha3_256_finalize_spec (s : keccak_kmac.fips202.Sha3_256) (M : List Std.U8)
    (h : Abs s M) :
    keccak_kmac.fips202.Sha3_256.finalize s ⦃ r => specBytes r.val = SHA3_256 (specBytes M) ⦄ := by
  rw [keccak_kmac.Sponge.sha3_256_finalize s (toByteArray (specBytes M)) (by exact h)]
  simp only [WP.spec_ok, keccak_kmac.Sponge.arrOf, Array.make_val, specBytes]
  exact keccak_kmac.Sponge.map_b8_ofb8 _

/-- `fips202::sha3_256` is FIPS 202's SHA3-256. -/
@[step]
theorem sha3_256_call_spec (d : Slice Std.U8) :
    keccak_kmac.fips202.sha3_256 d ⦃ r => specBytes r.val = SHA3_256 (specBytes d.val) ⦄ := by
  rw [keccak_kmac.Sponge.sha3_256_spec]
  simp only [WP.spec_ok, keccak_kmac.Sponge.arrOf, Array.make_val, specBytes]
  exact keccak_kmac.Sponge.map_b8_ofb8 _

@[step]
theorem sha3_512_new_spec : keccak_kmac.fips202.Sha3_512.new ⦃ s => Abs s [] ⦄ := by
  unfold keccak_kmac.fips202.Sha3_512.new
  step with new_abs 72#usize (by decide) (by decide) (by decide) as ⟨s, hs⟩
  exact hs

@[step]
theorem sha3_512_update_spec (s : keccak_kmac.fips202.Sha3_512) (d : Slice Std.U8)
    (M : List Std.U8) (h : Abs s M) :
    keccak_kmac.fips202.Sha3_512.update s d ⦃ s' => Abs s' (M ++ d.val) ⦄ := by
  unfold keccak_kmac.fips202.Sha3_512.update
  step with absorb_abs s d M (by decide) h as ⟨s', hs⟩
  exact hs

@[step]
theorem sha3_512_finalize_spec (s : keccak_kmac.fips202.Sha3_512) (M : List Std.U8)
    (h : Abs s M) :
    keccak_kmac.fips202.Sha3_512.finalize s ⦃ r => specBytes r.val = SHA3_512 (specBytes M) ⦄ := by
  rw [keccak_kmac.Sponge.sha3_512_finalize s (toByteArray (specBytes M)) (by exact h)]
  simp only [WP.spec_ok, keccak_kmac.Sponge.arrOf, Array.make_val, specBytes]
  exact keccak_kmac.Sponge.map_b8_ofb8 _

@[step]
theorem shake128_new_spec : keccak_kmac.fips202.Shake128.new ⦃ s => Abs s [] ⦄ := by
  unfold keccak_kmac.fips202.Shake128.new
  step with new_abs 168#usize (by decide) (by decide) (by decide) as ⟨s, hs⟩
  exact hs

@[step]
theorem shake128_update_spec (s : keccak_kmac.fips202.Shake128) (d : Slice Std.U8)
    (M : List Std.U8) (h : Abs s M) :
    keccak_kmac.fips202.Shake128.update s d ⦃ s' => Abs s' (M ++ d.val) ⦄ := by
  unfold keccak_kmac.fips202.Shake128.update
  step with absorb_abs s d M (by decide) h as ⟨s', hs⟩
  exact hs

@[step]
theorem shake256_new_spec : keccak_kmac.fips202.Shake256.new ⦃ s => Abs s [] ⦄ := by
  unfold keccak_kmac.fips202.Shake256.new
  step with new_abs 136#usize (by decide) (by decide) (by decide) as ⟨s, hs⟩
  exact hs

@[step]
theorem shake256_update_spec (s : keccak_kmac.fips202.Shake256) (d : Slice Std.U8)
    (M : List Std.U8) (h : Abs s M) :
    keccak_kmac.fips202.Shake256.update s d ⦃ s' => Abs s' (M ++ d.val) ⦄ := by
  unfold keccak_kmac.fips202.Shake256.update
  step with absorb_abs s d M (by decide) h as ⟨s', hs⟩
  exact hs

/-! ### Squeezing -/

theorem finalize_reads {R : Std.Usize} (s : keccak_kmac.sponge.Absorbing R) (M : List Std.U8)
    (hR : R.val ≤ 200) (h : Abs s M) :
    keccak_kmac.sponge.Absorbing.finalize s keccak_kmac.sponge.Domain.SHAKE
      ⦃ q => Reads q M 0 ⦄ := by
  refine spec_of_ok ?_
  obtain ⟨q, e, h'⟩ := keccak_kmac.Sponge.finalize_api s _ keccak_kmac.sponge.Domain.SHAKE hR h
  rw [keccak_kmac.Sponge.b8_shake] at h'
  exact ⟨q, e, h'⟩

@[step]
theorem shake128_finalize_spec (s : keccak_kmac.fips202.Shake128) (M : List Std.U8)
    (h : Abs s M) : keccak_kmac.fips202.Shake128.finalize s ⦃ q => Reads q M 0 ⦄ := by
  unfold keccak_kmac.fips202.Shake128.finalize
  exact finalize_reads s M (by decide) h

@[step]
theorem shake256_finalize_spec (s : keccak_kmac.fips202.Shake256) (M : List Std.U8)
    (h : Abs s M) : keccak_kmac.fips202.Shake256.finalize s ⦃ q => Reads q M 0 ⦄ := by
  unfold keccak_kmac.fips202.Shake256.finalize
  exact finalize_reads s M (by decide) h

/-- A computation whose every continuation agrees on the outcomes `P` admits returns one. -/
theorem ok_of_bind {α : Type} {m : Result α} {P : α → Prop}
    (h : ∀ K : α → Result Unit, (∀ x, P x → K x = ok ()) → Aeneas.Std.bind m K = ok ()) :
    ∃ x, m = ok x ∧ P x := by
  classical
  have h' := h (fun x => if P x then ok () else fail .panic) (fun x hx => by simp [hx])
  cases m with
  | ret x =>
    refine ⟨x, rfl, ?_⟩
    by_contra hn
    change Aeneas.Std.bind (ok x) _ = _ at h'
    rw [bind_ok, if_neg hn] at h'
    simp at h'
  | vis i k => rw [Aeneas.Std.bind_vis] at h'; simp at h'
  | div => rw [Aeneas.Std.bind_div] at h'; simp at h'

/-- The first squeeze gives the first `out.length` bytes of the output. -/
@[step]
theorem squeeze_spec {R : Std.Usize} (q : keccak_kmac.sponge.Squeezing R) (out : Slice Std.U8)
    (M : List Std.U8) (hR : 0 < R.val) (hR2 : R.val ≤ 200) (h : Reads q M 0) :
    keccak_kmac.sponge.Squeezing.squeeze q out ⦃ _ o =>
      o.val = keccakSponge R.val SHAKE_DOMAIN M out.length ⦄ := by
  refine spec_of_ok (ok_of_bind fun K hK => ?_)
  refine keccak_kmac.Sponge.squeeze_then q _ 0 out K _ hR hR2 h fun q' out' hl _ hb => hK _ ?_
  have := keccak_kmac.Sponge.squeezed_bytes R.val hR (specByte SHAKE_DOMAIN) (specBytes M)
    out.length out' hl hb
  show out'.val = rustBytes _
  rw [← this, rustBytes]
  exact (keccak_kmac.Sponge.map_ofb8_b8 _).symm

theorem block_bytes {R : Std.Usize} (hR : 0 < R.val) (M : List Std.U8) (r : Nat)
    (o : Array Std.U8 R)
    (h : ∀ i, i < R.val → keccak_kmac.Sponge.b8 (o.val[i]!) =
      keccak_kmac.Multi.stream R.val (specByte SHAKE_DOMAIN) (specBytes M) (R.val * r + i)) :
    o.val = (keccakSponge R.val SHAKE_DOMAIN M (R.val * r + R.val)).drop (R.val * r) := by
  have := keccak_kmac.Multi.block_hash R hR _ _ r o h
  rw [keccakSponge, rustBytes, ← List.map_drop, ← this]
  exact (keccak_kmac.Sponge.map_ofb8_b8 _).symm

/-- Reading a whole block from a reader that has given whole blocks gives the next block. -/
theorem squeeze_block_spec {R : Std.Usize} (q : keccak_kmac.sponge.Squeezing R)
    (o : Array Std.U8 R) (M : List Std.U8) (r : Nat) (hR : 0 < R.val) (hR2 : R.val ≤ 200)
    (h : Reads q M (R.val * r)) :
    keccak_kmac.sponge.Squeezing.squeeze_block q o ⦃ q' b =>
      b.val = (keccakSponge R.val SHAKE_DOMAIN M (R.val * r + R.val)).drop (R.val * r) ∧
      Reads q' M (R.val * (r + 1)) ⦄ := by
  refine spec_of_ok ?_
  obtain ⟨q', o', e, hq, hb⟩ := keccak_kmac.Multi.squeeze_block_spec hR hR2 q _ r h o
  exact ⟨(q', o'), e, block_bytes hR M r o' hb, hq⟩

/-- `squeeze_block` at SHAKE128's rate. -/
theorem squeeze_block168_spec (q : keccak_kmac.sponge.Squeezing 168#usize)
    (o : Array Std.U8 168#usize) (M : List Std.U8) (r : Nat) (h : Reads q M (168 * r)) :
    keccak_kmac.sponge.Squeezing.squeeze_block q o ⦃ q' b =>
      b.val = (keccakSponge 168 SHAKE_DOMAIN M (168 * r + 168)).drop (168 * r) ∧
      Reads q' M (168 * (r + 1)) ⦄ :=
  squeeze_block_spec q o M r (by decide) (by decide) h

/-! ### Two sponges -/

@[step]
theorem x2_absorb_final_spec (R : Std.Usize) (a b : Slice Std.U8) (hR : R.val ≤ 200)
    (ha : a.length < R.val) (hb : b.length < R.val) :
    keccak_kmac.x2.SpongeX2.absorb_final R (Array.make 2#usize [a, b])
      keccak_kmac.sponge.Domain.SHAKE ⦃ s => Reads2 s a.val b.val 0 ⦄ := by
  refine spec_of_ok ?_
  obtain ⟨s, e, h1, h2⟩ := keccak_kmac.Multi.x2_absorb_final_spec R a b
    keccak_kmac.sponge.Domain.SHAKE hR ha hb
  rw [keccak_kmac.Sponge.b8_shake] at h1 h2
  exact ⟨s, e, h1, h2⟩

/-- `SpongeX2::squeeze_blocks` gives the next block of each lane. -/
theorem x2_squeeze_blocks_spec {R : Std.Usize} (s : keccak_kmac.x2.SpongeX2 R)
    (oa ob : Array Std.U8 R) (Ma Mb : List Std.U8) (r : Nat) (hR : 0 < R.val)
    (hR2 : R.val ≤ 200) (h : Reads2 s Ma Mb r) :
    keccak_kmac.x2.SpongeX2.squeeze_blocks s oa ob ⦃ s' a b =>
      a.val = (keccakSponge R.val SHAKE_DOMAIN Ma (R.val * r + R.val)).drop (R.val * r) ∧
      b.val = (keccakSponge R.val SHAKE_DOMAIN Mb (R.val * r + R.val)).drop (R.val * r) ∧
      Reads2 s' Ma Mb (r + 1) ⦄ := by
  refine spec_of_ok ?_
  obtain ⟨s', a, b, e, pa, pb, ba, bb⟩ := keccak_kmac.Multi.x2_squeeze_blocks_spec R hR2
    _ _ _ r s h.1 h.2 oa ob
  exact ⟨(s', a, b), e, block_bytes hR Ma r a ba, block_bytes hR Mb r b bb, pa, pb⟩

/-- `SpongeX2::squeeze_blocks` at SHAKE128's rate. -/
theorem x2_squeeze_blocks168_spec (s : keccak_kmac.x2.SpongeX2 168#usize)
    (oa ob : Array Std.U8 168#usize) (Ma Mb : List Std.U8) (r : Nat) (h : Reads2 s Ma Mb r) :
    keccak_kmac.x2.SpongeX2.squeeze_blocks s oa ob ⦃ s' a b =>
      a.val = (keccakSponge 168 SHAKE_DOMAIN Ma (168 * r + 168)).drop (168 * r) ∧
      b.val = (keccakSponge 168 SHAKE_DOMAIN Mb (168 * r + 168)).drop (168 * r) ∧
      Reads2 s' Ma Mb (r + 1) ⦄ :=
  x2_squeeze_blocks_spec s oa ob Ma Mb r (by decide) (by decide) h

/-- `SpongeX2::squeeze_blocks` at SHAKE256's rate, on its first block. -/
theorem x2_first_blocks136_spec (s : keccak_kmac.x2.SpongeX2 136#usize)
    (oa ob : Array Std.U8 136#usize) (Ma Mb : List Std.U8) (h : Reads2 s Ma Mb 0) :
    keccak_kmac.x2.SpongeX2.squeeze_blocks s oa ob ⦃ _ a b =>
      a.val = keccakSponge 136 SHAKE_DOMAIN Ma 136 ∧
      b.val = keccakSponge 136 SHAKE_DOMAIN Mb 136 ⦄ := by
  apply WP.spec_mono (x2_squeeze_blocks_spec s oa ob Ma Mb 0 (by decide) (by decide) h)
  rintro ⟨s', a, b⟩ ⟨ha, hb, -⟩
  exact ⟨ha, hb⟩

/-! ### FIPS 202 -/

/-- The sponge at rate 168 and SHAKE's domain byte is FIPS 202's SHAKE128. -/
theorem sponge_shake128 (M : List Std.U8) (ℓ : Nat) :
    keccakSponge 168 SHAKE_DOMAIN M ℓ = rustBytes (SHAKE128 (specBytes M) ℓ) := by
  rw [keccakSponge, SHAKE128, Keccak.SpongeBytes.shake128_hash]; rfl

/-- The sponge at rate 136 and SHAKE's domain byte is FIPS 202's SHAKE256. -/
theorem sponge_shake256 (M : List Std.U8) (ℓ : Nat) :
    keccakSponge 136 SHAKE_DOMAIN M ℓ = rustBytes (SHAKE256 (specBytes M) ℓ) := by
  rw [keccakSponge, SHAKE256, Keccak.SpongeBytes.shake256_hash]; rfl

/-- `fips202::shake256` fills its output with FIPS 202's SHAKE256. -/
@[step]
theorem shake256_call_spec (d out : Slice Std.U8) :
    keccak_kmac.fips202.shake256 d out ⦃ o =>
      o.val = rustBytes (SHAKE256 (specBytes d.val) out.length) ⦄ := by
  refine spec_of_ok ?_
  obtain ⟨o, e, h⟩ := keccak_kmac.Sponge.shake256_spec d out
  refine ⟨o, e, ?_⟩
  show o.val = rustBytes (Keccak.Spec.Bytes.shake256 (toByteArray (specBytes d.val))
    out.val.length).data.toList
  rw [rustBytes, show (Keccak.Spec.Bytes.shake256 (toByteArray (specBytes d.val))
    out.val.length).data.toList = o.val.map keccak_kmac.Sponge.b8 from h.symm]
  exact (keccak_kmac.Sponge.map_ofb8_b8 _).symm

end MlKemCrate
