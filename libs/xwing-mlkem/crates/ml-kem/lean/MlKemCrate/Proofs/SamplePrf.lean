/-
`prf_cbd2`, `prf_cbd2_x2` and `noise_vectors` (`src/mlkem/sample.rs`) are FIPS 203's
`SamplePolyCBD_2(PRF_2(σ, N))` (Algorithm 13 lines 9 to 16, Algorithm 14 lines 9 to 17) for the
nonces they use.

`PRF_η(s, b)` is `SHAKE256(s ‖ b, 8 · 64η)` (§4.1, (4.3)), 128 bytes for `η = 2`. The Rust
squeezes one 136-byte SHAKE256 block and passes it to `cbd2`, which reads its first 128 bytes;
the prefix property of SHAKE256 (`SampleHash.lean`) makes those bytes the PRF output.

`noise_vectors` writes `2K` polynomials into a `[[Poly; K]; 2]`, polynomial `m` at row `m / K` and
column `m % K` (`noiseAt`), with nonce `m`. The statements need `K ≤ 4`, because `nonce_byte`
asserts that a nonce is at most 8, ML-KEM's largest (`2K` for `K = 4`).
-/
import MlKemCrate.Proofs.SampleHash
import MlKemCrate.Proofs.SampleCbd

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate.Sample

theorem div_mod_inj (m m' K : Nat) (h1 : m / K = m' / K) (h2 : m % K = m' % K) : m = m' := by
  rw [← Nat.div_add_mod m K, ← Nat.div_add_mod m' K, h1, h2]

theorem specByte_eq_byte (x : Std.U8) (m : Nat) (h : x.val = m) : specByte x = byte m := by
  apply UInt8.toNat_inj.mp
  have hx : x.val < 256 := by have := x.hBounds; simpa using this
  show x.bv.toNat = (UInt8.ofNat m).toNat
  simp
  omega

theorem div_mod_iff (m n K : Nat) : (m / K = n / K ∧ m % K = n % K) ↔ m = n :=
  ⟨fun h => div_mod_inj _ _ _ h.1 h.2, fun h => by subst h; simp⟩

theorem prf_block (M : List Std.U8) :
    specBytes (List.take 128 (keccakSponge 136 SHAKE_DOMAIN M 136)) =
      SHAKE256 (specBytes M) 128 := by
  rw [sponge_shake256, rustBytes, ← List.map_take, ← rustBytes, specBytes_rustBytes,
    ← SHAKE256_prefix _ _ _ (by omega)]

theorem prf_from (seed : Std.Array Std.U8 32#usize) (x : Std.U8) (m : Nat)
    (hx : x.val = m) (M : List Std.U8) (hM : M = seed.val ++ [x]) :
    specBytes (List.take 128 (keccakSponge 136 SHAKE_DOMAIN M 136)) = PRF 2 (specBytes seed.val) (byte m) := by
  rw [prf_block, hM, PRF, specBytes, List.map_append, List.map_singleton,
    specByte_eq_byte x m hx]
  rfl

end MlKemCrate.Sample

namespace MlKemCrate
open Sample

theorem seed_nonce_val (seed : Std.Array Std.U8 32#usize) (nonce : Std.U8)
    (a : Std.Array Std.U8 33#usize) (ha : a = Array.repeat 33#usize 0#u8)
    (back : Slice Std.U8 → Std.Array Std.U8 33#usize)
    (h : ∀ s' : Slice Std.U8, (back s').val = a.val.setSlice! 0 s'.val) :
    (back seed.to_slice).val.set 32 nonce = seed.val ++ [nonce] := by
  rw [h, Std.Array.val_to_slice, ha]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases hi : i < 32
    · simp_lists
    · have hl : seed.val.length = 32 := by simp
      obtain rfl : i = 32 := by simp at h2; omega
      simp_lists
      simp

@[step]
theorem prf_cbd2_spec (seed : Std.Array Std.U8 32#usize) (nonce : Std.U8)
    (out : ml_kem.mlkem.poly.Poly) :
    ml_kem.mlkem.sample.prf_cbd2 seed nonce out ⦃ out' =>
      polyOf out' = SamplePolyCBD 2 (PRF 2 (specBytes seed.val) (specByte nonce)) ∧
      ∀ i < 256, -2 ≤ (out'.val[i]!).val ∧ (out'.val[i]!).val ≤ 2 ⦄ := by
  unfold ml_kem.mlkem.sample.prf_cbd2
  step*
  refine ⟨?_, out1_post1⟩
  have hin : input2.val = seed.val ++ [nonce] := by
    rw [input2_post, s2_post, s1_post, Std.Array.set_val_eq]
    exact seed_nonce_val _ _ _ rfl _ s_post2
  have hb : (to_slice_mut_back s6).val =
      rustBytes (SHAKE256 (specBytes (seed.val ++ [nonce])) 128) := by
    have hl : s6.length = 128 := by
      rw [Slice.length, __post, keccakSponge_length _ (by decide)]; scalar_tac
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by scalar_tac), __post, s3_post,
      Std.Array.val_to_slice, hin]
    simp only [List.nil_append, show s5.length = 128 by simp [Slice.length, s5_post]]
    exact sponge_shake256 _ 128
  rw [out1_post, hb, PRF, rustBytes, ← List.map_take, ← rustBytes, specBytes_rustBytes,
    List.take_of_length_le (by rw [SHAKE256_length])]
  simp [specBytes]

@[step]
theorem nonce_byte_spec (n : Std.Usize) (h : n.val ≤ 8) :
    ml_kem.mlkem.sample.nonce_byte n ⦃ b => b.val = n.val ⦄ := by
  unfold ml_kem.mlkem.sample.nonce_byte
  step*

/-- Polynomial `m` of `noise` read as `2K` polynomials, row `m / K` and column `m % K`. -/
def noiseAt {K : Std.Usize} (noise : Std.Array (Std.Array ml_kem.mlkem.poly.Poly K) 2#usize)
    (m : Nat) : ml_kem.mlkem.poly.Poly :=
  (noise.val[m / K.val]!).val[m % K.val]!

theorem noiseAt_set {K : Std.Usize}
    (noise : Std.Array (Std.Array ml_kem.mlkem.poly.Poly K) 2#usize) (r c : Std.Usize)
    (hr : r.val < 2) (hc : c.val < K.val) (p : ml_kem.mlkem.poly.Poly)
    (row : Std.Array ml_kem.mlkem.poly.Poly K) (hrow : row = noise.val[r.val]!) (m : Nat)
    (hm : m < 2 * K.val) :
    noiseAt (noise.set r (row.set c p)) m =
      if m / K.val = r.val ∧ m % K.val = c.val then p else noiseAt noise m := by
  have hK : 0 < K.val := by omega
  have h1 : m / K.val < 2 := Nat.div_lt_of_lt_mul (by omega)
  have h2 : m % K.val < K.val := Nat.mod_lt _ hK
  subst hrow
  unfold noiseAt
  by_cases hr' : m / K.val = r.val
  · by_cases hc' : m % K.val = c.val
    · rw [ite_pos' ⟨hr', hc'⟩]
      simp_lists [hr', hc']
    · rw [ite_neg' (by tauto)]
      simp_lists [hr']
  · rw [ite_neg' (by tauto)]
    simp_lists

@[step]
theorem prf_cbd2_x2_spec {K : Std.Usize} (seed : Std.Array Std.U8 32#usize)
    (n : Std.Usize) (noise : Std.Array (Std.Array ml_kem.mlkem.poly.Poly K) 2#usize)
    (hK0 : 0 < K.val) (hn : n.val + 1 < 2 * K.val) (hn8 : n.val + 1 ≤ 8) :
    ml_kem.mlkem.sample.prf_cbd2_x2 seed n noise ⦃ noise' =>
      ∀ m < 2 * K.val,
        (m = n.val ∨ m = n.val + 1 →
          polyOf (noiseAt noise' m) = SamplePolyCBD 2 (PRF 2 (specBytes seed.val) (byte m)) ∧
          ∀ i < 256, -2 ≤ ((noiseAt noise' m).val[i]!).val ∧
            ((noiseAt noise' m).val[i]!).val ≤ 2) ∧
        (m ≠ n.val → m ≠ n.val + 1 → noiseAt noise' m = noiseAt noise m) ⦄ := by
  have hd0 : n.val / K.val < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hd1 : (n.val + 1) / K.val < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hm0 : n.val % K.val < K.val := Nat.mod_lt _ hK0
  have hm1 : (n.val + 1) % K.val < K.val := Nat.mod_lt _ hK0
  unfold ml_kem.mlkem.sample.prf_cbd2_x2
  simp only [ml_kem.keccak.SHAKE_DS, ml_kem.keccak_kmac.sponge.Domain.SHAKE, bind_ok]
  step*
  step with x2_first_blocks136_spec xof _ _ _ _ (by assumption) as ⟨_x, b01, b11, hb01, hb11⟩
  step*
  have hrep : (Array.repeat 2#usize (Array.repeat 33#usize 0#u8)).val[0] =
      Array.repeat 33#usize 0#u8 := by simp [Array.repeat]
  have hrep1 : (Array.repeat 2#usize (Array.repeat 33#usize 0#u8)).val[1] =
      Array.repeat 33#usize 0#u8 := by simp [Array.repeat]
  have e4 : a4.val = seed.val ++ [i] := by
    rw [a4_post, a3_post, index_mut_back_post, s2_post, s1_post]
    simp only [Std.Array.set_val_eq]
    simp_lists
    exact seed_nonce_val _ _ a1 (by rw [a1_post, hrep]) _ s_post2
  have e8 : a8.val = seed.val ++ [i2] := by
    rw [a8_post, a7_post, index_mut_back3_post, s5_post, s4_post]
    simp only [Std.Array.set_val_eq]
    simp_lists
    refine seed_nonce_val _ _ a5 ?_ _ s3_post2
    rw [a5_post, index_mut_back2_post, index_mut_back_post]
    simp_lists
    exact hrep1
  have e9 : a9 = a4 := by
    rw [a9_post, index_mut_back5_post, index_mut_back3_post, index_mut_back2_post]
    simp_lists
  have e10 : a10 = a8 := by
    rw [a10_post, index_mut_back5_post]
    simp only [Std.Array.set_val_eq, List.getElem_set]
    rfl
  have hr5 : i5.val < 2 := by rw [i5_post, i1_post]; exact hd1
  have hc6 : i6.val < K.val := by rw [i6_post, i1_post]; exact hm1
  have hr3 : i3.val < 2 := by rw [i3_post]; exact hd0
  have hc4 : i4.val < K.val := by rw [i4_post]; exact hm0
  intro m hm
  rw [index_mut_back8_post, index_mut_back9_post,
    noiseAt_set _ _ _ hr5 hc6 _ a13 (by rw [a13_post]; exact (getElem!_pos _ _ _).symm) _ hm,
    index_mut_back6_post, index_mut_back7_post,
    noiseAt_set _ _ _ hr3 hc4 _ a11 (by rw [a11_post]; exact (getElem!_pos _ _ _).symm) _ hm]
  simp only [i5_post, i6_post, i1_post, i3_post, i4_post, div_mod_iff]
  refine ⟨fun h => ?_, fun h0 h1 => by rw [ite_neg' h1, ite_neg' h0]⟩
  rcases h with rfl | rfl
  · rw [ite_neg' (by omega), ite_pos' rfl]
    refine ⟨?_, p1_post1⟩
    rw [p1_post, hb01]
    congr 1
    exact prf_from seed i _ i_post _ (by simp [s6_post, e9, e4])
  · rw [ite_pos' rfl]
    refine ⟨?_, p3_post1⟩
    rw [p3_post, hb11]
    congr 1
    exact prf_from seed i2 _ (by rw [i2_post, i1_post]) _ (by simp [s7_post, e10, e8])

@[step]
theorem noise_vectors_spec {K : Std.Usize} (seed : Std.Array Std.U8 32#usize)
    (noise : Std.Array (Std.Array ml_kem.mlkem.poly.Poly K) 2#usize) (hK4 : K.val ≤ 4) :
    ml_kem.mlkem.sample.noise_vectors seed noise ⦃ noise' =>
      ∀ m < 2 * K.val,
        polyOf (noiseAt noise' m) = SamplePolyCBD 2 (PRF 2 (specBytes seed.val) (byte m)) ∧
        ∀ i < 256, -2 ≤ ((noiseAt noise' m).val[i]!).val ∧
          ((noiseAt noise' m).val[i]!).val ≤ 2 ⦄ := by
  unfold ml_kem.mlkem.sample.noise_vectors ml_kem.mlkem.sample.noise_vectors_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array ml_kem.mlkem.poly.Poly K) 2#usize × Std.Usize) =>
      2 * K.val - x.2.val)
    (fun x => x.2.val % 2 = 0 ∧ x.2.val ≤ 2 * K.val ∧ ∀ m < x.2.val,
      polyOf (noiseAt x.1 m) = SamplePolyCBD 2 (PRF 2 (specBytes seed.val) (byte m)) ∧
      ∀ i < 256, -2 ≤ ((noiseAt x.1 m).val[i]!).val ∧ ((noiseAt x.1 m).val[i]!).val ≤ 2)
  · rintro ⟨nz, g⟩ ⟨hg2, hg, ho⟩
    simp only at hg2 hg ho ⊢
    unfold ml_kem.mlkem.sample.noise_vectors_loop.body
    step as ⟨i, hi⟩
    split
    · have hn : g.val + 1 < 2 * K.val := by scalar_tac
      step with prf_cbd2_x2_spec seed g nz (by omega) hn (by omega) as ⟨nz1, hnz1⟩
      step as ⟨n1, hn1⟩
      refine ⟨by omega, by omega, fun m hm => ?_, by omega⟩
      obtain ⟨h1, h2⟩ := hnz1 m (by omega)
      by_cases hm' : m = g.val ∨ m = g.val + 1
      · exact h1 hm'
      · rw [h2 (by omega) (by omega)]
        exact ho m (by omega)
    · rw [WP.spec_ok]
      intro m hm
      exact ho m (by scalar_tac)
  · simp

end MlKemCrate
