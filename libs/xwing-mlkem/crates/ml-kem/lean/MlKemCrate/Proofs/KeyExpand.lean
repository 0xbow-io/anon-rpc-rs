/-
Key expansion as `EncapsulationKey::expand` computes it. `expand_a_t` samples Â's transpose with
SampleNTT (FIPS 203 Algorithm 7), `with_matrix` decodes t̂ with ByteDecode₁₂ and hashes the key
with H, and the hypothesis `Fills` states that every SampleNTT run finishes within the 280 passes
the Rust allows; `sample_ntt_bound` shows the code panics otherwise.
-/
import MlKemCrate.Proofs.SampleHash
import MlKemCrate.Proofs.Sample
import MlKemCrate.Proofs.KPkeDecrypt
open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
namespace MlKemCrate

/-- `sha3_256` is H (FIPS 203 (4.4)). -/
@[step]
theorem sha3_256_spec (s : Slice Std.U8) :
    keccak_kmac.fips202.sha3_256 s ⦃ r => specBytes r.val = H (specBytes s.val) ⦄ := by
  exact sha3_256_call_spec s

/-- Absorbing `a` then `b` into SHA3-512 and finalizing is SHA3-512 of `a ‖ b`, G's hash. -/
theorem sha3_512_two_spec (a b : Slice Std.U8) :
    (do
      let h ← keccak_kmac.fips202.Sha3_512.new
      let h1 ← keccak_kmac.fips202.Sha3_512.update h a
      let h2 ← keccak_kmac.fips202.Sha3_512.update h1 b
      keccak_kmac.fips202.Sha3_512.finalize h2) ⦃ r =>
      specBytes r.val = SHA3_512 (specBytes a.val ++ specBytes b.val) ⦄ := by
  step*
  simp [specBytes_append, *]

/-- `split_g` splits G's 64 bytes into its two 32-byte halves. -/
@[step]
theorem split_g_spec (out : Std.Array Std.U8 64#usize) :
    ml_kem.mlkem.split_g out ⦃ a b =>
      a.val = out.val.take 32 ∧ b.val = out.val.drop 32 ⦄ := by
  unfold ml_kem.mlkem.split_g
  have hl : out.val.length = 64 := out.property
  simp [lift, core.slice.Slice.as_chunks, Array.to_slice, core.slice.Slice.split_at, chunkOf, hl,
    Slice.index_usize]

open ml_kem
open Sample

@[step]
theorem index_spec (i : Std.Usize) (h : i.val < 256) : mlkem.index i ⦃ b => b.val = i.val ⦄ := by
  unfold mlkem.index
  step*

/-- Every SampleNTT run of Â for the seed `ρ` fills its polynomial within the 280 passes the code
allows (`sample_ntt_bound`: otherwise the code panics). -/
def Fills (ρ : Bytes) (k : Nat) : Prop :=
  ∀ r < k, ∀ c < k, 256 ≤ (nttRun (shakeByte (ρ ++ [byte r, byte c])) 280 0 nttInit).2

/-- Entry `m` of a `K × K` matrix, row by row. -/
def matAt {K : Std.Usize} (a : Std.Array (Std.Array mlkem.poly.Poly K) K) (m : Nat) :
    mlkem.poly.Poly :=
  (a.val[m / K.val]!).val[m % K.val]!

/-- Entry `m` of Â's transpose is SampleNTT of `ρ ‖ m / K ‖ m mod K`, in `[0, q)`. -/
def EntryOk (ρ : Bytes) (K : Nat) (p : mlkem.poly.Poly) (m : Nat) : Prop :=
  SampleNTT XOF (ρ ++ [byte (m / K), byte (m % K)]) = some (polyOf p) ∧ InRange p

theorem matAt_set {K : Std.Usize} (a : Std.Array (Std.Array mlkem.poly.Poly K) K) (r c : Std.Usize)
    (hr : r.val < K.val) (hc : c.val < K.val) (p : mlkem.poly.Poly)
    (row : Std.Array mlkem.poly.Poly K) (hrow : row = a.val[r.val]!) (m : Nat)
    (hm : m < K.val * K.val) :
    matAt (a.set r (row.set c p)) m =
      if m / K.val = r.val ∧ m % K.val = c.val then p else matAt a m := by
  have hK : 0 < K.val := by omega
  have h1 : m / K.val < K.val := Nat.div_lt_of_lt_mul hm
  have h2 : m % K.val < K.val := Nat.mod_lt _ hK
  have hl : a.val.length = K.val := a.property
  subst hrow
  unfold matAt
  by_cases hr' : m / K.val = r.val
  · by_cases hc' : m % K.val = c.val
    · rw [ite_pos' ⟨hr', hc'⟩]
      simp_lists [hr', hc']
    · rw [ite_neg' (by tauto)]
      simp_lists [hr']
  · rw [ite_neg' (by tauto)]
    simp_lists

theorem specByte_index (x : Std.U8) (m : Nat) (h : x.val = m) : specByte x = byte m :=
  specByte_eq_byte x m h

theorem expand_a_t_loop_spec {K : Std.Usize} (rho : Std.Array Std.U8 32#usize)
    (a : Std.Array (Std.Array mlkem.poly.Poly K) K) (entries n : Std.Usize) (hK0 : 0 < K.val)
    (hK4 : K.val ≤ 4) (he : entries.val = K.val * K.val) (hF : Fills (specBytes rho.val) K.val)
    (hn : n.val ≤ entries.val)
    (hinv : ∀ m < n.val, EntryOk (specBytes rho.val) K.val (matAt a m) m) :
    mlkem.expand_a_t_loop rho a entries n ⦃ r => entries.val ≤ r.2.val + 1 ∧
      r.2.val ≤ entries.val ∧ ∀ m < r.2.val, EntryOk (specBytes rho.val) K.val (matAt r.1 m) m ⦄ := by
  unfold mlkem.expand_a_t_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array mlkem.poly.Poly K) K × Std.Usize) => entries.val - x.2.val)
    (fun x => x.2.val ≤ entries.val ∧
      ∀ m < x.2.val, EntryOk (specBytes rho.val) K.val (matAt x.1 m) m)
  · rintro ⟨a, n⟩ ⟨hn, ho⟩
    simp only at hn ho ⊢
    unfold mlkem.expand_a_t_loop.body
    have h16 : K.val * K.val ≤ 16 := Nat.mul_le_mul hK4 hK4
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      have hlt' : i.val < entries.val := hlt
      have hd0 : n.val / K.val < K.val := Nat.div_lt_of_lt_mul (by rw [← he]; omega)
      have hd1 : i.val / K.val < K.val := Nat.div_lt_of_lt_mul (by rw [← he]; omega)
      have hm0 : n.val % K.val < K.val := Nat.mod_lt _ hK0
      have hm1 : i.val % K.val < K.val := Nat.mod_lt _ hK0
      step as ⟨i1, hi1⟩
      step with index_spec i1 (by omega) as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with index_spec i3 (by omega) as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step with index_spec i5 (by omega) as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step with index_spec i7 (by omega) as ⟨i8, hi8⟩
      have hx0 : x2Input rho (Array.make 2#usize [(i2, i4), (i6, i8)]) 0 =
          specBytes rho.val ++ [byte (n.val / K.val), byte (n.val % K.val)] := by
        simp [x2Input, Array.make, specByte_index i2 _ (by rw [hi2, hi1]),
          specByte_index i4 _ (by rw [hi4, hi3])]
      have hx1 : x2Input rho (Array.make 2#usize [(i2, i4), (i6, i8)]) 1 =
          specBytes rho.val ++ [byte (i.val / K.val), byte (i.val % K.val)] := by
        simp [x2Input, Array.make, specByte_index i6 _ (by rw [hi6, hi5]),
          specByte_index i8 _ (by rw [hi8, hi7])]
      step with sample_ntt_x2_spec rho (Array.make 2#usize [(i2, i4), (i6, i8)]) (by
        intro c hc
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · rw [hx0]; exact hF _ hd0 _ hm0
        · rw [hx1]; exact hF _ hd1 _ hm1) as ⟨ps, hps⟩
      step*
      have hps0 := hps 0 (by omega)
      have hps1 := hps 1 (by omega)
      rw [hx0] at hps0
      rw [hx1] at hps1
      have e0 : (↑ps : List mlkem.poly.Poly)[0]! = p := by rw [p_post]; exact getElem!_pos _ _ _
      have e1 : (↑ps : List mlkem.poly.Poly)[1]! = p1 := by rw [p1_post]; exact getElem!_pos _ _ _
      rw [e0] at hps0
      rw [e1] at hps1
      refine ⟨by omega, fun m hm => ?_, by omega⟩
      have hmK : m < K.val * K.val := by omega
      rw [index_mut_back1_post, a3_post,
        matAt_set _ _ _ (by rw [i9_post]; exact hd1) (by rw [i10_post]; exact hm1) _ a2
          (by rw [a2_post]; exact (getElem!_pos _ _ _).symm) m hmK,
        index_mut_back_post, a1_post,
        matAt_set _ _ _ (by rw [hi1]; exact hd0) (by rw [hi3]; exact hm0) _ a
          (by rw [a_post]; exact (getElem!_pos _ _ _).symm) m hmK]
      simp only [i9_post, i10_post, hi1, hi3, div_mod_iff]
      by_cases h1 : m = i.val
      · rw [ite_pos' h1]; subst h1; exact hps1
      · rw [ite_neg' h1]
        by_cases h0 : m = n.val
        · rw [ite_pos' h0]; subst h0; exact hps0
        · rw [ite_neg' h0]; exact ho m (by omega)
    · rename_i hnot
      have : ¬ i.val < entries.val := hnot
      simp only [WP.spec_ok]
      exact ⟨by omega, hn, ho⟩
  · exact ⟨hn, hinv⟩

/-- `expand_a_t` is Â's transpose, entry `(r, c)` = SampleNTT(ρ‖r‖c), when every run fills within
280 passes. -/
@[step]
theorem expand_a_t_spec (K : Std.Usize) (rho : Std.Array Std.U8 32#usize)
    (hK0 : 0 < K.val) (hK4 : K.val ≤ 4) (hF : Fills (specBytes rho.val) K.val) :
    mlkem.expand_a_t K rho ⦃ a =>
      ∀ m < K.val * K.val, EntryOk (specBytes rho.val) K.val (matAt a m) m ⦄ := by
  unfold mlkem.expand_a_t
  have h16 : K.val * K.val ≤ 16 := Nat.mul_le_mul hK4 hK4
  step as ⟨entries, he⟩
  step with expand_a_t_loop_spec rho _ entries 0#usize hK0 hK4 he hF (by simp)
    (by simp) as ⟨a, n, h1, h2, h3⟩
  split
  · rename_i hlt
    have hlt' : n.val < entries.val := hlt
    have hd0 : n.val / K.val < K.val := Nat.div_lt_of_lt_mul (by rw [← he]; omega)
    have hm0 : n.val % K.val < K.val := Nat.mod_lt _ hK0
    step as ⟨i, hi⟩
    step with index_spec i (by omega) as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with index_spec i2 (by omega) as ⟨i3, hi3⟩
    step with sample_ntt_spec rho i1 i3 (by
      rw [specByte_index i1 _ (by rw [hi1, hi]), specByte_index i3 _ (by rw [hi3, hi2])]
      exact hF _ hd0 _ hm0) as ⟨p, hp1, hp2⟩
    rw [specByte_index i1 _ (by rw [hi1, hi]), specByte_index i3 _ (by rw [hi3, hi2])] at hp1
    step*
    intro m hm
    rw [index_mut_back_post, a2_post, matAt_set _ _ _ (by rw [hi]; exact hd0) (by rw [hi2]; exact hm0) _ _
      (by rw [a1_post]; exact (getElem!_pos _ _ _).symm) m hm]
    simp only [hi, hi2, div_mod_iff]
    by_cases h0 : m = n.val
    · rw [ite_pos' h0]; subst h0; exact ⟨hp1, hp2⟩
    · rw [ite_neg' h0]; exact h3 m (by omega)
  · rename_i hnot
    have : ¬ n.val < entries.val := hnot
    simp only [WP.spec_ok]
    intro m hm
    exact h3 m (by omega)

/-- `K`, `EK` and `CT` are ML-KEM-768's or ML-KEM-1024's rank and byte lengths (FIPS 203 §8,
Table 3), the instances the crate compiles. -/
def Params (K EK CT : Std.Usize) : Prop :=
  (K.val = 3 ∧ EK.val = 1184 ∧ CT.val = 1088) ∨ (K.val = 4 ∧ EK.val = 1568 ∧ CT.val = 1568)

theorem Params.k {K EK CT : Std.Usize} (h : Params K EK CT) : 0 < K.val ∧ K.val ≤ 4 := by
  rcases h with h | h <;> omega

theorem Params.ek {K EK CT : Std.Usize} (h : Params K EK CT) : EK.val = 384 * K.val + 32 := by
  rcases h with h | h <;> omega

theorem Params.ct {K EK CT : Std.Usize} (h : Params K EK CT) :
    CT.val = 32 * (du K * K.val + dv K) := by
  rcases h with h | h <;> simp [du, dv, h.1] <;> omega

@[step]
theorem assert_parameters_spec {K EK CT : Std.Usize} (h : Params K EK CT) :
    mlkem.assert_parameters K EK CT ⦃ _ => True ⦄ := by
  unfold mlkem.assert_parameters mlkem.is_supported mlkem.encapsulation_key_len
    mlkem.ciphertext_len mlkem.poly_bytes_du mlkem.poly_bytes_dv
  rcases h with ⟨hK, hE, hC⟩ | ⟨hK, hE, hC⟩
  · obtain rfl : K = 3#usize := UScalar.eq_of_val_eq (by simpa using hK)
    obtain rfl : EK = 1184#usize := UScalar.eq_of_val_eq (by simpa using hE)
    obtain rfl : CT = 1088#usize := UScalar.eq_of_val_eq (by simpa using hC)
    simp [mlkem.encode.POLY_BYTES, mlkem.encode.POLY_BYTES_10, mlkem.encode.POLY_BYTES_4]
    step*
  · obtain rfl : K = 4#usize := UScalar.eq_of_val_eq (by simpa using hK)
    obtain rfl : EK = 1568#usize := UScalar.eq_of_val_eq (by simpa using hE)
    obtain rfl : CT = 1568#usize := UScalar.eq_of_val_eq (by simpa using hC)
    simp [mlkem.encode.POLY_BYTES, mlkem.encode.POLY_BYTES_11, mlkem.encode.POLY_BYTES_5]
    step*

theorem specBytes_window (l : List Std.U8) (o n : Nat) :
    specBytes (Encode.window l o n) = slice (specBytes l) o (o + n) := by
  simp [Encode.window, specBytes, slice, List.map_take, List.map_drop]

/-- Polynomial `i` of `t` is ByteDecode₁₂ of the `i`-th 384 bytes of `bytes`, unreduced, so in
`[0, 2^12)`. -/
def Decoded12 {K L : Std.Usize} (t : Std.Array mlkem.poly.Poly K) (bytes : Std.Array Std.U8 L)
    (i : Nat) : Prop :=
  polyOf (t.val[i]!) = ByteDecode12 (slice (specBytes bytes.val) (384 * i) (384 * i + 384)) ∧
    ∀ k < 256, 0 ≤ ((t.val[i]!).val[k]!).val ∧ ((t.val[i]!).val[k]!).val < 4096

theorem decoded12_set {K L : Std.Usize} (bytes : Std.Array Std.U8 L)
    (t : Std.Array mlkem.poly.Poly K) (i o : Std.Usize) (hi : i.val < K.val)
    (ho : o.val = 384 * i.val) (p : mlkem.poly.Poly)
    (hp1 : polyOf p = ByteDecode12 (specBytes (Encode.window bytes.val o.val 384)))
    (hp2 : ∀ k < 256, (p.val[k]!).val = Encode.dv 12 (Encode.window bytes.val o.val 384) k)
    (j : Nat) (hj : j < K.val) :
    (j = i.val → Decoded12 (t.set i p) bytes j) ∧
      (j ≠ i.val → (t.set i p).val[j]! = t.val[j]!) := by
  have hl : t.val.length = K.val := t.property
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    have e1 : (t.set i p).val[i.val]! = p := by rw [Std.Array.set_val_eq]; simp_lists
    unfold Decoded12
    rw [e1]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hp1, specBytes_window, ho]
    · have := Encode.dv_lt 12 (Encode.window bytes.val o.val 384) k
      rw [hp2 k hk]; omega
  · rw [Std.Array.set_val_eq]
    simp_lists

theorem with_matrix_loop_spec {K L : Std.Usize} (bytes : Std.Array Std.U8 L)
    (t : Std.Array mlkem.poly.Poly K) (i : Std.Usize) (hL : 384 * K.val ≤ L.val) (hi : i.val ≤ K.val)
    (hinv : ∀ j < i.val, Decoded12 t bytes j) :
    mlkem.EncapsulationKey.with_matrix_loop bytes t i ⦃ r => ∀ j < K.val, Decoded12 r bytes j ⦄ := by
  unfold mlkem.EncapsulationKey.with_matrix_loop
  apply loop.spec_decr_nat (fun (x : Std.Array mlkem.poly.Poly K × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ ∀ j < x.2.val, Decoded12 x.1 bytes j)
  · rintro ⟨t, i⟩ ⟨hi, ho⟩
    simp only at hi ho ⊢
    unfold mlkem.EncapsulationKey.with_matrix_loop.body
    have hP : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
    split
    · rename_i hlt
      have hlt' : i.val < K.val := hlt
      have hle : 384 * (i.val + 1) ≤ 384 * K.val := Nat.mul_le_mul_left _ (by omega)
      step as ⟨o, ho1⟩
      have ho' : o.val = 384 * i.val := by rw [ho1, hP, Nat.mul_comm]
      step with Encode.decode12_at_spec bytes o (by omega) as ⟨p, hp1, hp2⟩
      step as ⟨t', ht'⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      have hs := decoded12_set bytes t i o hlt' ho' p hp1 hp2 j (by omega)
      rw [ht']
      by_cases e : j = i.val
      · exact hs.1 e
      · unfold Decoded12; rw [hs.2 e]; exact ho j (by omega)
    · rename_i hnot
      have : ¬ i.val < K.val := hnot
      simp only [WP.spec_ok]
      intro j hj
      exact ho j (by omega)
  · exact ⟨hi, hinv⟩

/-- `ρ` of an encoded encapsulation key of rank `k`: the 32 bytes after t̂. -/
def ekRho (k : Nat) (ek : Bytes) : Bytes := slice ek (384 * k) (384 * k + 32)

/-- An expanded encapsulation key of the parameter set: t̂ decodes from its bytes, `a_t` is Â's
transpose for its ρ, and `h` is H of its bytes. -/
def EkOk {K EK CT : Std.Usize} (e : mlkem.EncapsulationKey K EK CT) : Prop :=
  (∀ j < K.val, Decoded12 e.t_hat e.bytes j) ∧
    (∀ m < K.val * K.val, EntryOk (ekRho K.val (specBytes e.bytes.val)) K.val (matAt e.a_t m) m) ∧
    specBytes e.h.val = H (specBytes e.bytes.val)

@[step]
theorem with_matrix_spec {K EK : Std.Usize} (CT : Std.Usize)
    (hP : Params K EK CT) (bytes : Std.Array Std.U8 EK)
    (a_t : Std.Array (Std.Array mlkem.poly.Poly K) K) :
    mlkem.EncapsulationKey.with_matrix CT bytes a_t ⦃ e =>
      e.bytes = bytes ∧ e.a_t = a_t ∧ (∀ j < K.val, Decoded12 e.t_hat bytes j) ∧
      specBytes e.h.val = H (specBytes bytes.val) ⦄ := by
  unfold mlkem.EncapsulationKey.with_matrix
  have hE := hP.ek
  step with assert_parameters_spec hP
  step with with_matrix_loop_spec (K := K) bytes _ 0#usize (by omega) (by simp) (by simp) as ⟨t, ht⟩
  simp only [lift, Array.to_slice, bind_ok]
  step with sha3_256_spec as ⟨h, hh⟩
  exact ⟨ht, by simpa using hh⟩

@[step]
theorem rho_of_spec (K : Std.Usize) {EK : Std.Usize} (CT : Std.Usize)
    (bytes : Std.Array Std.U8 EK) (hE : EK.val = 384 * K.val + 32) :
    mlkem.EncapsulationKey.rho_of K CT bytes ⦃ r =>
      specBytes r.val = ekRho K.val (specBytes bytes.val) ⦄ := by
  unfold mlkem.EncapsulationKey.rho_of
  have hl : bytes.val.length = EK.val := bytes.property
  simp [lift, Array.to_slice, core.slice.Slice.last_chunk, hl, hE,
    core.option.Option.expect, ekRho, specBytes, slice, List.map_drop]

/-- `expand` decodes t̂, expands Â from the key's ρ and hashes the key, when Â's SampleNTT runs
fill. -/
@[step]
theorem expand_spec (K : Std.Usize) {EK : Std.Usize} (CT : Std.Usize)
    (hP : Params K EK CT) (bytes : Std.Array Std.U8 EK)
    (hF : Fills (ekRho K.val (specBytes bytes.val)) K.val) :
    mlkem.EncapsulationKey.expand K CT bytes ⦃ e => e.bytes = bytes ∧ EkOk e ⦄ := by
  unfold mlkem.EncapsulationKey.expand
  step with rho_of_spec K CT bytes hP.ek as ⟨rho, hrho⟩
  step with expand_a_t_spec K rho hP.k.1 hP.k.2 (by rw [hrho]; exact hF) as ⟨a, ha⟩
  step with with_matrix_spec CT hP bytes a as ⟨e, he1, he2, he3, he4⟩
  refine ⟨he1, fun j hj => ?_, fun m hm => ?_, by rw [he4, he1]⟩
  · rw [he1]; exact he3 j hj
  · rw [he1, he2, ← hrho]; exact ha m hm
