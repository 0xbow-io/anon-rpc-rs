/-
ML-KEM.KeyGen_internal (FIPS 203 Algorithm 16, with K-PKE.KeyGen, Algorithm 13) as
`DecapsulationKey::from_seed` computes it. The key it returns is the one `decapsulate_spec` takes:
`DkOk` of the specification's decapsulation key. The Rust writes t̂ straight into the encapsulation
key's bytes and keeps ŝ in the NTT domain, reduced, so ŝ is ByteDecode₁₂ of the specification's
`dk_PKE` (`byteDecode12_byteEncode12`). Â's SampleNTT runs must fill within the code's 280 passes
(`Fills`), or the code panics (`sample_ntt_bound`).
-/
import MlKemCrate.Proofs.Kem
import MlKemCrate.Proofs.KeyCheck

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate
open Sample

theorem Params.dk_le {K EK CT : Std.Usize} (h : Params K EK CT) : 768 * K.val + 96 ≤ 3168 := by
  rcases h with h | h <;> omega

@[step]
theorem dk_assert_parameters_spec {E : Type} {K EK CT : Std.Usize} (DK : Std.Usize)
    (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT)) (hP : Params K EK CT)
    (hDK : DK.val = 768 * K.val + 96) :
    mlkem.DecapsulationKey.assert_parameters DK W ⦃ _ => True ⦄ := by
  unfold mlkem.DecapsulationKey.assert_parameters mlkem.decapsulation_key_len
  have hK := hP.k
  have hP3 : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  step with assert_parameters_spec hP
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have : DK = i2 := UScalar.eq_of_val_eq (by rw [hDK, hi2, hi1, hi, hP3])
  simp [massert, this]

/-- Polynomial `m` of `noise` is NTT of `noise0`'s, reduced, below `n`, and `noise0`'s from `n`. -/
def NttAll {K : Std.Usize} (noise0 noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize)
    (n : Nat) : Prop :=
  (∀ m < n, polyOf (noiseAt noise m) = NTT (polyOf (noiseAt noise0 m)) ∧
    Bounded (noiseAt noise m) 1665) ∧
  (∀ m, n ≤ m → m < 2 * K.val → noiseAt noise m = noiseAt noise0 m)

theorem from_seed_loop0_spec {K : Std.Usize} (hK0 : 0 < K.val) (hK4 : K.val ≤ 4)
    (noise0 noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize) (index : Std.Usize)
    (hi : index.val ≤ 2 * K.val) (hb : ∀ m < 2 * K.val, Bounded (noiseAt noise0 m) 3329)
    (hinv : NttAll noise0 noise index.val) :
    mlkem.DecapsulationKey.from_seed_loop0 noise index ⦃ r => NttAll noise0 r (2 * K.val) ⦄ := by
  unfold mlkem.DecapsulationKey.from_seed_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize × Std.Usize) => 2 * K.val - x.2.val)
    (fun x => x.2.val ≤ 2 * K.val ∧ NttAll noise0 x.1 x.2.val)
  · rintro ⟨noise, index⟩ ⟨hi, h1, h2⟩
    simp only at hi h1 h2 ⊢
    unfold mlkem.DecapsulationKey.from_seed_loop0.body
    step as ⟨n2, hn2⟩
    split
    · rename_i hlt
      have hlt' : index.val < 2 * K.val := by have : index.val < n2.val := hlt; omega
      have hd : index.val / K.val < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hm : index.val % K.val < K.val := Nat.mod_lt _ hK0
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with Array.index_mut_usize_spec noise i1 (by simp; omega) as ⟨a, back, ha, hback⟩
      step with Array.index_mut_usize_spec a i2 (by rw [Std.Array.length]; simp; omega)
        as ⟨p, back1, hp, hback1⟩
      have ea : a = noise.val[i1.val]! := by rw [ha]; exact (getElem!_pos _ _ _).symm
      have hp' : p = noiseAt noise0 index.val := by
        rw [hp, ← h2 index.val (le_refl _) hlt', noiseAt, ← hi1, ← hi2, ← ea]
        exact (getElem!_pos _ _ _).symm
      step with ntt_spec p (by rw [hp']; exact hb _ hlt') as ⟨p1, hn1, hn2⟩
      step with reduce_spec p1 as ⟨p2, hr1, hr2⟩
      step as ⟨index1, hidx⟩
      have hset : ∀ m < 2 * K.val, noiseAt (back (back1 p2)) m =
          if m = index.val then p2 else noiseAt noise m := by
        intro m hm2
        rw [hback, hback1, noiseAt_set noise i1 i2 (by omega) (by omega) p2 a ea m hm2]
        simp only [hi1, hi2, div_mod_iff]
      refine ⟨by omega, ⟨fun m hm2 => ?_, fun m hm1 hm2 => ?_⟩, by omega⟩
      · rw [hset m (by omega)]
        by_cases e : m = index.val
        · rw [ite_pos' e, hr1, hn1, hp', e]
          exact ⟨rfl, fun j hj => by have := hr2 j hj; omega⟩
        · rw [ite_neg' e]; exact h1 m (by omega)
      · rw [hset m hm2, ite_neg' (by omega)]; exact h2 m (by omega) hm2
    · rename_i hnot
      have : index.val = 2 * K.val := by have : ¬ index.val < n2.val := hnot; omega
      simp only [WP.spec_ok]
      rw [this] at h1 h2
      exact ⟨h1, h2⟩
  · exact ⟨hi, hinv⟩

theorem from_seed_row_spec {K : Std.Usize} (a_t : Std.Array (Std.Array mlkem.poly.Poly K) K)
    (r : Std.Usize) (hr : r.val < K.val) (row : Std.Array mlkem.poly.Poly K) (column : Std.Usize)
    (hc : column.val ≤ K.val)
    (hinv : ∀ c < column.val, row.val[c]! = (a_t.val[c]!).val[r.val]!) :
    mlkem.DecapsulationKey.from_seed_loop1_loop0 a_t r row column ⦃ row' =>
      ∀ c < K.val, row'.val[c]! = (a_t.val[c]!).val[r.val]! ⦄ := by
  unfold mlkem.DecapsulationKey.from_seed_loop1_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array mlkem.poly.Poly K × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ ∀ c < x.2.val, x.1.val[c]! = (a_t.val[c]!).val[r.val]!)
  · rintro ⟨row, column⟩ ⟨hc, ho⟩
    simp only at hc ho ⊢
    unfold mlkem.DecapsulationKey.from_seed_loop1_loop0.body
    split
    · rename_i hlt
      have hlt' : column.val < K.val := hlt
      step with Array.index_usize_spec a_t column (by simp; omega) as ⟨a, ha⟩
      step with Array.index_usize_spec a r (by simp; omega) as ⟨p, hp⟩
      step with Array.update_spec row column p (by simp; omega) as ⟨row1, hrow1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, fun c hc2 => ?_, by omega⟩
      rw [hrow1, arr_set_get! _ _ _ _ (by omega)]
      by_cases e : c = column.val
      · rw [ite_pos' e, hp, ha, e]
        rw [arr_get_eq _ _ hr, arr_get_eq _ _ hlt']
      · rw [ite_neg' e]; exact ho c (by omega)
    · rename_i hnot
      have : column.val = K.val := by have : ¬ column.val < K.val := hnot; omega
      simp only [WP.spec_ok]
      rw [this] at ho
      exact ho
  · exact ⟨hc, hinv⟩

/-- `D · 2^-16 · 2^16 = D`: `to_mont` undoes `basemul_acc`'s Montgomery factor. -/
theorem mont_cancel (D : Poly) : (D.map (· * montInv)).map (· * toZq 65536) = D := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  exact zq_cancel _

theorem window_congr (l l' : List Std.U8) (o n : Nat) (hl : o + n ≤ l.length)
    (hl' : o + n ≤ l'.length) (h : ∀ k, o ≤ k → k < o + n → l'[k]! = l[k]!) :
    Encode.window l' o n = Encode.window l o n := by
  apply List.ext_getElem (by rw [Encode.window_length _ _ _ hl, Encode.window_length _ _ _ hl'])
  intro k h1 h2
  have hk : k < n := by rw [Encode.window_length _ _ _ hl'] at h1; exact h1
  have e1 := Encode.window_get! l' o n k hk hl'
  have e2 := Encode.window_get! l o n k hk hl
  rw [getElem!_pos (Encode.window l' o n) k h1] at e1
  rw [getElem!_pos (Encode.window l o n) k h2] at e2
  rw [e1, e2, h (o + k) (by omega) (by omega)]

/-- Row `r` of t̂ as `from_seed` computes it: row `r` of Â (column `r` of `a_t`) times ŝ, plus
ê[r]. -/
def tRust {K : Std.Usize} (a_t : Std.Array (Std.Array mlkem.poly.Poly K) K)
    (noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize) (r : Nat) : Poly :=
  polyAdd ((List.range K.val).foldl (fun acc c => polyAdd acc
      (MultiplyNTTs (polyOf ((a_t.val[c]!).val[r]!)) (polyOf ((noise.val[0]!).val[c]!)))) polyZero)
    (polyOf ((noise.val[1]!).val[r]!))

/-- The bytes of t̂'s rows below `n` are their ByteEncode₁₂, and from `384 n` the bytes of `ek0`. -/
def EkRows {K EK : Std.Usize} (a_t : Std.Array (Std.Array mlkem.poly.Poly K) K)
    (noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize) (ek0 ek : Std.Array Std.U8 EK)
    (n : Nat) : Prop :=
  (∀ r < n, specBytes (Encode.window ek.val (384 * r) 384) = ByteEncode 12 (tRust a_t noise r)) ∧
  (∀ k, 384 * n ≤ k → ek.val[k]! = ek0.val[k]!)

theorem from_seed_loop1_spec {K EK CT : Std.Usize} (hP : Params K EK CT)
    (a_t : Std.Array (Std.Array mlkem.poly.Poly K) K)
    (ha : ∀ m < K.val * K.val, InRange (matAt a_t m))
    (noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize)
    (hn0 : ∀ t < K.val, Bounded ((noise.val[0]!).val[t]!) 1665)
    (hn1 : ∀ t < K.val, Bounded ((noise.val[1]!).val[t]!) 1665)
    (ek0 ek : Std.Array Std.U8 EK) (r : Std.Usize) (hr : r.val ≤ K.val)
    (hinv : EkRows a_t noise ek0 ek r.val) :
    mlkem.DecapsulationKey.from_seed_loop1 a_t noise ek r ⦃ ek' =>
      EkRows a_t noise ek0 ek' K.val ⦄ := by
  have hK := hP.k
  have hE := hP.ek
  have hP3 : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  unfold mlkem.DecapsulationKey.from_seed_loop1
  apply loop.spec_decr_nat
    (fun (x : Std.Array Std.U8 EK × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ EkRows a_t noise ek0 x.1 x.2.val)
  · rintro ⟨ek, r⟩ ⟨hr, h1, h2⟩
    simp only at hr h1 h2 ⊢
    unfold mlkem.DecapsulationKey.from_seed_loop1.body
    split
    · rename_i hlt
      have hlt' : r.val < K.val := hlt
      step with from_seed_row_spec a_t r hlt' _ 0#usize (by simp) (by simp) as ⟨row, hrow⟩
      step with Array.index_usize_spec noise 0#usize (by simp) as ⟨a, ha0⟩
      have ea : a = noise.val[0]! := by rw [ha0, arr_get_eq _ _ (by simp)]
      have hrowb : ∀ c < K.val, Bounded (row.val[c]!) 4096 := by
        intro c hc
        have hdm := div_mod_entry K.val c r.val hlt'
        have := ha (c * K.val + r.val) (by nlinarith)
        rw [matAt, hdm.1, hdm.2] at this
        rw [hrow c hc]; exact inRange_bounded _ this
      step with basemul_acc_spec mlkem.poly.Poly.ZERO row a hK.2 hrowb (by rw [ea]; exact hn0)
        as ⟨t1, hb1, hb2⟩
      step with to_mont_spec t1 as ⟨t2, hm1, hm2⟩
      step with Array.index_usize_spec noise 1#usize (by simp) as ⟨a1, ha1⟩
      step with Array.index_usize_spec a1 r (by simp; omega) as ⟨p, hp⟩
      have ep : p = (noise.val[1]!).val[r.val]! := by
        rw [hp, arr_get_eq _ _ hlt', ha1, arr_get_eq _ _ (by simp)]
      step with add_assign_spec t2 p 3329 1665 hm2 (by rw [ep]; exact hn1 _ hlt') (by norm_num)
        as ⟨t3, hd1, hd2⟩
      step with reduce_spec t3 as ⟨t4, hr1, hr2⟩
      have hmul : r.val * mlkem.encode.POLY_BYTES.val ≤ 4 * 384 := by
        rw [hP3]; exact Nat.mul_le_mul (by omega) (le_refl _)
      step as ⟨o, ho⟩
      have eo : o.val = 384 * r.val := by rw [ho, hP3, Nat.mul_comm]
      have hle : 384 * (r.val + 1) ≤ 384 * K.val := Nat.mul_le_mul_left _ (by omega)
      step with Encode.encode12_at_spec t4 (fun k hk => by have := hr2 k hk; omega) ek o
        (by rw [eo, hE]; omega) as ⟨ek1, he1, he2⟩
      step as ⟨r1, hr1'⟩
      have hl : ek.val.length = EK.val := ek.property
      have hl1 : ek1.val.length = EK.val := ek1.property
      refine ⟨by omega, ⟨fun r' hr' => ?_, fun k hk => ?_⟩, by omega⟩
      · by_cases e : r' = r.val
        · rw [e, ← eo, he1, hr1, hd1, hm1, hb2, mont_cancel, ep]
          have hf := polyFoldl_congr K.val
            (fun j => MultiplyNTTs (vecOf row)[j]! (vecOf a)[j]!)
            (fun j => MultiplyNTTs (polyOf ((a_t.val[j]!).val[r.val]!))
              (polyOf ((noise.val[0]!).val[j]!)))
            (fun j hj => by
              rw [vecOf_getElem! _ _ hj, vecOf_getElem! _ _ hj, hrow j hj, ea]) polyZero
          unfold tRust dot
          rw [hf]
        · rw [window_congr ek.val ek1.val (384 * r') 384 (by rw [hl, hE]; omega)
            (by rw [hl1, hE]; omega) (fun k hk1 hk2 => he2 k (by rw [eo]; omega))]
          exact h1 r' (by omega)
      · rw [he2 k (by rw [eo]; omega)]
        exact h2 k (by omega)
    · rename_i hnot
      have : r.val = K.val := by have : ¬ r.val < K.val := hnot; omega
      simp only [WP.spec_ok]
      rw [this] at h1 h2
      exact ⟨h1, h2⟩
  · exact ⟨hr, hinv⟩

theorem from_seed_loop2_spec (K : Std.Usize) {EK : Std.Usize} (hK4 : K.val ≤ 4)
    (hE : EK.val = 384 * K.val + 32) (rho : Std.Array Std.U8 32#usize) (ek1 ek : Std.Array Std.U8 EK)
    (b : Std.Usize) (hb : b.val ≤ 32)
    (hinv : (∀ j < b.val, ek.val[384 * K.val + j]! = rho.val[j]!) ∧
      ∀ k < 384 * K.val, ek.val[k]! = ek1.val[k]!) :
    mlkem.DecapsulationKey.from_seed_loop2 K rho ek b ⦃ ek' =>
      (∀ j < 32, ek'.val[384 * K.val + j]! = rho.val[j]!) ∧
      ∀ k < 384 * K.val, ek'.val[k]! = ek1.val[k]! ⦄ := by
  have hP3 : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  unfold mlkem.DecapsulationKey.from_seed_loop2
  apply loop.spec_decr_nat
    (fun (x : Std.Array Std.U8 EK × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ (∀ j < x.2.val, x.1.val[384 * K.val + j]! = rho.val[j]!) ∧
      ∀ k < 384 * K.val, x.1.val[k]! = ek1.val[k]!)
  · rintro ⟨ek, b⟩ ⟨hb, h1, h2⟩
    simp only at hb h1 h2 ⊢
    unfold mlkem.DecapsulationKey.from_seed_loop2.body
    split
    · rename_i hlt
      have hlt' : b.val < 32 := hlt
      step with Array.index_usize_spec rho b (by simp; omega) as ⟨x, hx⟩
      have hmul : K.val * mlkem.encode.POLY_BYTES.val ≤ 4 * 384 := by
        rw [hP3]; exact Nat.mul_le_mul hK4 (le_refl _)
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have ei2 : i2.val = 384 * K.val + b.val := by rw [hi2, hi1, hP3, Nat.mul_comm]
      step with Array.update_spec ek i2 x (by simp; omega) as ⟨ek', hek'⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, fun j hj => ?_, fun k hk => ?_, by omega⟩
      · rw [hek', arr_set_get! _ _ _ _ (by omega), ei2]
        by_cases e : j = b.val
        · rw [ite_pos' (by omega), hx, e, arr_get_eq _ _ hlt']
        · rw [ite_neg' (by omega)]; exact h1 j (by omega)
      · rw [hek', arr_set_get! _ _ _ _ (by omega), ite_neg' (by omega)]; exact h2 k hk
    · rename_i hnot
      have : b.val = 32 := by have : ¬ b.val < 32 := hnot; omega
      simp only [WP.spec_ok]
      rw [this] at h1
      exact ⟨h1, h2⟩
  · exact ⟨hb, hinv⟩

theorem slice_app (A B C : Bytes) (a b : Nat) (ha : A.length = a) (hb : a + B.length = b) :
    slice (A ++ B ++ C) a b = B := by
  subst ha hb
  simp [slice, List.append_assoc]

theorem flatMap_range_length (m : Nat) (f : Nat → Bytes) :
    ∀ n, (∀ i < n, (f i).length = m) → ((List.range n).flatMap f).length = m * n
  | 0, _ => by simp
  | n + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      flatMap_range_length m f n (fun i hi => hf i (by omega))]
    simp [hf n (by omega), Nat.mul_succ]

/-- Block `t` of `m` bytes of a concatenation of `m`-byte blocks is the `t`-th block. -/
theorem slice_flatMap_range (m : Nat) (f : Nat → Bytes) :
    ∀ n, (∀ i < n, (f i).length = m) → ∀ t < n,
      slice ((List.range n).flatMap f) (m * t) (m * t + m) = f t
  | 0, _, t, ht => absurd ht (by omega)
  | n + 1, hf, t, ht => by
    have hX := flatMap_range_length m f n (fun i hi => hf i (by omega))
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases e : t < n
    · rw [← slice_flatMap_range m f n (fun i hi => hf i (by omega)) t e]
      have h1 : m * t + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ e
      simp only [slice, Nat.add_sub_cancel_left]
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · have : t = n := by omega
      subst this
      simp only [slice, Nat.add_sub_cancel_left]
      rw [List.drop_left' hX]
      exact List.take_of_length_le (by rw [hf t (by omega)])

theorem list_ext_get! (l l' : List Std.U8) (hl : l.length = l'.length)
    (h : ∀ k < l.length, l[k]! = l'[k]!) : l = l' := by
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k h1
  rwa [getElem!_pos l k h1, getElem!_pos l' k h2] at this

/-- The encapsulation key `from_seed` writes: t̂'s rows, then ρ. -/
theorem ek_assemble (K : Nat) {EK : Std.Usize} (hE : EK.val = 384 * K + 32)
    (ek : Std.Array Std.U8 EK) (enc : Nat → Bytes) (rho : Std.Array Std.U8 32#usize)
    (h1 : ∀ r < K, specBytes (Encode.window ek.val (384 * r) 384) = enc r)
    (h2 : ∀ j < 32, ek.val[384 * K + j]! = rho.val[j]!) :
    specBytes ek.val = (List.range K).flatMap enc ++ specBytes rho.val := by
  have hl : ek.val.length = EK.val := ek.property
  have hr : rho.val.length = 32 := rho.property
  have hs : (specBytes ek.val).length = 384 * K + 32 := by simp [specBytes, hl, hE]
  rw [← List.take_append_drop (384 * K) (specBytes ek.val)]
  congr 1
  · have := slice_chunks (specBytes ek.val) 384 K (by omega)
    simp only [slice, List.drop_zero, Nat.sub_zero] at this
    rw [this]
    apply flatMap_range_congr
    intro i hi
    rw [← h1 i hi, specBytes_window]
    simp [slice, Nat.mul_succ]
  · have hw : Encode.window ek.val (384 * K) 32 = rho.val := by
      apply list_ext_get! _ _ (by rw [Encode.window_length _ _ _ (by omega), hr])
      intro k hk
      rw [Encode.window_length _ _ _ (by omega)] at hk
      rw [Encode.window_get! _ _ _ _ hk (by omega), h2 k hk]
    rw [← hw, specBytes_window]
    simp only [slice]
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]

theorem rowOf_map (k : Nat) (f : Nat → Poly) (g : Poly → Poly) :
    (rowOf k f).map g = rowOf k fun t => g (f t) := by
  simp [rowOf]

theorem matMulVec_get! (k : Nat) (A : PolyMat) (y : PolyVec) (t : Nat) (ht : t < k) :
    (matMulVec k A y)[t]! =
      (List.range k).foldl (fun acc j => polyAdd acc (MultiplyNTTs (A[t]!)[j]! y[j]!)) polyZero := by
  unfold matMulVec
  rw [getElem!_pos _ _ (by simp [ht])]
  simp

theorem matMulVec_size (k : Nat) (A : PolyMat) (y : PolyVec) : (matMulVec k A y).size = k := by
  simp [matMulVec]

theorem byteEncode12Vec_rowOf (k : Nat) (f : Nat → Poly) :
    ByteEncode12Vec (rowOf k f) = (List.range k).flatMap fun t => ByteEncode 12 (f t) := by
  simp [ByteEncode12Vec, rowOf, List.flatMap_map]

@[step]
theorem split_at_spec {T : Type} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.split_at s n ⦃ a b => a.val = s.val.take n.val ∧ b.val = s.val.drop n.val ⦄ := by
  simp [core.slice.Slice.split_at, h]

/-- ML-KEM.KeyGen_internal (FIPS 203 Algorithm 16) for the parameter set `P` of rank `K`, from the
seed `d ‖ z`: the key is `DkOk` of the specification's decapsulation key, and its encapsulation key
holds the specification's. -/
theorem from_seed_spec {E : Type} {K EK CT DK : Std.Usize}
    (hP : Params K EK CT) (hDK : DK.val = 768 * K.val + 96)
    (W : mlkem.Wrapper E (mlkem.EncapsulationKey K EK CT))
    (hW : ∀ e, ∃ w, W.wrap e = ok w ∧ W.inner w = ok e)
    (seed : Std.Array Std.U8 64#usize) (P : ParamSet) (hPk : P.k = K.val) (hη₁ : P.η₁ = 2)
    (hF : Fills (G (slice (specBytes seed.val) 0 32 ++ [byte K.val])).1 K.val) :
    mlkem.DecapsulationKey.from_seed DK W seed ⦃ dk =>
      ∃ ek dkB, KeyGen_internal P (slice (specBytes seed.val) 0 32)
          (slice (specBytes seed.val) 32 64) = some (ek, dkB) ∧
        DkOk W dk dkB ∧ dkB.length = 768 * K.val + 96 ∧
        ∃ e, W.inner dk.ek = ok e ∧ specBytes e.bytes.val = ek ⦄ := by
  have hK4 := hP.k
  have hE := hP.ek
  have hsl : seed.val.length = 64 := seed.property
  unfold mlkem.DecapsulationKey.from_seed
  step with dk_assert_parameters_spec DK W hP hDK
  step as ⟨s, s_post⟩
  step as ⟨d, z, d_post, z_post⟩
  step as ⟨hash_g, hash_g_post⟩
  step as ⟨hash_g1, hash_g1_post⟩
  step with index_spec K (by omega) as ⟨i, i_post⟩
  step as ⟨s1, s1_post⟩
  step as ⟨hash_g2, hash_g2_post⟩
  step with sha3_512_finalize_spec as ⟨rho_sigma, rho_sigma_post⟩
  step as ⟨rho, sigma, rho_post, sigma_post⟩
  have hsv : s.val = seed.val := by rw [s_post, Std.Array.val_to_slice]
  have hd : specBytes d.val = slice (specBytes seed.val) 0 32 := by
    rw [d_post, hsv]; simp [slice, specBytes, List.map_take]
  have hG : G (slice (specBytes seed.val) 0 32 ++ [byte K.val]) =
      (specBytes rho.val, specBytes sigma.val) := by
    have hrs : specBytes rho_sigma.val = SHA3_512 (slice (specBytes seed.val) 0 32 ++ [byte K.val]) := by
      rw [rho_sigma_post, s1_post, ← hd]
      simp [specBytes, Array.to_slice, Array.make, specByte_eq_byte i K.val i_post]
    rw [rho_post, sigma_post, specBytes_take, specBytes_drop, hrs]
    rfl
  step with expand_a_t_spec K rho hK4.1 hK4.2 (by
    have := hF; rw [hG] at this; exact this) as ⟨a_t, hAt⟩
  step with noise_vectors_spec sigma _ hK4.2 as ⟨noise1, noise1_post⟩
  have hrow0 : ∀ (n : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize) t, t < K.val →
      noiseAt n t = (n.val[0]!).val[t]! := by
    intro n t ht; unfold noiseAt; rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
  have hrow1 : ∀ (n : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize) t, t < K.val →
      noiseAt n (K.val + t) = (n.val[1]!).val[t]! := by
    intro n t ht
    have := div_mod_entry K.val 1 t ht
    rw [Nat.one_mul] at this
    unfold noiseAt; rw [this.1, this.2]
  step with from_seed_loop0_spec hK4.1 hK4.2 noise1 noise1 0#usize (by simp)
    (fun m hm => bounded_of_cbd _ _ (by norm_num) (noise1_post m hm).2)
    ⟨fun m hm => absurd hm (by simp), fun _ _ _ => rfl⟩ as ⟨noise2, hN⟩
  obtain ⟨hN1, -⟩ := hN
  have hn0 : ∀ t < K.val, Bounded ((noise2.val[0]!).val[t]!) 1665 := fun t ht => by
    rw [← hrow0 noise2 t ht]; exact (hN1 t (by omega)).2
  have hn1 : ∀ t < K.val, Bounded ((noise2.val[1]!).val[t]!) 1665 := fun t ht => by
    rw [← hrow1 noise2 t ht]; exact (hN1 (K.val + t) (by omega)).2
  step with from_seed_loop1_spec hP a_t (fun m hm => (hAt m hm).2) noise2 hn0 hn1
    (Array.repeat EK 0#u8) _ 0#usize (by simp) ⟨fun r hr => absurd hr (by simp), fun _ _ => rfl⟩
    as ⟨ek1, hek1⟩
  obtain ⟨hek1a, -⟩ := hek1
  step with from_seed_loop2_spec K hK4.2 hE rho ek1 ek1 0#usize (by simp)
    ⟨fun j hj => absurd hj (by simp), fun _ _ => rfl⟩ as ⟨ek2, h2a, h2b⟩
  step*
  obtain ⟨w, hw1, hw2⟩ := hW ek3
  have hzl : z.length = (32#usize).val := by
    simp [Slice.length, z_post, hsv, hsl]
  simp only [hw1, core.array.TryFromArrayCopySlice.try_from, hzl, _root_.dite_true,
    core.result.Result.expect, bind_ok, WP.spec_ok]
  have hl2 : ek2.val.length = EK.val := ek2.property
  have hl1 : ek1.val.length = EK.val := ek1.property
  set ρ := specBytes rho.val with hρ
  set σ := specBytes sigma.val with hσ
  let M : Nat → Nat → Poly := fun i j => polyOf (matAt a_t (j * K.val + i))
  have hM : ∀ i < P.k, ∀ j < P.k, SampleNTT XOF
      ((G (slice (specBytes seed.val) 0 32 ++ [byte P.k])).1 ++ [byte j, byte i]) = some (M i j) := by
    intro i hi j hj
    rw [hPk] at hi hj ⊢
    rw [hG]
    have e := (hAt (j * K.val + i) (by nlinarith)).1
    have hdm := div_mod_entry K.val j i hi
    rw [hdm.1, hdm.2] at e
    exact e
  have hS : ∀ t < K.val, polyOf ((noise2.val[0]!).val[t]!) =
      NTT (SamplePolyCBD 2 (PRF 2 σ (byte t))) := by
    intro t ht
    rw [← hrow0 noise2 t ht, (hN1 t (by omega)).1, hrow0 noise1 t ht, ← hrow0 noise1 t ht,
      (noise1_post t (by omega)).1]
  have hEe : ∀ t < K.val, polyOf ((noise2.val[1]!).val[t]!) =
      NTT (SamplePolyCBD 2 (PRF 2 σ (byte (K.val + t)))) := by
    intro t ht
    rw [← hrow1 noise2 t ht, (hN1 (K.val + t) (by omega)).1, (noise1_post (K.val + t) (by omega)).1]
  set sS := (rowOf K.val fun t => SamplePolyCBD 2 (PRF 2 σ (byte t))).map NTT with hsS
  set eS := (rowOf K.val fun t => SamplePolyCBD 2 (PRF 2 σ (byte (K.val + t)))).map NTT with heS
  have hX : (matMulVec K.val (matOf K.val M) sS).size = K.val := matMulVec_size _ _ _
  have htR : ∀ r < K.val, (vecAdd (matMulVec K.val (matOf K.val M) sS) eS)[r]! =
      tRust a_t noise2 r := by
    intro r hr
    rw [heS, rowOf_map, vecAdd_get! _ _ _ hX r hr, matMulVec_get! _ _ _ r hr]
    have hf := polyFoldl_congr K.val
      (fun j => MultiplyNTTs ((matOf K.val M)[r]!)[j]! sS[j]!)
      (fun j => MultiplyNTTs (polyOf ((a_t.val[j]!).val[r]!)) (polyOf ((noise2.val[0]!).val[j]!)))
      (fun j hj => by
        have hdm := div_mod_entry K.val j r hr
        rw [matOf_get! _ _ _ _ hr hj, hsS, rowOf_map_get! _ _ _ _ hj, ← hS j hj]
        simp only [M, matAt, hdm.1, hdm.2]) polyZero
    unfold tRust
    rw [hf, hEe r hr]
  set tV := vecAdd (matMulVec K.val (matOf K.val M) sS) eS with htV
  have hekS : specBytes ek2.val = ByteEncode12Vec tV ++ ρ := by
    rw [ek_assemble K.val hE ek2 (fun r => ByteEncode 12 (tRust a_t noise2 r)) rho (fun r hr => by
        rw [window_congr ek1.val ek2.val (384 * r) 384 (by rw [hl1, hE]; omega)
          (by rw [hl2, hE]; omega) (fun k hk1 hk2 => h2b k (by omega))]
        exact hek1a r hr) h2a]
    unfold ByteEncode12Vec
    rw [toList_eq_range_map tV K.val (tRust a_t noise2) (by rw [htV, heS, rowOf_map]; exact vecAdd_size _ _ _ hX) htR,
      List.flatMap_map]
  have hlenS : (ByteEncode12Vec sS).length = 384 * K.val := by
    rw [hsS, rowOf_map, byteEncode12Vec_rowOf,
      flatMap_range_length 384 _ K.val (fun _ _ => byteEncode12_length _)]
  have hlenE : (specBytes ek2.val).length = 384 * K.val + 32 := by simp [specBytes, hl2, hE]
  have hlenH : (H (specBytes ek2.val)).length = 32 := by
    rw [← ek3_post1]; simp [specBytes, ek3.h.property]
  have hzS : specBytes (z.val) = slice (specBytes seed.val) 32 64 := by
    rw [z_post, hsv]
    simp [specBytes, slice, List.map_drop]
  have hlenZ : (slice (specBytes seed.val) 32 64).length = 32 := by
    rw [← hzS]; simp [specBytes, z_post, hsv, hsl]
  have ha3 : a3 = noise2.val[0]! := by
    rw [a3_post, arr_get_eq _ _ (by simp), index_mut_back_post, set1_get0]
  refine ⟨specBytes ek2.val, ByteEncode12Vec sS ++ specBytes ek2.val ++ H (specBytes ek2.val) ++
    slice (specBytes seed.val) 32 64, ?_, ⟨ek3, hw2, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    by simp only [List.length_append, hlenS, hlenE, hlenH, hlenZ]; omega,
    ⟨ek3, hw2, by rw [ek2_post]⟩⟩
  · simp only [KeyGen_internal, kpkeKeyGen_eq P _ M hM, hPk, hη₁, hG, hekS]
    rfl
  · rw [ek2_post]; exact ek3_post
  · intro m hm
    rw [ek2_post, a_t_post, ekRho, hekS]
    have hρl : ρ.length = 32 := by simp [hρ, specBytes]
    have hlt : (ByteEncode12Vec tV).length = 384 * K.val := by
      have := hlenE; rw [hekS, List.length_append] at this; omega
    have := slice_app (ByteEncode12Vec tV) ρ [] (384 * K.val) (384 * K.val + 32) hlt (by omega)
    rw [List.append_nil] at this
    rw [this]; exact hAt m hm
  · rw [ek3_post1, ek2_post]
  · rw [ek2_post, List.append_assoc]
    exact (slice_app (ByteEncode12Vec sS) (specBytes ek2.val) _ (384 * K.val) (768 * K.val + 32)
      hlenS (by rw [hlenE]; omega)).symm
  · rw [ek3_post1]
    exact (slice_app (ByteEncode12Vec sS ++ specBytes ek2.val) (H (specBytes ek2.val)) _
      (768 * K.val + 32) (768 * K.val + 64) (by rw [List.length_append, hlenS, hlenE]; omega)
      (by rw [hlenH])).symm
  · dsimp only
    rw [Array.from_val, hzS]
    have := slice_app (ByteEncode12Vec sS ++ specBytes ek2.val ++ H (specBytes ek2.val))
      (slice (specBytes seed.val) 32 64) [] (768 * K.val + 64) (768 * K.val + 96)
      (by rw [List.length_append, List.length_append, hlenS, hlenE, hlenH]; omega)
      (by rw [hlenZ])
    rw [List.append_nil] at this
    exact this.symm
  · intro t ht
    have h0 : slice (ByteEncode12Vec sS ++ specBytes ek2.val ++ H (specBytes ek2.val) ++
        slice (specBytes seed.val) 32 64) 0 (384 * K.val) = ByteEncode12Vec sS := by
      have := slice_app [] (ByteEncode12Vec sS)
        (specBytes ek2.val ++ H (specBytes ek2.val) ++ slice (specBytes seed.val) 32 64) 0
        (384 * K.val) rfl (by rw [hlenS]; omega)
      simpa only [List.nil_append, List.append_assoc] using this
    show polyOf (a3.val[t]!) = _
    rw [ha3, hS t ht, h0, byteDecode12Vec_get! _ _ _ ht, hsS, rowOf_map, byteEncode12Vec_rowOf,
      slice_flatMap_range 384 _ K.val (fun _ _ => byteEncode12_length _) t ht,
      byteDecode12_byteEncode12]
  · intro t ht
    show Bounded (a3.val[t]!) 4096
    rw [ha3]; exact fun k hk => by have := hn0 t ht k hk; omega

end MlKemCrate
