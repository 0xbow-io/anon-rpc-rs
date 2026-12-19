/-
The secret-input encoders of `src/mlkem/encode.rs`. `compress{10,5,4}_secret` compute the same
bytes as `compress{10,5,4}`, `ByteEncode_d (Compress_d (polyOf p))` for coefficients in
`(-q, q)`, but first store every compressed value in a scratch array (`compressed10`,
`compressed_small`), pack each group with `word16` or `get` and `squeeze`, and wipe the scratch
array at the end. The wipe is modelled as returning a default array, so its only obligation is
that it succeeds.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeSqueeze

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

theorem enc_mapM_ok {α β : Type} (f : α → Result β) (h : ∀ x, ∃ y, f x = ok y) :
    ∀ l : List α, ∃ l', l.mapM f = ok l' ∧ l'.length = l.length
  | [] => ⟨[], rfl, rfl⟩
  | x :: l => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨l', hl', hlen⟩ := enc_mapM_ok f h l
    refine ⟨y :: l', ?_, by simp [hlen]⟩
    rw [List.mapM_cons, hy, hl']
    simp only [bind_tc_ok]
    rfl

theorem enc_wipe_ok {T : Type} {N : Std.Usize} (W : ml_kem.ct_wipe.wipe.Wipe T)
    (hW : ∀ x, ∃ y, W.wipe x = ok y) (a : Std.Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe W a ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  obtain ⟨l', hl', hlen⟩ := enc_mapM_ok _ hW a.val
  rw [hl']
  have : l'.length = N.val := by rw [hlen]; exact a.property
  simp [this]

/-- Wiping the scratch array of compressed values always succeeds. -/
@[step] theorem enc_wipe_u16 {N : Std.Usize} (a : Std.Array Std.U16 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe
      (ct_wipe.wipe.Wipe.Blanket U16.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ :=
  enc_wipe_ok _ (fun _ => ⟨_, rfl⟩) a

@[step] theorem enc_wipe_u8 {N : Std.Usize} (a : Std.Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe
      (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ :=
  enc_wipe_ok _ (fun _ => ⟨_, rfl⟩) a

theorem compressed10_loop_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (t : Array Std.U16 256#usize) (i : Std.Usize) (hi : i.val ≤ 256)
    (ht : ∀ k < i.val, (t.val[k]!).val = cval 10 p k) :
    mlkem.encode.compressed10_loop p t i ⦃ r => ∀ k < 256, (r.val[k]!).val = cval 10 p k ⦄ := by
  unfold mlkem.encode.compressed10_loop
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U16 256#usize × Std.Usize) => 256 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 256 ∧ ∀ k < x.2.2.val, (x.2.1.val[k]!).val = cval 10 p k)
  · rintro ⟨p1, t, i⟩ ⟨hp1, hi, ht⟩
    simp only at hp1 hi ht ⊢
    subst hp1
    unfold mlkem.encode.compressed10_loop.body
    split
    · have hilt : i.val < 256 := by have := N_val; scalar_tac
      step as ⟨i1, hi1⟩
      have hb := bounded_get p1 hp i.val hilt (by scalar_tac)
      step with to_unsigned_coeff i1 (by rw [hi1]; exact hb.1) (by rw [hi1]; exact hb.2) as ⟨i2, hi2, hi2'⟩
      step*
      have hv : i5.val = cval 10 p1 i.val := by
        rw [i5_post, i4_post, i3_post, hi2, toZq_coeff, hi1, cval, ← getElem!_pos]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a_post, arr_set_get! _ _ _ (by scalar_tac)]
      by_cases e : k = i.val
      · rw [itePos e, hv, e]
      · rw [iteNeg e]; exact ht k (by scalar_tac)
    · rw [WP.spec_ok]
      have : i.val = 256 := by have := N_val; scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨rfl, hi, ht⟩


/-- `compressed10 p` holds `Compress_10` of each coefficient of `p`. -/
@[step] theorem compressed10_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329) :
    mlkem.encode.compressed10 p ⦃ t => ∀ k < 256, (t.val[k]!).val = cval 10 p k ⦄ := by
  unfold mlkem.encode.compressed10
  exact compressed10_loop_spec p hp _ 0#usize (by simp) (fun k hk => by simp at hk)

theorem compressed_small_loop_spec (D : Std.U32) (hD : D.val = 4 ∨ D.val = 5)
    (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (t : Array Std.U8 256#usize) (i : Std.Usize) (hi : i.val ≤ 256)
    (ht : ∀ k < i.val, (t.val[k]!).val = cval D.val p k) :
    mlkem.encode.compressed_small_loop D p t i ⦃ r =>
      ∀ k < 256, (r.val[k]!).val = cval D.val p k ⦄ := by
  unfold mlkem.encode.compressed_small_loop
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 256#usize × Std.Usize) => 256 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 256 ∧ ∀ k < x.2.2.val, (x.2.1.val[k]!).val = cval D.val p k)
  · rintro ⟨p1, t, i⟩ ⟨hp1, hi, ht⟩
    simp only at hp1 hi ht ⊢
    subst hp1
    unfold mlkem.encode.compressed_small_loop.body
    split
    · have hilt : i.val < 256 := by have := N_val; scalar_tac
      step as ⟨i1, hi1⟩
      have hb := bounded_get p1 hp i.val hilt (by scalar_tac)
      step with to_unsigned_coeff i1 (by rw [hi1]; exact hb.1) (by rw [hi1]; exact hb.2) as ⟨v, hv, hv'⟩
      have hc : ∀ c : Std.U64, c.val = (Compress D.val (toZq v.val)).val →
          c.val = cval D.val p1 i.val := by
        intro c hc
        rw [hc, hv, toZq_coeff, hi1, cval, ← getElem!_pos]
      apply WP.spec_bind (Pₘ := fun c : Std.U64 => c.val = cval D.val p1 i.val)
      · split
        · rename_i h4
          have : D.val = 4 := by rw [h4]; rfl
          apply WP.spec_mono (compress4_value_spec v hv')
          intro c h; apply hc; rw [h, this]
        · rename_i h4
          have : D.val = 5 := by
            rcases hD with h | h
            · exfalso; apply h4; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
            · exact h
          apply WP.spec_mono (compress_value_spec 5#u32 v (by simp) hv')
          intro c h; apply hc; rw [h, this]; rfl
      intro c hcv
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      have hD8 : D.val < 8 := by omega
      step as ⟨i3, hi3, _⟩
      have hi3v : i3.val = 2 ^ D.val := by
        rw [hi3, U8.size_eq]; rcases hD with h | h <;> rw [h] <;> rfl
      have : 1 ≤ i3.val := by rw [hi3v]; exact Nat.one_le_two_pow
      step*
      have hclt : c.val < 2 ^ D.val := by rw [hcv, cval]; exact (Compress _ _).isLt
      have hDle : D.val ≤ 8 := by omega
      have hv5 : i5.val = cval D.val p1 i.val := by
        rw [i5_post, UScalar.val_and, i4_post, hi3v, Nat.and_two_pow_sub_one_eq_mod, hi2,
          ← getElem!_pos, ha, le_byte_val c 0 (by simp), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hclt (by
            calc 2 ^ D.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hDle
              _ = 256 := rfl)),
          Nat.mod_eq_of_lt hclt, hcv]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a1_post, arr_set_get! _ _ _ (by scalar_tac)]
      by_cases e : k = i.val
      · rw [itePos e, hv5, e]
      · rw [iteNeg e]; exact ht k (by scalar_tac)
    · rw [WP.spec_ok]
      have : i.val = 256 := by have := N_val; scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨rfl, hi, ht⟩


/-- `compressed_small D p`, for `D` of 4 or 5, holds `Compress_D` of each coefficient of `p`. -/
@[step] theorem compressed_small_spec (D : Std.U32) (hD : D.val = 4 ∨ D.val = 5)
    (p : mlkem.poly.Poly) (hp : Bounded p 3329) :
    mlkem.encode.compressed_small D p ⦃ t => ∀ k < 256, (t.val[k]!).val = cval D.val p k ⦄ := by
  unfold mlkem.encode.compressed_small
  exact compressed_small_loop_spec D hD p hp _ 0#usize (by simp) (fun k hk => by simp at hk)


theorem packed_congr (d n : Nat) (hd : 0 < d) (c c' : Nat → Nat) (w : Nat)
    (h : ∀ k < n, c k = c' k) (hw : Packed d n c w) : Packed d n c' w := by
  intro m
  rw [hw m]
  by_cases hm : m < d * n
  · rw [h (m / d) ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hm))]
  · simp [hm]

theorem compress10_secret_loop_spec (p : mlkem.poly.Poly) (t : Array Std.U16 256#usize)
    (ht : ∀ k < 256, (t.val[k]!).val = cval 10 p k) (out : Array Std.U8 320#usize)
    (i : Std.Usize) (hi : i.val ≤ 64) (hok : EncOk 10 (cval 10 p) out.val (5 * i.val)) :
    mlkem.encode.compress10_secret_loop out t i ⦃ out' =>
      EncOk 10 (cval 10 p) out'.val 320 ⦄ := by
  unfold mlkem.encode.compress10_secret_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 320#usize × Std.Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ EncOk 10 (cval 10 p) x.1.val (5 * x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hok⟩
    simp only at hi hok ⊢
    unfold mlkem.encode.compress10_secret_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · have hilt : i.val < 64 := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨w, hw⟩
      have hc : ∀ k < 4, (t.val[4 * i.val + k]!).val = cval 10 p (4 * i.val + k) :=
        fun k hk => ht _ (by omega)
      step with squeeze_10_16_spec w _ hw (fun k hk => by
        rw [hc k hk]; exact (Compress _ _).isLt) as ⟨x, hx⟩
      step as ⟨out1, hout1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi3]
      exact encOk_put 10 4 5 i.val (by omega) (by omega) (cval 10 p) out.val out1.val x.val hok
        (packed_congr 10 4 (by omega) _ _ _ hc hx) (fun k => by rw [hout1 k, hi2])
    · rw [WP.spec_ok]
      have : i.val = 64 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨hi, hok⟩

/-- `compress10_secret` writes the same bytes as `compress10`, `ByteEncode_10 (Compress_10 p)`
for coefficients in `(-q, q)`. -/
@[step] theorem compress10_secret_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 320#usize) :
    mlkem.encode.compress10_secret p out ⦃ out' =>
      specBytes out'.val = ByteEncode 10 ((polyOf p).map (Compress 10)) ⦄ := by
  unfold mlkem.encode.compress10_secret
  step with compressed10_spec p hp as ⟨t, ht⟩
  step with compress10_secret_loop_spec p t ht out 0#usize (by simp)
    (by simpa using encOk_zero 10 (cval 10 p) out.val) as ⟨out1, hok⟩
  step
  exact encOk_final 10 (by omega) _ (cval 10 p) (cval_vf 10 p) out1.val (by simp) hok


theorem compress5_secret_loop_spec (p : mlkem.poly.Poly) (t : Array Std.U8 256#usize)
    (ht : ∀ k < 256, (t.val[k]!).val = cval 5 p k) (out : Array Std.U8 160#usize)
    (i : Std.Usize) (hi : i.val ≤ 32) (hok : EncOk 5 (cval 5 p) out.val (5 * i.val)) :
    mlkem.encode.compress5_secret_loop out t i ⦃ out' =>
      EncOk 5 (cval 5 p) out'.val 160 ⦄ := by
  unfold mlkem.encode.compress5_secret_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 160#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ EncOk 5 (cval 5 p) x.1.val (5 * x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hok⟩
    simp only at hi hok ⊢
    unfold mlkem.encode.compress5_secret_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · have hilt : i.val < 32 := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨w, hw⟩
      have hw' : Packed 8 8 (fun k => (t.val[8 * i.val + k]!).val) w.val := by
        intro m; rw [hw m, hi3]
      have hc : ∀ k < 8, (t.val[8 * i.val + k]!).val = cval 5 p (8 * i.val + k) :=
        fun k hk => ht _ (by omega)
      step with squeeze_5_8_spec w _ hw' (fun k hk => by
        rw [hc k hk]; exact (Compress _ _).isLt) as ⟨x, hx⟩
      step as ⟨out1, hout1⟩
      step as ⟨i4, hi4⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi4]
      exact encOk_put 5 8 5 i.val (by omega) (by omega) (cval 5 p) out.val out1.val x.val hok
        (packed_congr 5 8 (by omega) _ _ _ hc hx) (fun k => by rw [hout1 k, hi2])
    · rw [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨hi, hok⟩

/-- `compress5_secret` writes the same bytes as `compress5`, `ByteEncode_5 (Compress_5 p)`
for coefficients in `(-q, q)`. -/
@[step] theorem compress5_secret_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 160#usize) :
    mlkem.encode.compress5_secret p out ⦃ out' =>
      specBytes out'.val = ByteEncode 5 ((polyOf p).map (Compress 5)) ⦄ := by
  unfold mlkem.encode.compress5_secret
  step with compressed_small_spec 5#u32 (by simp) p hp as ⟨t, ht⟩
  step with compress5_secret_loop_spec p t ht out 0#usize (by simp)
    (by simpa using encOk_zero 5 (cval 5 p) out.val) as ⟨out1, hok⟩
  step
  exact encOk_final 5 (by omega) _ (cval 5 p) (cval_vf 5 p) out1.val (by simp) hok

theorem compress4_secret_loop_spec (p : mlkem.poly.Poly) (t : Array Std.U8 256#usize)
    (ht : ∀ k < 256, (t.val[k]!).val = cval 4 p k) (out : Array Std.U8 128#usize)
    (i : Std.Usize) (hi : i.val ≤ 32) (hok : EncOk 4 (cval 4 p) out.val (4 * i.val)) :
    mlkem.encode.compress4_secret_loop out t i ⦃ out' =>
      EncOk 4 (cval 4 p) out'.val 128 ⦄ := by
  unfold mlkem.encode.compress4_secret_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 128#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ EncOk 4 (cval 4 p) x.1.val (4 * x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hok⟩
    simp only at hi hok ⊢
    unfold mlkem.encode.compress4_secret_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · have hilt : i.val < 32 := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨w, hw⟩
      have hw' : Packed 8 8 (fun k => (t.val[8 * i.val + k]!).val) w.val := by
        intro m; rw [hw m, hi3]
      have hc : ∀ k < 8, (t.val[8 * i.val + k]!).val = cval 4 p (8 * i.val + k) :=
        fun k hk => ht _ (by omega)
      step with squeeze_4_8_spec w _ hw' (fun k hk => by
        rw [hc k hk]; exact (Compress _ _).isLt) as ⟨x, hx⟩
      step as ⟨out1, hout1⟩
      step as ⟨i4, hi4⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi4]
      exact encOk_put 4 8 4 i.val (by omega) (by omega) (cval 4 p) out.val out1.val x.val hok
        (packed_congr 4 8 (by omega) _ _ _ hc hx) (fun k => by rw [hout1 k, hi2])
    · rw [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨hi, hok⟩

/-- `compress4_secret` writes the same bytes as `compress4`, `ByteEncode_4 (Compress_4 p)`
for coefficients in `(-q, q)`. -/
@[step] theorem compress4_secret_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 128#usize) :
    mlkem.encode.compress4_secret p out ⦃ out' =>
      specBytes out'.val = ByteEncode 4 ((polyOf p).map (Compress 4)) ⦄ := by
  unfold mlkem.encode.compress4_secret
  step with compressed_small_spec 4#u32 (by simp) p hp as ⟨t, ht⟩
  step with compress4_secret_loop_spec p t ht out 0#usize (by simp)
    (by simpa using encOk_zero 4 (cval 4 p) out.val) as ⟨out1, hok⟩
  step
  exact encOk_final 4 (by omega) _ (cval 4 p) (cval_vf 4 p) out1.val (by simp) hok

end MlKemCrate.Encode
