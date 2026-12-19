/-
`compress{1,4,5,10,11}` of `src/mlkem/encode.rs` write `ByteEncode_d (Compress_d (polyOf p))` for
a polynomial whose coefficients lie in `(-q, q)`, the range the Rust states for its inputs. Each
encoder packs the compressed values of a group of coefficients into one word and stores it with
`put`; the proofs carry `Packed` for the word and `EncOk` for the bytes written so far, and
`encOk_final` turns the finished byte stream into `ByteEncode`.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeWords

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

theorem compress10_inner_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329) (group : Std.Usize)
    (hg : group.val < 64) (w : Std.U64) (i : Std.Usize) (hi : i.val ≤ 4)
    (hw : Packed 10 i.val (fun k => cval 10 p (4 * group.val + k)) w.val) :
    mlkem.encode.compress10_loop0_loop0 p group w i ⦃ r =>
      r.1 = p ∧ Packed 10 4 (fun k => cval 10 p (4 * group.val + k)) r.2.val ⦄ := by
  unfold mlkem.encode.compress10_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.U64 × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 4 ∧
      Packed 10 x.2.2.val (fun k => cval 10 p (4 * group.val + k)) x.2.1.val)
  · rintro ⟨p1, w, i⟩ ⟨hp1, hi, hw⟩
    simp only at hp1 hi hw ⊢
    subst hp1
    unfold mlkem.encode.compress10_loop0_loop0.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb := bounded_get p1 hp i2.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i3 (by rw [hi3]; exact hb.1) (by rw [hi3]; exact hb.2) as ⟨i4, hi4, hi4'⟩
      step as ⟨i5, hi5⟩
      step as ⟨t, ht⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8, _⟩
      step as ⟨w1, hw1⟩
      step as ⟨i9, hi9⟩
      have hc : t.val = cval 10 p1 (4 * group.val + i.val) := by
        rw [ht, hi5, hi4, toZq_coeff, hi3, cval, ← getElem!_pos, hi2, hi1]
      have hclt : t.val < 2 ^ 10 := by rw [ht]; exact (Compress 10 _).isLt
      have hilt : i.val < 4 := by scalar_tac
      have hw1' : w1.val = w.val ||| (cval 10 p1 (4 * group.val + i.val) <<< (10 * i.val)) := by
        have := shl_lt _ (10 * i.val) 10 64 hclt (by omega)
        rw [hw1, UScalar.val_or, hi8, hi6, hi7, U64.size_eq, Nat.mod_eq_of_lt (by simpa using this),
          hc]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi9, hw1']
      exact packed_step 10 i.val (fun k => cval 10 p1 (4 * group.val + k)) w.val (by omega)
        (by rw [← hc]; exact hclt) hw
    · rw [WP.spec_ok]
      have : i.val = 4 := by scalar_tac
      rw [this] at hw
      exact ⟨rfl, hw⟩
  · exact ⟨rfl, hi, hw⟩


theorem compress10_outer_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 320#usize) (group : Std.Usize) (hg : group.val ≤ 64)
    (hok : EncOk 10 (cval 10 p) out.val (5 * group.val)) :
    mlkem.encode.compress10_loop0 p out group ⦃ out' => EncOk 10 (cval 10 p) out'.val 320 ⦄ := by
  unfold mlkem.encode.compress10_loop0
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 320#usize × Std.Usize) => 64 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 64 ∧ EncOk 10 (cval 10 p) x.2.1.val (5 * x.2.2.val))
  · rintro ⟨p1, out, group⟩ ⟨hp1, hg, hok⟩
    simp only at hp1 hg hok ⊢
    subst hp1
    unfold mlkem.encode.compress10_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 64 := by scalar_tac
      step with compress10_inner_spec p1 hp group hg' 0#u64 0#usize (by simp)
        (by simpa using packed_zero 10 (fun k => cval 10 p1 (4 * group.val + k))) as ⟨p2, w, hr1, hr2⟩
      step as ⟨i1, hi1⟩
      step as ⟨out1, hout1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨hr1, by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1]
      exact encOk_put 10 4 5 group.val (by omega) (by omega) (cval 10 p1) out.val out1.val w.val
        hok hr2 (fun k => by rw [hout1 k, hi1])
    · rw [WP.spec_ok]
      have : group.val = 64 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨rfl, hg, hok⟩

/-- `compress10` writes `ByteEncode_10 (Compress_10 p)` for coefficients in `(-q, q)`. -/
@[step] theorem compress10_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 320#usize) :
    mlkem.encode.compress10 p out ⦃ out' =>
      specBytes out'.val = ByteEncode 10 ((polyOf p).map (Compress 10)) ⦄ := by
  unfold mlkem.encode.compress10
  apply WP.spec_mono (compress10_outer_spec p hp out 0#usize (by simp)
    (by simpa using encOk_zero 10 (cval 10 p) out.val))
  intro out' hok
  exact encOk_final 10 (by omega) _ (cval 10 p) (cval_vf 10 p) out'.val (by simp) hok


theorem compress11_inner_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329) (group : Std.Usize)
    (hg : group.val < 32) (w : Std.U128) (i : Std.Usize) (hi : i.val ≤ 8)
    (hw : Packed 11 i.val (fun k => cval 11 p (8 * group.val + k)) w.val) :
    mlkem.encode.compress11_loop0_loop0 p group w i ⦃ r =>
      r.1 = p ∧ Packed 11 8 (fun k => cval 11 p (8 * group.val + k)) r.2.val ⦄ := by
  unfold mlkem.encode.compress11_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.U128 × Std.Usize) => 8 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 8 ∧
      Packed 11 x.2.2.val (fun k => cval 11 p (8 * group.val + k)) x.2.1.val)
  · rintro ⟨p1, w, i⟩ ⟨hp1, hi, hw⟩
    simp only at hp1 hi hw ⊢
    subst hp1
    unfold mlkem.encode.compress11_loop0_loop0.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb := bounded_get p1 hp i2.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i3 (by rw [hi3]; exact hb.1) (by rw [hi3]; exact hb.2) as ⟨i4, hi4, hi4'⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8, _⟩
      step as ⟨w1, hw1⟩
      step as ⟨i9, hi9⟩
      have hc : i5.val = cval 11 p1 (8 * group.val + i.val) := by
        rw [hi5, hi4, toZq_coeff, hi3, cval, ← getElem!_pos, hi2, hi1]; rfl
      have hclt : i5.val < 2 ^ 11 := by rw [hi5]; exact (Compress _ _).isLt
      have hilt : i.val < 8 := by scalar_tac
      have hw1' : w1.val = w.val ||| (cval 11 p1 (8 * group.val + i.val) <<< (11 * i.val)) := by
        have := shl_lt _ (11 * i.val) 11 128 hclt (by omega)
        rw [hw1, UScalar.val_or, hi8, hi6, hi7, U128.size_eq,
          Nat.mod_eq_of_lt (by simpa using this), hc]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi9, hw1']
      exact packed_step 11 i.val (fun k => cval 11 p1 (8 * group.val + k)) w.val (by omega)
        (by rw [← hc]; exact hclt) hw
    · rw [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at hw
      exact ⟨rfl, hw⟩
  · exact ⟨rfl, hi, hw⟩

theorem compress11_outer_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 352#usize) (group : Std.Usize) (hg : group.val ≤ 32)
    (hok : EncOk 11 (cval 11 p) out.val (11 * group.val)) :
    mlkem.encode.compress11_loop0 p out group ⦃ out' => EncOk 11 (cval 11 p) out'.val 352 ⦄ := by
  unfold mlkem.encode.compress11_loop0
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 352#usize × Std.Usize) => 32 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 32 ∧ EncOk 11 (cval 11 p) x.2.1.val (11 * x.2.2.val))
  · rintro ⟨p1, out, group⟩ ⟨hp1, hg, hok⟩
    simp only at hp1 hg hok ⊢
    subst hp1
    unfold mlkem.encode.compress11_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 32 := by scalar_tac
      step with compress11_inner_spec p1 hp group hg' 0#u128 0#usize (by simp)
        (by simpa using packed_zero 11 (fun k => cval 11 p1 (8 * group.val + k))) as ⟨p2, w, hr1, hr2⟩
      step as ⟨i1, hi1⟩
      step as ⟨out1, hout1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨hr1, by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1]
      exact encOk_put 11 8 11 group.val (by omega) (by omega) (cval 11 p1) out.val out1.val w.val
        hok hr2 (fun k => by rw [hout1 k, hi1])
    · rw [WP.spec_ok]
      have : group.val = 32 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨rfl, hg, hok⟩

/-- `compress11` writes `ByteEncode_11 (Compress_11 p)` for coefficients in `(-q, q)`. -/
@[step] theorem compress11_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 352#usize) :
    mlkem.encode.compress11 p out ⦃ out' =>
      specBytes out'.val = ByteEncode 11 ((polyOf p).map (Compress 11)) ⦄ := by
  unfold mlkem.encode.compress11
  apply WP.spec_mono (compress11_outer_spec p hp out 0#usize (by simp)
    (by simpa using encOk_zero 11 (cval 11 p) out.val))
  intro out' hok
  exact encOk_final 11 (by omega) _ (cval 11 p) (cval_vf 11 p) out'.val (by simp) hok

theorem compress5_inner_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329) (group : Std.Usize)
    (hg : group.val < 32) (w : Std.U64) (i : Std.Usize) (hi : i.val ≤ 8)
    (hw : Packed 5 i.val (fun k => cval 5 p (8 * group.val + k)) w.val) :
    mlkem.encode.compress5_loop0_loop0 p group w i ⦃ r =>
      r.1 = p ∧ Packed 5 8 (fun k => cval 5 p (8 * group.val + k)) r.2.val ⦄ := by
  unfold mlkem.encode.compress5_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.U64 × Std.Usize) => 8 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 8 ∧
      Packed 5 x.2.2.val (fun k => cval 5 p (8 * group.val + k)) x.2.1.val)
  · rintro ⟨p1, w, i⟩ ⟨hp1, hi, hw⟩
    simp only at hp1 hi hw ⊢
    subst hp1
    unfold mlkem.encode.compress5_loop0_loop0.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb := bounded_get p1 hp i2.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i3 (by rw [hi3]; exact hb.1) (by rw [hi3]; exact hb.2) as ⟨i4, hi4, hi4'⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7, _⟩
      step as ⟨w1, hw1⟩
      step as ⟨i8, hi8⟩
      have hc : i5.val = cval 5 p1 (8 * group.val + i.val) := by
        rw [hi5, hi4, toZq_coeff, hi3, cval, ← getElem!_pos, hi2, hi1]; rfl
      have hclt : i5.val < 2 ^ 5 := by rw [hi5]; exact (Compress _ _).isLt
      have hilt : i.val < 8 := by scalar_tac
      have hw1' : w1.val = w.val ||| (cval 5 p1 (8 * group.val + i.val) <<< (5 * i.val)) := by
        have := shl_lt _ (5 * i.val) 5 64 hclt (by omega)
        rw [hw1, UScalar.val_or, hi7, hi6, U64.size_eq,
          Nat.mod_eq_of_lt (by simpa using this), hc]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi8, hw1']
      exact packed_step 5 i.val (fun k => cval 5 p1 (8 * group.val + k)) w.val (by omega)
        (by rw [← hc]; exact hclt) hw
    · rw [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at hw
      exact ⟨rfl, hw⟩
  · exact ⟨rfl, hi, hw⟩

theorem compress5_outer_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 160#usize) (group : Std.Usize) (hg : group.val ≤ 32)
    (hok : EncOk 5 (cval 5 p) out.val (5 * group.val)) :
    mlkem.encode.compress5_loop0 p out group ⦃ out' => EncOk 5 (cval 5 p) out'.val 160 ⦄ := by
  unfold mlkem.encode.compress5_loop0
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 160#usize × Std.Usize) => 32 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 32 ∧ EncOk 5 (cval 5 p) x.2.1.val (5 * x.2.2.val))
  · rintro ⟨p1, out, group⟩ ⟨hp1, hg, hok⟩
    simp only at hp1 hg hok ⊢
    subst hp1
    unfold mlkem.encode.compress5_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 32 := by scalar_tac
      step with compress5_inner_spec p1 hp group hg' 0#u64 0#usize (by simp)
        (by simpa using packed_zero 5 (fun k => cval 5 p1 (8 * group.val + k))) as ⟨p2, w, hr1, hr2⟩
      step as ⟨i1, hi1⟩
      step as ⟨out1, hout1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨hr1, by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1]
      exact encOk_put 5 8 5 group.val (by omega) (by omega) (cval 5 p1) out.val out1.val w.val
        hok hr2 (fun k => by rw [hout1 k, hi1])
    · rw [WP.spec_ok]
      have : group.val = 32 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨rfl, hg, hok⟩

/-- `compress5` writes `ByteEncode_5 (Compress_5 p)` for coefficients in `(-q, q)`. -/
@[step] theorem compress5_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 160#usize) :
    mlkem.encode.compress5 p out ⦃ out' =>
      specBytes out'.val = ByteEncode 5 ((polyOf p).map (Compress 5)) ⦄ := by
  unfold mlkem.encode.compress5
  apply WP.spec_mono (compress5_outer_spec p hp out 0#usize (by simp)
    (by simpa using encOk_zero 5 (cval 5 p) out.val))
  intro out' hok
  exact encOk_final 5 (by omega) _ (cval 5 p) (cval_vf 5 p) out'.val (by simp) hok


theorem compress4_loop_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 128#usize) (i : Std.Usize) (hi : i.val ≤ 128)
    (hok : EncOk 4 (cval 4 p) out.val i.val) :
    mlkem.encode.compress4_loop p out i ⦃ out' => EncOk 4 (cval 4 p) out'.val 128 ⦄ := by
  unfold mlkem.encode.compress4_loop
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 128#usize × Std.Usize) => 128 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 128 ∧ EncOk 4 (cval 4 p) x.2.1.val x.2.2.val)
  · rintro ⟨p1, out, i⟩ ⟨hp1, hi, hok⟩
    simp only at hp1 hi hok ⊢
    subst hp1
    unfold mlkem.encode.compress4_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb := bounded_get p1 hp i2.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i3 (by rw [hi3]; exact hb.1) (by rw [hi3]; exact hb.2) as ⟨i4, hi4, hi4'⟩
      step as ⟨t0, ht0⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      have hb' := bounded_get p1 hp i5.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i6 (by rw [hi6]; exact hb'.1) (by rw [hi6]; exact hb'.2) as ⟨i7, hi7, hi7'⟩
      step as ⟨t1, ht1⟩
      step as ⟨i8, hi8, _⟩
      step as ⟨i9, hi9⟩
      step as ⟨a, ha⟩
      step as ⟨i10, hi10⟩
      step as ⟨a1, ha1⟩
      step as ⟨i11, hi11⟩
      have hc0 : t0.val = cval 4 p1 (2 * i.val + 0) := by
        rw [ht0, hi4, toZq_coeff, hi3, cval, ← getElem!_pos, hi2, Nat.add_zero]
      have hc1 : t1.val = cval 4 p1 (2 * i.val + 1) := by
        rw [ht1, hi7, toZq_coeff, hi6, cval, ← getElem!_pos, hi5, hi2]
      have hc0lt : t0.val < 2 ^ 4 := by rw [ht0]; exact (Compress _ _).isLt
      have hc1lt : t1.val < 2 ^ 4 := by rw [ht1]; exact (Compress _ _).isLt
      have hc0l : cval 4 p1 (2 * i.val + 0) < 2 ^ 4 := by rw [← hc0]; exact hc0lt
      have hc1l : cval 4 p1 (2 * i.val + 1) < 2 ^ 4 := by rw [← hc1]; exact hc1lt
      have hP := packed_step 4 1 (fun k => cval 4 p1 (2 * i.val + k)) _ (by omega) hc1l
        (packed_step 4 0 (fun k => cval 4 p1 (2 * i.val + k)) 0 (by omega) hc0l (packed_zero 4 _))
      simp only [Nat.zero_or, Nat.mul_zero, Nat.shiftLeft_zero, Nat.mul_one] at hP
      have hv : i9.val = cval 4 p1 (2 * i.val + 0) ||| (cval 4 p1 (2 * i.val + 1) <<< 4) := by
        have := shl_lt _ 4 4 64 hc1lt (by omega)
        rw [hi9, UScalar.val_or, hi8, U64.size_eq, Nat.mod_eq_of_lt (by simpa using this), ← hc0,
          ← hc1]
      have hlt : i9.val < 256 := by
        rw [hv]
        have := shl_lt _ 4 4 8 hc1l (by omega)
        exact Nat.or_lt_two_pow (by omega) this
      have hi10v : i10.val = i9.val := by
        rw [hi10, ← getElem!_pos, ha, le_byte_val i9 0 (by simp)]
        simp [Nat.mod_eq_of_lt hlt]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi11]
      exact encOk_set 4 2 i.val (by omega) (by omega) (cval 4 p1) out.val a1.val i9.val hok
        (by rw [hv]; exact hP) hlt
        (fun k => by rw [ha1, array_set_val _ _ _ _ (by scalar_tac), hi10v])
    · rw [WP.spec_ok]
      have : i.val = 128 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨rfl, hi, hok⟩

/-- `compress4` writes `ByteEncode_4 (Compress_4 p)` for coefficients in `(-q, q)`. -/
@[step] theorem compress4_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 128#usize) :
    mlkem.encode.compress4 p out ⦃ out' =>
      specBytes out'.val = ByteEncode 4 ((polyOf p).map (Compress 4)) ⦄ := by
  unfold mlkem.encode.compress4
  apply WP.spec_mono (compress4_loop_spec p hp out 0#usize (by simp)
    (by simpa using encOk_zero 4 (cval 4 p) out.val))
  intro out' hok
  exact encOk_final 4 (by omega) _ (cval 4 p) (cval_vf 4 p) out'.val (by simp) hok


theorem compress1_inner_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329) (group : Std.Usize)
    (hg : group.val < 32) (w : Std.U32) (i : Std.Usize) (hi : i.val ≤ 8)
    (hw : Packed 1 i.val (fun k => cval 1 p (8 * group.val + k)) w.val) :
    mlkem.encode.compress1_loop0_loop0 p group w i ⦃ r =>
      r.1 = p ∧ Packed 1 8 (fun k => cval 1 p (8 * group.val + k)) r.2.val ⦄ := by
  unfold mlkem.encode.compress1_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.U32 × Std.Usize) => 8 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 8 ∧
      Packed 1 x.2.2.val (fun k => cval 1 p (8 * group.val + k)) x.2.1.val)
  · rintro ⟨p1, w, i⟩ ⟨hp1, hi, hw⟩
    simp only at hp1 hi hw ⊢
    subst hp1
    unfold mlkem.encode.compress1_loop0_loop0.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb := bounded_get p1 hp i2.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i3 (by rw [hi3]; exact hb.1) (by rw [hi3]; exact hb.2) as ⟨i4, hi4, hi4'⟩
      step as ⟨x, hx⟩
      step*
      have h1 := compress1_nat i4.val hi4'
      have hc : i9.val = cval 1 p1 (8 * group.val + i.val) := by
        have e5 : i5.val = 2 * i4.val := by
          rw [i5_post, hx, Nat.shiftLeft_eq, U32.size_eq]; rw [Nat.mod_eq_of_lt (by omega)]; ring
        rw [i9_post, UScalar.val_and, i8_post, i7_post, i6_post, e5, Nat.shiftRight_eq_div_pow,
          show (1#u32).val = 1 from rfl, Nat.and_one_is_mod, h1.2, hi4, toZq_coeff, hi3, cval,
          ← getElem!_pos, hi2, hi1]
      have hclt : i9.val < 2 ^ 1 := by rw [hc]; exact (Compress _ _).isLt
      have hilt : i.val < 8 := by scalar_tac
      have hw1' : byte1.val = w.val ||| (cval 1 p1 (8 * group.val + i.val) <<< (1 * i.val)) := by
        have := shl_lt _ i.val 1 32 hclt (by omega)
        rw [byte1_post, UScalar.val_or, i10_post, U32.size_eq,
          Nat.mod_eq_of_lt (by simpa using this), hc, Nat.one_mul]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i11_post, hw1']
      exact packed_step 1 i.val (fun k => cval 1 p1 (8 * group.val + k)) w.val (by omega)
        (by rw [← hc]; exact hclt) hw
    · rw [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at hw
      exact ⟨rfl, hw⟩
  · exact ⟨rfl, hi, hw⟩


theorem compress1_outer_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 32#usize) (group : Std.Usize) (hg : group.val ≤ 32)
    (hok : EncOk 1 (cval 1 p) out.val group.val) :
    mlkem.encode.compress1_loop0 p out group ⦃ out' => EncOk 1 (cval 1 p) out'.val 32 ⦄ := by
  unfold mlkem.encode.compress1_loop0
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 32#usize × Std.Usize) => 32 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 32 ∧ EncOk 1 (cval 1 p) x.2.1.val x.2.2.val)
  · rintro ⟨p1, out, group⟩ ⟨hp1, hg, hok⟩
    simp only at hp1 hg hok ⊢
    subst hp1
    unfold mlkem.encode.compress1_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 32 := by scalar_tac
      step with compress1_inner_spec p1 hp group hg' 0#u32 0#usize (by simp)
        (by simpa using packed_zero 1 (fun k => cval 1 p1 (8 * group.val + k))) as ⟨p2, w, hr1, hr2⟩
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      step as ⟨a1, ha1⟩
      step as ⟨group1, hgroup1⟩
      have hlt : w.val < 256 := by
        apply Nat.lt_pow_two_of_testBit (n := 8)
        intro m hm
        rw [hr2 m]
        simp [show ¬ m < 8 by omega]
      have hi1v : i1.val = w.val := by
        rw [hi1, ← getElem!_pos, ha, le_byte_val w 0 (by simp)]
        simp [Nat.mod_eq_of_lt hlt]
      refine ⟨hr1, by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1]
      exact encOk_set 1 8 group.val (by omega) (by omega) (cval 1 p1) out.val a1.val w.val hok
        hr2 hlt (fun k => by rw [ha1, array_set_val _ _ _ _ (by scalar_tac), hi1v])
    · rw [WP.spec_ok]
      have : group.val = 32 := by scalar_tac
      rw [this] at hok
      exact hok
  · exact ⟨rfl, hg, hok⟩

/-- `compress1` writes `ByteEncode_1 (Compress_1 p)` for coefficients in `(-q, q)`. -/
@[step] theorem compress1_spec (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 32#usize) :
    mlkem.encode.compress1 p out ⦃ out' =>
      specBytes out'.val = ByteEncode 1 ((polyOf p).map (Compress 1)) ⦄ := by
  unfold mlkem.encode.compress1
  apply WP.spec_mono (compress1_outer_spec p hp out 0#usize (by simp)
    (by simpa using encOk_zero 1 (cval 1 p) out.val))
  intro out' hok
  exact encOk_final 1 (by omega) _ (cval 1 p) (cval_vf 1 p) out'.val (by simp) hok

end MlKemCrate.Encode
