/-
`decompress{1,4,5,10,11}`, `decompress10_fused` and `decompress10_split` of
`src/mlkem/encode.rs` return a polynomial whose `polyOf` is
`Decompress_d (ByteDecode_d bytes)` and whose coefficients lie in `[0, q)`. The range is part of
the statement because later arithmetic relies on canonical inputs. Each decoder loads a group of
bytes with `get` (or reads one byte), extracts `d`-bit fields, and maps each through
`(q·y + 2^(d-1)) >> d`; the proofs carry `DecOk` for the coefficients written so far.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeWords

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

/-- The first `n` coefficients of `p` are `(q·y + 2^(d-1)) / 2^d` for the `d`-bit values `y` that
`bytes` holds. -/
def DecOk (d : Nat) (bytes : List Std.U8) (p : mlkem.poly.Poly) (n : Nat) : Prop :=
  ∀ i < n, (p.val[i]!).val = (((dv d bytes i * 3329 + 2 ^ (d - 1)) / 2 ^ d : Nat) : Int)

theorem decOk_zero (d : Nat) (bytes : List Std.U8) (p : mlkem.poly.Poly) : DecOk d bytes p 0 := by
  intro i hi; omega

theorem decOk_set (d : Nat) (bytes : List Std.U8) (p : mlkem.poly.Poly) (n : Nat)
    (h : DecOk d bytes p n) (j : Std.Usize) (hj : j.val = n) (hn : n < 256) (x : Std.I16)
    (hx : x.val = (((dv d bytes n * 3329 + 2 ^ (d - 1)) / 2 ^ d : Nat) : Int)) :
    DecOk d bytes (p.set j x) (n + 1) := by
  intro i hi
  rw [Array.set_val_eq, list_set_get!' _ _ _ _ (by simp; omega)]
  by_cases e : i = j.val
  · rw [itePos e, hx, e, hj]
  · rw [iteNeg e]; exact h i (by omega)

theorem decOk_final (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ 11) (bytes : List Std.U8)
    (hlen : bytes.length = 32 * d) (p : mlkem.poly.Poly) (h : DecOk d bytes p 256) :
    polyOf p = (ByteDecode d (specBytes bytes)).map (Decompress d) ∧
      ∀ i < 256, 0 ≤ (p.val[i]!).val ∧ (p.val[i]!).val < 3329 := by
  refine ⟨?_, fun i hi => ?_⟩
  · apply Vector.ext
    intro i hi
    have hy : (ByteDecode d (specBytes bytes))[i] = ⟨dv d bytes i, dv_lt d bytes i⟩ :=
      Fin.ext (byteDecode_dv d bytes hlen i hi)
    simp only [polyOf, Vector.getElem_ofFn, Vector.getElem_map, coeff]
    rw [hy, h i hi]
    exact decompress_coeff d _ hd hd' (dv_lt d bytes i)
  · rw [h i hi]
    have := (decompress_nat d _ hd hd' (dv_lt d bytes i)).2
    generalize (dv d bytes i * 3329 + 2 ^ (d - 1)) / 2 ^ d = v at this ⊢
    omega


theorem decompress10_fused_inner_spec (bytes : Array Std.U8 320#usize) (group : Std.Usize)
    (hg : group.val < 64) (w : Std.U64)
    (hw : ∀ m, w.val.testBit m =
      (decide (m < 8 * 5) && (bytes.val[5 * group.val + m / 8]!).val.testBit (m % 8)))
    (p : mlkem.poly.Poly) (i : Std.Usize) (hi : i.val ≤ 4)
    (hp : DecOk 10 bytes.val p (4 * group.val + i.val)) :
    mlkem.encode.decompress10_fused_loop0_loop0 p group w i ⦃ r =>
      DecOk 10 bytes.val r (4 * group.val + 4) ⦄ := by
  unfold mlkem.encode.decompress10_fused_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ DecOk 10 bytes.val x.1 (4 * group.val + x.2.val))
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decompress10_fused_loop0_loop0.body
    split
    · have hilt : i.val < 4 := by scalar_tac
      have hy := extract_dv 10 4 5 group.val (by omega) bytes.val w.val hw i.val hilt
      have hylt := dv_lt 10 bytes.val (4 * group.val + i.val)
      have hn := (decompress_nat 10 _ (by omega) (by omega) hylt).2
      step*
      have hyv : y.val = dv 10 bytes.val (4 * group.val + i.val) := by
        rw [y_post, UScalar.val_and, i2_post, i1_post, Nat.shiftRight_eq_div_pow,
          show (1023#u64).val = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hy]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, i9_post, ← Nat.add_assoc]
      apply decOk_set 10 bytes.val p _ hp i8 (by scalar_tac) (by omega) i6
      rw [i6_post, i5_post, i4_post, i3_post, hyv, Nat.shiftRight_eq_div_pow]
      rfl
    · rw [WP.spec_ok]
      have : i.val = 4 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩


theorem decompress10_fused_outer_spec (bytes : Array Std.U8 320#usize) (p : mlkem.poly.Poly)
    (group : Std.Usize) (hg : group.val ≤ 64) (hp : DecOk 10 bytes.val p (4 * group.val)) :
    mlkem.encode.decompress10_fused_loop0 bytes p group ⦃ r => DecOk 10 bytes.val r 256 ⦄ := by
  unfold mlkem.encode.decompress10_fused_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ DecOk 10 bytes.val x.1 (4 * x.2.val))
  · rintro ⟨p, group⟩ ⟨hg, hp⟩
    simp only at hg hp ⊢
    unfold mlkem.encode.decompress10_fused_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 64 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step with decompress10_fused_inner_spec bytes group hg' w
        (fun m => by rw [hw m, hi1]) p 0#usize (by simp) (by simpa using hp) as ⟨p1, hp1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1, Nat.mul_succ]
      exact hp1
    · rw [WP.spec_ok]
      have : group.val = 64 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hg, hp⟩

/-- `decompress10_fused` returns `Decompress_10 (ByteDecode_10 bytes)`, with coefficients in
`[0, q)`. -/
@[step] theorem decompress10_fused_spec (bytes : Array Std.U8 320#usize) :
    mlkem.encode.decompress10_fused bytes ⦃ r =>
      polyOf r = (ByteDecode 10 (specBytes bytes.val)).map (Decompress 10) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress10_fused
  apply WP.spec_mono (decompress10_fused_outer_spec bytes _ 0#usize (by simp)
    (by simpa using decOk_zero 10 bytes.val _))
  intro r hr
  exact decOk_final 10 (by omega) (by omega) bytes.val (by simp) r hr


theorem decompress11_inner_spec (bytes : Array Std.U8 352#usize) (group : Std.Usize)
    (hg : group.val < 32) (w : Std.U128)
    (hw : ∀ m, w.val.testBit m =
      (decide (m < 8 * 11) && (bytes.val[11 * group.val + m / 8]!).val.testBit (m % 8)))
    (p : mlkem.poly.Poly) (i : Std.Usize) (hi : i.val ≤ 8)
    (hp : DecOk 11 bytes.val p (8 * group.val + i.val)) :
    mlkem.encode.decompress11_loop0_loop0 p group w i ⦃ r =>
      DecOk 11 bytes.val r (8 * group.val + 8) ⦄ := by
  unfold mlkem.encode.decompress11_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ DecOk 11 bytes.val x.1 (8 * group.val + x.2.val))
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decompress11_loop0_loop0.body
    split
    · have hilt : i.val < 8 := by scalar_tac
      have hy := extract_dv 11 8 11 group.val (by omega) bytes.val w.val hw i.val hilt
      have hylt := dv_lt 11 bytes.val (8 * group.val + i.val)
      have hn := (decompress_nat 11 _ (by omega) (by omega) hylt).2
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2, _⟩
      step as ⟨i3, hi3, _⟩
      have hi3v : i3.val = dv 11 bytes.val (8 * group.val + i.val) := by
        rw [hi3, UScalar.val_and, hi2, hi1, Nat.shiftRight_eq_div_pow,
          show (2047#u128).val = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hy]
      step as ⟨y, hyv⟩
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, i10_post, ← Nat.add_assoc]
      apply decOk_set 11 bytes.val p _ hp i9 (by scalar_tac) (by omega) i7
      rw [i7_post, i6_post, i5_post, i4_post, hyv, hi3v, Nat.shiftRight_eq_div_pow]
      rfl
    · rw [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩

theorem decompress11_outer_spec (bytes : Array Std.U8 352#usize) (p : mlkem.poly.Poly)
    (group : Std.Usize) (hg : group.val ≤ 32) (hp : DecOk 11 bytes.val p (8 * group.val)) :
    mlkem.encode.decompress11_loop0 bytes p group ⦃ r => DecOk 11 bytes.val r 256 ⦄ := by
  unfold mlkem.encode.decompress11_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ DecOk 11 bytes.val x.1 (8 * x.2.val))
  · rintro ⟨p, group⟩ ⟨hg, hp⟩
    simp only at hg hp ⊢
    unfold mlkem.encode.decompress11_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 32 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step with decompress11_inner_spec bytes group hg' w
        (fun m => by rw [hw m, hi1]) p 0#usize (by simp) (by simpa using hp) as ⟨p1, hp1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1, Nat.mul_succ]
      exact hp1
    · rw [WP.spec_ok]
      have : group.val = 32 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hg, hp⟩

/-- `decompress11` returns `Decompress_11 (ByteDecode_11 bytes)`, with coefficients in `[0, q)`. -/
@[step] theorem decompress11_spec (bytes : Array Std.U8 352#usize) :
    mlkem.encode.decompress11 bytes ⦃ r =>
      polyOf r = (ByteDecode 11 (specBytes bytes.val)).map (Decompress 11) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress11
  apply WP.spec_mono (decompress11_outer_spec bytes _ 0#usize (by simp)
    (by simpa using decOk_zero 11 bytes.val _))
  intro r hr
  exact decOk_final 11 (by omega) (by omega) bytes.val (by simp) r hr

theorem decompress5_inner_spec (bytes : Array Std.U8 160#usize) (group : Std.Usize)
    (hg : group.val < 32) (w : Std.U64)
    (hw : ∀ m, w.val.testBit m =
      (decide (m < 8 * 5) && (bytes.val[5 * group.val + m / 8]!).val.testBit (m % 8)))
    (p : mlkem.poly.Poly) (i : Std.Usize) (hi : i.val ≤ 8)
    (hp : DecOk 5 bytes.val p (8 * group.val + i.val)) :
    mlkem.encode.decompress5_loop0_loop0 p group w i ⦃ r =>
      DecOk 5 bytes.val r (8 * group.val + 8) ⦄ := by
  unfold mlkem.encode.decompress5_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ DecOk 5 bytes.val x.1 (8 * group.val + x.2.val))
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decompress5_loop0_loop0.body
    split
    · have hilt : i.val < 8 := by scalar_tac
      have hy := extract_dv 5 8 5 group.val (by omega) bytes.val w.val hw i.val hilt
      have hylt := dv_lt 5 bytes.val (8 * group.val + i.val)
      have hn := (decompress_nat 5 _ (by omega) (by omega) hylt).2
      step*
      have hyv : y.val = dv 5 bytes.val (8 * group.val + i.val) := by
        rw [y_post, UScalar.val_and, i2_post, i1_post, Nat.shiftRight_eq_div_pow,
          show (31#u64).val = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hy]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, i9_post, ← Nat.add_assoc]
      apply decOk_set 5 bytes.val p _ hp i8 (by scalar_tac) (by omega) i6
      rw [i6_post, i5_post, i4_post, i3_post, hyv, Nat.shiftRight_eq_div_pow]
      rfl
    · rw [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩

theorem decompress5_outer_spec (bytes : Array Std.U8 160#usize) (p : mlkem.poly.Poly)
    (group : Std.Usize) (hg : group.val ≤ 32) (hp : DecOk 5 bytes.val p (8 * group.val)) :
    mlkem.encode.decompress5_loop0 bytes p group ⦃ r => DecOk 5 bytes.val r 256 ⦄ := by
  unfold mlkem.encode.decompress5_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ DecOk 5 bytes.val x.1 (8 * x.2.val))
  · rintro ⟨p, group⟩ ⟨hg, hp⟩
    simp only at hg hp ⊢
    unfold mlkem.encode.decompress5_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 32 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step with decompress5_inner_spec bytes group hg' w
        (fun m => by rw [hw m, hi1]) p 0#usize (by simp) (by simpa using hp) as ⟨p1, hp1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1, Nat.mul_succ]
      exact hp1
    · rw [WP.spec_ok]
      have : group.val = 32 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hg, hp⟩

/-- `decompress5` returns `Decompress_5 (ByteDecode_5 bytes)`, with coefficients in `[0, q)`. -/
@[step] theorem decompress5_spec (bytes : Array Std.U8 160#usize) :
    mlkem.encode.decompress5 bytes ⦃ r =>
      polyOf r = (ByteDecode 5 (specBytes bytes.val)).map (Decompress 5) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress5
  apply WP.spec_mono (decompress5_outer_spec bytes _ 0#usize (by simp)
    (by simpa using decOk_zero 5 bytes.val _))
  intro r hr
  exact decOk_final 5 (by omega) (by omega) bytes.val (by simp) r hr


theorem decompress4_loop_spec (bytes : Array Std.U8 128#usize) (p : mlkem.poly.Poly)
    (i : Std.Usize) (hi : i.val ≤ 128) (hp : DecOk 4 bytes.val p (2 * i.val)) :
    mlkem.encode.decompress4_loop bytes p i ⦃ r => DecOk 4 bytes.val r 256 ⦄ := by
  unfold mlkem.encode.decompress4_loop
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 128 - x.2.val)
    (fun x => x.2.val ≤ 128 ∧ DecOk 4 bytes.val x.1 (2 * x.2.val))
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decompress4_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · have hilt : i.val < 128 := by scalar_tac
      have hy0 := extract_dv 4 2 1 i.val (by omega) bytes.val _ (byte_hw bytes.val i.val) 0 (by omega)
      have hy1 := extract_dv 4 2 1 i.val (by omega) bytes.val _ (byte_hw bytes.val i.val) 1 (by omega)
      have hylt0 := dv_lt 4 bytes.val (2 * i.val + 0)
      have hylt1 := dv_lt 4 bytes.val (2 * i.val + 1)
      have hn0 := (decompress_nat 4 _ (by omega) (by omega) hylt0).2
      have hn1 := (decompress_nat 4 _ (by omega) (by omega) hylt1).2
      have hb := u8_lt (bytes.val[i.val]!)
      step*
      have hbv : b.val = (bytes.val[i.val]!).val := by rw [b_post, i2_post, ← getElem!_pos]
      have e0 : i3.val = dv 4 bytes.val (2 * i.val + 0) := by
        rw [i3_post, UScalar.val_and, hbv, show (15#u64).val = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, ← hy0, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      have e1 : i9.val = dv 4 bytes.val (2 * i.val + 1) := by
        rw [i9_post, hbv, Nat.shiftRight_eq_div_pow, ← hy1, Nat.mul_one,
          Nat.mod_eq_of_lt (by omega)]
      have h1 := decOk_set 4 bytes.val p _ hp i8 i8_post (by omega) i7 (by
        rw [i7_post, i6_post, i5_post, i4_post, e0, Nat.shiftRight_eq_div_pow, Nat.add_zero]
        rfl)
      have h2 := decOk_set 4 bytes.val _ _ h1 i14 (by rw [i14_post, i8_post]) (by omega) i13 (by
        rw [i13_post, i12_post, i11_post, i10_post, e1, Nat.shiftRight_eq_div_pow]
        rfl)
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a1_post, a_post, show 2 * i15.val = 2 * i.val + 1 + 1 by scalar_tac]
      exact h2
    · rw [WP.spec_ok]
      have : i.val = 128 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩


/-- `decompress4` returns `Decompress_4 (ByteDecode_4 bytes)`, with coefficients in `[0, q)`. -/
@[step] theorem decompress4_spec (bytes : Array Std.U8 128#usize) :
    mlkem.encode.decompress4 bytes ⦃ r =>
      polyOf r = (ByteDecode 4 (specBytes bytes.val)).map (Decompress 4) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress4
  apply WP.spec_mono (decompress4_loop_spec bytes _ 0#usize (by simp)
    (by simpa using decOk_zero 4 bytes.val _))
  intro r hr
  exact decOk_final 4 (by omega) (by omega) bytes.val (by simp) r hr


theorem decompress1_inner_spec (msg : Array Std.U8 32#usize) (group : Std.Usize)
    (hg : group.val < 32) (p : mlkem.poly.Poly) (i : Std.Usize) (hi : i.val ≤ 8)
    (hp : DecOk 1 msg.val p (8 * group.val + i.val)) :
    mlkem.encode.decompress1_loop0_loop0 msg p group i ⦃ r =>
      DecOk 1 msg.val r (8 * group.val + 8) ⦄ := by
  unfold mlkem.encode.decompress1_loop0_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ DecOk 1 msg.val x.1 (8 * group.val + x.2.val))
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decompress1_loop0_loop0.body
    split
    · have hilt : i.val < 8 := by scalar_tac
      have hy := extract_dv 1 8 1 group.val (by omega) msg.val _ (byte_hw msg.val group.val)
        i.val hilt
      have hylt := dv_lt 1 msg.val (8 * group.val + i.val)
      have hQ : mlkem.poly.Q.val = 3329 := by simp [mlkem.poly.Q]
      step*
      have hbit : (i3.val : Int) = dv 1 msg.val (8 * group.val + i.val) := by
        rw [i3_post, UScalar.val_and, i2_post, i1_post, ← getElem!_pos, Nat.shiftRight_eq_div_pow,
          show (1#u8).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ← hy, Nat.one_mul]
      have hi6 : i6 = 1665#i16 := IScalar.eq_of_val_eq (by rw [i6_post, i5_post, hQ]; rfl)
      have hv : i9.val = (((dv 1 msg.val (8 * group.val + i.val) * 3329 + 2 ^ (1 - 1)) / 2 ^ 1 :
          Nat) : Int) := by
        rw [i9_post, hi6]
        rcases (by omega : dv 1 msg.val (8 * group.val + i.val) = 0 ∨
          dv 1 msg.val (8 * group.val + i.val) = 1) with e | e
        · have : i4 = 0#i16 := IScalar.eq_of_val_eq (by rw [i4_post, bit_post, hbit, e]; rfl)
          rw [this, e]; rfl
        · have : i4 = (⟨BitVec.ofInt 16 (-1)⟩ : Std.I16) :=
            IScalar.eq_of_val_eq (by rw [i4_post, bit_post, hbit, e]; rfl)
          rw [this, e]; rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, i10_post, ← Nat.add_assoc]
      exact decOk_set 1 msg.val p _ hp i8 (by scalar_tac) (by omega) i9 hv
    · rw [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩


theorem decompress1_outer_spec (msg : Array Std.U8 32#usize) (p : mlkem.poly.Poly)
    (group : Std.Usize) (hg : group.val ≤ 32) (hp : DecOk 1 msg.val p (8 * group.val)) :
    mlkem.encode.decompress1_loop0 msg p group ⦃ r => DecOk 1 msg.val r 256 ⦄ := by
  unfold mlkem.encode.decompress1_loop0
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ DecOk 1 msg.val x.1 (8 * x.2.val))
  · rintro ⟨p, group⟩ ⟨hg, hp⟩
    simp only at hg hp ⊢
    unfold mlkem.encode.decompress1_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 32 := by scalar_tac
      step with decompress1_inner_spec msg group hg' p 0#usize (by simp) (by simpa using hp)
        as ⟨p1, hp1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1, Nat.mul_succ]
      exact hp1
    · rw [WP.spec_ok]
      have : group.val = 32 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hg, hp⟩

/-- `decompress1` returns `Decompress_1 (ByteDecode_1 msg)`, with coefficients in `[0, q)`. -/
@[step] theorem decompress1_spec (msg : Array Std.U8 32#usize) :
    mlkem.encode.decompress1 msg ⦃ r =>
      polyOf r = (ByteDecode 1 (specBytes msg.val)).map (Decompress 1) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress1
  apply WP.spec_mono (decompress1_outer_spec msg _ 0#usize (by simp)
    (by simpa using decOk_zero 1 msg.val _))
  intro r hr
  exact decOk_final 1 (by omega) (by omega) msg.val (by simp) r hr


theorem decompress10_split_inner_spec (bytes : Array Std.U8 320#usize) (group : Std.Usize)
    (hg : group.val < 64) (w : Std.U64)
    (hw : ∀ m, w.val.testBit m =
      (decide (m < 8 * 5) && (bytes.val[5 * group.val + m / 8]!).val.testBit (m % 8)))
    (values : Array Std.U32 256#usize) (i : Std.Usize) (hi : i.val ≤ 4)
    (hv : ∀ k < 4 * group.val + i.val, (values.val[k]!).val = dv 10 bytes.val k) :
    mlkem.encode.decompress10_split_loop0_loop0 values group w i ⦃ r =>
      ∀ k < 4 * group.val + 4, (r.val[k]!).val = dv 10 bytes.val k ⦄ := by
  unfold mlkem.encode.decompress10_split_loop0_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U32 256#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧
      ∀ k < 4 * group.val + x.2.val, (x.1.val[k]!).val = dv 10 bytes.val k)
  · rintro ⟨values, i⟩ ⟨hi, hv⟩
    simp only at hi hv ⊢
    unfold mlkem.encode.decompress10_split_loop0_loop0.body
    split
    · have hilt : i.val < 4 := by scalar_tac
      have hy := extract_dv 10 4 5 group.val (by omega) bytes.val w.val hw i.val hilt
      have hylt := dv_lt 10 bytes.val (4 * group.val + i.val)
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2, _⟩
      step as ⟨i3, hi3, _⟩
      have hi3v : i3.val = dv 10 bytes.val (4 * group.val + i.val) := by
        rw [hi3, UScalar.val_and, hi2, hi1, Nat.shiftRight_eq_div_pow,
          show (1023#u64).val = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hy]
      step as ⟨i4, hi4⟩
      step with enc_cast_unsigned_nonneg i4 (by rw [hi4]; omega) as ⟨i5, hi5⟩
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a_post, Array.set_val_eq, list_set_get!' _ _ _ _ (by simp; scalar_tac)]
      by_cases e : k = i8.val
      · rw [itePos e, i6_post]
        have : (i5.val : Int) = dv 10 bytes.val (4 * group.val + i.val) := by rw [hi5, hi4, hi3v]
        rw [e, i8_post, i7_post]
        exact_mod_cast this
      · rw [iteNeg e]
        exact hv k (by scalar_tac)
    · rw [WP.spec_ok]
      have : i.val = 4 := by scalar_tac
      rw [this] at hv
      exact hv
  · exact ⟨hi, hv⟩


theorem decompress10_split_outer_spec (bytes : Array Std.U8 320#usize)
    (values : Array Std.U32 256#usize) (group : Std.Usize) (hg : group.val ≤ 64)
    (hv : ∀ k < 4 * group.val, (values.val[k]!).val = dv 10 bytes.val k) :
    mlkem.encode.decompress10_split_loop0 bytes values group ⦃ r =>
      ∀ k < 256, (r.val[k]!).val = dv 10 bytes.val k ⦄ := by
  unfold mlkem.encode.decompress10_split_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U32 256#usize × Std.Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧ ∀ k < 4 * x.2.val, (x.1.val[k]!).val = dv 10 bytes.val k)
  · rintro ⟨values, group⟩ ⟨hg, hv⟩
    simp only at hg hv ⊢
    unfold mlkem.encode.decompress10_split_loop0.body
    step as ⟨i, hi⟩
    rw [N_val] at hi
    split
    · have hg' : group.val < 64 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step with decompress10_split_inner_spec bytes group hg' w
        (fun m => by rw [hw m, hi1]) values 0#usize (by simp) (by simpa using hv) as ⟨v1, hv1⟩
      step as ⟨group1, hgroup1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hgroup1, Nat.mul_succ]
      exact hv1
    · rw [WP.spec_ok]
      have : group.val = 64 := by scalar_tac
      rw [this] at hv
      exact hv
  · exact ⟨hg, hv⟩

theorem decompress10_split_loop1_spec (bytes : Array Std.U8 320#usize)
    (values : Array Std.U32 256#usize)
    (hv : ∀ k < 256, (values.val[k]!).val = dv 10 bytes.val k) (p : mlkem.poly.Poly)
    (i : Std.Usize) (hi : i.val ≤ 256) (hp : DecOk 10 bytes.val p i.val) :
    mlkem.encode.decompress10_split_loop1 values p i ⦃ r => DecOk 10 bytes.val r 256 ⦄ := by
  unfold mlkem.encode.decompress10_split_loop1
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 256 - x.2.val)
    (fun x => x.2.val ≤ 256 ∧ DecOk 10 bytes.val x.1 x.2.val)
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decompress10_split_loop1.body
    split
    · rename_i hlt
      have hilt : i.val < 256 := by rw [N_val.symm]; scalar_tac
      have hylt := dv_lt 10 bytes.val i.val
      have hn := (decompress_nat 10 _ (by omega) (by omega) hylt).2
      have hvi := hv i.val hilt
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = dv 10 bytes.val i.val := by rw [hi1, ← getElem!_pos, hvi]
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, i7_post]
      apply decOk_set 10 bytes.val p _ hp i rfl hilt i6
      rw [i6_post, i5_post, i4_post, i3_post, i2_post, hi1v, Nat.shiftRight_eq_div_pow]
      rfl
    · rw [WP.spec_ok]
      have : i.val = 256 := by
        have := N_val; scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩

/-- `decompress10_split` returns `Decompress_10 (ByteDecode_10 bytes)`, with coefficients in
`[0, q)`. -/
@[step] theorem decompress10_split_spec (bytes : Array Std.U8 320#usize) :
    mlkem.encode.decompress10_split bytes ⦃ r =>
      polyOf r = (ByteDecode 10 (specBytes bytes.val)).map (Decompress 10) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress10_split
  apply WP.spec_bind (decompress10_split_outer_spec bytes _ 0#usize (by simp)
    (fun k hk => by simp at hk))
  intro values hv
  apply WP.spec_mono (decompress10_split_loop1_spec bytes values hv _ 0#usize (by simp)
    (by simpa using decOk_zero 10 bytes.val _))
  intro r hr
  exact decOk_final 10 (by omega) (by omega) bytes.val (by simp) r hr

/-- `decompress10` is `decompress10_split` in this extraction, so it returns
`Decompress_10 (ByteDecode_10 bytes)` with coefficients in `[0, q)`. -/
@[step] theorem decompress10_spec (bytes : Array Std.U8 320#usize) :
    mlkem.encode.decompress10 bytes ⦃ r =>
      polyOf r = (ByteDecode 10 (specBytes bytes.val)).map (Decompress 10) ∧
      ∀ i < 256, 0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < 3329 ⦄ := by
  unfold mlkem.encode.decompress10
  exact decompress10_split_spec bytes

end MlKemCrate.Encode
