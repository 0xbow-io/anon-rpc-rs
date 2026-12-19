/-
The 12-bit encoding of `src/mlkem/encode.rs`. `encode12_at` writes `ByteEncode_12 (polyOf p)`
into a 384-byte window of a larger buffer and leaves the rest of it, so callers can lay several
polynomials side by side. `decode12_at` returns the unreduced 12-bit values `dv 12` of a window,
whose reduction mod q is `ByteDecode_12`; the unreduced form is kept because `is_reduced12`,
the modulus check of FIPS 203 §7.2, is stated on the same values.
-/
import MlKemCrate.Proofs.Common
import MlKemCrate.Proofs.EncodeWords

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem ml_kem

namespace MlKemCrate.Encode

theorem dec12_lo (b0 b1 : Nat) (h0 : b0 < 2 ^ 8) (t : Nat) (ht : t < 12) :
    (b0 ||| ((b1 &&& (2 ^ 4 - 1)) <<< 8)).testBit t =
      (if t < 8 then b0.testBit t else b1.testBit (t - 8)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases h : t < 8
  · simp [h, show ¬ t ≥ 8 by omega]
  · have : b0.testBit t = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h, this, show t ≥ 8 by omega, show t - 8 < 4 by omega]

theorem dec12_hi (b1 b2 : Nat) (h1 : b1 < 2 ^ 8) (t : Nat) :
    ((b1 >>> 4) ||| (b2 <<< 4)).testBit t =
      (if t < 4 then b1.testBit (t + 4) else b2.testBit (t - 4)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : t < 4
  · simp [h, show ¬ t ≥ 4 by omega, Nat.add_comm]
  · have : b1.testBit (4 + t) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h, this, show t ≥ 4 by omega]

theorem dec12_lo_lt (b0 b1 : Nat) (h0 : b0 < 2 ^ 8) :
    b0 ||| ((b1 &&& (2 ^ 4 - 1)) <<< 8) < 2 ^ 12 := by
  apply Nat.or_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Nat.shiftLeft_eq]
  have : b1 &&& (2 ^ 4 - 1) < 2 ^ 4 := by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  calc (b1 &&& (2 ^ 4 - 1)) * 2 ^ 8 < 2 ^ 4 * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right this (by omega)
    _ = 2 ^ 12 := by norm_num

theorem dec12_hi_lt (b1 b2 : Nat) (h1 : b1 < 2 ^ 8) (h2 : b2 < 2 ^ 8) :
    (b1 >>> 4) ||| (b2 <<< 4) < 2 ^ 12 := by
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact shl_lt _ 4 8 12 h2 (by omega)

/-- The two 12-bit values packed in bytes `3i, 3i+1, 3i+2` of a stream are the values
`b0 | (b1 & 15) << 8` and `b1 >> 4 | b2 << 4`. -/
theorem dv12_pair (bytes : List Std.U8) (i : Nat) :
    dv 12 bytes (2 * i) = (bytes[3 * i]!).val |||
        (((bytes[3 * i + 1]!).val &&& (2 ^ 4 - 1)) <<< 8) ∧
      dv 12 bytes (2 * i + 1) = ((bytes[3 * i + 1]!).val >>> 4) |||
        ((bytes[3 * i + 2]!).val <<< 4) := by
  constructor
  · symm
    apply eq_bitsVal _ _ _ (dec12_lo_lt _ _ (u8_lt _))
    intro t ht
    rw [dec12_lo _ _ (u8_lt _) t ht]
    by_cases h : t < 8
    · rw [itePos h, show (2 * i * 12 + t) / 8 = 3 * i by omega,
        show (2 * i * 12 + t) % 8 = t by omega]
    · rw [iteNeg h, show (2 * i * 12 + t) / 8 = 3 * i + 1 by omega,
        show (2 * i * 12 + t) % 8 = t - 8 by omega]
  · symm
    apply eq_bitsVal _ _ _ (dec12_hi_lt _ _ (u8_lt _) (u8_lt _))
    intro t ht
    rw [dec12_hi _ _ (u8_lt _) t]
    by_cases h : t < 4
    · rw [itePos h, show ((2 * i + 1) * 12 + t) / 8 = 3 * i + 1 by omega,
        show ((2 * i + 1) * 12 + t) % 8 = t + 4 by omega]
    · rw [iteNeg h, show ((2 * i + 1) * 12 + t) / 8 = 3 * i + 2 by omega,
        show ((2 * i + 1) * 12 + t) % 8 = t - 4 by omega]


/-- The `n` bytes of `l` from `o`. -/
def window (l : List Std.U8) (o n : Nat) : List Std.U8 := (l.drop o).take n

theorem window_length (l : List Std.U8) (o n : Nat) (h : o + n ≤ l.length) :
    (window l o n).length = n := by
  simp [window]; omega

theorem window_get! (l : List Std.U8) (o n k : Nat) (hk : k < n) (h : o + n ≤ l.length) :
    (window l o n)[k]! = l[o + k]! := by
  rw [getElem!_pos (window l o n) k (by rw [window_length l o n h]; exact hk),
    getElem!_pos l (o + k) (by omega)]
  simp [window, List.getElem_take, List.getElem_drop]

theorem i16_val_of_bv (y : Std.I16) (x : Std.U16) (h : y.bv = x.bv) (hx : x.val < 2 ^ 15) :
    y.val = x.val := by
  have e1 : y.val = y.bv.toInt := rfl
  have e2 : x.val = x.bv.toNat := rfl
  rw [e1, e2, h, BitVec.toInt_eq_toNat_of_lt]
  rw [← e2]; have := hx; simp at this ⊢; omega

theorem byteDecode12_dv (bytes : List Std.U8) (hlen : bytes.length = 384) (i : Nat)
    (hi : i < 256) : ((ByteDecode12 (specBytes bytes))[i]).val = dv 12 bytes i % 3329 := by
  rw [ByteDecode12, byteDecodeMod_get 12 _ _ (by rw [specBytes_length, hlen]) i hi, dv]
  congr 1
  apply bitsVal_congr
  intro j _
  rw [specBytes_get!]

theorem poly_set_get! (p : mlkem.poly.Poly) (j : Std.Usize) (x : Std.I16) (hj : j.val < 256)
    (k : Nat) : (p.set j x).val[k]! = if k = j.val then x else p.val[k]! := by
  rw [Array.set_val_eq, list_set_get!' _ _ _ _ (by simpa using hj)]

theorem and15_shl8_lt (b : Nat) : (b &&& (2 ^ 4 - 1)) <<< 8 < 2 ^ 16 := by
  apply shl_lt _ 8 4 16 _ (by omega)
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)

theorem decode12_at_loop_spec {L : Std.Usize} (bytes : Array Std.U8 L) (offset : Std.Usize)
    (hoff : offset.val + 384 ≤ L.val) (p : mlkem.poly.Poly) (i : Std.Usize) (hi : i.val ≤ 128)
    (hp : ∀ k < 2 * i.val, (p.val[k]!).val = dv 12 (window bytes.val offset.val 384) k) :
    mlkem.encode.decode12_at_loop bytes offset p i ⦃ r =>
      ∀ k < 256, (r.val[k]!).val = dv 12 (window bytes.val offset.val 384) k ⦄ := by
  have hL : offset.val + 384 ≤ bytes.val.length := by simpa using hoff
  unfold mlkem.encode.decode12_at_loop
  apply loop.spec_decr_nat (fun (x : mlkem.poly.Poly × Std.Usize) => 128 - x.2.val)
    (fun x => x.2.val ≤ 128 ∧
      ∀ k < 2 * x.2.val, (x.1.val[k]!).val = dv 12 (window bytes.val offset.val 384) k)
  · rintro ⟨p, i⟩ ⟨hi, hp⟩
    simp only at hi hp ⊢
    unfold mlkem.encode.decode12_at_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · have hilt : i.val < 128 := by scalar_tac
      obtain ⟨hd0, hd1⟩ := dv12_pair (window bytes.val offset.val 384) i.val
      have w0 := window_get! bytes.val offset.val 384 (3 * i.val) (by omega) hL
      have w1 := window_get! bytes.val offset.val 384 (3 * i.val + 1) (by omega) hL
      have w2 := window_get! bytes.val offset.val 384 (3 * i.val + 2) (by omega) hL
      rw [w0, w1] at hd0
      rw [w1, w2] at hd1
      step*
      have hb0 : b0.val = (bytes.val[offset.val + 3 * i.val]!).val := by
        rw [b0_post, i4_post, ← getElem!_pos, i3_post, i2_post]
      have hb1 : b1.val = (bytes.val[offset.val + (3 * i.val + 1)]!).val := by
        rw [b1_post, i7_post, ← getElem!_pos, i6_post, i5_post, i2_post, Nat.add_assoc]
      have hb2 : b2.val = (bytes.val[offset.val + (3 * i.val + 2)]!).val := by
        rw [b2_post, i10_post, ← getElem!_pos, i9_post, i8_post, i2_post, Nat.add_assoc]
      have h13 : i13.val = dv 12 (window bytes.val offset.val 384) (2 * i.val) := by
        rw [i13_post, UScalar.val_or, i12_post, i11_post, UScalar.val_and,
          show (15#u16).val = 2 ^ 4 - 1 from rfl, U16.size_eq,
          Nat.mod_eq_of_lt (by simpa using and15_shl8_lt b1.val), hb0, hb1, hd0]
      have h18 : i18.val = dv 12 (window bytes.val offset.val 384) (2 * i.val + 1) := by
        rw [i18_post, UScalar.val_or, i16_post, i17_post, U16.size_eq,
          Nat.mod_eq_of_lt (by simpa using shl_lt _ 4 8 16 (by rw [hb2]; exact u8_lt _) (by omega)),
          hb1, hb2, hd1]
      have l13 := dv_lt 12 (window bytes.val offset.val 384) (2 * i.val)
      have l18 := dv_lt 12 (window bytes.val offset.val 384) (2 * i.val + 1)
      have v14 := i16_val_of_bv i14 i13 i14_post (by rw [h13]; omega)
      have v19 := i16_val_of_bv i19 i18 i19_post (by rw [h18]; omega)
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a1_post, a_post, poly_set_get! _ _ _ (by scalar_tac), poly_set_get! _ _ _ (by scalar_tac)]
      by_cases e1 : k = i20.val
      · rw [itePos e1, v19, h18, e1, i20_post, i15_post]
      · rw [iteNeg e1]
        by_cases e0 : k = i15.val
        · rw [itePos e0, v14, h13, e0, i15_post]
        · rw [iteNeg e0]
          exact hp k (by scalar_tac)
    · rw [WP.spec_ok]
      have : i.val = 128 := by scalar_tac
      rw [this] at hp
      exact hp
  · exact ⟨hi, hp⟩


/-- `decode12_at` reads the 384 bytes from `offset` as 256 unreduced 12-bit values, so each
coefficient lies in `[0, 2^12)`, and reducing them mod q gives `ByteDecode_12` of those bytes. -/
@[step] theorem decode12_at_spec {L : Std.Usize} (bytes : Array Std.U8 L) (offset : Std.Usize)
    (hoff : offset.val + 384 ≤ L.val) :
    mlkem.encode.decode12_at bytes offset ⦃ r =>
      polyOf r = ByteDecode12 (specBytes (window bytes.val offset.val 384)) ∧
      ∀ k < 256, (r.val[k]!).val = dv 12 (window bytes.val offset.val 384) k ⦄ := by
  unfold mlkem.encode.decode12_at
  have hP : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  step*
  apply WP.spec_mono (decode12_at_loop_spec bytes offset hoff _ 0#usize (by simp)
    (fun k hk => by simp at hk))
  intro r hr
  refine ⟨?_, hr⟩
  have hlen : (window bytes.val offset.val 384).length = 384 :=
    window_length _ _ _ (by simpa using hoff)
  apply Vector.ext
  intro k hk
  simp only [polyOf, Vector.getElem_ofFn, coeff]
  apply Fin.ext
  rw [byteDecode12_dv _ hlen k hk, hr k hk]
  simp only [zq]
  omega


theorem is_reduced12_loop_spec {L : Std.Usize} (bytes : Array Std.U8 L) (len : Std.Usize)
    (hlen : len.val ≤ L.val) (reduced : Bool) (i : Std.Usize) (hi : i.val ≤ len.val / 3)
    (hr : reduced = true ↔ ∀ k < 2 * i.val, dv 12 bytes.val k < 3329) :
    mlkem.encode.is_reduced12_loop bytes len reduced i ⦃ r =>
      r = true ↔ ∀ k < 2 * (len.val / 3), dv 12 bytes.val k < 3329 ⦄ := by
  unfold mlkem.encode.is_reduced12_loop
  apply loop.spec_decr_nat (fun (x : Bool × Std.Usize) => len.val / 3 - x.2.val)
    (fun x => x.2.val ≤ len.val / 3 ∧
      (x.1 = true ↔ ∀ k < 2 * x.2.val, dv 12 bytes.val k < 3329))
  · rintro ⟨reduced, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold mlkem.encode.is_reduced12_loop.body
    step as ⟨i1, hi1⟩
    split
    · have hilt : i.val < len.val / 3 := by scalar_tac
      obtain ⟨hd0, hd1⟩ := dv12_pair bytes.val i.val
      have hQ : mlkem.poly.Q.val = 3329 := by simp [mlkem.poly.Q]
      step*
      have hb0 : b0.val = (bytes.val[3 * i.val]!).val := by
        rw [b0_post, i3_post, ← getElem!_pos, i2_post]
      have hb1 : b1.val = (bytes.val[3 * i.val + 1]!).val := by
        rw [b1_post, i5_post, ← getElem!_pos, i4_post, i2_post]
      have hb2 : b2.val = (bytes.val[3 * i.val + 2]!).val := by
        rw [b2_post, i7_post, ← getElem!_pos, i6_post, i2_post]
      have h1 : d1.val = dv 12 bytes.val (2 * i.val) := by
        rw [d1_post, UScalar.val_or, i9_post, i8_post, UScalar.val_and,
          show (15#u16).val = 2 ^ 4 - 1 from rfl, U16.size_eq,
          Nat.mod_eq_of_lt (by simpa using and15_shl8_lt b1.val), hb0, hb1, hd0]
      have h2 : d2.val = dv 12 bytes.val (2 * i.val + 1) := by
        rw [d2_post, UScalar.val_or, i10_post, i11_post, U16.size_eq,
          Nat.mod_eq_of_lt (by simpa using shl_lt _ 4 8 16 (by rw [hb2]; exact u8_lt _) (by omega)),
          hb1, hb2, hd1]
      have h12 : i12.val = 3329 := by rw [hQ] at i12_post; exact_mod_cast i12_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have e1 : (d1 < i12) ↔ dv 12 bytes.val (2 * i.val) < 3329 := by
        rw [← h1, ← h12]; exact Iff.rfl
      have e2 : (d2 < i12) ↔ dv 12 bytes.val (2 * i.val + 1) < 3329 := by
        rw [← h2, ← h12]; exact Iff.rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, hr, e1, e2, i13_post]
      constructor
      · rintro ⟨ha, hb, hc⟩ k hk
        by_cases hk' : k < 2 * i.val
        · exact ha k hk'
        · rcases (by omega : k = 2 * i.val ∨ k = 2 * i.val + 1) with e | e <;> rw [e] <;> assumption
      · intro h
        exact ⟨fun k hk => h k (by omega), h _ (by omega), h _ (by omega)⟩
    · rw [WP.spec_ok]
      have : i.val = len.val / 3 := by scalar_tac
      rw [this] at hr
      exact hr
  · exact ⟨hi, hr⟩


/-- `is_reduced12 bytes len` is true exactly when each 12-bit value in the first `len` bytes is
below q, the modulus check of FIPS 203 §7.2. -/
@[step] theorem is_reduced12_spec {L : Std.Usize} (bytes : Array Std.U8 L) (len : Std.Usize)
    (hlen : len.val ≤ L.val) (h3 : len.val % 3 = 0) :
    mlkem.encode.is_reduced12 bytes len ⦃ r =>
      r = true ↔ ∀ k < 2 * (len.val / 3), dv 12 bytes.val k < 3329 ⦄ := by
  unfold mlkem.encode.is_reduced12
  step
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  have : (len.val % (3#usize).val == 0) = true := by simp [h3]
  rw [this]
  step
  exact is_reduced12_loop_spec bytes len hlen true 0#usize (by simp) (by simp)


theorem enc12_b0 (t0 j : Nat) (hj : j < 8) : (t0 % 256).testBit j = t0.testBit j := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]; simp [hj]

theorem enc12_b1 (t0 t1 j : Nat) (h0 : t0 < 2 ^ 12) (hj : j < 8) :
    (((t0 >>> 8) ||| (t1 <<< 4 % 2 ^ 16)) % 256).testBit j =
      (if j < 4 then t0.testBit (8 + j) else t1.testBit (j - 4)) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases h : j < 4
  · simp [h, hj, show ¬ j ≥ 4 by omega, show j < 16 by omega, Nat.add_comm]
  · have : t0.testBit (8 + j) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [this]; simp [h, hj, show j ≥ 4 by omega, show j < 16 by omega]

theorem enc12_b2 (t1 j : Nat) (hj : j < 8) :
    ((t1 >>> 4) % 256).testBit j = t1.testBit (4 + j) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

/-- The first `n` bytes of `out` from `off` hold the `ByteEncode_12` bit stream of `C`. -/
def Enc12Ok (C : Nat → Nat) (off : Nat) (out : List Std.U8) (n : Nat) : Prop :=
  ∀ k < n, ∀ j < 8,
    (out[off + k]!).val.testBit j = (C ((8 * k + j) / 12)).testBit ((8 * k + j) % 12)

def cv (p : mlkem.poly.Poly) (n : Nat) : Nat := (coeff (p.val[n]!)).val

theorem cv_lt (p : mlkem.poly.Poly) (n : Nat) : cv p n < 2 ^ 12 :=
  Nat.lt_of_lt_of_le (coeff _).isLt (by decide)

theorem encode12_at_loop_spec {L : Std.Usize} (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out0 out : Array Std.U8 L) (offset : Std.Usize) (hoff : offset.val + 384 ≤ L.val)
    (i : Std.Usize) (hi : i.val ≤ 128)
    (hf : ∀ k, ¬ (offset.val ≤ k ∧ k < offset.val + 3 * i.val) → out.val[k]! = out0.val[k]!)
    (hok : Enc12Ok (cv p) offset.val out.val (3 * i.val)) :
    mlkem.encode.encode12_at_loop p out offset i ⦃ out' =>
      (∀ k, ¬ (offset.val ≤ k ∧ k < offset.val + 384) → out'.val[k]! = out0.val[k]!) ∧
      Enc12Ok (cv p) offset.val out'.val 384 ⦄ := by
  unfold mlkem.encode.encode12_at_loop
  apply loop.spec_decr_nat
    (fun (x : mlkem.poly.Poly × Array Std.U8 L × Std.Usize) => 128 - x.2.2.val)
    (fun x => x.1 = p ∧ x.2.2.val ≤ 128 ∧
      (∀ k, ¬ (offset.val ≤ k ∧ k < offset.val + 3 * x.2.2.val) →
        x.2.1.val[k]! = out0.val[k]!) ∧
      Enc12Ok (cv p) offset.val x.2.1.val (3 * x.2.2.val))
  · rintro ⟨p1, out, i⟩ ⟨hp1, hi, hf, hok⟩
    simp only at hp1 hi hf hok ⊢
    subst hp1
    unfold mlkem.encode.encode12_at_loop.body
    step as ⟨i1, hi1⟩
    rw [N_val] at hi1
    split
    · have hilt : i.val < 128 := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hb := bounded_get p1 hp i2.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i3 (by rw [hi3]; exact hb.1) (by rw [hi3]; exact hb.2) as ⟨t0, ht0, ht0'⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hb' := bounded_get p1 hp i4.val (by scalar_tac) (by scalar_tac)
      step with to_unsigned_coeff i5 (by rw [hi5]; exact hb'.1) (by rw [hi5]; exact hb'.2) as ⟨t1, ht1, ht1'⟩
      step*
      have hv6 : i6.val = t0.val % 256 := by
        rw [i6_post, ← getElem!_pos, a_post, le_byte_val t0 0 (by simp)]; simp
      have hv12 : i12.val = i11.val % 256 := by
        rw [i12_post, ← getElem!_pos, a1_post, le_byte_val i11 0 (by simp)]; simp
      have hv16 : i16.val = i15.val % 256 := by
        rw [i16_post, ← getElem!_pos, a2_post, le_byte_val i15 0 (by simp)]; simp
      have hct0 : t0.val = cv p1 (2 * i.val) := by rw [ht0, hi3, cv, ← getElem!_pos, hi2]
      have hct1 : t1.val = cv p1 (2 * i.val + 1) := by
        rw [ht1, hi5, cv, ← getElem!_pos, hi4, hi2]
      have l0 := cv_lt p1 (2 * i.val)
      have l1 := cv_lt p1 (2 * i.val + 1)
      have hi11v : i11.val = (t0.val >>> 8) ||| (t1.val <<< 4 % 2 ^ 16) := by
        rw [i11_post, UScalar.val_or, i9_post, i10_post, U16.size_eq]; rfl
      have e8 : i8.val = offset.val + 3 * i.val := by rw [i8_post, i7_post]
      have e14 : i14.val = offset.val + 3 * i.val + 1 := by rw [i14_post, i13_post, i7_post]
      have e18 : i18.val = offset.val + 3 * i.val + 2 := by rw [i18_post, i17_post, i7_post]
      have hget : ∀ k, a3.val[k]! = if k = offset.val + 3 * i.val + 2 then i16
          else if k = offset.val + 3 * i.val + 1 then i12
          else if k = offset.val + 3 * i.val then i6 else out.val[k]! := by
        intro k
        rw [a3_post, arr_set_get! _ _ _ (by scalar_tac), out2_post,
          arr_set_get! _ _ _ (by scalar_tac), out1_post, arr_set_get! _ _ _ (by scalar_tac),
          e8, e14, e18]
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro k hk
        rw [hget k, iteNeg (by scalar_tac), iteNeg (by scalar_tac), iteNeg (by scalar_tac)]
        exact hf k (by scalar_tac)
      · intro k hk j hj
        rw [i19_post] at hk
        rw [hget]
        by_cases hk' : k < 3 * i.val
        · rw [iteNeg (by omega), iteNeg (by omega), iteNeg (by omega)]
          exact hok k hk' j hj
        · rcases (by omega : k = 3 * i.val ∨ k = 3 * i.val + 1 ∨ k = 3 * i.val + 2) with
            e | e | e <;> subst e
          · rw [iteNeg (by omega), iteNeg (by omega), itePos (by omega), hv6, enc12_b0 _ _ hj,
              show (8 * (3 * i.val) + j) / 12 = 2 * i.val by omega,
              show (8 * (3 * i.val) + j) % 12 = j by omega, hct0]
          · rw [iteNeg (by omega), itePos (by omega), hv12, hi11v,
              enc12_b1 _ _ _ (by rw [hct0]; exact l0) hj]
            by_cases h4 : j < 4
            · rw [itePos h4, show (8 * (3 * i.val + 1) + j) / 12 = 2 * i.val by omega,
                show (8 * (3 * i.val + 1) + j) % 12 = 8 + j by omega, hct0]
            · rw [iteNeg h4, show (8 * (3 * i.val + 1) + j) / 12 = 2 * i.val + 1 by omega,
                show (8 * (3 * i.val + 1) + j) % 12 = j - 4 by omega, hct1]
          · rw [itePos (by omega), hv16, i15_post, enc12_b2 _ _ hj,
              show (8 * (3 * i.val + 2) + j) / 12 = 2 * i.val + 1 by omega,
              show (8 * (3 * i.val + 2) + j) % 12 = 4 + j by omega, hct1]
    · rw [WP.spec_ok]
      have : i.val = 128 := by scalar_tac
      rw [this] at hf hok
      exact ⟨hf, hok⟩
  · exact ⟨rfl, hi, hf, hok⟩


theorem vf_polyOf (p : mlkem.poly.Poly) (n : Nat) (hn : n < 256) :
    vf (polyOf p) n = cv p n := by
  simp [vf, hn, polyOf, cv]

/-- `encode12_at` writes `ByteEncode_12 (polyOf p)` into the 384 bytes of `out` from `offset`
and leaves every other byte, for coefficients in `(-q, q)`, the range the Rust states. -/
@[step] theorem encode12_at_spec {L : Std.Usize} (p : mlkem.poly.Poly) (hp : Bounded p 3329)
    (out : Array Std.U8 L) (offset : Std.Usize) (hoff : offset.val + 384 ≤ L.val) :
    mlkem.encode.encode12_at p out offset ⦃ out' =>
      specBytes (window out'.val offset.val 384) = ByteEncode 12 (polyOf p) ∧
      ∀ k, ¬ (offset.val ≤ k ∧ k < offset.val + 384) → out'.val[k]! = out.val[k]! ⦄ := by
  unfold mlkem.encode.encode12_at
  have hP : mlkem.encode.POLY_BYTES.val = 384 := by simp [mlkem.encode.POLY_BYTES]
  step*
  apply WP.spec_mono (encode12_at_loop_spec p hp out out offset hoff 0#usize (by simp)
    (fun k _ => rfl) (fun k hk => by simp at hk))
  rintro out' ⟨hf, hok⟩
  refine ⟨?_, hf⟩
  have hL : offset.val + 384 ≤ out'.val.length := by simpa using hoff
  apply specBytes_eq_byteEncode 12 (by omega) _ _ (window_length _ _ _ hL)
  intro k hk j hj
  rw [window_get! _ _ _ _ hk hL, hok k hk j hj, vf_polyOf p _ (by omega)]

end MlKemCrate.Encode
