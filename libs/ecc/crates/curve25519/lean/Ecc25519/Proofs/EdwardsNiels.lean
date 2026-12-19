/-
The affine table form `(y + x, y − x, 2 d x y)` of `src/base_table.rs` on the 64-bit backend:
the field's canonical words and back, `from_limbs` and `niels` on the data, the comb's table as
words and verification's odd multiples, `row_lookup`, and the mixed additions `add_affine` and
`add_affine_completed`.
-/
import Ecc25519.Proofs.BaseData
import Ecc25519.Proofs.EdwardsMul

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec Ecc25519.BaseData

/-! ## Canonical words -/

theorem field_bytes : field.FIELD_BYTES = 32#usize := by unfold field.FIELD_BYTES; rfl

theorem words_loop_spec (bytes : Array Std.U8 32#usize) (value : Array Std.U64 4#usize)
    (i : Std.Usize) (hi : i.val ≤ 32)
    (hinv : ∀ j < 4, (value.val.getD j 0#u64).val = wordPrefix (leNat bytes) i.val j) :
    field.FieldElement.words_loop bytes value i ⦃ w =>
      ∀ j < 4, (w.val.getD j 0#u64).val = leNat bytes / 2 ^ (64 * j) % 2 ^ 64 ⦄ := by
  unfold field.FieldElement.words_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧
      ∀ j < 4, (x.1.val.getD j 0#u64).val = wordPrefix (leNat bytes) x.2.val j)
  · rintro ⟨value, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.FieldElement.words_loop.body
    rw [field_bytes]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      simp only [lift, bind_ok]
      step*
      have hlen : i6.val < value.val.length := by rw [value.property]; scalar_tac
      have e1 : i1 = bytes.val.getD i.val 0#u8 := by
        rw [i1_post, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val < bytes.val.length by rw [bytes.property]; exact hi32)]
        rfl
      have e7 : i7 = value.val.getD i6.val 0#u64 := by
        rw [i7_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
      have hm : i.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have hbyte : i1.val = leNat bytes / 2 ^ (8 * (8 * (i.val / 8) + i.val % 8)) % 256 := by
        rw [e1, ← leNat_byte, Nat.div_add_mod]
      have hc : (UScalar.cast UScalarTy.U64 i1).val = i1.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := u8_lt i1; simp; omega)
      have h5 : i5.val = i1.val * 2 ^ (8 * (i.val % 8)) := by
        rw [i5_post, hc, i4_post, i3_post, Nat.shiftLeft_eq, u64_size_eq]
        exact Nat.mod_eq_of_lt (byte_shift_lt _ _ (u8_lt i1) hm)
      have hmin : min 8 (i.val - 8 * (i.val / 8)) = i.val % 8 := by omega
      have h7 : i7.val = leNat bytes / 2 ^ (8 * (8 * (i.val / 8))) % 2 ^ (8 * (i.val % 8)) := by
        rw [e7, hinv _ (by scalar_tac), wordPrefix, i6_post, hmin,
          show 64 * (i.val / 8) = 8 * (8 * (i.val / 8)) by ring]
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hji : j = i6.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hji), UScalar.val_or, h5, h7,
          or_disjoint _ _ _ (Nat.mod_lt _ (by positivity)),
          ← window_step _ _ _ _ hbyte.symm, hji, i6_post, wordPrefix, i9_post,
          show min 8 (i.val + 1 - 8 * (i.val / 8)) = i.val % 8 + 1 by omega,
          show 64 * (i.val / 8) = 8 * (8 * (i.val / 8)) by ring]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hji), hinv j hj, wordPrefix, wordPrefix, i9_post]
        have : j ≠ i.val / 8 := by rw [← i6_post]; exact hji
        rw [show min 8 (i.val + 1 - 8 * j) = min 8 (i.val - 8 * j) by omega]
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      intro j hj
      rw [hinv j hj, wordPrefix, this]
      congr 2
      omega
  · exact ⟨hi, hinv⟩

/-- `words`: the canonical value as four little-endian words. -/
theorem fe_words_spec {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.words a ⦃ w => val64 w = x.val ⦄ := by
  unfold field.FieldElement.words
  step with fe_to_bytes_spec ha as ⟨b, hb⟩
  apply WP.spec_mono (words_loop_spec b _ 0#usize (by simp) (fun j hj => by
    interval_cases j <;> simp [wordPrefix, Nat.mod_one]))
  intro w hw
  have hL : leNat b < 2 ^ 256 := leNat_lt32 b
  unfold val64
  rw [hw 0 (by norm_num), hw 1 (by norm_num), hw 2 (by norm_num), hw 3 (by norm_num), ← hb]
  omega

theorem bits_spec (w : Array Std.U64 4#usize) (i : Nat) (hi : i < 5) (off : Std.Usize)
    (hoff : off.val = 51 * i) :
    field.bits w off 51#usize ⦃ r => r.val = val64 w / 2 ^ (51 * i) % 2 ^ 51 ⦄ := by
  have h0 := u64_lt (w.val.getD 0 0#u64)
  have h1 := u64_lt (w.val.getD 1 0#u64)
  have h2 := u64_lt (w.val.getD 2 0#u64)
  have h3 := u64_lt (w.val.getD 3 0#u64)
  unfold field.bits
  step as ⟨word, hword⟩
  step as ⟨shift, hshift⟩
  step as ⟨iw, hiw⟩
  step as ⟨out, hout⟩
  step as ⟨i1, hi1⟩
  have hm : (2 : Nat) ^ 51 - 1 < 2 ^ 64 := by norm_num
  split
  · step as ⟨wd1, hwd1⟩
    step as ⟨iw1, hiw1⟩
    step as ⟨sh, hsh⟩
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [UScalar.val_and, UScalar.val_or, hi3, hi2, hx, hout, u64_size_eq,
      show (1 <<< 51) % 2 ^ 64 = 2 ^ 51 by norm_num, Nat.and_two_pow_sub_one_eq_mod, hiw, hiw1,
      ← List.getD_eq_getElem (d := 0#u64), ← List.getD_eq_getElem (d := 0#u64),
      Nat.shiftRight_eq_div_pow]
    have hs : 64 - shift.val + shift.val = 64 := by scalar_tac
    rw [hsh, or_shl _ _ _ (by omega) (by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, hs]; exact u64_lt _)]
    unfold val64
    rw [hwd1, hword]
    have hsv : shift.val = off.val % 64 := hshift
    rw [hsv, hoff] at *
    rw [hword] at hwd1
    interval_cases i <;> simp_all <;> omega
  · step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [UScalar.val_and, hi3, hi2, hout, show (1 <<< 51) % U64.size = 2 ^ 51 by
      rw [u64_size_eq]; norm_num, Nat.and_two_pow_sub_one_eq_mod, hiw,
      ← List.getD_eq_getElem (d := 0#u64), Nat.shiftRight_eq_div_pow]
    unfold val64
    rw [hword, hshift, hoff]
    interval_cases i <;> simp_all <;> omega

theorem limbs_const : field.radix51.LIMBS = 5#usize := by unfold field.radix51.LIMBS; rfl

theorem from_words_loop_spec (w : Array Std.U64 4#usize) (limbs : Array Std.U64 5#usize) :
    field.radix51.FieldElement.from_words_loop w limbs 0#usize ⦃ l =>
      ∀ k < 5, limb l k = val64 w / 2 ^ (51 * k) % 2 ^ 51 ⦄ := by
  unfold field.radix51.FieldElement.from_words_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 5#usize × Std.Usize) => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧ ∀ k < x.2.val, limb x.1 k = val64 w / 2 ^ (51 * k) % 2 ^ 51)
  · rintro ⟨limbs, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.radix51.FieldElement.from_words_loop.body
    rw [limbs_const]
    split
    · step as ⟨i1, hi1⟩
      step with bits_spec w i.val (by scalar_tac) i1 hi1 as ⟨r, hr⟩
      step as ⟨l1, hl1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      have hlen : i.val < limbs.val.length := by rw [limbs.property]; scalar_tac
      unfold limb
      rw [hl1, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hk' : k = i.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk'), hr, hk']
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk')]
        exact hinv k (by scalar_tac)
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `from_words`: the element of four canonical words, in limbs below `2^51`. -/
theorem fe_from_words_spec (w : Array Std.U64 4#usize) (hw : val64 w < p) :
    field.radix51.FieldElement.from_words w ⦃ a => Elem a (val64 w : F) ⦄ := by
  unfold field.radix51.FieldElement.from_words
  step with from_words_loop_spec w _ as ⟨l, hl⟩
  constructor
  · intro k hk
    rw [hl k hk]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)
  unfold Ecc25519.Repr val51
  rw [hl 0 (by norm_num), hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num),
    hl 4 (by norm_num)]
  congr 1
  have := digits51 (val64 w)
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at this ⊢
  rw [this, Nat.mod_eq_of_lt (by unfold p at hw; omega)]

/-! ## The affine table form -/

/-- `n` holds the curve point `P` as `(y + x, y − x, 2 d x y)`. -/
def NRepr (n : base_table.AffineNiels) (P : Pt) : Prop :=
  OnE dE P ∧ Elem n.y_plus_x (P.y + P.x) ∧ Elem n.y_minus_x (P.y - P.x) ∧
    Elem n.xy2d (P.x * P.y * (2 * dE))

/-- The value of words `4 k` to `4 k + 3` of a table entry. -/
def wv (w : Array Std.U64 12#usize) (k : Nat) : Nat :=
  (w.val.getD (4 * k) 0#u64).val + 2 ^ 64 * (w.val.getD (4 * k + 1) 0#u64).val +
    2 ^ 128 * (w.val.getD (4 * k + 2) 0#u64).val + 2 ^ 192 * (w.val.getD (4 * k + 3) 0#u64).val

/-- `w` holds the curve point `P` as the canonical words of `(y + x, y − x, 2 d x y)`. -/
def WRepr (w : Array Std.U64 12#usize) (P : Pt) : Prop :=
  OnE dE P ∧ wv w 0 = (P.y + P.x).val ∧ wv w 1 = (P.y - P.x).val ∧
    wv w 2 = (P.x * P.y * (2 * dE)).val

theorem niels_words_const : base_table.NIELS_WORDS ⦃ n => n.val = 12 ⦄ := by
  unfold base_table.NIELS_WORDS field.WORDS
  step*

theorem words_const : field.WORDS = 4#usize := by unfold field.WORDS; rfl

theorem identity_nrepr : NRepr base_table.AffineNiels.IDENTITY O := by
  unfold base_table.AffineNiels.IDENTITY
  refine ⟨onE_O, ?_, ?_, ?_⟩
  · simpa [O] using one_elem
  · simpa [O] using one_elem
  · simpa [O] using zero_elem

theorem niels_select_spec (a b : base_table.AffineNiels) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    base_table.AffineNiels.select a b c ⦃ r => r = if c.val = 0 then a else b ⦄ := by
  unfold base_table.AffineNiels.select
  step with fe_select_spec a.y_plus_x b.y_plus_x c hc as ⟨x, hx⟩
  step with fe_select_spec a.y_minus_x b.y_minus_x c hc as ⟨y, hy⟩
  step with fe_select_spec a.xy2d b.xy2d c hc as ⟨z, hz⟩
  by_cases h : c.val = 0 <;> simp_all

theorem niels_neg_spec {n : base_table.AffineNiels} {P : Pt} (h : NRepr n P) :
    base_table.AffineNiels.neg n ⦃ r => NRepr r (negE P) ⦄ := by
  obtain ⟨hP, hp, hm, ht⟩ := h
  unfold base_table.AffineNiels.neg
  step with fe_neg ht as ⟨t, htt⟩
  refine ⟨onE_neg hP, ?_, ?_, ?_⟩
  · unfold negE; simp only; convert hm using 1; ring
  · unfold negE; simp only; convert hp using 1; ring
  · unfold negE; simp only; convert htt using 1; ring

theorem niels_words_loop_spec (coords : Array (Array Std.U64 4#usize) 3#usize)
    (words : Array Std.U64 12#usize) :
    base_table.AffineNiels.words_loop coords words 0#usize ⦃ w =>
      ∀ m < 12, w.val.getD m 0#u64 =
        ((coords.val.getD (m / 4) (Array.repeat 4#usize 0#u64)).val.getD (m % 4) 0#u64) ⦄ := by
  unfold base_table.AffineNiels.words_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 12#usize × Std.Usize) => 12 - x.2.val)
    (fun x => x.2.val ≤ 12 ∧ ∀ m < x.2.val, x.1.val.getD m 0#u64 =
        ((coords.val.getD (m / 4) (Array.repeat 4#usize 0#u64)).val.getD (m % 4) 0#u64))
  · rintro ⟨words, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold base_table.AffineNiels.words_loop.body
    step with niels_words_const as ⟨n, hn⟩
    split
    · rw [words_const]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      step as ⟨a1, ha1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by scalar_tac, fun m hm => ?_, by scalar_tac⟩
      have hlen : i.val < words.val.length := by rw [words.property]; scalar_tac
      rw [ha1, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hk : m = i.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hi4, ha, hk, ← hi2, ← hi3,
          ← List.getD_eq_getElem (d := 0#u64)]
        congr 1
        rw [← List.getD_eq_getElem (d := Array.repeat 4#usize 0#u64)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
        exact hinv m (by scalar_tac)
    · simp only [WP.spec_ok]
      intro m hm
      exact hinv m (by scalar_tac)
  · exact ⟨by simp, fun m hm => by simp at hm⟩

theorem niels_words_spec {n : base_table.AffineNiels} {P : Pt} (h : NRepr n P) :
    base_table.AffineNiels.words n ⦃ w => WRepr w P ⦄ := by
  obtain ⟨hP, hp, hm, ht⟩ := h
  unfold base_table.AffineNiels.words
  step with fe_words_spec hp as ⟨a, ha⟩
  step with fe_words_spec hm as ⟨a1, ha1⟩
  step with fe_words_spec ht as ⟨a2, ha2⟩
  apply WP.spec_mono (niels_words_loop_spec _ _)
  intro w hw
  refine ⟨hP, ?_, ?_, ?_⟩
  · rw [← ha]; unfold wv val64
    rw [hw 0 (by norm_num), hw 1 (by norm_num), hw 2 (by norm_num), hw 3 (by norm_num)]
    rfl
  · rw [← ha1]; unfold wv val64
    rw [hw 4 (by norm_num), hw 5 (by norm_num), hw 6 (by norm_num), hw 7 (by norm_num)]
    rfl
  · rw [← ha2]; unfold wv val64
    rw [hw 8 (by norm_num), hw 9 (by norm_num), hw 10 (by norm_num), hw 11 (by norm_num)]
    rfl

theorem niels_from_words_loop_spec (w : Array Std.U64 12#usize)
    (coords : Array (Array Std.U64 4#usize) 3#usize) :
    base_table.AffineNiels.from_words_loop w coords 0#usize ⦃ c =>
      ∀ m < 12, (c.val.getD (m / 4) (Array.repeat 4#usize 0#u64)).val.getD (m % 4) 0#u64 =
        w.val.getD m 0#u64 ⦄ := by
  unfold base_table.AffineNiels.from_words_loop
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U64 4#usize) 3#usize × Std.Usize) => 12 - x.2.val)
    (fun x => x.2.val ≤ 12 ∧ ∀ m < x.2.val,
      (x.1.val.getD (m / 4) (Array.repeat 4#usize 0#u64)).val.getD (m % 4) 0#u64 =
        w.val.getD m 0#u64)
  · rintro ⟨coords, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold base_table.AffineNiels.from_words_loop.body
    step with niels_words_const as ⟨n, hn⟩
    split
    · rw [words_const]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨a, back, ha, hback⟩
      step as ⟨a1, ha1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by scalar_tac, fun m hm => ?_, by scalar_tac⟩
      have hlen : i3.val < coords.val.length := by rw [coords.property]; scalar_tac
      have hlen4 : i4.val < a.val.length := by rw [a.property]; scalar_tac
      rw [hback, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hq : m / 4 = i3.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ha1, Array.set_val_eq,
          getD_set _ _ _ _ _ hlen4]
        by_cases hr : m % 4 = i4.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), hi2,
            ← List.getD_eq_getElem (d := 0#u64)]
          congr 1
          scalar_tac
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ha,
            ← List.getD_eq_getElem (d := Array.repeat 4#usize 0#u64), ← hq]
          exact hinv m (by scalar_tac)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
        exact hinv m (by scalar_tac)
    · simp only [WP.spec_ok]
      intro m hm
      exact hinv m (by scalar_tac)
  · exact ⟨by simp, fun m hm => by simp at hm⟩

theorem val64_lt {x : F} : x.val < p := ZMod.val_lt x

theorem niels_from_words_spec {w : Array Std.U64 12#usize} {P : Pt} (h : WRepr w P) :
    base_table.AffineNiels.from_words w ⦃ n => NRepr n P ⦄ := by
  obtain ⟨hP, h0, h1, h2⟩ := h
  unfold base_table.AffineNiels.from_words
  step with niels_from_words_loop_spec w _ as ⟨c, hc⟩
  have hv : ∀ k < 3, ∀ a, c.val.getD k (Array.repeat 4#usize 0#u64) = a → val64 a = wv w k := by
    intro k hk a e
    unfold val64 wv
    have := hc (4 * k) (by omega); have := hc (4 * k + 1) (by omega)
    have := hc (4 * k + 2) (by omega); have := hc (4 * k + 3) (by omega)
    simp_all [Nat.mul_add_div]
  step as ⟨a1, ha1⟩
  have v1 := hv 0 (by norm_num) a1 (by
    rw [ha1, ← List.getD_eq_getElem (d := Array.repeat 4#usize 0#u64)])
  step with fe_from_words_spec a1 (by rw [v1, h0]; exact val64_lt) as ⟨f1, hf1⟩
  step as ⟨a2, ha2⟩
  have v2 := hv 1 (by norm_num) a2 (by
    rw [ha2, ← List.getD_eq_getElem (d := Array.repeat 4#usize 0#u64)])
  step with fe_from_words_spec a2 (by rw [v2, h1]; exact val64_lt) as ⟨f2, hf2⟩
  step as ⟨a3, ha3⟩
  have v3 := hv 2 (by norm_num) a3 (by
    rw [ha3, ← List.getD_eq_getElem (d := Array.repeat 4#usize 0#u64)])
  step with fe_from_words_spec a3 (by rw [v3, h2]; exact val64_lt) as ⟨f3, hf3⟩
  refine ⟨hP, ?_, ?_, ?_⟩
  · rwa [v1, h0, ZMod.natCast_zmod_val] at hf1
  · rwa [v2, h1, ZMod.natCast_zmod_val] at hf2
  · rwa [v3, h2, ZMod.natCast_zmod_val] at hf3

/-! ## Mixed addition -/

theorem add_affine_completed_spec {a : edwards.EdwardsPoint} {q : base_table.AffineNiels}
    {P Q : Pt} (ha : PtRepr a P) (hq : NRepr q Q) :
    edwards.EdwardsPoint.add_affine_completed a q ⦃ c => CRepr c (addE dE P Q) ⦄ := by
  obtain ⟨hP, Z1, hz1, hx1, hy1, hzz1, ht1⟩ := ha
  obtain ⟨hQ, hp, hm, ht⟩ := hq
  unfold edwards.EdwardsPoint.add_affine_completed
  step with sub_for_mul hy1 hx1 as ⟨s, hs⟩
  step with sum_mul hs hm as ⟨aa, haa⟩
  step with add_for_mul hy1 hx1 as ⟨s1, hs1⟩
  step with sum_mul hs1 hp as ⟨bb, hbb⟩
  step with fe_mul ht1 ht as ⟨cc, hcc⟩
  step with fe_add hzz1 hzz1 as ⟨dd, hdd⟩
  apply WP.spec_mono (new_spec haa hbb hcc hdd)
  rintro c ⟨he, hf, hg, hh⟩
  obtain ⟨g0, f0, ex, ey⟩ := add_math P Q hP hQ hz1 one_ne_zero
  refine ⟨onE_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ, _, _, _, _, he, hf, hg, hh,
    ?_, ?_, ?_, ?_⟩
  · convert g0 using 1; ring
  · convert f0 using 1; ring
  · linear_combination ex
  · linear_combination ey

theorem add_affine_spec {a : edwards.EdwardsPoint} {q : base_table.AffineNiels}
    {P Q : Pt} (ha : PtRepr a P) (hq : NRepr q Q) :
    edwards.EdwardsPoint.add_affine a q ⦃ r => PtRepr r (addE dE P Q) ⦄ := by
  unfold edwards.EdwardsPoint.add_affine
  step with add_affine_completed_spec ha hq as ⟨c, hc⟩
  exact extended_spec hc

/-! ## The tables -/

theorem byte_of_limb (x s : Nat) (hs : s + 8 ≤ 64) : x % 2 ^ 64 / 2 ^ s % 256 = x / 2 ^ s % 256 := by
  rw [show (2 : Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, show (256 : Nat) = 2 ^ 8 by norm_num]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

theorem from_limbs_loop0_spec (v : Nat) (limbs : Array Std.U64 4#usize)
    (hl : ∀ k < 4, (limbs.val.getD k 0#u64).val = v / 2 ^ (64 * k) % 2 ^ 64)
    (bytes : Array Std.U8 32#usize) :
    base_table.from_limbs_loop0 limbs bytes 0#usize ⦃ b =>
      ∀ i < 32, (b.val.getD i 0#u8).val = v / 2 ^ (8 * i) % 256 ⦄ := by
  unfold base_table.from_limbs_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ i < x.2.val, (x.1.val.getD i 0#u8).val = v / 2 ^ (8 * i) % 256)
  · rintro ⟨bytes, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold base_table.from_limbs_loop0.body
    rw [field_bytes]
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      simp only [lift, bind_ok]
      step as ⟨a, ha⟩
      step as ⟨i7, hi7⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      have hlen : i.val < bytes.val.length := by rw [bytes.property]; scalar_tac
      rw [ha, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hk' : k = i.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk'), UScalar.cast_val_eq, hi5, hi4, hi3,
          Nat.shiftRight_eq_div_pow, hi2, ← List.getD_eq_getElem (d := 0#u64),
          hl _ (by scalar_tac), hi1, show (UScalarTy.U8).numBits = 8 from rfl,
          show (2 : Nat) ^ 8 = 256 by norm_num, byte_of_limb _ _ (by omega),
          Nat.div_div_eq_div_mul, ← pow_add, hk']
        congr 3
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk')]
        exact hinv k (by scalar_tac)
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

theorem from_limbs_loop1_spec (bytes canonical : Array Std.U8 32#usize)
    (h : ∀ k < 32, canonical.val.getD k 0#u8 = bytes.val.getD k 0#u8) :
    base_table.from_limbs_loop1 bytes canonical 0#usize ⦃ _ => True ⦄ := by
  unfold base_table.from_limbs_loop1
  apply loop.spec_decr_nat (fun (i : Std.Usize) => 32 - i.val) (fun i => i.val ≤ 32)
  · intro i hi
    unfold base_table.from_limbs_loop1.body
    rw [field_bytes]
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with massert_spec (i1 = i2) (by
        rw [hi1, hi2, ← List.getD_eq_getElem (d := 0#u8), ← List.getD_eq_getElem (d := 0#u8)]
        exact h i.val (by scalar_tac))
      step as ⟨i3, hi3⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
  · simp

/-- The limbs of `v` as `FunsExternal.lean` writes them. -/
theorem limbsOf_getD (v : Nat) (k : Nat) (hk : k < 4) :
    ((Ecc25519.BaseTable.limbsOf v).val.getD k 0#u64).val = v / 2 ^ (64 * k) % 2 ^ 64 := by
  unfold Ecc25519.BaseTable.limbsOf
  interval_cases k <;> simp [Array.make, Nat.shiftRight_eq_div_pow] <;>
    exact BitVec.toNat_ofNat _ _

/-- `from_limbs`: the element of four limbs below `p`. -/
theorem from_limbs_spec (v : Nat) (hv : v < p) :
    base_table.from_limbs (Ecc25519.BaseTable.limbsOf v) ⦃ e => Elem e (v : F) ⦄ := by
  unfold base_table.from_limbs
  step with from_limbs_loop0_spec v _ (limbsOf_getD v) _ as ⟨b, hb⟩
  have hlb : leNat b = v :=
    leNat_of_bytes b v (by unfold p at hv; simp; omega) (fun k hk => hb k (by simpa using hk))
  step with fe_from_bytes_spec b as ⟨e, he1, he2⟩
  have hev : ((leNat b % 2 ^ 255 : Nat) : F) = (v : F) := by
    rw [hlb, Nat.mod_eq_of_lt (by unfold p at hv; omega)]
  have hE : Elem e (v : F) := ⟨bounded_carried he1, by rw [← hev]; exact he2⟩
  step with fe_to_bytes_spec hE as ⟨c, hc⟩
  have hval : (v : F).val = v := ZMod.val_cast_of_lt hv
  step with from_limbs_loop1_spec b c ((bytes_eq_iff c b).mpr (by rw [hc, hval, hlb]))
  exact hE

theorem eq_vartime_loop_spec (a b : Array Std.U8 32#usize)
    (h : ∀ k < 32, a.val.getD k 0#u8 = b.val.getD k 0#u8) :
    field.FieldElement.eq_vartime_loop a b 0#usize ⦃ r => r = true ⦄ := by
  unfold field.FieldElement.eq_vartime_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => 32 - i.val) (fun i => i.val ≤ 32)
  · intro i hi
    unfold field.FieldElement.eq_vartime_loop.body
    rw [field_bytes]
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e : i1 = i2 := by
        rw [hi1, hi2, ← List.getD_eq_getElem (d := 0#u8), ← List.getD_eq_getElem (d := 0#u8)]
        exact h i.val (by scalar_tac)
      simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i3, hi3⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
  · simp

theorem eq_vartime_spec {a b : field.FieldElement} {x : F} (ha : Elem a x) (hb : Elem b x) :
    field.FieldElement.eq_vartime a b ⦃ r => r = true ⦄ := by
  unfold field.FieldElement.eq_vartime
  step with fe_to_bytes_spec ha as ⟨c, hc⟩
  step with fe_to_bytes_spec hb as ⟨d, hd⟩
  exact eq_vartime_loop_spec c d ((bytes_eq_iff c d).mpr (by rw [hc, hd]))

/-- `niels` on a table entry: the entry's table form. -/
theorem niels_spec (q : Nat × Nat) (hq : onN q = true) :
    base_table.niels (Ecc25519.BaseTable.pointOf q) ⦃ n => NRepr n (toF q) ⦄ := by
  have hP := onE_of_onN hq
  obtain ⟨hx, hy⟩ := onN_lt hq
  unfold base_table.niels
  step as ⟨l0, hl0⟩
  have e0 : l0 = Ecc25519.BaseTable.limbsOf q.1 := by rw [hl0]; rfl
  rw [e0]
  step with from_limbs_spec q.1 hx as ⟨x, hxe⟩
  step as ⟨l1, hl1⟩
  have e1 : l1 = Ecc25519.BaseTable.limbsOf q.2 := by rw [hl1]; rfl
  rw [e1]
  step with from_limbs_spec q.2 hy as ⟨y, hye⟩
  step with fe_square hxe as ⟨xx, hxx⟩
  step with fe_square hye as ⟨yy, hyy⟩
  step with fe_sub hyy hxx as ⟨f, hf⟩
  step with d_spec as ⟨dd, hdd⟩
  step with fe_mul hdd hxx as ⟨f2, hf2⟩
  step with fe_mul hf2 hyy as ⟨f3, hf3⟩
  step with fe_add one_elem hf3 as ⟨f4, hf4⟩
  have hon : (q.2 : F) * q.2 - q.1 * q.1 = 1 + dE * (q.1 * q.1) * (q.2 * q.2) := by
    unfold OnE toF at hP; simp only at hP; linear_combination hP
  step with eq_vartime_spec hf (hon ▸ hf4) as ⟨b, hb⟩
  step with massert_spec _ hb
  step with fe_add hye hxe as ⟨f5, hf5⟩
  step with fe_sub hye hxe as ⟨f6, hf6⟩
  step with fe_mul hxe hye as ⟨f7, hf7⟩
  step with d2_spec as ⟨f8, hf8⟩
  step with fe_mul hf7 hf8 as ⟨f9, hf9⟩
  exact ⟨hP, hf5, hf6, hf9⟩

/-- A default point entry of the data. -/
abbrev dPt : Array (Array Std.U64 4#usize) 2#usize := Array.repeat 2#usize (Array.repeat 4#usize 0#u64)
/-- A default row of the data. -/
abbrev dRow : Array (Array (Array Std.U64 4#usize) 2#usize) 16#usize := Array.repeat 16#usize dPt
/-- A default entry of the comb's table. -/
abbrev dW : Array Std.U64 12#usize := Array.repeat 12#usize 0#u64
/-- A default row of the comb's table. -/
abbrev dWRow : Array (Array Std.U64 12#usize) 16#usize := Array.repeat 16#usize dW

theorem base_points_spec : base_table.data.BASE_POINTS ⦃ a =>
    ∀ r < 52, ∀ j < 16, (a.val.getD r dRow).val.getD j dPt = Ecc25519.BaseTable.pointOf (bp r j) ⦄ := by
  unfold base_table.data.BASE_POINTS
  rw [WP.spec_ok]
  intro r hr j hj
  simp only [Array.make, Array.from_val, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr, hj,
    ↓reduceDIte, Option.getD_some, bp]

theorem odd_points_spec : base_table.data.ODD_POINTS ⦃ a =>
    ∀ j < 64, a.val.getD j dPt = Ecc25519.BaseTable.pointOf (op j) ⦄ := by
  unfold base_table.data.ODD_POINTS
  rw [WP.spec_ok]
  intro j hj
  simp only [Array.make, Array.from_val, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj,
    ↓reduceDIte, Option.getD_some, op]

theorem base_rows_const : base_table.BASE_ROWS ⦃ n => n.val = 52 ⦄ := by
  unfold base_table.BASE_ROWS base_table.DIGIT_BITS
  step*

theorem row_entries_const : base_table.ROW_ENTRIES ⦃ n => n.val = 16 ⦄ := by
  unfold base_table.ROW_ENTRIES base_table.DIGIT_BITS
  have hb : 4 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  rw [hn, hi]
  have h16 : 16 < 2 ^ System.Platform.numBits :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb)
  simp only [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by rw [Usize.size]; simpa [Usize.numBits] using h16)

/-- Entry `j` of row `r` of the comb's table. -/
def tget (t : Array (Array (Array Std.U64 12#usize) 16#usize) 52#usize) (r j : Nat) :
    Array Std.U64 12#usize := (t.val.getD r dWRow).val.getD j dW

/-- The comb's table: entry `j` of row `r` holds `[(j + 1) 32^r] B`. -/
def TableOk (t : Array (Array (Array Std.U64 12#usize) 16#usize) 52#usize) : Prop :=
  ∀ r < 52, ∀ j < 16, WRepr (tget t r j) (toF (bp r j))

theorem base_table_row_spec (t : Array (Array (Array Std.U64 12#usize) 16#usize) 52#usize)
    (row : Std.Usize) (hrow : row.val < 52) :
    base_table.base_table_loop0_loop0 t row 0#usize ⦃ t' =>
      (∀ r ≠ row.val, t'.val.getD r dWRow = t.val.getD r dWRow) ∧
      ∀ j < 16, WRepr (tget t' row.val j) (toF (bp row.val j)) ⦄ := by
  unfold base_table.base_table_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array (Array Std.U64 12#usize) 16#usize) 52#usize × Std.Usize) =>
      16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧ (∀ r ≠ row.val, x.1.val.getD r dWRow = t.val.getD r dWRow) ∧
      ∀ j < x.2.val, WRepr (tget x.1 row.val j) (toF (bp row.val j)))
  · rintro ⟨t1, e⟩ ⟨he, hsame, hinv⟩
    simp only at he hsame hinv ⊢
    unfold base_table.base_table_loop0_loop0.body
    step with row_entries_const as ⟨n, hn⟩
    split
    · step with base_points_spec as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      have hpt : a2 = Ecc25519.BaseTable.pointOf (bp row.val e.val) := by
        rw [ha2, ha1, ← List.getD_eq_getElem (d := dPt), ← List.getD_eq_getElem (d := dRow)]
        exact ha row.val hrow e.val (by scalar_tac)
      rw [hpt]
      step with niels_spec _ (checks.2.1 row.val hrow e.val (by scalar_tac)) as ⟨an, han⟩
      step with niels_words_spec han as ⟨a3, ha3⟩
      step as ⟨a4, back, ha4, hback⟩
      step as ⟨a5, ha5⟩
      step as ⟨e1, he1⟩
      have hlen : row.val < t1.val.length := by rw [t1.property]; scalar_tac
      have hlen4 : e.val < a4.val.length := by rw [a4.property]; scalar_tac
      refine ⟨by scalar_tac, fun r hr => ?_, fun j hj => ?_, by scalar_tac⟩
      · rw [hback, Array.set_val_eq, getD_set _ _ _ _ _ hlen,
          ite_eq_right_of_eq_false _ _ (eq_false hr)]
        exact hsame r hr
      · unfold tget
        rw [hback, Array.set_val_eq, getD_set _ _ _ _ _ hlen,
          ite_eq_left_of_eq_true _ _ (eq_true rfl), ha5, Array.set_val_eq,
          getD_set _ _ _ _ _ hlen4]
        by_cases hje : j = e.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hje), hje]; exact ha3
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hje), ha4,
            ← List.getD_eq_getElem (d := dWRow)]
          exact hinv j (by scalar_tac)
    · simp only [WP.spec_ok]
      exact ⟨hsame, fun j hj => hinv j (by scalar_tac)⟩
  · exact ⟨by simp, fun r _ => rfl, fun j hj => by simp at hj⟩

theorem base_table_spec : base_table.BASE_TABLE ⦃ t => TableOk t ⦄ := by
  unfold base_table.BASE_TABLE base_table.base_table base_table.base_table_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array (Array Std.U64 12#usize) 16#usize) 52#usize × Std.Usize) =>
      52 - x.2.val)
    (fun x => x.2.val ≤ 52 ∧ ∀ r < x.2.val, ∀ j < 16, WRepr (tget x.1 r j) (toF (bp r j)))
  · rintro ⟨t, row⟩ ⟨hr, hinv⟩
    simp only at hr hinv ⊢
    unfold base_table.base_table_loop0.body
    step with base_rows_const as ⟨n, hn⟩
    split
    · step with base_table_row_spec t row (by scalar_tac) as ⟨t1, hsame, hrow⟩
      step as ⟨r1, hr1⟩
      refine ⟨by scalar_tac, fun r hr' j hj => ?_, by scalar_tac⟩
      by_cases hrr : r = row.val
      · rw [hrr]; exact hrow j hj
      · unfold tget; rw [hsame r hrr]; exact hinv r (by scalar_tac) j hj
    · simp only [WP.spec_ok]
      exact fun r hr' j hj => hinv r (by scalar_tac) j hj
  · exact ⟨by simp, fun r hr => by simp at hr⟩

/-- Verification's table: entry `j` holds `[2 j + 1] B`. -/
theorem odd_multiples_spec :
    base_table.ODD_MULTIPLES ⦃ t => ∀ j < 64,
      NRepr (t.val.getD j base_table.AffineNiels.IDENTITY) (toF (op j)) ⦄ := by
  unfold base_table.ODD_MULTIPLES base_table.odd_multiples base_table.odd_multiples_loop
  apply loop.spec_decr_nat
    (fun (x : Array base_table.AffineNiels 64#usize × Std.Usize) => 64 - x.2.val)
    (fun x => x.2.val ≤ 64 ∧
      ∀ j < x.2.val, NRepr (x.1.val.getD j base_table.AffineNiels.IDENTITY) (toF (op j)))
  · rintro ⟨t, e⟩ ⟨he, hinv⟩
    simp only at he hinv ⊢
    unfold base_table.odd_multiples_loop.body
    rw [show base_table.ODD_ENTRIES = 64#usize by unfold base_table.ODD_ENTRIES; rfl]
    split
    · step with odd_points_spec as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      have hpt : a1 = Ecc25519.BaseTable.pointOf (op e.val) := by
        rw [ha1, ← List.getD_eq_getElem (d := dPt)]
        exact ha e.val (by scalar_tac)
      rw [hpt]
      step with niels_spec _ (checks.2.2.2.2.1 e.val (by scalar_tac)) as ⟨an, han⟩
      step as ⟨a2, ha2⟩
      step as ⟨e1, he1⟩
      have hlen : e.val < t.val.length := by rw [t.property]; scalar_tac
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [ha2, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hje : j = e.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hje), hje]; exact han
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hje)]
        exact hinv j (by scalar_tac)
    · simp only [WP.spec_ok]
      exact fun j hj => hinv j (by scalar_tac)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-! ## `row_lookup` -/

/-- Coordinate `c` of the table form of `P`, as its canonical value. -/
def coordVal (P : Pt) (c : Nat) : Nat :=
  if c = 0 then (P.y + P.x).val else if c = 1 then (P.y - P.x).val else (P.x * P.y * (2 * dE)).val

/-- Word `k` of the table form of `P`. -/
def cw (P : Pt) (k : Nat) : Nat := coordVal P (k / 4) / 2 ^ (64 * (k % 4)) % 2 ^ 64

theorem wrepr_words {w : Array Std.U64 12#usize} {P : Pt} (h : WRepr w P) :
    ∀ k < 12, (w.val.getD k 0#u64).val = cw P k := by
  obtain ⟨-, h0, h1, h2⟩ := h
  have b : ∀ k, (w.val.getD k 0#u64).val < 2 ^ 64 := fun k => u64_lt _
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5
  have := b 6; have := b 7; have := b 8; have := b 9; have := b 10; have := b 11
  unfold wv at h0 h1 h2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add] at h0 h1 h2
  intro k hk
  unfold cw coordVal
  interval_cases k <;> simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul] <;>
    simp only [↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero, OfNat.ofNat_ne_zero] <;> omega

theorem wrepr_of_words {w : Array Std.U64 12#usize} {P : Pt} (hP : OnE dE P)
    (h : ∀ k < 12, (w.val.getD k 0#u64).val = cw P k) : WRepr w P := by
  have v0 : (P.y + P.x).val < p := ZMod.val_lt _
  have v1 : (P.y - P.x).val < p := ZMod.val_lt _
  have v2 : (P.x * P.y * (2 * dE)).val < p := ZMod.val_lt _
  unfold p at v0 v1 v2
  refine ⟨hP, ?_, ?_, ?_⟩ <;> unfold wv <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.mul_one] <;>
    rw [h _ (by norm_num), h _ (by norm_num), h _ (by norm_num), h _ (by norm_num)] <;>
    unfold cw coordVal <;> simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul] <;>
    simp only [↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero, OfNat.ofNat_ne_zero] <;> omega

theorem mask_and {m x : Std.U64} (hm : _root_.ecc_field.IsMask m) :
    (m &&& x).val = if m.val = 0 then 0 else x.val := by
  rw [UScalar.val_and]
  rcases mask_cases hm with h | h <;> rw [h]
  · simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (u64_lt x)]

theorem identity_words_spec : edwards.IDENTITY_WORDS ⦃ w => WRepr w O ⦄ := by
  unfold edwards.IDENTITY_WORDS
  exact niels_words_spec identity_nrepr

theorem row_lookup_loop0_spec (zero : Std.U64) (hz : _root_.ecc_field.IsMask zero)
    (words : Array Std.U64 12#usize) :
    edwards.row_lookup_loop0 zero words 0#usize ⦃ x =>
      ∀ k < 12, (x.val.getD k 0#u64).val = if zero.val = 0 then 0 else cw O k ⦄ := by
  unfold edwards.row_lookup_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 12#usize × Std.Usize) => 12 - x.2.val)
    (fun x => x.2.val ≤ 12 ∧
      ∀ k < x.2.val, (x.1.val.getD k 0#u64).val = if zero.val = 0 then 0 else cw O k)
  · rintro ⟨words, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold edwards.row_lookup_loop0.body
    step with niels_words_const as ⟨n, hn⟩
    split
    · step with identity_words_spec as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok]
      step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      have hlen : i.val < words.val.length := by rw [words.property]; scalar_tac
      rw [ha1, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hk' : k = i.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk'), mask_and hz, hi1,
          ← List.getD_eq_getElem (d := 0#u64), wrepr_words ha _ (by scalar_tac), hk']
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk')]
        exact hinv k (by scalar_tac)
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

theorem row_lookup_inner_spec (row : Array (Array Std.U64 12#usize) 16#usize) (entry : Std.Usize)
    (he : entry.val < 16) (hit : Std.U64) (words : Array Std.U64 12#usize) :
    edwards.row_lookup_loop1_loop0 row words entry hit 0#usize ⦃ x =>
      ∀ k < 12, (x.val.getD k 0#u64).val =
        ((words.val.getD k 0#u64) ||| (hit &&& ((row.val.getD entry.val dW).val.getD k 0#u64))).val ⦄ := by
  unfold edwards.row_lookup_loop1_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 12#usize × Std.Usize) => 12 - x.2.val)
    (fun x => x.2.val ≤ 12 ∧ ∀ k < 12, (x.1.val.getD k 0#u64).val = if k < x.2.val then
        ((words.val.getD k 0#u64) ||| (hit &&& ((row.val.getD entry.val dW).val.getD k 0#u64))).val
      else (words.val.getD k 0#u64).val)
  · rintro ⟨x, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold edwards.row_lookup_loop1_loop0.body
    step with niels_words_const as ⟨n, hn⟩
    split
    · step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok]
      step as ⟨i3, hi3⟩
      step as ⟨a1, ha1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      have hlen : i.val < x.val.length := by rw [x.property]; scalar_tac
      rw [ha1, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hk' : k = i.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk'),
          ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac : k < i5.val)), hk']
        have e3 : i3 = words.val.getD i.val 0#u64 := by
          apply UScalar.eq_of_val_eq
          rw [hi3, ← List.getD_eq_getElem (d := 0#u64), hinv i.val (by scalar_tac),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        rw [e3, hi1, ha, ← List.getD_eq_getElem (d := dW), ← List.getD_eq_getElem (d := 0#u64)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk'), hinv k hk]
        by_cases hlt : k < i.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt),
            ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac : k < i5.val))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
            ite_eq_right_of_eq_false _ _ (eq_false (by scalar_tac : ¬ k < i5.val))]
    · simp only [WP.spec_ok]
      intro k hk
      rw [hinv k hk, ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac : k < i.val))]
  · refine ⟨by simp, fun k hk => ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))]

/-- Word `k` of `row_lookup`'s selection after `e` entries. -/
def selW (Qs : Nat → Pt) (m e k : Nat) : Nat :=
  if m = 0 then cw O k else if m ≤ e then cw (Qs (m - 1)) k else 0

theorem row_lookup_loop1_spec (row : Array (Array Std.U64 12#usize) 16#usize) (Qs : Nat → Pt)
    (hrow : ∀ e < 16, WRepr (row.val.getD e dW) (Qs e)) (magnitude : Std.U64)
    (words : Array Std.U64 12#usize)
    (hw : ∀ k < 12, (words.val.getD k 0#u64).val = selW Qs magnitude.val 0 k) :
    edwards.row_lookup_loop1 row magnitude words 0#usize ⦃ x =>
      ∀ k < 12, (x.val.getD k 0#u64).val = selW Qs magnitude.val 16 k ⦄ := by
  unfold edwards.row_lookup_loop1
  apply loop.spec_decr_nat (fun (x : Array Std.U64 12#usize × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧
      ∀ k < 12, (x.1.val.getD k 0#u64).val = selW Qs magnitude.val x.2.val k)
  · rintro ⟨x, e⟩ ⟨he, hinv⟩
    simp only at he hinv ⊢
    unfold edwards.row_lookup_loop1.body
    step with row_entries_const as ⟨n, hn⟩
    split
    · simp only [lift, bind_ok]
      step as ⟨i2, hi2⟩
      step with ch_from_eq_spec as ⟨c, hch⟩
      obtain ⟨hcm, hc⟩ := hch
      step with ch_mask_spec as ⟨hit, hhit⟩
      step with row_lookup_inner_spec row e (by scalar_tac) hit x as ⟨x1, hx1⟩
      step as ⟨e1, he1⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      have hcast : i2.val = e.val + 1 := by
        rw [hi2, UScalar.cast_val_eq]; congr 1; exact Nat.mod_eq_of_lt (by scalar_tac)
      rw [hx1 k hk, UScalar.val_or, hhit, mask_and hcm, hinv k hk]
      unfold selW
      by_cases hm : magnitude.val = e.val + 1
      · have hc0 : c.val ≠ 0 := hc.mpr (by rw [hcast, hm])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc0),
          wrepr_words (hrow e.val (by scalar_tac)) k hk]
        simp only [hm, Nat.add_one_ne_zero, ↓reduceIte, he1, show ¬ e.val + 1 ≤ e.val by omega,
          le_refl, Nat.add_sub_cancel, Nat.zero_or]
      · have hc0 : c.val = 0 := by
          by_contra h; exact hm (by rw [← hcast]; exact (hc.mp h).symm)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc0), Nat.or_zero, he1]
        by_cases h0 : magnitude.val = 0
        · simp only [h0, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
          by_cases hle : magnitude.val ≤ e.val
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hle),
              ite_eq_left_of_eq_true _ _ (eq_true (by omega : magnitude.val ≤ e.val + 1))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hle),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ magnitude.val ≤ e.val + 1))]
    · simp only [WP.spec_ok]
      have : e.val = 16 := by scalar_tac
      rw [← this]
      exact hinv
  · exact ⟨by simp, hw⟩

/-- `row_lookup`: `e T` for the signed digit `e` of magnitude `m ≤ 16` and the sign `negative`,
from the row `T` that holds `Qs 0` to `Qs 15`. -/
theorem row_lookup_spec (row : Array (Array Std.U64 12#usize) 16#usize) (Qs : Nat → Pt)
    (hrow : ∀ e < 16, WRepr (row.val.getD e dW) (Qs e)) (magnitude : Std.U64)
    (hm : magnitude.val ≤ 16) (negative : _root_.ct_choice.choice.Choice) {N : Prop}
    [Decidable N] (hn : Ch negative N) :
    edwards.row_lookup row magnitude negative ⦃ n => NRepr n
      (let M := if magnitude.val = 0 then O else Qs (magnitude.val - 1)
       if N then negE M else M) ⦄ := by
  unfold edwards.row_lookup
  step with ch_from_eq_spec as ⟨c, hch⟩
  obtain ⟨hcm, hc⟩ := hch
  step with ch_mask_spec as ⟨zero, hzero⟩
  step with row_lookup_loop0_spec zero (hzero ▸ hcm) _ as ⟨w1, hw1⟩
  step with row_lookup_loop1_spec row Qs hrow magnitude w1 (fun k hk => by
    rw [hw1 k hk, hzero]; unfold selW
    by_cases h0 : magnitude.val = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (hc.mpr (by rw [h0]))),
        ite_eq_left_of_eq_true _ _ (eq_true h0)]
    · have : c.val = 0 := by
        by_contra h; exact h0 (by have := hc.mp h; rw [← this])
      rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_right_of_eq_false _ _ (eq_false h0),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]) as ⟨w2, hw2⟩
  have hM : OnE dE (if magnitude.val = 0 then O else Qs (magnitude.val - 1)) := by
    split
    · exact onE_O
    · exact (hrow _ (by omega)).1
  have hW : WRepr w2 (if magnitude.val = 0 then O else Qs (magnitude.val - 1)) := by
    apply wrepr_of_words hM
    intro k hk
    rw [hw2 k hk]
    unfold selW
    by_cases h0 : magnitude.val = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, hm]
  step with niels_from_words_spec hW as ⟨out, hout⟩
  step with niels_neg_spec hout as ⟨an, han⟩
  apply WP.spec_mono (niels_select_spec out an negative hn.1)
  intro r hr
  rw [hr]
  by_cases hN : N
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hn.2.mpr hN))]
    simp only [hN, ↓reduceIte]
    exact han
  · have : negative.val = 0 := by by_contra h; exact hN (hn.2.mp h)
    rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
    simp only [hN, ↓reduceIte]
    exact hout

end ecc_25519
