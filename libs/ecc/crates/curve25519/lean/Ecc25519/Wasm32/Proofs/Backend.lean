/-
The facts about the backend that the 64-bit proofs above the field rest on, stated for wasm32:
the literal elements, `from_words` and the scalar arithmetic's `mac`, which forms its 128-bit
product from 32-bit halves. Each has the name and the shape of its 64-bit counterpart, which is how `Ecc25519.Wasm32.Transport` finds it.
-/
import Ecc25519.Wasm32.Proofs.Radix25Bytes
import Ecc25519.Proofs.Scalar

open Aeneas Aeneas.Std Result

namespace ecc_25519.wasm32

open Ecc25519

/-! ## Elements -/

theorem elem_loose {a : field.FieldElement} {x : F} (h : Elem a x) : LooseElem a x :=
  ⟨fun i hi => by have := h.1 i hi; have := wid_two i; omega, h.2⟩

theorem bounded_carried {a : field.FieldElement} (h : Bounded (2 ^ 51) a) : Carried a :=
  fun i hi => lt_of_lt_of_le (h i hi) (by omega)

theorem zero_elem : Elem field.radix25.FieldElement.ZERO 0 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> simp [field.radix25.FieldElement.ZERO, limb, wid]
  · simp [Repr, val25, digits, field.radix25.FieldElement.ZERO, limb]

theorem one_elem : Elem field.radix25.FieldElement.ONE 1 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> simp [field.radix25.FieldElement.ONE, limb, wid]
  · simp [Repr, val25, digits, field.radix25.FieldElement.ONE, limb]

/-! ## `from_words` -/

/-- `bits`: the `width` bits of four words at bit `off`. -/
theorem bits_spec (w : Array Std.U64 4#usize) (i : Nat) (hi : i < 10) (offset width : Std.Usize)
    (hoff : offset.val = off i) (hw : width.val = wid i) :
    field.bits w offset width ⦃ r => r.val = val64 w / 2 ^ off i % 2 ^ wid i ⦄ := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, w = Array.make 4#usize [w0, w1, w2, w3] := by
    have hl : w.val.length = 4 := w.property
    rcases hv : w.val with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, l⟩⟩⟩⟩⟩ <;> simp_all
    exact ⟨w0, w1, w2, w3, Aeneas.Std.Array.ext _ _ (by simp [hv])⟩
  have h0 := u64_lt w0; have h1 := u64_lt w1; have h2 := u64_lt w2; have h3 := u64_lt w3
  have hwl := wid_le i
  have hoi : off i ≤ 230 := by unfold off; omega
  unfold field.bits
  step as ⟨word, hword⟩
  step as ⟨shift, hshift⟩
  step with index_getD (Array.make 4#usize [w0, w1, w2, w3]) word 0#u64 (show word.val < 4 by omega) as ⟨iw, hiw⟩
  step as ⟨out, hout⟩
  step as ⟨i1, hi1⟩
  have hp := wid_two i
  have hm : (1 <<< width.val) % U64.size = 2 ^ wid i := by
    rw [hw, Nat.shiftLeft_eq, one_mul, u64_size_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hout' : out.val = iw.val / 2 ^ shift.val := by rw [hout, Nat.shiftRight_eq_div_pow]
  split
  · have hc : 64 < off i % 64 + wid i := by rw [← hoff, ← hshift, ← hw, ← hi1]; scalar_tac
    have hlast : off i / 64 + 1 < 4 := by
      clear * - hc hi; interval_cases i <;> simp [off, wid] at hc <;> decide
    step as ⟨wd1, hwd1⟩
    have hb : wd1.val < 4 := by rw [hwd1, hword, hoff]; exact hlast
    step with index_getD (Array.make 4#usize [w0, w1, w2, w3]) wd1 0#u64 hb as ⟨iw1, hiw1⟩
    step as ⟨sh, hsh⟩
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hs : 64 - shift.val + shift.val = 64 := by omega
    have hx' : (out ||| x).val = iw.val / 2 ^ shift.val +
        iw1.val % 2 ^ shift.val * 2 ^ (64 - shift.val) := by
      rw [UScalar.val_or, hx, hout', u64_size_eq, hsh, or_shl _ _ _ (by omega) (by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, hs]; exact u64_lt _),
        show 64 - (64 - shift.val) = shift.val by omega]
    rw [UScalar.val_and, hi3, hi2, hm, Nat.and_two_pow_sub_one_eq_mod, hx', val64_make4, hiw, hiw1,
      hwd1, hword, hshift, hoff]
    clear * - hc hi h0 h1 h2 h3
    interval_cases i <;> simp [off, wid] at hc ⊢ <;> omega
  · step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [UScalar.val_and, hi3, hi2, hm, Nat.and_two_pow_sub_one_eq_mod, hout', val64_make4, hiw, hword,
      hshift, hoff]
    have hc : off i % 64 + wid i ≤ 64 := by rw [← hoff, ← hshift, ← hw, ← hi1]; scalar_tac
    clear * - hc hi h0 h1 h2 h3
    interval_cases i <;> simp [off, wid] at hc ⊢ <;> omega

theorem from_words_loop_spec (w : Array Std.U64 4#usize) (limbs : Array Std.U32 10#usize) :
    field.radix25.FieldElement.from_words_loop w limbs 0#usize 0#usize ⦃ l =>
      ∀ k < 10, limb l k = val64 w / 2 ^ off k % 2 ^ wid k ⦄ := by
  unfold field.radix25.FieldElement.from_words_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U32 10#usize × Std.Usize × Std.Usize) => 10 - x.2.2.val)
    (fun x => x.2.2.val ≤ 10 ∧ x.2.1.val = off x.2.2.val ∧
      ∀ k < x.2.2.val, (x.1.val.getD k 0#u32).val = val64 w / 2 ^ off k % 2 ^ wid k)
  · rintro ⟨limbs, offset, i⟩ ⟨hi, hof, hinv⟩
    simp only at hi hof hinv ⊢
    unfold field.radix25.FieldElement.from_words_loop.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with widths_spec i hi10 as ⟨w0, hw0⟩
      have hwl := wid_le i.val
      have hc : (UScalar.cast .Usize w0).val = wid i.val := by
        rw [UScalar.cast_val_eq, hw0]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (show wid i.val < 2 ^ 32 by omega)
          (Nat.pow_le_pow_right (by norm_num) (by
            have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)))
      simp only [lift, bind_ok]
      step with bits_spec w i.val hi10 offset _ hof hc as ⟨r, hr⟩
      have hp := wid_two i.val
      have br : r.val < 2 ^ 26 := by
        rw [hr]; exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hp.2
      step as ⟨l1, hl1⟩
      have hoi : off i.val ≤ 230 := by unfold off; omega
      step as ⟨o1, ho1⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, by rw [ho1, hof, hc, hi', off_succ], ?_, by omega⟩
      refine fill_step limbs l1 i i' _ 0#u32
        (fun k v => v.val = val64 w / 2 ^ off k % 2 ^ wid k) (by simpa using hi10) hl1 hi' hinv ?_
      rw [← hr, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_trans br (by simp))
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨by simp, by simp [off], fun k hk => absurd hk (by simp)⟩

theorem digits_windows (V : Nat) : digits (fun k => V / 2 ^ off k % 2 ^ wid k) = V % 2 ^ 255 := by
  rw [← digits25 V]
  simp only [digits, off, wid]
  norm_num

/-- `from_words`: the element of four canonical words, in limbs below their widths' powers. -/
theorem fe_from_words_spec (w : Array Std.U64 4#usize) (hw : val64 w < p) :
    field.radix25.FieldElement.from_words w ⦃ a => Elem a (val64 w : F) ⦄ := by
  unfold field.radix25.FieldElement.from_words
  step with from_words_loop_spec w _ as ⟨l, hl⟩
  constructor
  · intro k hk
    rw [hl k hk]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by omega)
  unfold Repr val25
  rw [digits_congr hl, digits_windows, Nat.mod_eq_of_lt (by unfold p at hw; omega)]

/-! ## `mac` -/

/-- `mac`: `a + b c + carry` as its low and high words, from the four products of 32-bit halves. -/
theorem scalar.mac_spec (a b c carry : Std.U64) :
    scalar.mac a b c carry ⦃ r => r.1.val + 2 ^ 64 * r.2.val =
      a.val + b.val * c.val + carry.val ⦄ := by
  unfold scalar.mac
  have hH : ∀ x : Std.U64, (x &&& scalar.HALF).val = x.val % 2 ^ 32 := fun x => by
    rw [UScalar.val_and, show scalar.HALF.val = 2 ^ 32 - 1 by unfold scalar.HALF; rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have sq : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    fun hx hy => Nat.mul_le_mul (by omega) (by omega)
  have ha := u64_lt a; have hb := u64_lt b; have hc := u64_lt c; have hy := u64_lt carry
  simp only [lift, bind_ok]
  have eb0 := hH b; have ec0 := hH c
  generalize (b &&& scalar.HALF) = b0 at eb0 ⊢
  generalize (c &&& scalar.HALF) = c0 at ec0 ⊢
  step as ⟨b1, hb1⟩
  step as ⟨c1, hc1⟩
  rw [Nat.shiftRight_eq_div_pow] at hb1 hc1
  have q00 := sq (x := b0.val) (y := c0.val) (by omega) (by omega)
  have q01 := sq (x := b0.val) (y := c1.val) (by omega) (by omega)
  have q10 := sq (x := b1.val) (y := c0.val) (by omega) (by omega)
  have q11 := sq (x := b1.val) (y := c1.val) (by omega) (by omega)
  step as ⟨p00, h00⟩
  step as ⟨p01, h01⟩
  step as ⟨p10, h10⟩
  step as ⟨p11, h11⟩
  rw [← h00] at q00; rw [← h01] at q01; rw [← h10] at q10; rw [← h11] at q11
  have hbc : b.val * c.val = p00.val + 2 ^ 32 * (p01.val + p10.val) + 2 ^ 64 * p11.val := by
    rw [h00, h01, h10, h11]
    have e1 : b.val = b0.val + 2 ^ 32 * b1.val := by omega
    have e2 : c.val = c0.val + 2 ^ 32 * c1.val := by omega
    rw [e1, e2]; ring
  have em01 := hH p01; have em10 := hH p10; have em00 := hH p00
  generalize (p01 &&& scalar.HALF) = m01 at em01 ⊢
  generalize (p10 &&& scalar.HALF) = m10 at em10 ⊢
  generalize (p00 &&& scalar.HALF) = m00 at em00 ⊢
  clear h00 h01 h10 h11 hb1 hc1 eb0 ec0 sq hH
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i2, hi2⟩
  step as ⟨middle, hmid⟩
  step as ⟨i5, hi5⟩
  have e6 : (m00 ||| i5).val = m00.val + middle.val % 2 ^ 32 * 2 ^ 32 := by
    rw [UScalar.val_or, hi5, u64_size_eq, or_shl _ _ 32 (by norm_num) (by omega)]
  generalize (m00 ||| i5) = i6 at e6 ⊢
  have hov : ∀ x y : Std.U64, (core.num.U64.overflowing_add x y).1.val +
      2 ^ 64 * (core.num.U64.overflowing_add x y).2.toNat = x.val + y.val := fun x y =>
    scalar.add_post _ _ _ _ (by
      have h := core.num.U64.overflowing_add_eq x y
      rwa [show UScalar.size .U64 = U64.size by simp [U64.size, U64.numBits]] at h)
  have hbit : ∀ b : Bool, (UScalar.cast_fromBool .U64 b).val = b.toNat := fun b => by
    cases b <;> rfl
  rcases ho1 : core.num.U64.overflowing_add i6 a with ⟨low, first⟩
  simp only [uncurry_apply_pair]
  rcases ho2 : core.num.U64.overflowing_add low carry with ⟨low1, second⟩
  simp only [uncurry_apply_pair]
  have s1 := hov i6 a; have s2 := hov low carry
  rw [ho1] at s1; rw [ho2] at s2
  dsimp only at s1 s2
  have t1 := Bool.toNat_le first; have t2 := Bool.toNat_le second
  have l1 := u64_lt low1
  have e1 := hbit first; have e2 := hbit second
  clear hov hbit ho1 ho2
  step as ⟨i7, h7⟩
  rw [Nat.shiftRight_eq_div_pow] at h7
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  rw [Nat.shiftRight_eq_div_pow] at h9
  step as ⟨i10, h10'⟩
  step as ⟨i11, h11'⟩
  rw [Nat.shiftRight_eq_div_pow] at h11'
  step as ⟨high, hh⟩
  have total : low1.val + 2 ^ 64 * (high.val + first.toNat + second.toNat) =
      a.val + b.val * c.val + carry.val := by
    rw [hbc]; omega
  have bound : b.val * c.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have room : high.val + first.toNat + second.toNat < 2 ^ 64 := by
    clear * - total bound ha hy; omega
  step as ⟨i13, h13⟩
  step as ⟨i15, h15⟩
  rw [h15, h13, e1, e2]
  exact total

end ecc_25519.wasm32
