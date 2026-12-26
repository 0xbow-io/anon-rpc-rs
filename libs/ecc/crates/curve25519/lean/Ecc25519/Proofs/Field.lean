/-
The operations of `src/field.rs` above the limbs, on the 64-bit backend: the wrappers a ladder
or point formula calls, negation, comparison, the sign, inversion through ecc-field's safegcd,
and the square-root chain. Each states its result as an element of `F = ZMod p`.
-/
import Ecc25519.Proofs.Radix51Bytes
import Ecc25519.Proofs.Choice
import Ecc25519.Proofs.Primes
import Ecc25519.Proofs.ScalarLimbs
import EccField.Proofs.SafegcdBound
import Ct.Proofs.Collections

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519

instance p_neZero : NeZero Ecc25519.p := ⟨by unfold Ecc25519.p; norm_num⟩

instance p_fact : Fact (Nat.Prime Ecc25519.p) := ⟨Primes.p_prime⟩

theorem elem_loose {a : field.FieldElement} {x : F} (h : Elem a x) : LooseElem a x :=
  ⟨fun i hi => lt_trans (h.1 i hi) (by norm_num), h.2⟩

theorem bounded_carried {a : field.FieldElement} (h : Bounded (2 ^ 51) a) : Carried a :=
  fun i hi => lt_trans (h i hi) (by norm_num)

/-! ## The calls the formulas make -/

theorem fe_add {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.add a b ⦃ c => Elem c (x + y) ⦄ := fe_add_spec a b x y ha hb

theorem fe_sub {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.sub a b ⦃ c => Elem c (x - y) ⦄ := fe_sub_spec a b x y ha hb

theorem fe_mul {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.radix51.FieldElement.mul a b ⦃ c => Elem c (x * y) ⦄ :=
  fe_mul_spec a b x y (elem_loose ha) (elem_loose hb)

theorem fe_square {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.radix51.FieldElement.square a ⦃ c => Elem c (x * x) ⦄ :=
  WP.spec_mono (fe_square_spec a x (elem_loose ha)) fun c h => by rwa [sq] at h

theorem sum_of {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.Sum.of a ⦃ s => LooseElem s x ⦄ := by
  unfold field.Sum.of; simp only [WP.spec_ok]; exact elem_loose ha

theorem sum_mul {a : field.Sum} {b : field.FieldElement} {x y : F} (ha : LooseElem a x)
    (hb : Elem b y) : field.Sum.mul a b ⦃ c => Elem c (x * y) ⦄ := by
  unfold field.Sum.mul; exact fe_mul_spec a b x y ha (elem_loose hb)

theorem sum_mul_sum {a b : field.Sum} {x y : F} (ha : LooseElem a x) (hb : LooseElem b y) :
    field.Sum.mul_sum a b ⦃ c => Elem c (x * y) ⦄ := by
  unfold field.Sum.mul_sum; exact fe_mul_spec a b x y ha hb

theorem sum_square {a : field.Sum} {x : F} (ha : LooseElem a x) :
    field.Sum.square a ⦃ c => Elem c (x * x) ⦄ := by
  unfold field.Sum.square
  exact WP.spec_mono (fe_square_spec a x ha) fun c h => by rwa [sq] at h

theorem sum_mul_a24 {a : field.Sum} {x : F} (ha : LooseElem a x) :
    field.Sum.mul_a24 a ⦃ c => Elem c (121665 * x) ⦄ := by
  unfold field.Sum.mul_a24; exact fe_mul_a24_spec a x ha

theorem add_for_mul {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.FieldElement.add_for_mul a b ⦃ s => LooseElem s (x + y) ⦄ := by
  unfold field.FieldElement.add_for_mul
  step with fe_add_uncarried_spec a b x y ha hb as ⟨c, hc⟩
  simpa using hc

theorem sub_for_mul {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.FieldElement.sub_for_mul a b ⦃ s => LooseElem s (x - y) ⦄ := by
  unfold field.FieldElement.sub_for_mul
  step with fe_sub_uncarried_spec a b x y ha hb as ⟨c, hc⟩
  simpa using hc

theorem zero_elem : Elem field.radix51.FieldElement.ZERO 0 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> simp [field.radix51.FieldElement.ZERO, limb]
  · simp [Ecc25519.Repr, val51, field.radix51.FieldElement.ZERO, limb]

theorem one_elem : Elem field.radix51.FieldElement.ONE 1 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i <;> simp [field.radix51.FieldElement.ONE, limb]
  · simp [Ecc25519.Repr, val51, field.radix51.FieldElement.ONE, limb]

theorem fe_neg {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.neg a ⦃ c => Elem c (-x) ⦄ := by
  unfold field.FieldElement.neg
  exact WP.spec_mono (fe_sub_spec _ a 0 x zero_elem ha) fun c h => by simpa using h

/-! ## Comparison and sign -/

theorem nat_xor_eq_zero (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have h2 : (a ^^^ b) ^^^ b = 0 ^^^ b := by rw [h]
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h2
  · intro h; rw [h, Nat.xor_self]

/-- ct-choice's comparison of two 32-octet strings (`Ct.Proofs.Collections`): zero exactly when
they are equal. -/
theorem octets_ct_difference_spec (a b : Array Std.U8 32#usize) :
    Array.Insts.Ct_choiceTraitsCtEq.ct_difference U8.Insts.Ct_choiceTraitsCtEq a b
      ⦃ d => d.val = 0 ↔ a = b ⦄ := by
  unfold Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  exact _root_.ct_choice.array_ct_difference_spec _
    (fun x y => _root_.ct_choice.u8_ct_difference_spec x y) a b

theorem bytes_eq_iff (a b : Array Std.U8 32#usize) :
    (∀ k < 32, a.val.getD k 0#u8 = b.val.getD k 0#u8) ↔ leNat a = leNat b := by
  constructor
  · intro h; congr 1; exact arr_eq_of_getD _ _ 0#u8 h
  · intro h k _
    apply UScalar.eq_of_val_eq
    rw [← leNat_byte, ← leNat_byte, h]

/-- `ct_eq`: set exactly when the two elements are equal. -/
theorem fe_ct_eq {a b : field.FieldElement} {x y : F} (ha : Elem a x) (hb : Elem b y) :
    field.FieldElement.ct_eq a b ⦃ c => Ch c (x = y) ⦄ := by
  unfold field.FieldElement.ct_eq
  step with fe_to_bytes_spec ha as ⟨ba, hba⟩
  step with fe_to_bytes_spec hb as ⟨bb, hbb⟩
  step with octets_ct_difference_spec ba bb as ⟨d, hz⟩
  apply WP.spec_mono (ch_from_eq_spec d 0#u64)
  rintro c ⟨hm, hc⟩
  refine ⟨hm, hc.trans ?_⟩
  have hab : ba = bb ↔ ∀ k < 32, ba.val.getD k 0#u8 = bb.val.getD k 0#u8 :=
    ⟨fun h _ _ => by rw [h], fun h => arr_eq_of_getD _ _ 0#u8 h⟩
  rw [show (0#u64).val = 0 from rfl, hz, hab, bytes_eq_iff, hba, hbb]
  exact ⟨fun h => ZMod.val_injective _ h, fun h => by rw [h]⟩

/-- `is_zero`: set exactly when the element is zero. -/
theorem fe_is_zero {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.is_zero a ⦃ c => Ch c (x = 0) ⦄ := by
  unfold field.FieldElement.is_zero
  exact fe_ct_eq ha zero_elem

/-- `is_negative`: set exactly when the canonical value is odd, RFC 8032's sign of `x`. -/
theorem fe_is_negative {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.is_negative a ⦃ c => Ch c (x.val % 2 = 1) ⦄ := by
  unfold field.FieldElement.is_negative
  step with fe_to_bytes_spec ha as ⟨b, hb⟩
  simp only [lift, bind_ok]
  step as ⟨i, i_post⟩
  have e0 : i = b.val.getD 0 0#u8 := by
    rw [i_post, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 0 < b.val.length by rw [b.property]; norm_num)]; rfl
  have h0 : i.val = x.val % 256 := by
    rw [e0, ← leNat_byte b 0, hb]; simp
  have h2 : (core.convert.num.FromU64U8.from (i &&& 1#u8)).val = x.val % 2 := by
    rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and, h0]
    simp only [show (1#u8).val = 1 from rfl, Nat.and_one_is_mod]
    omega
  apply WP.spec_mono (ch_from_bit_spec _ (by rw [h2]; omega))
  rintro c ⟨hm, hc⟩
  exact ⟨hm, by rw [hc, h2]⟩

/-! ## Inversion -/

/-- The bits of word `j` that `invert`'s first loop has set after `i` octets. -/
def wordPrefix (L i j : Nat) : Nat := L / 2 ^ (64 * j) % 2 ^ (8 * min 8 (i - 8 * j))

theorem invert_loop0_spec (bytes : Array Std.U8 32#usize) (value : Array Std.U64 4#usize)
    (i : Std.Usize) (hi : i.val ≤ 32)
    (hinv : ∀ j < 4, (value.val.getD j 0#u64).val = wordPrefix (leNat bytes) i.val j) :
    field.FieldElement.invert_loop0 bytes value i ⦃ w =>
      ∀ j < 4, (w.val.getD j 0#u64).val = leNat bytes / 2 ^ (64 * j) % 2 ^ 64 ⦄ := by
  unfold field.FieldElement.invert_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧
      ∀ j < 4, (x.1.val.getD j 0#u64).val = wordPrefix (leNat bytes) x.2.val j)
  · rintro ⟨value, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.FieldElement.invert_loop0.body
    rw [show field.FIELD_BYTES = 32#usize by unfold field.FIELD_BYTES; rfl]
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
      have h5 : i5.val = i1.val * 2 ^ (8 * (i.val % 8)) := by
        rw [i5_post, core.convert.num.FromU64U8.from_val_eq, i4_post, i3_post, Nat.shiftLeft_eq,
          u64_size_eq]
        exact Nat.mod_eq_of_lt (byte_shift_lt _ _ (u8_lt i1) hm)
      have hmin : min 8 (i.val - 8 * (i.val / 8)) = i.val % 8 := by omega
      have h7 : i7.val = leNat bytes / 2 ^ (8 * (8 * (i.val / 8))) % 2 ^ (8 * (i.val % 8)) := by
        rw [e7, hinv _ (by scalar_tac), wordPrefix, i6_post, hmin,
          show 64 * (i.val / 8) = 8 * (8 * (i.val / 8)) by ring]
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hji : j = i6.val
      · rw [if_pos hji, UScalar.val_or, h5, h7,
          or_disjoint _ _ _ (Nat.mod_lt _ (by positivity)),
          ← window_step _ _ _ _ hbyte.symm, hji, i6_post, wordPrefix, i9_post,
          show min 8 (i.val + 1 - 8 * (i.val / 8)) = i.val % 8 + 1 by omega,
          show 64 * (i.val / 8) = 8 * (8 * (i.val / 8)) by ring]
      · rw [if_neg hji, hinv j hj, wordPrefix, wordPrefix, i9_post]
        have : j ≠ i.val / 8 := by rw [← i6_post]; exact hji
        rw [show min 8 (i.val + 1 - 8 * j) = min 8 (i.val - 8 * j) by omega]
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      intro j hj
      rw [hinv j hj, wordPrefix, this]
      congr 2
      omega
  · exact ⟨hi, hinv⟩

theorem invert_loop1_spec (w : Array Std.U64 4#usize) (out : Array Std.U8 32#usize)
    (i : Std.Usize) (hi : i.val ≤ 32)
    (hinv : ∀ k < i.val, (out.val.getD k 0#u8).val = val64 w / 2 ^ (8 * k) % 256) :
    field.FieldElement.invert_loop1 w out i ⦃ o =>
      ∀ k < 32, (o.val.getD k 0#u8).val = val64 w / 2 ^ (8 * k) % 256 ⦄ := by
  unfold field.FieldElement.invert_loop1
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧
      ∀ k < x.2.val, (x.1.val.getD k 0#u8).val = val64 w / 2 ^ (8 * k) % 256)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.FieldElement.invert_loop1.body
    rw [show field.FIELD_BYTES = 32#usize by unfold field.FIELD_BYTES; rfl]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step*
      obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, w = Array.make 4#usize [w0, w1, w2, w3] := by
        have hl : w.val.length = 4 := w.property
        rcases hv : w.val with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, l⟩⟩⟩⟩⟩ <;> simp_all
        exact ⟨w0, w1, w2, w3, Aeneas.Std.Array.ext _ _ (by simp [hv])⟩
      have hlen : i.val < out.val.length := by rw [out.property]; exact hi32
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      rw [a1_post, Array.set_val_eq, getD_set _ _ _ _ _ hlen]
      by_cases hki : k = i.val
      · subst hki
        simp only [ite_true]
        have e2 : i2 = [w0, w1, w2, w3].getD i1.val 0#u64 := by
          have h4 : i1.val < [w0, w1, w2, w3].length := by simp; scalar_tac
          rw [i2_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]; rfl
        have h3 : i3.val < 8 := by scalar_tac
        rw [i4_post, scalar.getElem_getD _ _ 0#u8, a_post, scalar.le_byte _ _ h3, e2, i3_post,
          i1_post, val64_make4, ← byte_of_words _ _ _ _ _ hi32, pow_mul]
        rfl
      · simp only [hki, ite_false]
        exact hinv k (by scalar_tac)
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hinv
      exact hinv
  · exact ⟨hi, hinv⟩

/-- Fermat: `z^(p−2)` is the inverse in `F`, `0` included. -/
theorem pow_p_sub_two (z : F) : z ^ (Ecc25519.p - 2) = z⁻¹ := by
  by_cases hz : z = 0
  · rw [hz, inv_zero, zero_pow (by norm_num)]
  · have hf := ZMod.pow_card_sub_one_eq_one hz
    rw [show Ecc25519.p - 1 = (Ecc25519.p - 2) + 1 by norm_num, pow_succ] at hf
    exact eq_inv_of_mul_eq_one_left hf

/-- `invert`: `1/x`, and 0 for 0, through ecc-field's safegcd. -/
theorem fe_invert {a : field.FieldElement} {x : F} (ha : Elem a x) :
    field.FieldElement.invert a ⦃ c => Elem c x⁻¹ ⦄ := by
  unfold field.FieldElement.invert
  step with fe_to_bytes_spec ha as ⟨b, hb⟩
  step with invert_loop0_spec b (Array.repeat 4#usize 0#u64) 0#usize (by simp) (fun j hj => by
    interval_cases j <;> simp [wordPrefix, Nat.mod_one]) as ⟨v, hv⟩
  unfold field.P
  step with _root_.ecc_field.new_spec (Array.make 4#usize [18446744073709551597#u64,
      18446744073709551615#u64, 18446744073709551615#u64, 9223372036854775807#u64])
    (by decide) (by decide)
    (by simp [_root_.ecc_field.val_four]) (by simp [_root_.ecc_field.val_four])
    (by simp [_root_.ecc_field.val_four]) as ⟨m, hmp, hmv⟩
  have hpv : _root_.ecc_field.val m.p = p := by
    rw [hmp, _root_.ecc_field.val_four]; simp [p]
  have hvx : _root_.ecc_field.val v = x.val := by
    have hL : leNat b < 2 ^ 256 := leNat_lt32 b
    rw [_root_.ecc_field.val_four, hv 0 (by norm_num), hv 1 (by norm_num), hv 2 (by norm_num),
      hv 3 (by norm_num), ← hb]
    omega
  have hxp : x.val < p := ZMod.val_lt x
  step with _root_.ecc_field.modulus4_invert_spec m hmv (by rw [hpv]; exact Primes.p_prime) v
    (by rw [hpv, hvx]; exact hxp) as ⟨r, hr⟩
  step with invert_loop1_spec r _ 0#usize (by simp) (by simp) as ⟨o, ho⟩
  apply WP.spec_mono (fe_from_bytes_spec o)
  rintro c ⟨hcb, hcr⟩
  refine ⟨bounded_carried hcb, ?_⟩
  have hr4 : val64 r = _root_.ecc_field.val r := by rw [val64, _root_.ecc_field.val_four]
  have hrp : _root_.ecc_field.val r < p := by rw [hr, hpv]; exact Nat.mod_lt _ (by norm_num [p])
  have hlo : leNat o = _root_.ecc_field.val r := by
    rw [leNat_of_bytes o (val64 r) (by rw [hr4]; simp; unfold p at hrp; omega) ho, hr4]
  unfold Ecc25519.Repr at hcr ⊢
  rw [hcr, hlo, Nat.mod_eq_of_lt (by unfold p at hrp; omega), hr, hpv, hvx, ZMod.natCast_mod,
    Nat.cast_pow, ZMod.natCast_zmod_val, pow_p_sub_two]

end ecc_25519
