import X509Verify.Proofs.Header

/-!
# Primitive contents (X.690 §8.2, §8.3, §8.6, §8.8, §11.1, §11.2)

The contents checks of `src/der.rs`, proven on the extracted code for every input: each refuses
what the specification refuses, with the same refusal, and otherwise returns the value the
specification decodes.
-/

open Aeneas Aeneas.Std Result
open x509_verify X509.Spec.Der

namespace X509Verify

theorem slice_one (s : Slice Std.U8) (h : s.length = 1) : s.val = [s.val[0]!] := by
  match hs : s.val, h with
  | [b], _ => simp
  | [], h => simp [Slice.length, hs] at h
  | _ :: _ :: _, h => simp [Slice.length, hs] at h

/-- `decode_boolean` is `Der.decodeBoolean`. -/
theorem decode_boolean_spec (contents : Slice Std.U8) :
    der.decode_boolean contents ⦃ r =>
      Agrees (fun a b => a = b) r (decodeBoolean (bytes contents.val)) ⦄ := by
  unfold der.decode_boolean
  dsimp only
  split
  · rename_i h
    have hl : contents.length ≠ 1 := by scalar_tac
    simp only [WP.spec_ok]
    match hs : contents.val with
    | [_] => simp [Slice.length, hs] at hl
    | [] => simp [decodeBoolean, bytes]
    | _ :: _ :: _ => simp [decodeBoolean, bytes]
  · rename_i h
    have hl : contents.length = 1 := by scalar_tac
    rw [index_usize_spec contents 0#usize (by simp [hl]), bind_ok]
    rw [slice_one contents hl]
    generalize contents.val[0]! = b
    have hb : b.val < 256 := by scalar_tac
    simp only [decodeBoolean, bytes, List.map_cons, List.map_nil]
    rw [show ([b] : List Std.U8)[(0#usize : Std.Usize).val]! = b from rfl]
    split
    · simp only [WP.spec_ok]
      rw [if_pos (by rfl)]; simp
    · simp only [WP.spec_ok]
      rw [if_neg (by decide), if_pos (by rfl)]; simp
    · rename_i h255 h0
      have h1 : byte b ≠ 0xff := by
        intro h; apply h255; apply byte_injective; rw [h]; rfl
      have h2 : byte b ≠ 0 := by
        intro h; apply h0; apply byte_injective; rw [h]; rfl
      simp [h1, h2]

theorem slice_is_empty (s : Slice Std.U8) :
    core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
  simp [core.slice.Slice.is_empty, Slice.length]

theorem slice_two (s : Slice Std.U8) (h : 2 ≤ s.length) :
    ∃ rest, s.val = s.val[0]! :: s.val[1]! :: rest := by
  match hs : s.val, h with
  | a :: b :: rest, _ => exact ⟨rest, by simp⟩
  | [], h => simp [Slice.length, hs] at h
  | [_], h => simp [Slice.length, hs] at h

/-- `check_integer` refuses what `Der.decodeInteger` refuses, with the same refusal. -/
theorem check_integer_spec (contents : Slice Std.U8) :
    der.check_integer contents ⦃ r =>
      Agrees (fun _ _ => True) r (decodeInteger (bytes contents.val)) ⦄ := by
  unfold der.check_integer
  rw [slice_is_empty, bind_ok]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h, decodeInteger, bytes]
  · rename_i h
    simp only [decide_eq_true_eq] at h
    dsimp only
    split
    · rename_i h2
      have hl : 2 ≤ contents.length := by scalar_tac
      rw [index_usize_spec contents 0#usize (by scalar_tac), bind_ok,
        index_usize_spec contents 1#usize (by scalar_tac), bind_ok]
      obtain ⟨rest, hr⟩ := slice_two contents hl
      have h0 : contents.val[(0#usize : Std.Usize).val]! = contents.val[0]! := rfl
      have h1 : contents.val[(1#usize : Std.Usize).val]! = contents.val[1]! := rfl
      rw [h0, h1]
      rw [hr]
      generalize contents.val[0]! = b0
      generalize contents.val[1]! = b1
      clear hr
      simp only [decodeInteger, bytes, List.map_cons, byte_toNat]
      simp only [show ∀ (a b : Std.U8) l, (a :: b :: l)[0]! = a from fun _ _ _ => rfl,
        show ∀ (a b : Std.U8) l, (a :: b :: l)[1]! = b from fun _ _ _ => rfl]
      have e0' : byte b0 = 0 ↔ b0.val = 0 := byte_eq_iff b0 0 (by decide)
      have e255' : byte b0 = 255 ↔ b0.val = 255 := byte_eq_iff b0 255 (by decide)
      simp only [e0', e255']
      have hb0 : b0.val < 256 := by scalar_tac
      have hb1 : b1.val < 256 := by scalar_tac
      split
      · rename_i e0
        have v0 : b0.val = 0 := by scalar_tac
        split
        · rename_i e1
          have v1 : b1.val < 128 := by scalar_tac
          rw [if_pos (Or.inl ⟨v0, v1⟩)]; simp
        · rename_i e1
          have v1 : ¬ b1.val < 128 := by scalar_tac
          have : b0 ≠ 255#u8 := by intro h; subst h; simp at e0
          simp only [this, ite_false]
          rw [if_neg (by omega)]; simp
      · rename_i e0
        have v0 : b0.val ≠ 0 := by intro h; apply e0; scalar_tac
        split
        · rename_i e255
          have v255 : b0.val = 255 := by scalar_tac
          split
          · rename_i e1
            have v1 : b1.val ≥ 128 := by scalar_tac
            rw [if_pos (Or.inr ⟨v255, v1⟩)]; simp
          · rename_i e1
            have v1 : ¬ b1.val ≥ 128 := by scalar_tac
            rw [if_neg (by omega)]; simp
        · rename_i e255
          have v255 : b0.val ≠ 255 := by intro h; apply e255; scalar_tac
          rw [if_neg (by omega)]; simp
    · rename_i h2
      have hl : contents.length < 2 := by scalar_tac
      simp only [WP.spec_ok]
      match hs : contents.val with
      | [] => exact absurd hs h
      | [b] => simp [decodeInteger, bytes]
      | _ :: _ :: _ => simp [Slice.length, hs] at hl

/-- `decode_null` is `Der.decodeNull`. -/
theorem decode_null_spec (contents : Slice Std.U8) :
    der.decode_null contents ⦃ r =>
      Agrees (fun _ _ => True) r (decodeNull (bytes contents.val)) ⦄ := by
  unfold der.decode_null
  rw [slice_is_empty, bind_ok]
  by_cases h : contents.val = [] <;> simp [h, decodeNull, bytes]

/-- What `decode_bit_string` returns stands for the specification's `BitString`. -/
def bitRel (a : der.BitString) (b : BitString) : Prop :=
  a.unused.val = b.unused ∧ bytes a.bytes.val = b.bytes

theorem split_first_spec (s : Slice Std.U8) :
    core.slice.Slice.split_first s ⦃ o => match o with
      | none => s.val = []
      | some (x, rest) => s.val = x :: rest.val ⦄ := by
  unfold core.slice.Slice.split_first
  split <;> simp_all [Slice.from]
  exact Data.ListN.ListN.from_to_inverse.symm

theorem slice_last (s : Slice Std.U8) : core.slice.Slice.last s = ok s.val.getLast? := rfl

theorem getLastD_bytes (l : List Std.U8) :
    (bytes l).getLastD 0 = match l.getLast? with | none => 0 | some x => byte x := by
  cases h : l.getLast? with
  | none => simp_all [bytes, List.getLastD]
  | some x =>
    simp only [bytes, List.getLastD_eq_getLast?, List.getLast?_map, h, Option.map_some,
      Option.getD_some]

/-- `decode_bit_string` is `Der.decodeBitString`. -/
theorem decode_bit_string_spec (contents : Slice Std.U8) :
    der.decode_bit_string contents ⦃ r =>
      Agrees bitRel r (decodeBitString (bytes contents.val)) ⦄ := by
  unfold der.decode_bit_string
  step with split_first_spec contents as ⟨o, ho⟩
  rcases o with _ | ⟨unused, rest⟩
  · simp only at ho
    simp [ho, decodeBitString, bytes]
  · simp only at ho
    simp only [Function.uncurry_apply_pair, ho, decodeBitString, bytes, List.map_cons, byte_toNat]
    have hu : unused.val < 256 := by scalar_tac
    simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, core.slice.Slice.is_empty,
      Slice.length, List.length_eq_zero_iff, bne_iff_ne, ne_eq, UScalar.neq_to_neq_val, ite_not,
      bind_ok, decide_eq_true_eq, Function.uncurry_apply_pair, List.isEmpty_map, List.isEmpty_iff,
      except_throw, List.getLastD_eq_getLast?, List.getLast?_map, except_pure]
    have hu0 : byte unused = 0 ↔ unused.val = 0 := byte_eq_iff unused 0 (by decide)
    simp only [hu0]
    by_cases h7 : 7 < unused.val
    · simp [h7]
    · by_cases he : rest.val = []
      · by_cases hz : unused.val = 0
        · simp [h7, he, hz, slice_last, bitRel, bytes]
        · simp [h7, he, hz]
      · obtain ⟨x, hx⟩ : ∃ x, rest.val.getLast? = some x := by
          cases h : rest.val.getLast? with
          | none => simp at h; exact absurd h he
          | some x => exact ⟨x, rfl⟩
        simp [h7, he, slice_last, hx, byte_toNat]
        have hxv : x.val < 256 := by scalar_tac
        simp only [lift, bind_tc_ok]
        step as ⟨i1, hi1, _⟩
        have hpow : i1.val = 2 ^ unused.val := by
          rw [hi1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
          have : 2 ^ unused.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
          simp [U32.size, U32.numBits]; omega
        step with U32.rem_spec _ (by rw [hpow]; positivity) as ⟨i2, hi2⟩
        rw [hpow, core.convert.num.FromU32U8.from_val_eq] at hi2
        rw [hi2]
        by_cases hm : x.val % 2 ^ unused.val = 0
        · simp [hm, bitRel, bytes]
        · simp [hm]

/-- `BitString::octets` is `BitString.octets?`. -/
theorem octets_spec (a : der.BitString) (b : BitString) (h : bitRel a b) :
    der.BitString.octets a ⦃ o => o.map (fun s => bytes s.val) = b.octets? ⦄ := by
  obtain ⟨hu, hb⟩ := h
  unfold der.BitString.octets BitString.octets?
  by_cases hz : a.unused.val = 0
  · have : a.unused = 0#u8 := by scalar_tac
    simp [this, ← hu, hz, hb]
  · have : a.unused ≠ 0#u8 := by intro h; apply hz; rw [h]; rfl
    simp [this, ← hu, hz]

theorem and_one (x : Nat) : x &&& 1 = x % 2 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 1; simpa using this

/-- `BitString::bit` is `BitString.bit`, for unused bits below 8. -/
theorem bit_spec (a : der.BitString) (b : BitString) (h : bitRel a b) (i : Std.Usize)
    (hu : a.unused.val < 8) :
    der.BitString.bit a i ⦃ r => r = b.bit i.val ⦄ := by
  obtain ⟨hun, hb⟩ := h
  have hblen : b.bytes.length = a.bytes.length := by rw [← hb]; simp [bytes, Slice.length]
  have hlen : (Slice.len a.bytes).val = a.bytes.length := by simp
  unfold der.BitString.bit BitString.bit
  step as ⟨o, ho⟩
  step as ⟨m, hm⟩
  step as ⟨shift, hshift⟩
  by_cases hge : a.bytes.length ≤ o.val
  · rw [ite_eq_left (by scalar_tac)]
    have : ¬ i.val < 8 * b.bytes.length - b.unused := by omega
    simp [this, WP.spec_ok]
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨l, hl⟩
  have hidx : o.val < a.bytes.length := by omega
  have tail : (do
      let i3 ← Slice.index_usize a.bytes o
      let i4 ← i3 >>> shift
      let i5 ← lift (i4 &&& 1#u8)
      ok (decide (i5 = 1#u8))) ⦃ r => r = decide ((b.bytes.getD (i.val / 8) 0).toNat /
        2 ^ (7 - i.val % 8) % 2 = 1) ⦄ := by
    rw [index_usize_spec a.bytes o hidx, bind_ok]
    step as ⟨i8, hi8, _⟩
    have hget : b.bytes.getD (i.val / 8) 0 = byte (a.bytes.val[o.val]!) := by
      rw [← hb, ho]
      simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by simpa [Slice.length] using hidx.trans_eq' (by rw [ho]))]
      simp [getElem!_pos a.bytes.val (i.val / 8) (by simpa [Slice.length, ho] using hidx)]
    rw [hget, byte_toNat]
    have hx : (i8 &&& 1#u8).val = i8.val % 2 := by rw [UScalar.val_and]; exact and_one _
    have : (i8 &&& 1#u8 = 1#u8) ↔ i8.val % 2 = 1 := by
      constructor
      · intro h; rw [← hx, h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [hx, h]; rfl
    simp only [lift, bind_ok, WP.spec_ok]
    refine decide_eq_decide.mpr (this.trans ?_)
    rw [hi8, hshift, hm, Nat.shiftRight_eq_div_pow]
  have hbits : (7 - i.val % 8 < b.unused ∧ o.val = a.bytes.length - 1) ↔
      ¬ i.val < 8 * b.bytes.length - b.unused := by omega
  by_cases hlast : o = l
  · rw [ite_eq_left hlast]
    simp only [lift, bind_ok]
    by_cases hs : shift.val < a.unused.val
    · rw [ite_eq_left (by scalar_tac)]
      have : ¬ i.val < 8 * b.bytes.length - b.unused :=
        hbits.mp ⟨by omega, by rw [hlast, hl, hlen]⟩
      simp [this, WP.spec_ok]
    · rw [ite_eq_right (by scalar_tac)]
      have : i.val < 8 * b.bytes.length - b.unused := by
        by_contra hn
        have := (hbits.mpr hn).1
        omega
      simpa [this, lift] using tail
  · rw [ite_eq_right hlast]
    have : i.val < 8 * b.bytes.length - b.unused := by
      by_contra hn
      exact hlast (UScalar.eq_of_val_eq (by rw [(hbits.mpr hn).2, hl, hlen]))
    simpa [this, lift] using tail

/-- `BitString::named_bits_minimal` is `BitString.namedBitsMinimal`, for unused bits below 8. -/
theorem named_bits_minimal_spec (a : der.BitString) (b : BitString) (h : bitRel a b)
    (hu : a.unused.val < 8) :
    der.BitString.named_bits_minimal a ⦃ r => r = b.namedBitsMinimal ⦄ := by
  obtain ⟨hun, hb⟩ := h
  unfold der.BitString.named_bits_minimal BitString.namedBitsMinimal
  rw [slice_last, bind_ok, ← hb]
  cases hl : a.bytes.val.getLast? with
  | none =>
    have : (bytes a.bytes.val).getLast? = none := by simp [bytes, hl]
    simp [this]
  | some last =>
    have : (bytes a.bytes.val).getLast? = some (byte last) := by simp [bytes, hl]
    simp only [this]
    step as ⟨i, hi, _⟩
    simp only [lift, bind_tc_ok, bind_ok, WP.spec_ok]
    have hx : (i &&& 1#u8).val = i.val % 2 := by rw [UScalar.val_and]; exact and_one _
    have : (i &&& 1#u8 = 1#u8) ↔ i.val % 2 = 1 := by
      constructor
      · intro h; rw [← hx, h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [hx, h]; rfl
    rw [show decide (i &&& 1#u8 = 1#u8) = decide (i.val % 2 = 1) from decide_eq_decide.mpr this]
    simp only [hi, Nat.shiftRight_eq_div_pow, byte_toNat, hun]

end X509Verify
