import X509Verify.Proofs.Rel

/-!
# Identifier and length octets (X.690 §8.1.2, §8.1.3, §10.1)

`decode_tag`, `decode_length` and `read_tlv` of `src/der.rs`, proven on the extracted code for
every input and position: each returns the specification's answer, `Der.decodeTag`,
`Der.decodeLength` and `Der.readTlv` on the octets from the position, with the position after
what it read standing for the specification's remaining octets. The bounds are the
specification's: at most `maxTagNumberOctets` subsequent identifier octets, definite lengths
only, in the fewest octets.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

theorem suffix_cons (input : Slice Std.U8) (pos : Nat) (h : pos < input.length) :
    suffix input pos = byte (input.val[pos]!) :: suffix input (pos + 1) := by
  simp only [suffix, bytes]
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [getElem!_pos input.val pos h]

theorem suffix_nil (input : Slice Std.U8) (pos : Nat) (h : input.length ≤ pos) :
    suffix input pos = [] := by
  simp only [suffix]; apply List.drop_eq_nil_of_le; simpa using h

theorem index_usize_spec (input : Slice Std.U8) (i : Std.Usize) (h : i.val < input.length) :
    Slice.index_usize input i = ok (input.val[i.val]!) := by
  simp [Slice.index_usize, h, getElem!_pos input.val i.val h]

/-- One base-128 digit appended to a number below `2^21`. -/
theorem shift7_or (n i3 : Std.U32) (o : Std.U8) (h : n.val < 2 ^ 21)
    (h3 : i3.val = n.val <<< 7 % U32.size) :
    (i3 ||| core.convert.num.FromU32U8.from (o &&& 127#u8)).val = 128 * n.val + o.val % 128 := by
  simp only [UScalar.val_or, core.convert.num.FromU32U8.from_val_eq, UScalar.val_and]
  have h127 : (127#u8 : Std.U8).val = 2^7 - 1 := by rfl
  rw [h127, Nat.and_two_pow_sub_one_eq_mod, h3]
  have hs : n.val <<< 7 % U32.size = n.val <<< 7 := by
    apply Nat.mod_eq_of_lt; simp only [Nat.shiftLeft_eq, U32.size]; scalar_tac
  rw [hs, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  simp only [Nat.shiftLeft_eq]; omega

/-- What `high_tag_number` returns stands for what `highTagNumber` returns. -/
def tagNumberRel (input : Slice Std.U8) (pos : Nat) (a : Std.U32 × Std.Usize) (b : Nat × Bytes) :
    Prop :=
  a.1.val = b.1 ∧ pos < a.2.val ∧ a.2.val ≤ input.length ∧ suffix input a.2.val = b.2

theorem high_tag_number_loop_spec (input : Slice Std.U8) (pos : Std.Usize) (number : Std.U32)
    (i : Std.Usize) (hi : i.val ≤ 4) (hn : number.val < 2 ^ (7 * i.val))
    (hp : pos.val + i.val ≤ input.length) :
    der.high_tag_number_loop input pos number i ⦃ r =>
      Agrees (tagNumberRel input pos.val) r
        (highTagNumber (4 - i.val) number.val (suffix input (pos.val + i.val))) ⦄ := by
  unfold der.high_tag_number_loop
  apply loop.spec_decr_nat (fun (s : Std.U32 × Std.Usize) => 4 - s.2.val)
    (fun s => s.2.val ≤ 4 ∧ s.1.val < 2 ^ (7 * s.2.val) ∧ pos.val + s.2.val ≤ input.length ∧
      highTagNumber (4 - s.2.val) s.1.val (suffix input (pos.val + s.2.val)) =
        highTagNumber (4 - i.val) number.val (suffix input (pos.val + i.val)))
  · rintro ⟨n, j⟩ ⟨hj, hnj, hpj, heq⟩
    simp only at hj hnj hpj heq ⊢
    rw [← heq]
    unfold der.high_tag_number_loop.body
    simp only [der.MAX_TAG_NUMBER_OCTETS]
    split
    · rename_i hlt
      have hj4 : j.val < 4 := by scalar_tac
      obtain ⟨k, hk⟩ : ∃ k, 4 - j.val = k + 1 := ⟨3 - j.val, by omega⟩
      step as ⟨i1, hi1⟩
      split
      · rename_i hge
        simp only [WP.spec_ok]
        rw [hk, suffix_nil input _ (by scalar_tac)]
        simp [highTagNumber]
      · rename_i hlt2
        have hlt2' : i1.val < input.length := by scalar_tac
        rw [index_usize_spec input i1 hlt2', bind_ok]
        have h21 : n.val < 2 ^ 21 := by
          have : 2 ^ (7 * j.val) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        step as ⟨i3, h3, h3b⟩
        simp only [lift, bind_ok]
        have hnum := shift7_or n i3 (input.val[i1.val]!) h21 h3
        generalize i3 ||| core.convert.num.FromU32U8.from (input.val[i1.val]! &&& 127#u8) = number1
          at hnum ⊢
        rw [hk, ← hi1, suffix_cons input _ (by scalar_tac)]
        simp only [highTagNumber, byte_toNat]
        split
        · rename_i hsmall
          step as ⟨i6, hi6⟩
          have hlt128 : ¬ (input.val[i1.val]!).val ≥ 128 := by scalar_tac
          simp only [hlt128, ite_false, agrees_ok_ok, tagNumberRel]
          refine ⟨by omega, by scalar_tac, by scalar_tac, by rw [hi6]⟩
        · rename_i hbig
          step as ⟨i6, hi6⟩
          have hge128 : (input.val[i1.val]!).val ≥ 128 := by scalar_tac
          simp only [hge128, ite_true]
          refine ⟨by scalar_tac, ?_, by scalar_tac, ?_, by scalar_tac⟩
          · rw [hi6, hnum]
            have : 2 ^ (7 * (j.val + 1)) = 128 * 2 ^ (7 * j.val) := by
              rw [Nat.mul_add, Nat.pow_add]; omega
            rw [this]; have : (input.val[i1.val]!).val % 128 < 128 := Nat.mod_lt _ (by decide)
            omega
          · rw [hi6, hnum, hi1]
            have : 4 - (j.val + 1) = k := by omega
            rw [this, Nat.add_assoc]
    · rename_i hge
      have hj4 : j.val = 4 := by scalar_tac
      simp only [WP.spec_ok, hj4, Nat.sub_self, highTagNumber]
      simp [err]
  · exact ⟨hi, hn, hp, rfl⟩

theorem high_tag_number_spec (input : Slice Std.U8) (pos : Std.Usize)
    (hp : pos.val ≤ input.length) :
    der.high_tag_number input pos ⦃ r =>
      Agrees (tagNumberRel input pos.val) r (highTagNumber 4 0 (suffix input pos.val)) ⦄ := by
  unfold der.high_tag_number
  have := high_tag_number_loop_spec input pos 0#u32 0#usize (by simp) (by simp) (by simpa using hp)
  simpa using this

theorem class_bits (n : Nat) (h : n < 256) :
    (n &&& 32 ≠ 0 ↔ n / 32 % 2 = 1) ∧ n &&& 31 = n % 32 := by
  refine ⟨?_, by have := Nat.and_two_pow_sub_one_eq_mod n 5; simpa using this⟩
  have := Nat.and_two_pow n 5
  rw [show (2:Nat)^5 = 32 by rfl] at this
  rw [this, Nat.testBit_eq_decide_div_mod_eq]
  simp

theorem classes_index (x : Std.U8) (i1 : Std.U8) (h1 : i1.val = x.val / 64) :
    Array.index_usize der.CLASSES (core.convert.num.FromUsizeU8.from i1) ⦃ c =>
      cls c = classOf (byte x) ⦄ := by
  have hx : x.val < 256 := by scalar_tac
  have hi : (core.convert.num.FromUsizeU8.from i1).val = x.val / 64 := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, h1]
  have h4 : x.val / 64 < 4 := by omega
  simp only [classOf, byte_toNat]
  unfold der.CLASSES
  simp only [Array.index_usize, Array.make, hi]
  rcases (by omega : x.val / 64 = 0 ∨ x.val / 64 = 1 ∨ x.val / 64 = 2 ∨ x.val / 64 = 3) with
    h | h | h | h <;> simp [h1, h, cls]

/-- What `decode_tag` returns stands for what `decodeTag` returns. -/
def tagRel (input : Slice Std.U8) (pos : Nat) (a : der.Tag × Std.Usize)
    (b : X509.Spec.Der.Tag × Bytes) : Prop :=
  tag a.1 = b.1 ∧ pos < a.2.val ∧ a.2.val ≤ input.length ∧ suffix input a.2.val = b.2

/-- `decode_tag` is `Der.decodeTag` on the octets from `pos`. -/
theorem decode_tag_spec (input : Slice Std.U8) (pos : Std.Usize) :
    der.decode_tag input pos ⦃ r => Agrees (tagRel input pos.val) r (decodeTag (suffix input pos.val)) ⦄ := by
  unfold der.decode_tag
  dsimp only
  split
  · rename_i hge
    rw [suffix_nil input _ (by scalar_tac)]
    simp [decodeTag]
  · rename_i hlt
    have hlt' : pos.val < input.length := by scalar_tac
    rw [index_usize_spec input pos hlt', bind_ok, suffix_cons input _ hlt']
    generalize hx : input.val[pos.val]! = x
    have hx256 : x.val < 256 := by scalar_tac
    obtain ⟨hcon, hlow⟩ := class_bits x.val hx256
    step as ⟨i1, hi1, hi1b⟩
    simp only [lift, bind_ok]
    have hcls := classes_index x i1 (by rw [hi1, Nat.shiftRight_eq_div_pow])
    refine WP.spec_bind hcls ?_
    intro c hc
    have hlowv : (x &&& 31#u8).val = x.val % 32 := by rw [UScalar.val_and]; exact hlow
    have hconv : ((x &&& 32#u8) != 0#u8) = decide ((byte x).toNat / 32 % 2 = 1) := by
      rw [byte_toNat]
      have hv : (x &&& 32#u8).val = x.val &&& 32 := UScalar.val_and _ _
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      rw [← hcon]
      constructor
      · intro h h0; apply h; apply UScalar.eq_of_val_eq; rw [hv, h0]; rfl
      · intro h h0; apply h; rw [← hv, h0]; rfl
    simp only [decodeTag, byte_toNat]
    split
    · rename_i hl31
      have hl : x.val % 32 < 31 := by rw [← hlowv]; scalar_tac
      simp only [hl, ite_true, except_pure]
      step as ⟨i5, hi5⟩
      simp only [lift, bind_ok, WP.spec_ok, agrees_ok_ok, tagRel, tag, hc, hconv]
      refine ⟨by simp [core.convert.num.FromU32U8.from_val_eq, hlowv], by scalar_tac, by scalar_tac,
        by rw [hi5]⟩
    · rename_i hl31
      have hl : ¬ x.val % 32 < 31 := by rw [← hlowv]; scalar_tac
      simp only [hl, ite_false]
      step as ⟨i4, hi4⟩
      split
      · rename_i hge2
        rw [show pos.val + 1 = i4.val by scalar_tac, suffix_nil input _ (by scalar_tac)]
        simp
      · rename_i hlt2
        have hlt2' : i4.val < input.length := by scalar_tac
        rw [index_usize_spec input i4 hlt2', bind_ok, show pos.val + 1 = i4.val by scalar_tac,
          suffix_cons input _ hlt2']
        simp only
        split
        · rename_i h80
          have : byte (input.val[i4.val]!) = 0x80 := by rw [h80]; rfl
          simp only [this, ite_true, except_throw, except_error_bind, WP.spec_ok, agrees_err_err,
            err]
        · rename_i h80
          have : byte (input.val[i4.val]!) ≠ 0x80 := by
            intro h; apply h80; apply byte_injective; rw [h]; rfl
          simp only [this, ite_false, except_pure, except_ok_bind, maxTagNumberOctets]
          rw [← suffix_cons input _ hlt2']
          step with high_tag_number_spec input i4 (by scalar_tac) as ⟨r, hr⟩
          rcases r with ⟨number, next⟩ | e
          · obtain ⟨⟨n, rest⟩, hs, hn, hprog, hnext, hrest⟩ := agrees_ok_inv hr
            rw [hs]
            rust_try_ok
            dsimp only at hn hprog hnext hrest ⊢
            have hprog' : pos.val < next.val := by scalar_tac
            by_cases h31 : number.val < 31
            · have : n < 31 := by rw [← hn]; exact h31
              simp [this, h31]
            · have : ¬ n < 31 := by rw [← hn]; exact h31
              simp [this, h31, tagRel, tag, hc, hconv, hn, hprog', hnext, hrest]
          · rw [agrees_err_inv hr]
            rust_try_err

theorem usize_max_pos : 2 ^ 31 ≤ Usize.max := by
  rw [Usize.max]; cases System.Platform.numBits_eq <;> simp_all [Usize.numBits]

theorem saturating_add_val (x y : Std.Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.max_USize_eq]
  rw [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    rw [Usize.max]; simp [Usize.numBits]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) this

theorem saturating_mul_val (x y : Std.Usize) :
    (core.num.Usize.saturating_mul x y ⦃ z => z.val = min Usize.max (x.val * y.val) ⦄) := by
  simp only [core.num.Usize.saturating_mul, WP.spec_ok]
  rw [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    rw [Usize.max]; simp [Usize.numBits]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) this

theorem octetsToNat_append (l : Bytes) (b : UInt8) :
    octetsToNat (l ++ [b]) = 256 * octetsToNat l + b.toNat := by
  simp [octetsToNat, List.foldl_append]

/-- One more base-256 digit under saturation: saturating before or after gives the same. -/
theorem sat_digit (a c M : Nat) (hc : c < 256) (hM : 256 ≤ M) :
    min M (min M (min a M * 256) + c) = min (a * 256 + c) M := by
  omega

theorem take_succ_suffix (input : Slice Std.U8) (p i : Nat) (h : p + i < input.length) :
    (suffix input p).take (i + 1) = (suffix input p).take i ++ [byte (input.val[p + i]!)] := by
  rw [List.take_add_one]
  congr
  simp only [suffix, bytes, List.getElem?_drop, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp [getElem!_pos input.val (p + i) (by simpa using h)]

theorem decode_length_loop_spec (input : Slice Std.U8) (pos count length i : Std.Usize)
    (hc : pos.val + 1 + count.val ≤ input.length) (hi : i.val ≤ count.val)
    (hl : length.val = min (octetsToNat ((suffix input (pos.val + 1)).take i.val)) Usize.max) :
    der.decode_length_loop input pos count length i ⦃ r =>
      r.val = min (octetsToNat ((suffix input (pos.val + 1)).take count.val)) Usize.max ⦄ := by
  unfold der.decode_length_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize × Std.Usize) => count.val - s.2.val)
    (fun s => s.2.val ≤ count.val ∧
      s.1.val = min (octetsToNat ((suffix input (pos.val + 1)).take s.2.val)) Usize.max)
  · rintro ⟨len, j⟩ ⟨hj, hlen⟩
    simp only at hj hlen ⊢
    unfold der.decode_length_loop.body
    split
    · rename_i hlt
      step with saturating_mul_val len 256#usize as ⟨m, hm⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val < input.length := by scalar_tac
      rw [index_usize_spec input i3 hi3', bind_ok]
      simp only [lift, bind_tc_ok, bind_ok]
      step as ⟨i6, hi6⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [saturating_add_val, core.convert.num.FromUsizeU8.from_val_eq, hm, hlen, hi6,
        take_succ_suffix input _ _ (by scalar_tac), octetsToNat_append, byte_toNat,
        show pos.val + 1 + j.val = i3.val by scalar_tac]
      have h256 : (input.val[i3.val]!).val < 256 := by scalar_tac
      have := sat_digit (octetsToNat ((suffix input (pos.val + 1)).take j.val))
        (input.val[i3.val]!).val Usize.max h256 (by have := usize_max_pos; omega)
      rw [Nat.mul_comm 256 (octetsToNat _)]; exact this
    · rename_i hge
      simp only [WP.spec_ok]
      have : j.val = count.val := by scalar_tac
      rw [hlen, this]
  · exact ⟨hi, hl⟩

/-- What `decode_length` returns stands for what `decodeLength` returns: the length saturated at
`usize::MAX`, which no input can hold. -/
def lengthRel (input : Slice Std.U8) (pos : Nat) (a : Std.Usize × Std.Usize) (b : Nat × Bytes) :
    Prop :=
  a.1.val = min b.1 Usize.max ∧ pos < a.2.val ∧ a.2.val ≤ input.length ∧ suffix input a.2.val = b.2

/-- `decode_length` is `Der.decodeLength` on the octets from `pos`. -/
theorem decode_length_spec (input : Slice Std.U8) (pos : Std.Usize) :
    der.decode_length input pos ⦃ r =>
      Agrees (lengthRel input pos.val) r (decodeLength (suffix input pos.val)) ⦄ := by
  unfold der.decode_length
  dsimp only
  split
  · rename_i hge
    rw [suffix_nil input _ (by scalar_tac)]
    simp [decodeLength]
  · rename_i hlt
    have hlt' : pos.val < input.length := by scalar_tac
    rw [index_usize_spec input pos hlt', bind_ok, suffix_cons input _ hlt']
    generalize hx : input.val[pos.val]! = x
    have hx256 : x.val < 256 := by scalar_tac
    simp only [decodeLength, byte_toNat]
    split
    · rename_i h128
      have : x.val < 128 := by scalar_tac
      rw [if_pos this]
      simp only [Std.lift, bind_tc_ok]
      step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac, by scalar_tac, by rw [hi2]⟩
      have := usize_max_pos
      simp only [core.convert.num.FromUsizeU8.from_val_eq]; omega
    · rename_i h128
      have h128' : ¬ x.val < 128 := by scalar_tac
      simp only [h128', ite_false]
      split
      · rename_i h80
        have : byte x = 0x80 := by rw [h80]; rfl
        simp [this]
      · rename_i h80
        have h80' : byte x ≠ 0x80 := by
          intro h; apply h80; apply byte_injective; rw [h]; rfl
        simp only [h80', ite_false]
        split
        · rename_i hff
          have : byte x = 0xff := by rw [hff]; rfl
          simp [this]
        · rename_i hff
          have hff' : byte x ≠ 0xff := by
            intro h; apply hff; apply byte_injective; rw [h]; rfl
          simp only [hff', ite_false, lift, bind_tc_ok, bind_ok]
          have hcount : (core.convert.num.FromUsizeU8.from (x &&& 127#u8)).val = x.val - 128 := by
            rw [core.convert.num.FromUsizeU8.from_val_eq, UScalar.val_and]
            have h127 : (127#u8 : Std.U8).val = 2^7 - 1 := by rfl
            rw [h127, Nat.and_two_pow_sub_one_eq_mod]; omega
          generalize core.convert.num.FromUsizeU8.from (x &&& 127#u8) = count at hcount ⊢
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          have hrestlen : (suffix input (pos.val + 1)).length = input.length - (pos.val + 1) := by
            simp [suffix]
          split
          · rename_i htr
            have : (suffix input (pos.val + 1)).length < x.val - 128 := by
              rw [hrestlen]; scalar_tac
            rw [if_pos this]; simp
          · rename_i htr
            have htr' : ¬ (suffix input (pos.val + 1)).length < x.val - 128 := by
              rw [hrestlen]; scalar_tac
            simp only [htr', ite_false]
            have hcpos : 0 < count.val := by
              have : x.val ≠ 128 := fun h => h80 (UScalar.eq_of_val_eq (by rw [h]; rfl))
              omega
            have hi3' : i3.val < input.length := by scalar_tac
            rw [index_usize_spec input i3 hi3', bind_ok]
            have hhead : (List.take (x.val - 128) (suffix input (pos.val + 1))).headD 0 =
                byte (input.val[i3.val]!) := by
              rw [hi3, suffix_cons input _ (by scalar_tac), ← hcount]
              cases hc : count.val with
              | zero => omega
              | succ k => simp
            split
            · rename_i hz
              have : (List.take (x.val - 128) (suffix input (pos.val + 1))).headD 0 = 0 := by
                rw [hhead, hz]; rfl
              rw [if_pos (Or.inl this)]; simp
            · rename_i hz
              have hz' : (List.take (x.val - 128) (suffix input (pos.val + 1))).headD 0 ≠ 0 := by
                rw [hhead]; intro h; apply hz; apply byte_injective; rw [h]; rfl
              step with decode_length_loop_spec input pos count 0#usize 0#usize
                (by scalar_tac) (by simp) (by simp [octetsToNat]) as ⟨len, hlen⟩
              rw [hcount] at hlen
              generalize octetsToNat (List.take (x.val - 128) (suffix input (pos.val + 1))) = n
                at hlen ⊢
              have hM := usize_max_pos
              split
              · rename_i hsmall
                have : n < 128 := by scalar_tac
                rw [if_pos (Or.inr this)]; simp
              · rename_i hsmall
                have : ¬ n < 128 := by scalar_tac
                rw [if_neg (by simp only [not_or]; exact ⟨hz', this⟩)]
                step as ⟨i6, hi6⟩
                step as ⟨i7, hi7⟩
                refine ⟨hlen, by scalar_tac, by scalar_tac, ?_⟩
                rw [hi7, hi6, hcount, suffix, suffix, List.drop_drop]

/-- What `read_tlv` returns stands for what `readTlv` returns: the tag, and the contents octets,
the whole encoding and the octets after it as offsets into the input. -/
def tlvRel (input : Slice Std.U8) (pos : Nat) (t : der.Tlv) (s : X509.Spec.Der.Tlv × Bytes) :
    Prop :=
  tag t.tag = s.1.tag ∧ t.start.val = pos ∧ t.contents.val ≤ t.end.val ∧
    t.end.val ≤ input.length ∧
    s.1.contents = (suffix input t.contents.val).take (t.end.val - t.contents.val) ∧
    s.1.encoding = (suffix input t.start.val).take (t.end.val - t.start.val) ∧
    s.2 = suffix input t.end.val

/-- `read_tlv` is `Der.readTlv` on the octets from `pos`. -/
theorem read_tlv_spec (input : Slice Std.U8) (pos : Std.Usize) :
    der.read_tlv input pos ⦃ r => Agrees (tlvRel input pos.val) r (readTlv (suffix input pos.val)) ⦄ := by
  unfold der.read_tlv
  step with decode_tag_spec input pos as ⟨r1, hr1⟩
  simp only [readTlv]
  rcases r1 with ⟨t, afterTag⟩ | e
  · obtain ⟨⟨st, rest⟩, hs, ht, hpt, hat, hrest⟩ := agrees_ok_inv hr1
    rw [hs]
    rust_try_ok
    dsimp only at ht hpt hat hrest
    step with decode_length_spec input afterTag as ⟨r2, hr2⟩
    rcases r2 with ⟨length, contents⟩ | e
    · obtain ⟨⟨len, rest2⟩, hs2, hl, hcpos, hc, hrest2⟩ := agrees_ok_inv hr2
      rw [← hrest, hs2]
      rust_try_ok
      dsimp only at hl hcpos hc hrest2
      have hrl : rest2.length = input.length - contents.val := by rw [← hrest2]; simp [suffix]
      step as ⟨i1, hi1⟩
      by_cases hb : rest2.length < len
      · have : i1 < length := by have := usize_max_pos; scalar_tac
        simp [this, hb]
      · have : ¬ i1 < length := by have := usize_max_pos; scalar_tac
        have hlen : length.val = len := by have := usize_max_pos; scalar_tac
        simp only [this, hb, ite_false]
        step as ⟨i2, hi2⟩
        simp only [except_pure', agrees_ok_ok, tlvRel]
        have hend : i2.val ≤ input.length := by omega
        refine ⟨ht, trivial, by omega, hend, ?_, ?_, ?_⟩
        · rw [← hrest2, hi2, hlen]; congr 1; omega
        · have hd : (List.drop len rest2).length = input.length - contents.val - len := by
            rw [List.length_drop, hrl]
          rw [hd]
          simp only [suffix, List.length_drop, bytes_length]
          congr 1
          simp only [Slice.length] at *
          omega
        · rw [← hrest2, hi2, hlen, suffix, suffix, List.drop_drop]
    · rw [← hrest, agrees_err_inv hr2]
      rust_try_err
  · rw [agrees_err_inv hr1]
    rust_try_err

end X509Verify
