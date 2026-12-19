import X509Verify.Proofs.Oid

/-!
# INTEGER values and §11.6's order (X.690 §8.3, §11.6)

`integer_to_u128` and `padded_le` of `src/der.rs`, proven on the extracted code for every input:
`padded_le` is `Der.paddedLe`, and `integer_to_u128` returns the value `Der.decodeInteger`
decodes from contents `check_integer` accepted when that value is in `u128`'s range, and `None`
otherwise.
-/

open Aeneas Aeneas.Std Result ControlFlow
open x509_verify X509.Spec.Der

namespace X509Verify

theorem padded_le_loop_spec (a b : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ a.length) :
    der.padded_le_loop a b i ⦃ r => r = paddedLe (suffix a i.val) (suffix b i.val) ⦄ := by
  unfold der.padded_le_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => a.length - j.val)
    (fun j => i.val ≤ j.val ∧ j.val ≤ a.length ∧
      paddedLe (suffix a j.val) (suffix b j.val) = paddedLe (suffix a i.val) (suffix b i.val))
  · rintro j ⟨hij, hj, heq⟩
    rw [← heq]
    unfold der.padded_le_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : j.val < a.length := by scalar_tac
      rw [suffix_cons a _ hlt']
      split
      · rename_i hb
        have hb' : j.val < b.length := by scalar_tac
        simp only [index_usize_spec b j hb', index_usize_spec a j hlt', bind_ok]
        rw [suffix_cons b _ hb']
        generalize a.val[j.val]! = x
        generalize b.val[j.val]! = y
        simp only [paddedLe]
        by_cases hxy : x = y
        · subst hxy
          have hne : (x != x) = false := by simp
          rw [hne]; simp only [Bool.false_eq_true, ite_false]
          step as ⟨k, hk⟩
          refine ⟨by omega, by scalar_tac, by rw [hk]; simp, by scalar_tac⟩
        · have hb2 : byte x ≠ byte y := fun h => hxy (byte_injective h)
          have : (x != y) = true := by simp [hxy]
          simp only [this, ite_true, WP.spec_ok, hb2, false_and, or_false]
          have hl : (byte x < byte y) ↔ x < y := by
            rw [UInt8.lt_iff_toNat_lt, byte_toNat, byte_toNat]
            constructor <;> intro h <;> scalar_tac
          simp [hl]
      · rename_i hb
        have hb' : b.length ≤ j.val := by scalar_tac
        simp only [index_usize_spec a j hlt', bind_ok]
        rw [suffix_nil b _ hb']
        generalize a.val[j.val]! = x
        simp only [paddedLe]
        have hz : byte x = 0 ↔ x.val = 0 := byte_eq_iff x 0 (by decide)
        by_cases hx : x.val = 0
        · have : (x != 0#u8) = false := by simp; scalar_tac
          simp only [this, Bool.false_eq_true, ite_false]
          step as ⟨k, hk⟩
          refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
          rw [hk, suffix_nil b _ (by omega : b.length ≤ j.val + 1)]
          simp [hz.mpr hx]
        · have : (x != 0#u8) = true := by simp; scalar_tac
          simp only [this, ite_true, WP.spec_ok]
          have : ¬ x < 0#u8 := by scalar_tac
          simp [hz, hx, this]
    · rename_i hge
      have : j.val = a.length := by scalar_tac
      rw [this, suffix_nil a _ (le_refl _)]
      simp [paddedLe]
  · exact ⟨le_refl _, hi, rfl⟩

/-- `padded_le` is `Der.paddedLe`. -/
theorem padded_le_spec (a b : Slice Std.U8) :
    der.padded_le a b ⦃ r => r = paddedLe (bytes a.val) (bytes b.val) ⦄ := by
  unfold der.padded_le
  have := padded_le_loop_spec a b 0#usize (by simp)
  simpa [suffix] using this

theorem foldl_octets (acc : Nat) (l : Bytes) :
    l.foldl (fun x o => 256 * x + o.toNat) acc = acc * 256 ^ l.length + octetsToNat l := by
  induction l generalizing acc with
  | nil => simp [octetsToNat]
  | cons b l ih =>
    simp only [List.foldl_cons, octetsToNat, List.length_cons]
    rw [ih, ih (0 * 256 + b.toNat)]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
    ring

theorem octetsToNat_cons (b : UInt8) (l : Bytes) :
    octetsToNat (b :: l) = b.toNat * 256 ^ l.length + octetsToNat l := by
  have := foldl_octets (256 * 0 + b.toNat) l
  simp only [octetsToNat, List.foldl_cons] at this ⊢
  rw [this]; simp

theorem octetsToNat_lt (l : Bytes) : octetsToNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [octetsToNat]
  | cons b l ih =>
    rw [octetsToNat_cons, List.length_cons, Nat.pow_succ]
    have : b.toNat ≤ 255 := by have := b.toNat_lt; omega
    nlinarith

theorem octetsToNat_ge (b : UInt8) (l : Bytes) (hb : 1 ≤ b.toNat) :
    256 ^ l.length ≤ octetsToNat (b :: l) := by
  rw [octetsToNat_cons]
  have := Nat.mul_le_mul_right (256 ^ l.length) hb
  omega

theorem shift8_or_u128 (v i3 : Std.U128) (o : Std.U8) (h : v.val < 2 ^ 120)
    (h3 : i3.val = v.val <<< 8 % U128.size) :
    (i3 ||| core.convert.num.FromU128U8.from o).val = 256 * v.val + o.val := by
  simp only [UScalar.val_or, core.convert.num.FromU128U8.from_val_eq, h3]
  have hs : v.val <<< 8 % U128.size = v.val <<< 8 := by
    have : U128.size = 2 ^ 128 := by rw [U128.size, U128.numBits]; rfl
    apply Nat.mod_eq_of_lt; rw [this, Nat.shiftLeft_eq]; omega
  have ho : o.val < 2 ^ 8 := by scalar_tac
  rw [hs, ← Nat.shiftLeft_add_eq_or_of_lt ho]
  simp only [Nat.shiftLeft_eq]; omega

theorem integer_to_u128_loop_spec (c : Slice Std.U8) (start i : Std.Usize) (value : Std.U128)
    (hs : start.val ≤ i.val) (hi : i.val ≤ c.length) (h16 : c.length - start.val ≤ 16)
    (hv : value.val = octetsToNat ((suffix c start.val).take (i.val - start.val))) :
    der.integer_to_u128_loop c value i ⦃ r => r.val = octetsToNat (suffix c start.val) ⦄ := by
  unfold der.integer_to_u128_loop
  apply loop.spec_decr_nat (fun (s : Std.U128 × Std.Usize) => c.length - s.2.val)
    (fun s => start.val ≤ s.2.val ∧ s.2.val ≤ c.length ∧
      s.1.val = octetsToNat ((suffix c start.val).take (s.2.val - start.val)))
  · rintro ⟨v, j⟩ ⟨hsj, hj, hvj⟩
    simp only at hsj hj hvj ⊢
    unfold der.integer_to_u128_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : j.val < c.length := by scalar_tac
      have hsmall : v.val < 2 ^ 120 := by
        rw [hvj]
        have := octetsToNat_lt ((suffix c start.val).take (j.val - start.val))
        have hlen : ((suffix c start.val).take (j.val - start.val)).length ≤ 15 := by
          rw [List.length_take]; omega
        have : 256 ^ ((suffix c start.val).take (j.val - start.val)).length ≤ 256 ^ 15 :=
          Nat.pow_le_pow_right (by decide) hlen
        have : (256 : Nat) ^ 15 = 2 ^ 120 := by norm_num
        omega
      step as ⟨i2, hi2, _⟩
      rw [index_usize_spec c j hlt', bind_ok]
      simp only [lift]
      have hval := shift8_or_u128 v i2 (c.val[j.val]!) hsmall (by rw [hi2])
      step as ⟨i5, hi5⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      rw [hval, hi5, show j.val + 1 - start.val = (j.val - start.val) + 1 by omega,
        take_succ_suffix c _ _ (by omega), octetsToNat_append, byte_toNat, hvj,
        show start.val + (j.val - start.val) = j.val by omega]
    · rename_i hge
      have : j.val = c.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hvj, this, List.take_of_length_le]
      simp [suffix]
  · exact ⟨hs, hi, hv⟩

theorem twos_nonneg (l : Bytes) (h : (l.headD 0).toNat < 128) :
    twosComplement l = (octetsToNat l : Int) := by
  have : ¬ 128 ≤ (l.headD 0).toNat := by omega
  simp only [twosComplement, this, ite_false]

theorem twos_neg (l : Bytes) (h : 128 ≤ (l.headD 0).toNat) (hne : l ≠ []) :
    twosComplement l < 0 := by
  simp only [twosComplement, h, ite_true]
  obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.headD_cons] at h
  have := octetsToNat_lt rest
  rw [octetsToNat_cons]
  simp only [List.length_cons]
  have hb : b.toNat < 256 := b.toNat_lt
  have : b.toNat * 256 ^ rest.length + octetsToNat rest < 256 ^ (rest.length + 1) := by
    rw [Nat.pow_succ]; nlinarith
  have h8 : 2 ^ (8 * (rest.length + 1)) = 256 ^ (rest.length + 1) := by
    rw [Nat.pow_mul]
  rw [h8]; omega

/-- `integer_to_u128` returns the value `Der.decodeInteger` decodes from the contents when it is
in `u128`'s range, and `None` otherwise. -/
theorem integer_to_u128_spec (c : Slice Std.U8) (i : Int)
    (h : decodeInteger (bytes c.val) = .ok i) :
    der.integer_to_u128 c ⦃ r =>
      r.map (fun v => (v.val : Int)) = if 0 ≤ i ∧ i < 2 ^ 128 then some i else none ⦄ := by
  obtain ⟨b0, rest, hc⟩ : ∃ b0 rest, c.val = b0 :: rest := by
    cases hc : c.val with
    | nil => simp [hc, bytes, decodeInteger] at h
    | cons b0 rest => exact ⟨b0, rest, rfl⟩
  have hi : i = twosComplement (bytes c.val) := by
    revert h; rw [hc]
    cases rest with
    | nil => simp [bytes, decodeInteger]; intro h; exact h.symm
    | cons b1 r =>
      simp only [bytes, List.map_cons, decodeInteger]
      split <;> simp_all
  have hmin : ∀ b1 r, rest = b1 :: r → b0.val = 0 → 128 ≤ b1.val := by
    intro b1 r hr hz
    subst hr
    revert h; rw [hc]
    simp only [bytes, List.map_cons, decodeInteger, byte_toNat]
    have : byte b0 = 0 := (byte_eq_iff b0 0 (by decide)).mpr hz
    simp only [this, true_and]
    intro h; by_contra hlt
    have hlt' : b1.val < 128 := by omega
    rw [if_pos (Or.inl hlt')] at h; cases h
  have hlen : c.length = rest.length + 1 := by simp [Slice.length, hc]
  have hb0 : b0.val < 256 := by scalar_tac
  unfold der.integer_to_u128 der.integer_is_negative
  rw [slice_is_empty, bind_ok]
  have hne : decide (c.val = []) = false := by simp [hc]
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [index_usize_spec c 0#usize (by simp [hlen]), bind_ok]
  have h0 : c.val[(0#usize : Std.Usize).val]! = b0 := by simp [hc]
  rw [h0]
  by_cases hneg : 128 ≤ b0.val
  · have hd : decide (b0 ≥ 128#u8) = true := by simp; scalar_tac
    simp only [hd, bind_ok, ite_true, WP.spec_ok, Option.map_none]
    have : i < 0 := by
      rw [hi]; apply twos_neg _ _ (by simp [bytes, hc])
      simp [bytes, hc, byte_toNat, hneg]
    rw [if_neg (by intro h'; omega)]
  · have hpos : decide (b0 ≥ 128#u8) = false := by simp; scalar_tac
    simp only [hpos, bind_ok, Bool.false_eq_true, ite_false]
    have hi' : i = (octetsToNat (bytes c.val) : Int) := by
      rw [hi]; apply twos_nonneg; simp [bytes, hc, byte_toNat]; omega
    -- The offset of the first octet that isn't a sign-only leading zero.
    obtain ⟨st, hst, hval, hlead, hst1⟩ : ∃ st : Std.Usize,
        (if c.len > 1#usize then if b0 = 0#u8 then ok 1#usize else ok 0#usize
          else ok 0#usize) = ok st ∧
        octetsToNat (bytes c.val) = octetsToNat (suffix c st.val) ∧
        (c.length - st.val > 1 → 1 ≤ ((suffix c st.val).headD 0).toNat) ∧ st.val ≤ 1 := by
      by_cases hz : rest ≠ [] ∧ b0.val = 0
      · obtain ⟨b1, r, hr⟩ := List.exists_cons_of_ne_nil hz.1
        have hb1 := hmin b1 r hr hz.2
        have hgt : c.len > 1#usize := by scalar_tac
        have hb0z : b0 = 0#u8 := by scalar_tac
        refine ⟨1#usize, by simp [hgt, hb0z], ?_, ?_, by simp⟩
        · simp only [suffix, hc, bytes, List.map_cons, List.drop_succ_cons, List.drop_zero,
            octetsToNat_cons, byte_toNat, hz.2, Nat.zero_mul, Nat.zero_add]
          rfl
        · intro _
          simp [suffix, hc, bytes, hr, byte_toNat]; omega
      · refine ⟨0#usize, ?_, by simp [suffix], ?_, by simp⟩
        · by_cases hgt : c.len > 1#usize
          · have hne' : rest ≠ [] := by
              intro h'
              have : c.length = 1 := by rw [hlen, h']; rfl
              have : ¬ c.len > 1#usize := by scalar_tac
              exact this hgt
            have : b0 ≠ 0#u8 := by intro h'; apply hz; exact ⟨hne', by rw [h']; rfl⟩
            simp [hgt, this]
          · simp [hgt]
        · intro hl
          have hne' : rest ≠ [] := by intro h'; simp [hlen, h'] at hl
          have : b0.val ≠ 0 := fun h' => hz ⟨hne', h'⟩
          simp [suffix, hc, bytes, byte_toNat]; omega
    rw [hst, bind_ok]
    have hstl : st.val ≤ c.length := by omega
    step as ⟨n, hn⟩
    have hsuf : (suffix c st.val).length = c.length - st.val := by simp [suffix, Slice.length]
    split
    · rename_i hbig
      have hbig' : 16 < c.length - st.val := by scalar_tac
      simp only [WP.spec_ok, Option.map_none]
      have hge : 2 ^ 128 ≤ octetsToNat (suffix c st.val) := by
        have hl := hlead (by omega)
        cases hs : suffix c st.val with
        | nil => simp only [hs, List.length_nil, Slice.length] at hsuf hbig'; omega
        | cons b r =>
          rw [hs] at hl hsuf
          have := octetsToNat_ge b r (by simpa using hl)
          have hp : (256 : Nat) ^ 16 ≤ 256 ^ r.length :=
            Nat.pow_le_pow_right (by decide)
              (by simp only [List.length_cons, Slice.length] at hsuf hbig'; omega)
          have : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
          omega
      rw [if_neg]; rw [hi', hval]; intro h'; have := h'.2; omega
    · rename_i hsmall
      have hsmall' : c.length - st.val ≤ 16 := by scalar_tac
      step with integer_to_u128_loop_spec c st st 0#u128 (le_refl _) hstl hsmall' (by simp [octetsToNat])
        as ⟨v, hv⟩
      simp only [WP.spec_ok, Option.map_some]
      have hlt : octetsToNat (suffix c st.val) < 2 ^ 128 := by
        have := octetsToNat_lt (suffix c st.val)
        have hp : (256 : Nat) ^ (suffix c st.val).length ≤ 256 ^ 16 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
        omega
      rw [if_pos ⟨by rw [hi']; omega, by rw [hi', hval]; exact_mod_cast hlt⟩, hi', hval, hv]

end X509Verify
