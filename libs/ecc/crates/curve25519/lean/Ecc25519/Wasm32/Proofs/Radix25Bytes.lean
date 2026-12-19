/-
The encodings of `src/field/radix25.rs`, proven on the wasm32 extraction: `from_bytes` reads the
low 255 bits of 32 little-endian octets (RFC 7748 §5) and `to_bytes` writes the canonical value in
`[0, p)`. The octet lemmas are the 64-bit proofs' (`Ecc25519.Proofs.Radix51Bytes`).
-/
import Ecc25519.Wasm32.Proofs.Radix25Mul
import Ecc25519.Proofs.ScalarLimbs

open Aeneas Aeneas.Std Result

namespace ecc_25519.wasm32

open Ecc25519

/-! ## `from_bytes` -/

theorem bounded_make {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U32}
    (h0 : x0.val < 2 ^ 26) (h1 : x1.val < 2 ^ 25) (h2 : x2.val < 2 ^ 26) (h3 : x3.val < 2 ^ 25)
    (h4 : x4.val < 2 ^ 26) (h5 : x5.val < 2 ^ 25) (h6 : x6.val < 2 ^ 26) (h7 : x7.val < 2 ^ 25)
    (h8 : x8.val < 2 ^ 26) (h9 : x9.val < 2 ^ 25) :
    Bounded (2 ^ 51) (Array.make 10#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) := by
  intro k hk
  rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  interval_cases k <;> assumption

theorem load4_spec (bytes : Array Std.U8 32#usize) (at' : Std.Usize) (hat : at'.val ≤ 28) :
    field.radix25.load4 bytes at' ⦃ v => v.val = leNat bytes / 2 ^ (8 * at'.val) % 2 ^ 32 ⦄ := by
  unfold field.radix25.load4
  step with index_getD bytes at' 0#u8 (by simp; omega) as ⟨b0, h0⟩
  step as ⟨i1, e1⟩
  step with index_getD bytes i1 0#u8 (by simp; omega) as ⟨b1, h1⟩
  step as ⟨i2, e2⟩
  step with index_getD bytes i2 0#u8 (by simp; omega) as ⟨b2, h2⟩
  step as ⟨i3, e3⟩
  step with index_getD bytes i3 0#u8 (by simp; omega) as ⟨b3, h3⟩
  have e : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
    unfold core.num.U32.from_le_bytes
    simp only [UScalar.val, BitVec.toNat_cast]
    rw [scalar.fromLEBytes_toNat, List.foldr_map]
    rfl
  rw [e]
  have g0 := leNat_byte bytes at'.val
  have g1 := leNat_byte bytes (at'.val + 1)
  have g2 := leNat_byte bytes (at'.val + 2)
  have g3 := leNat_byte bytes (at'.val + 3)
  rw [h0, h1, h2, h3, e1, e2, e3, ← g0, ← g1, ← g2, ← g3]
  simp only [Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul]
  generalize leNat bytes / 2 ^ (8 * at'.val) = V
  clear * -
  omega

theorem window25 (x s w : Nat) (h : s + w ≤ 32) :
    x % 2 ^ 32 / 2 ^ s % 2 ^ w = x / 2 ^ s % 2 ^ w := by
  rw [show (2:Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem digits25 (V : Nat) : V % 2 ^ 26 + 2 ^ 26 * (V / 2 ^ 26 % 2 ^ 25) +
    2 ^ 51 * (V / 2 ^ 51 % 2 ^ 26) + 2 ^ 77 * (V / 2 ^ 77 % 2 ^ 25) +
    2 ^ 102 * (V / 2 ^ 102 % 2 ^ 26) + 2 ^ 128 * (V / 2 ^ 128 % 2 ^ 25) +
    2 ^ 153 * (V / 2 ^ 153 % 2 ^ 26) + 2 ^ 179 * (V / 2 ^ 179 % 2 ^ 25) +
    2 ^ 204 * (V / 2 ^ 204 % 2 ^ 26) + 2 ^ 230 * (V / 2 ^ 230 % 2 ^ 25) = V % 2 ^ 255 := by
  have m : ∀ a w : Nat, V % 2 ^ (a + w) = V % 2 ^ a + 2 ^ a * (V / 2 ^ a % 2 ^ w) := fun a w => by
    rw [pow_add, Nat.mod_mul]
  have e1 := m 26 25; have e2 := m 51 26; have e3 := m 77 25; have e4 := m 102 26
  have e5 := m 128 25; have e6 := m 153 26; have e7 := m 179 25; have e8 := m 204 26
  have e9 := m 230 25
  simp only [Nat.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  clear m
  omega

/-- A masked, shifted load is the window of the value at its bit offset. -/
theorem load_window (L : Nat) (x y m : Std.U32) (at' s w : Nat) (hsw : s + w ≤ 32)
    (hx : x.val = L / 2 ^ (8 * at') % 2 ^ 32) (hy : y.val = x.val / 2 ^ s)
    (hm : m.val = 2 ^ w - 1) : (y &&& m).val = L / 2 ^ (8 * at' + s) % 2 ^ w := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, hy, hx, window25 _ _ _ hsw,
    Nat.div_div_eq_div_mul, ← pow_add]

/-- `from_bytes`: the value of the octets below `2^255`, in limbs below their widths' powers. -/
theorem fe_from_bytes_spec (b : Array Std.U8 32#usize) :
    field.radix25.FieldElement.from_bytes b ⦃ a =>
      Bounded (2 ^ 51) a ∧ Repr a ((leNat b % 2 ^ 255 : Nat) : F) ⦄ := by
  unfold field.radix25.FieldElement.from_bytes
  have hm26 : (67108863#u32).val = 2 ^ 26 - 1 := rfl
  have hm25 : (33554431#u32).val = 2 ^ 25 - 1 := rfl
  step with load4_spec b 0#usize (by simp) as ⟨x0, h0⟩
  step with mask26_spec as ⟨m, hm⟩
  subst hm
  simp only [lift, bind_ok]
  step with load4_spec b 3#usize (by simp) as ⟨x1, h1⟩
  step as ⟨y1, g1⟩
  step with mask25_spec as ⟨m, hm⟩
  subst hm
  step with load4_spec b 6#usize (by simp) as ⟨x2, h2⟩
  step as ⟨y2, g2⟩
  step with load4_spec b 9#usize (by simp) as ⟨x3, h3⟩
  step as ⟨y3, g3⟩
  step with load4_spec b 12#usize (by simp) as ⟨x4, h4⟩
  step as ⟨y4, g4⟩
  step with load4_spec b 16#usize (by simp) as ⟨x5, h5⟩
  step with load4_spec b 19#usize (by simp) as ⟨x6, h6⟩
  step as ⟨y6, g6⟩
  step with load4_spec b 22#usize (by simp) as ⟨x7, h7⟩
  step as ⟨y7, g7⟩
  step with load4_spec b 25#usize (by simp) as ⟨x8, h8⟩
  step as ⟨y8, g8⟩
  step with load4_spec b 28#usize (by simp) as ⟨x9, h9⟩
  step as ⟨y9, g9⟩
  have w0 := load_window (leNat b) x0 x0 67108863#u32 0 0 26 (by norm_num) h0 (by simp) hm26
  have w1 := load_window (leNat b) x1 y1 33554431#u32 3 2 25 (by norm_num) h1 (by rw [g1, Nat.shiftRight_eq_div_pow]) hm25
  have w2 := load_window (leNat b) x2 y2 67108863#u32 6 3 26 (by norm_num) h2 (by rw [g2, Nat.shiftRight_eq_div_pow]) hm26
  have w3 := load_window (leNat b) x3 y3 33554431#u32 9 5 25 (by norm_num) h3 (by rw [g3, Nat.shiftRight_eq_div_pow]) hm25
  have w4 := load_window (leNat b) x4 y4 67108863#u32 12 6 26 (by norm_num) h4 (by rw [g4, Nat.shiftRight_eq_div_pow]) hm26
  have w5 := load_window (leNat b) x5 x5 33554431#u32 16 0 25 (by norm_num) h5 (by simp) hm25
  have w6 := load_window (leNat b) x6 y6 67108863#u32 19 1 26 (by norm_num) h6 (by rw [g6, Nat.shiftRight_eq_div_pow]) hm26
  have w7 := load_window (leNat b) x7 y7 33554431#u32 22 3 25 (by norm_num) h7 (by rw [g7, Nat.shiftRight_eq_div_pow]) hm25
  have w8 := load_window (leNat b) x8 y8 67108863#u32 25 4 26 (by norm_num) h8 (by rw [g8, Nat.shiftRight_eq_div_pow]) hm26
  have w9 := load_window (leNat b) x9 y9 33554431#u32 28 6 25 (by norm_num) h9 (by rw [g9, Nat.shiftRight_eq_div_pow]) hm25
  simp only [Nat.reduceMul, Nat.reduceAdd, pow_zero, Nat.div_one] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9
  have b0 : (x0 &&& 67108863#u32).val < 2 ^ 26 := by rw [w0]; exact Nat.mod_lt _ (by positivity)
  have b1 : (y1 &&& 33554431#u32).val < 2 ^ 25 := by rw [w1]; exact Nat.mod_lt _ (by positivity)
  have b2 : (y2 &&& 67108863#u32).val < 2 ^ 26 := by rw [w2]; exact Nat.mod_lt _ (by positivity)
  have b3 : (y3 &&& 33554431#u32).val < 2 ^ 25 := by rw [w3]; exact Nat.mod_lt _ (by positivity)
  have b4 : (y4 &&& 67108863#u32).val < 2 ^ 26 := by rw [w4]; exact Nat.mod_lt _ (by positivity)
  have b5 : (x5 &&& 33554431#u32).val < 2 ^ 25 := by rw [w5]; exact Nat.mod_lt _ (by positivity)
  have b6 : (y6 &&& 67108863#u32).val < 2 ^ 26 := by rw [w6]; exact Nat.mod_lt _ (by positivity)
  have b7 : (y7 &&& 33554431#u32).val < 2 ^ 25 := by rw [w7]; exact Nat.mod_lt _ (by positivity)
  have b8 : (y8 &&& 67108863#u32).val < 2 ^ 26 := by rw [w8]; exact Nat.mod_lt _ (by positivity)
  have b9 : (y9 &&& 33554431#u32).val < 2 ^ 25 := by rw [w9]; exact Nat.mod_lt _ (by positivity)
  refine ⟨bounded_make b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, ?_⟩
  unfold Repr
  rw [val25_make, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, digits25]

/-! ## `to_bytes` -/

/-- One carry moves digit `i`'s high bits up and keeps the value, on 32-bit limbs. -/
theorem carry_step (h h' : Array Std.U32 10#usize) (i : Nat) (hi : i < 9)
    (g : ∀ k, limb h' k = if k = i + 1 then limb h (i + 1) + limb h i / 2 ^ wid i else
      if k = i then limb h i % 2 ^ wid i else limb h k) :
    digits (limb h') = digits (limb h) := by
  refine digits_carry _ _ i hi ?_ ?_ ?_
  · rw [g, ite_eq_right (by omega)]; simp
  · rw [g]; simp
  · intro k _ h1 h2; rw [g, ite_eq_right h2, ite_eq_right h1]

/-- The first pass: every limb to its width, the top carry folded back into limb 0. -/
theorem to_bytes_loop0_spec (a : Array Std.U32 10#usize) (ha : Carried a) :
    field.radix25.FieldElement.to_bytes_loop0 a 0#usize ⦃ h => ∃ c ≤ 1,
      digits (limb h) + 2 ^ 255 * c = digits (limb a) + 19 * c ∧ limb h 0 < 2 ^ 26 + 19 ∧
        ∀ k < 10, 0 < k → limb h k < 2 ^ wid k ⦄ := by
  unfold field.radix25.FieldElement.to_bytes_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U32 10#usize × Std.Usize) => 10 - x.2.val)
    (fun x => (x.2.val < 10 ∧ digits (limb x.1) = digits (limb a) ∧
        (∀ k < x.2.val, limb x.1 k < 2 ^ wid k) ∧ limb x.1 x.2.val < 2 ^ wid x.2.val + 2 ^ 17 + 2 ∧
        ∀ k < 10, x.2.val < k → limb x.1 k < 2 ^ wid k + 2 ^ 17) ∨
      (x.2.val = 10 ∧ ∃ c ≤ 1, digits (limb x.1) + 2 ^ 255 * c = digits (limb a) + 19 * c ∧
        limb x.1 0 < 2 ^ 26 + 19 ∧ ∀ k < 10, 0 < k → limb x.1 k < 2 ^ wid k))
  · rintro ⟨h, i⟩ hinv
    simp only at hinv ⊢
    unfold field.radix25.FieldElement.to_bytes_loop0.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      obtain ⟨-, hv, hlo, hat, hhi⟩ := hinv.resolve_right (by omega)
      have h2 := wid_two i.val
      have hwl := wid_le i.val
      step with index_getD h i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      have ex : x.val = limb h i.val := by rw [hx]; rfl
      step with widths_spec i hi10 as ⟨w, hw⟩
      step as ⟨c, hc⟩
      have ec : c.val = limb h i.val / 2 ^ wid i.val := by
        rw [hc, ex, hw, Nat.shiftRight_eq_div_pow]
      have bc : c.val ≤ 1 := by
        rw [ec]
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
      step with mask_spec i hi10 as ⟨m, hm⟩
      simp only [lift, bind_ok]
      have ev : (x &&& m).val = limb h i.val % 2 ^ wid i.val := by
        rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, ex]
      step with Array.index_mut_usize_spec h i (by simpa using hi10) as ⟨x', back, _hx', hback⟩
      subst hback
      step as ⟨i5, h5⟩
      have l0 : i.val < h.val.length := by rw [h.property]; simpa using hi10
      have g1 : ∀ k, limb (h.set i (x &&& m)) k =
          if k = i.val then limb h i.val % 2 ^ wid i.val else limb h k := by
        intro k
        rw [limb, Array.set_val_eq, getD_set _ _ _ _ _ l0]
        split
        · exact ev
        · rfl
      split
      · rename_i hi9
        have e9 : i.val = 9 := by rw [hi9]; omega
        step as ⟨d, hd⟩
        step with index_getD (h.set i (x &&& m)) 0#usize 0#u32 (by simp) as ⟨y, hy⟩
        have ey : y.val = limb h 0 := by
          rw [hy]
          exact (g1 0).trans (by rw [ite_eq_right (by omega)])
        have b0 := hlo 0 (by omega)
        simp only [wid, Nat.zero_mod, ite_true] at b0
        step as ⟨t, ht⟩
        step as ⟨h1, e1⟩
        step as ⟨i', hi'⟩
        have l1 : (0#usize).val < (h.set i (x &&& m)).val.length := by
          rw [(h.set i (x &&& m)).property]; simp
        have g : ∀ k, limb h1 k = if k = 0 then limb h 0 + 19 * c.val else
            if k = 9 then limb h 9 % 2 ^ 25 else limb h k := by
          intro k
          rw [limb, e1, Array.set_val_eq, getD_set _ _ _ _ _ l1]
          simp only [show (0#usize).val = 0 from rfl]
          split
          · rw [ht, ey, hd]
          · refine (g1 k).trans ?_
            rw [e9]; rfl
        refine ⟨Or.inr ⟨by omega, c.val, bc, ?_, ?_, ?_⟩, by omega⟩
        · rw [← hv]
          have ec' : c.val = limb h 9 / 2 ^ 25 := by rw [ec, e9]; rfl
          simp only [digits, g]
          clear * - ec'
          norm_num
          omega
        · rw [g]; simp only [ite_true]; omega
        · intro k hk hk0
          rw [g, ite_eq_right (by omega)]
          split
          · rename_i h; rw [h]; exact Nat.mod_lt _ (by norm_num)
          · exact hlo k (by omega)
      · rename_i hi9
        have e9 : i.val < 9 := by
          have : i.val ≠ 9 := fun h => hi9 (UScalar.eq_of_val_eq (by rw [h, h5]))
          omega
        step as ⟨i6, h6⟩
        step with index_getD (h.set i (x &&& m)) i6 0#u32 (by simp; omega) as ⟨y, hy⟩
        have ey : y.val = limb h (i.val + 1) := by
          rw [hy, h6]
          exact (g1 (i.val + 1)).trans (by rw [ite_eq_right (by omega)])
        have b1 := hhi (i.val + 1) (by omega) (by omega)
        have hw1 := wid_two (i.val + 1)
        step as ⟨t, ht⟩
        step as ⟨h1, e1⟩
        step as ⟨i', hi'⟩
        have l1 : i6.val < (h.set i (x &&& m)).val.length := by
          rw [(h.set i (x &&& m)).property]; simp; omega
        have g : ∀ k, limb h1 k = if k = i.val + 1 then
            limb h (i.val + 1) + limb h i.val / 2 ^ wid i.val else
            if k = i.val then limb h i.val % 2 ^ wid i.val else limb h k := by
          intro k
          rw [limb, e1, Array.set_val_eq, getD_set _ _ _ _ _ l1, h6]
          split
          · rw [ht, ey, ec]
          · exact g1 k
        refine ⟨Or.inl ⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [← hv]; exact carry_step h h1 i.val e9 g
        · intro k hk
          rw [g, ite_eq_right (by omega)]
          split
          · rename_i h; rw [h]; exact Nat.mod_lt _ (by positivity)
          · exact hlo k (by omega)
        · rw [g, hi']; simp only [ite_true]; omega
        · intro k hk hk'
          rw [g, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hhi k hk (by omega)
    · have h10 : i.val = 10 := by
        rcases hinv with h | h
        · exact absurd h.1 (by scalar_tac)
        · exact h.1
      simp only [WP.spec_ok]
      exact (hinv.resolve_left (by omega)).2
  · refine Or.inl ⟨by simp, rfl, fun k hk => absurd hk (by simp), ?_, fun k hk _ => ha k hk⟩
    exact lt_trans (ha 0 (by norm_num)) (by simp)

/-- The bit offset of limb `k`. -/
def off (k : Nat) : Nat := 25 * k + (k + 1) / 2

theorem off_succ (k : Nat) : off (k + 1) = off k + wid k := by unfold off wid; split <;> omega

/-- The value of the first `n` digits. -/
def below (f : Nat → Nat) (n : Nat) : Nat := ∑ k ∈ Finset.range n, 2 ^ off k * f k

theorem below_succ (f : Nat → Nat) (n : Nat) :
    below f (n + 1) = below f n + 2 ^ off n * f n := Finset.sum_range_succ _ _

theorem below_ten (f : Nat → Nat) : below f 10 = digits f := by
  simp [below, Finset.sum_range_succ, off, digits]

/-- The quotient chain: the carry out of the top limb of `value + 19`. -/
theorem to_bytes_loop1_spec (h : Array Std.U32 10#usize) (hh : ∀ k < 10, limb h k < 2 ^ 28)
    (q : Std.U32) (hq : q.val = (limb h 0 + 19) / 2 ^ 26) :
    field.radix25.FieldElement.to_bytes_loop1 h q 1#usize ⦃ q =>
      q.val = (digits (limb h) + 19) / 2 ^ 255 ⦄ := by
  unfold field.radix25.FieldElement.to_bytes_loop1
  apply loop.spec_decr_nat (fun (x : Std.U32 × Std.Usize) => 10 - x.2.val)
    (fun x => x.2.val ≤ 10 ∧ x.1.val < 2 ^ 8 ∧
      x.1.val = (below (limb h) x.2.val + 19) / 2 ^ off x.2.val)
  · rintro ⟨q, i⟩ ⟨hi, hb, hv⟩
    simp only at hi hb hv ⊢
    unfold field.radix25.FieldElement.to_bytes_loop1.body
    rw [limbs_eq]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step with index_getD h i 0#u32 (by simpa using hi10) as ⟨x, hx⟩
      have ex : x.val = limb h i.val := by rw [hx]; rfl
      have bx := hh i.val hi10
      step as ⟨y, hy⟩
      step with widths_spec i hi10 as ⟨w, hw⟩
      have hwl := wid_le i.val
      have h2 := wid_two i.val
      step as ⟨q', hq'⟩
      step as ⟨i', hi'⟩
      have e : q'.val = (limb h i.val + q.val) / 2 ^ wid i.val := by
        rw [hq', hy, ex, hw, Nat.shiftRight_eq_div_pow]
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [e, Nat.div_lt_iff_lt_mul (by positivity)]; omega
      · rw [e, hv, hi', off_succ, pow_add, ← Nat.div_div_eq_div_mul,
          below_succ]
        congr 1
        rw [show below (limb h) i.val + 2 ^ off i.val * limb h i.val + 19 =
          below (limb h) i.val + 19 + 2 ^ off i.val * limb h i.val by ring,
          Nat.add_mul_div_left _ _ (by positivity), add_comm]
    · simp only [WP.spec_ok]
      have h10 : i.val = 10 := by scalar_tac
      rw [hv, h10, below_ten]; rfl
  · have b0 := hh 0 (by norm_num)
    refine ⟨by simp, show q.val < 2 ^ 8 by omega, ?_⟩
    rw [hq]
    simp [below, off]

/-- The last pass: carries from limb 0 to limb 8, which keep the value. -/
theorem to_bytes_loop2_spec (a : Array Std.U32 10#usize) (ha : ∀ k < 10, limb a k < 2 ^ 27) :
    field.radix25.FieldElement.to_bytes_loop2 a 0#usize ⦃ h =>
      digits (limb h) = digits (limb a) ∧ ∀ k < 9, limb h k < 2 ^ wid k ⦄ := by
  unfold field.radix25.FieldElement.to_bytes_loop2
  apply loop.spec_decr_nat (fun (x : Array Std.U32 10#usize × Std.Usize) => 9 - x.2.val)
    (fun x => x.2.val ≤ 9 ∧ digits (limb x.1) = digits (limb a) ∧
      (∀ k < x.2.val, limb x.1 k < 2 ^ wid k) ∧ limb x.1 x.2.val < 2 ^ 27 + 2 ^ 3 ∧
      ∀ k < 10, x.2.val < k → limb x.1 k < 2 ^ 27)
  · rintro ⟨h, i⟩ ⟨hi, hv, hlo, hat, hhi⟩
    simp only at hi hv hlo hat hhi ⊢
    unfold field.radix25.FieldElement.to_bytes_loop2.body
    rw [limbs_eq]
    step as ⟨n, hn⟩
    split
    · have hi9 : i.val < 9 := by scalar_tac
      have h2 := wid_two i.val
      have hwl := wid_le i.val
      step with index_getD h i 0#u32 (by simp; omega) as ⟨x, hx⟩
      have ex : x.val = limb h i.val := by rw [hx]; rfl
      step with widths_spec i (by omega) as ⟨w, hw⟩
      step as ⟨c, hc⟩
      have ec : c.val = limb h i.val / 2 ^ wid i.val := by
        rw [hc, ex, hw, Nat.shiftRight_eq_div_pow]
      have bc : c.val < 2 ^ 3 := by
        rw [ec, Nat.div_lt_iff_lt_mul (by positivity)]; omega
      step as ⟨i5, h5⟩
      step with index_getD h i5 0#u32 (by simp; omega) as ⟨y, hy⟩
      have ey : y.val = limb h (i.val + 1) := by rw [hy, h5]; rfl
      have b1 := hhi (i.val + 1) (by omega) (by omega)
      step as ⟨t, ht⟩
      step as ⟨h1, e1⟩
      step with mask_spec i (by omega) as ⟨m, hm⟩
      step with index_getD h1 i 0#u32 (by simp; omega) as ⟨u, hu⟩
      have l1 : i5.val < h.val.length := by rw [h.property]; simp; omega
      have eu : u.val = x.val := by
        rw [hu, e1, Array.set_val_eq, getD_set _ _ _ _ _ l1, ite_eq_right (by omega), hx]
      simp only [lift, bind_ok]
      have ev : (u &&& m).val = limb h i.val % 2 ^ wid i.val := by
        rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, eu, ex]
      step as ⟨h2', e2⟩
      have l0 : i.val < h1.val.length := by rw [h1.property]; simp; omega
      have g : ∀ k, limb h2' k = if k = i.val + 1 then
          limb h (i.val + 1) + limb h i.val / 2 ^ wid i.val else
          if k = i.val then limb h i.val % 2 ^ wid i.val else limb h k := by
        intro k
        rw [limb, e2, Array.set_val_eq, getD_set _ _ _ _ _ l0]
        by_cases hk : k = i.val
        · rw [hk, ite_eq_right (show ¬ i.val = i.val + 1 by omega)]; simp only [ite_true]; exact ev
        · simp only [hk, ite_false]
          rw [e1, Array.set_val_eq, getD_set _ _ _ _ _ l1, h5]
          split
          · rw [ht, ey, ec]
          · rfl
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [← hv]; exact carry_step h h2' i.val hi9 g
      · intro k hk
        rw [g, ite_eq_right (by omega)]
        split
        · rename_i h; rw [h]; exact Nat.mod_lt _ (by positivity)
        · exact hlo k (by omega)
      · rw [g, h5]; simp only [ite_true]; omega
      · intro k hk hk'
        rw [g, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hhi k hk (by omega)
    · have h9 : i.val = 9 := by scalar_tac
      simp only [WP.spec_ok]
      rw [h9] at hlo
      exact ⟨hv, hlo⟩
  · refine ⟨by simp, rfl, fun k hk => absurd hk (by simp), ?_, fun k hk _ => ha k hk⟩
    exact lt_trans (ha 0 (by norm_num)) (by norm_num)

/-! ## The octets of four words -/

@[step] theorem octet_spec25 (w : Std.U64) (k : Std.Usize) (hk : k.val < 8) :
    field.radix25.octet w k ⦃ b => b.val = w.val / 2 ^ (8 * k.val) % 256 ⦄ := by
  unfold field.radix25.octet
  step*

theorem to_bytes_loop3_spec (w0 w1 w2 w3 : Std.U64) (out : Array Std.U8 32#usize) :
    field.radix25.FieldElement.to_bytes_loop3 (Array.make 4#usize [w0, w1, w2, w3]) out 0#usize
      ⦃ o => leNat o = w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val ⦄ := by
  have hb : w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val <
      2 ^ (8 * (32#usize).val) := by
    have := u64_lt w0; have := u64_lt w1; have := u64_lt w2; have := u64_lt w3
    simp only [show (32#usize).val = 32 from rfl]; omega
  suffices h : field.radix25.FieldElement.to_bytes_loop3 (Array.make 4#usize [w0, w1, w2, w3])
      out 0#usize ⦃ o => ∀ k < 32, (o.val.getD k 0#u8).val =
        (w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val) / 2 ^ (8 * k) % 256 ⦄ from
    WP.spec_mono h fun o ho => leNat_of_bytes o _ hb fun k hk => ho k hk
  unfold field.radix25.FieldElement.to_bytes_loop3
  apply loop.spec_decr_nat (fun (x : Array Std.U8 32#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ ∀ k < x.2.val, (x.1.val.getD k 0#u8).val =
      (w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val) / 2 ^ (8 * k) % 256)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold field.radix25.FieldElement.to_bytes_loop3.body
    rw [show field.FIELD_BYTES = 32#usize by unfold field.FIELD_BYTES; rfl]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step as ⟨q, hq⟩
      step with index_getD (Array.make 4#usize [w0, w1, w2, w3]) q 0#u64 (by simp; omega)
        as ⟨w, hw⟩
      step as ⟨r, hr⟩
      step with octet_spec25 w r (by omega) as ⟨b, hb⟩
      step as ⟨out', ho⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      refine fill_step out out' i i' b 0#u8 (fun k v => v.val = (w0.val + 2 ^ 64 * w1.val +
        2 ^ 128 * w2.val + 2 ^ 192 * w3.val) / 2 ^ (8 * k) % 256) (by simpa using hi32) ho hi' hinv ?_
      rw [← byte_of_words _ _ _ _ _ hi32, hb, hr, hw, hq]; rfl
    · simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by scalar_tac)
  · exact ⟨by simp, fun k hk => absurd hk (by simp)⟩

/-! ## The words of ten limbs -/

theorem cast64_val (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans (u32_lt x) (by simp))

/-- Digits below their widths, packed into four 64-bit words at their bit offsets. -/
theorem words_digits (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
    (b0 : d0 < 2 ^ 26) (b1 : d1 < 2 ^ 25) (b2 : d2 < 2 ^ 26) (b3 : d3 < 2 ^ 25) (b4 : d4 < 2 ^ 26)
    (b5 : d5 < 2 ^ 25) (b6 : d6 < 2 ^ 26) (b7 : d7 < 2 ^ 25) (b8 : d8 < 2 ^ 26) (b9 : d9 < 2 ^ 25) :
    ((d0 ||| (d1 <<< 26) % 2 ^ 64) ||| (d2 <<< 51) % 2 ^ 64) +
      2 ^ 64 * ((d2 / 2 ^ 13 ||| (d3 <<< 13) % 2 ^ 64) ||| (d4 <<< 38) % 2 ^ 64) +
      2 ^ 128 * ((d5 ||| (d6 <<< 25) % 2 ^ 64) ||| (d7 <<< 51) % 2 ^ 64) +
      2 ^ 192 * ((d7 / 2 ^ 13 ||| (d8 <<< 12) % 2 ^ 64) ||| (d9 <<< 38) % 2 ^ 64) =
    d0 + 2 ^ 26 * d1 + 2 ^ 51 * d2 + 2 ^ 77 * d3 + 2 ^ 102 * d4 + 2 ^ 128 * d5 + 2 ^ 153 * d6 +
      2 ^ 179 * d7 + 2 ^ 204 * d8 + 2 ^ 230 * d9 := by
  have e0 : d0 ||| (d1 <<< 26) % 2 ^ 64 = d0 + d1 * 2 ^ 26 := by
    rw [or_shl _ _ 26 (by norm_num) b0, Nat.mod_eq_of_lt (by omega)]
  have e1 : d2 / 2 ^ 13 ||| (d3 <<< 13) % 2 ^ 64 = d2 / 2 ^ 13 + d3 * 2 ^ 13 := by
    rw [or_shl _ _ 13 (by norm_num) (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : d5 ||| (d6 <<< 25) % 2 ^ 64 = d5 + d6 * 2 ^ 25 := by
    rw [or_shl _ _ 25 (by norm_num) b5, Nat.mod_eq_of_lt (by omega)]
  have e3 : d7 / 2 ^ 13 ||| (d8 <<< 12) % 2 ^ 64 = d7 / 2 ^ 13 + d8 * 2 ^ 12 := by
    rw [or_shl _ _ 12 (by norm_num) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e0, e1, e2, e3, or_shl _ _ 51 (by norm_num) (by omega), or_shl _ _ 38 (by norm_num) (by omega),
    or_shl _ _ 51 (by norm_num) (by omega), or_shl _ _ 38 (by norm_num) (by omega)]
  clear e0 e1 e2 e3
  omega

/-- `to_bytes`: the canonical value, as 32 little-endian octets. -/
theorem fe_to_bytes_spec {a : field.FieldElement} {x : F} (h : Elem a x) :
    field.radix25.FieldElement.to_bytes a ⦃ b => leNat b = x.val ⦄ := by
  obtain ⟨hc, hr⟩ := h
  have hm26 : (67108863#u32).val = 2 ^ 26 - 1 := rfl
  have hm25 : (33554431#u32).val = 2 ^ 25 - 1 := rfl
  unfold field.radix25.FieldElement.to_bytes
  step with to_bytes_loop0_spec a hc as ⟨h, c, hc1, hv0, g0, hlo⟩
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, rfl⟩ := arr10_cases h
  have g1 : l1.val < 2 ^ 25 := hlo 1 (by norm_num) (by norm_num)
  have g2 : l2.val < 2 ^ 26 := hlo 2 (by norm_num) (by norm_num)
  have g3 : l3.val < 2 ^ 25 := hlo 3 (by norm_num) (by norm_num)
  have g4 : l4.val < 2 ^ 26 := hlo 4 (by norm_num) (by norm_num)
  have g5 : l5.val < 2 ^ 25 := hlo 5 (by norm_num) (by norm_num)
  have g6 : l6.val < 2 ^ 26 := hlo 6 (by norm_num) (by norm_num)
  have g7 : l7.val < 2 ^ 25 := hlo 7 (by norm_num) (by norm_num)
  have g8 : l8.val < 2 ^ 26 := hlo 8 (by norm_num) (by norm_num)
  have g9 : l9.val < 2 ^ 25 := hlo 9 (by norm_num) (by norm_num)
  clear hlo
  change l0.val < 2 ^ 26 + 19 at g0
  rw [digits_limb] at hv0
  simp only [index_make10_0, bind_ok]
  step as ⟨i1, h1⟩
  simp only [index_make10_1, bind_ok]
  step as ⟨n1, k1⟩
  simp only [update_make10_1, index_make10_0, bind_ok]
  step with mask26_spec as ⟨m, hm⟩
  subst hm
  simp only [lift, update_make10_0, index_make10_0, bind_ok]
  have k0 : (l0 &&& 67108863#u32).val = l0.val % 2 ^ 26 := by
    rw [UScalar.val_and, hm26, Nat.and_two_pow_sub_one_eq_mod]
  generalize (l0 &&& 67108863#u32) = n0 at k0
  have e1 : i1.val = l0.val / 2 ^ 26 := by rw [h1, Nat.shiftRight_eq_div_pow]
  have b0 : n0.val < 2 ^ 26 := by omega
  have b1 : n1.val < 2 ^ 25 + 1 := by omega
  step as ⟨i8, h8⟩
  step as ⟨q, hq⟩
  have eq0 : q.val = (n0.val + 19) / 2 ^ 26 := by rw [hq, h8, Nat.shiftRight_eq_div_pow]
  step with to_bytes_loop1_spec
    (Array.make 10#usize [n0, n1, l2, l3, l4, l5, l6, l7, l8, l9]) (by
    intro k hk
    interval_cases k <;>
      simp only [limb, Array.make_val, List.getD_cons_zero, List.getD_cons_succ] <;> omega) q (by rw [eq0]; rfl) as ⟨q1, hq1⟩
  rw [digits_limb] at hq1
  have bq : q1.val ≤ 1 := by rw [hq1]; omega
  step as ⟨i9, h9⟩
  step as ⟨i11, h11⟩
  step with to_bytes_loop2_spec
    (Array.make 10#usize [i11, n1, l2, l3, l4, l5, l6, l7, l8, l9]) (by
    intro k hk
    interval_cases k <;>
      simp only [limb, Array.make_val, List.getD_cons_zero, List.getD_cons_succ] <;> omega) as ⟨y, hvy, hy⟩
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, rfl⟩ := arr10_cases y
  have t0 : y0.val < 2 ^ 26 := hy 0 (by norm_num)
  have t1 : y1.val < 2 ^ 25 := hy 1 (by norm_num)
  have t2 : y2.val < 2 ^ 26 := hy 2 (by norm_num)
  have t3 : y3.val < 2 ^ 25 := hy 3 (by norm_num)
  have t4 : y4.val < 2 ^ 26 := hy 4 (by norm_num)
  have t5 : y5.val < 2 ^ 25 := hy 5 (by norm_num)
  have t6 : y6.val < 2 ^ 26 := hy 6 (by norm_num)
  have t7 : y7.val < 2 ^ 25 := hy 7 (by norm_num)
  have t8 : y8.val < 2 ^ 26 := hy 8 (by norm_num)
  clear hy
  rw [digits_limb, digits_limb] at hvy
  rw [limbs_eq]
  step as ⟨i12, h12⟩
  obtain rfl : i12 = 9#usize := UScalar.eq_of_val_eq (by simpa using h12)
  simp only [index_make10_9, bind_ok]
  step with mask25_spec as ⟨m, hm⟩
  subst hm
  simp only [update_make10_9, bind_ok]
  have k9 : (y9 &&& 33554431#u32).val = y9.val % 2 ^ 25 := by
    rw [UScalar.val_and, hm25, Nat.and_two_pow_sub_one_eq_mod]
  generalize (y9 &&& 33554431#u32) = z9 at k9
  simp only [index_make10_0, index_make10_1, index_make10_2, index_make10_3, index_make10_4,
    index_make10_5, index_make10_6, index_make10_7, index_make10_8, index_make10_9, bind_ok]
  step*
  apply WP.spec_mono (to_bytes_loop3_spec _ _ _ _ _)
  intro o ho
  have hR := words_digits y0.val y1.val y2.val y3.val y4.val y5.val y6.val y7.val y8.val z9.val
    t0 t1 t2 t3 t4 t5 t6 t7 t8 (by omega)
  rw [ho]
  simp only [UScalar.val_or, cast64_val, i38_post, i41_post, i43_post, i45_post, i48_post,
    i52_post, i55_post, i57_post, i59_post, i62_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
  rw [hR]
  obtain ⟨V, hV⟩ : ∃ V, V = n0.val + 2 ^ 26 * n1.val + 2 ^ 51 * l2.val + 2 ^ 77 * l3.val + 2 ^ 102 * l4.val +
      2 ^ 128 * l5.val + 2 ^ 153 * l6.val + 2 ^ 179 * l7.val + 2 ^ 204 * l8.val +
      2 ^ 230 * l9.val :=
    ⟨_, rfl⟩
  rw [← hV] at hq1
  have hV2 : V < 2 * p := by
    rw [hV]; unfold p; clear * - b0 b1 g2 g3 g4 g5 g6 g7 g8 g9; omega
  have hVa : V + 2 ^ 255 * c = digits (limb a) + 19 * c := by
    rw [← hv0, hV, k0, k1, e1]; clear * -; omega
  have hY : y0.val + 2 ^ 26 * y1.val + 2 ^ 51 * y2.val + 2 ^ 77 * y3.val + 2 ^ 102 * y4.val +
      2 ^ 128 * y5.val + 2 ^ 153 * y6.val + 2 ^ 179 * y7.val + 2 ^ 204 * y8.val +
      2 ^ 230 * z9.val = (V + 19 * q1.val) % 2 ^ 255 := by
    rw [show V + 19 * q1.val = y0.val + 2 ^ 26 * y1.val + 2 ^ 51 * y2.val + 2 ^ 77 * y3.val +
      2 ^ 102 * y4.val + 2 ^ 128 * y5.val + 2 ^ 153 * y6.val + 2 ^ 179 * y7.val +
      2 ^ 204 * y8.val + 2 ^ 230 * y9.val by rw [hvy, hV, h11, h9]; clear * -; omega, k9]
    clear * - t0 t1 t2 t3 t4 t5 t6 t7 t8
    omega
  obtain ⟨hVR, hRp⟩ := canon V q1.val _ hV2 hq1 hY
  have hfold : (digits (limb a) : F) = V := (cast_fold _ _ c hVa).symm
  unfold Repr val25 at hr
  rw [← hr, hfold, ZMod.val_natCast, hVR, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRp]

end ecc_25519.wasm32
