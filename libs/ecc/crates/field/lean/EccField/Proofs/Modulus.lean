/-
`src/modulus.rs`: `Modulus::new` returns normally for every odd modulus `p ≥ 3` of `1` to `64`
limbs that fills its top limb, and its constants are the ones Montgomery arithmetic needs
(`Valid`): `-p^-1 mod 2^64`, `R mod p`, `R^2 mod p` and `p - 2`.
-/
import EccField.Proofs.Mont

open Aeneas Aeneas.Std Result

namespace ecc_field

/-- The value of the first `n` signed 62-bit limbs. -/
def sv (l : List Std.I64) (n : Nat) : Int :=
  ∑ j ∈ Finset.range n, (l.getD j 0#i64).val * 2^(62 * j)

/-- An `L`-limb signed 62-bit value: five limbs for the four-word safegcd, seven for the
six-word one. -/
def sval {L : Std.Usize} (l : Array Std.I64 L) : Int := sv l.val L.val

/-- Non-negative 62-bit limbs and a top limb below `2^(2 (L - 1))`: a value below
`2^(64 (L - 1))`, so below `2^256` in five limbs and `2^384` in seven. -/
def Canonical62 {L : Std.Usize} (a : Array Std.I64 L) : Prop :=
  (∀ k < L.val - 1, 0 ≤ (a.val.getD k 0#i64).val ∧ (a.val.getD k 0#i64).val < 2^62) ∧
    0 ≤ (a.val.getD (L.val - 1) 0#i64).val ∧
    (a.val.getD (L.val - 1) 0#i64).val < 2^(2 * (L.val - 1))

/-- safegcd's constants for the odd modulus `P`: `P` in canonical signed 62-bit limbs and
`P^-1 mod 2^62`. -/
def SafegcdFor {L : Std.Usize} (sg : safegcd.SignedModulus L) (P : Nat) : Prop :=
  sval sg.limbs = P ∧ P * sg.inv62.val % 2^62 = 1 ∧ Canonical62 sg.limbs

/-- A modulus with correct Montgomery constants: what every field operation's proof assumes of
`FieldParams::MODULUS`, and of a run-time modulus from `Modulus::new_public`, which allows up to
`MAX_PUBLIC_LIMBS = 128` limbs. -/
structure Valid {N : Std.Usize} (m : modulus.Modulus N) : Prop where
  hN : 0 < N.val
  hN128 : N.val ≤ 128
  hp3 : 3 ≤ val m.p
  hodd : val m.p % 2 = 1
  hinv : NegInv (val m.p) m.inv
  hone : val m.one = R N % val m.p
  hr2 : val m.r2 = R N * R N % val m.p
  hpm2 : val m.p_minus_2 = val m.p - 2
  hsg : N.val ≤ 4 → SafegcdFor m.safegcd (val m.p)

/-! ## `-p0^-1 mod 2^64` by Newton's iteration -/

theorem newton_steps_eq : modulus.NEWTON_STEPS = 5#u32 := by unfold modulus.NEWTON_STEPS; rfl

theorem zmod_word_cast (a : Nat) : ((a % 2^64 : Nat) : ZMod (2^64)) = a := ZMod.natCast_mod a _

theorem zmod_word_sub (x : Nat) (hx : x < 2^64) :
    ((2^64 - x : Nat) : ZMod (2^64)) = -(x : ZMod (2^64)) := by
  rw [Nat.cast_sub hx.le]
  have : ((2^64 : Nat) : ZMod (2^64)) = 0 := ZMod.natCast_self _
  rw [this, zero_sub]

/-- Each step `x ← x (2 - p0 x)` squares the error `p0 x - 1`, modulo `2^64`. -/
theorem neg_inverse_word_loop_spec (p0 x : Std.U64) (step : Std.U32) (hs : step.val ≤ 5)
    (hx : ∃ t : ZMod (2^64), (p0.val : ZMod (2^64)) * (x.val : ZMod (2^64)) = 1 + 2^(3 * 2^step.val) * t) :
    modulus.neg_inverse_word_loop p0 x step ⦃ r =>
      ∃ t : ZMod (2^64), (p0.val : ZMod (2^64)) * (r.val : ZMod (2^64)) = 1 + 2^(3 * 2^5) * t ⦄ := by
  unfold modulus.neg_inverse_word_loop
  apply loop.spec_decr_nat (fun (y : Std.U64 × Std.U32) => 5 - y.2.val)
    (fun y => y.2.val ≤ 5 ∧
      ∃ t : ZMod (2^64), (p0.val : ZMod (2^64)) * (y.1.val : ZMod (2^64)) = 1 + 2^(3 * 2^y.2.val) * t)
  · rintro ⟨x, step⟩ ⟨hs, t, ht⟩
    simp only at hs ht ⊢
    unfold modulus.neg_inverse_word_loop.body
    rw [newton_steps_eq]
    split
    · rename_i hlt
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨x1, hx1⟩
      step as ⟨step1, hstep1⟩
      refine ⟨by scalar_tac, ⟨-t^2, ?_⟩, by scalar_tac⟩
      have hi' : (i.val : ZMod (2^64)) = p0.val * x.val := by
        rw [hi, wrapping_mul_val, zmod_word_cast]; push_cast; ring
      have hi1' : (i1.val : ZMod (2^64)) = 2 - i.val := by
        rw [hi1, core.num.U64.wrapping_sub_val_eq, u64_size, zmod_word_cast, Nat.cast_add,
          zmod_word_sub _ (u64_lt i)]
        simp; ring
      have hx1' : (x1.val : ZMod (2^64)) = x.val * i1.val := by
        rw [hx1, wrapping_mul_val, zmod_word_cast]; push_cast; ring
      have hexp : (2 : ZMod (2^64))^(3 * 2^(step.val + 1))
          = ((2 : ZMod (2^64))^(3 * 2^step.val))^2 := by
        rw [← pow_mul]; congr 1; ring
      rw [hx1', hi1', hi', hstep1, hexp]
      have e : (p0.val : ZMod (2^64)) * (x.val : ZMod (2^64)) - 1 = 2^(3 * 2^step.val) * t := by
        rw [ht]; ring
      linear_combination (-1 : ZMod (2^64)) * (((p0.val : ZMod (2^64)) * (x.val : ZMod (2^64)) - 1) +
        2^(3 * 2^step.val) * t) * e
    · have : step.val = 5 := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact ⟨t, ht⟩
  · obtain ⟨t, ht⟩ := hx
    exact ⟨hs, t, ht⟩

theorem odd_square (a : Nat) (ha : a % 2 = 1) : a * a % 8 = 1 := by
  have h := Nat.mod_lt a (by norm_num : 8 > 0)
  rw [Nat.mul_mod]
  have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [h]

theorem word_zero : ((2 : ZMod (2^64)))^(3 * 2^5) = 0 := by
  rw [show 3 * 2^5 = 64 + 32 by norm_num, pow_add]
  have : ((2 : ZMod (2^64)))^64 = 0 := by exact_mod_cast ZMod.natCast_self (2^64)
  rw [this, zero_mul]

/-- `neg_inverse_word`: `-p0^-1 mod 2^64` for odd `p0`, without failing its check. -/
@[step] theorem neg_inverse_word_spec (p0 : Std.U64) (hodd : p0.val % 2 = 1) :
    modulus.neg_inverse_word p0 ⦃ inv => (p0.val * inv.val + 1) % 2^64 = 0 ⦄ := by
  unfold modulus.neg_inverse_word
  have h8 := odd_square p0.val hodd
  obtain ⟨q, hq⟩ : ∃ q, p0.val * p0.val = 1 + 8 * q := ⟨p0.val * p0.val / 8, by omega⟩
  step with neg_inverse_word_loop_spec p0 p0 0#u32 (by simp)
    ⟨(q : ZMod (2^64)), by
      rw [show (0#u32).val = 0 from rfl, pow_zero, mul_one, ← Nat.cast_mul, hq]
      push_cast; norm_num⟩ as ⟨x, t, ht⟩
  rw [word_zero, zero_mul, add_zero] at ht
  have hone : (core.num.U64.wrapping_mul p0 x).val = 1 := by
    rw [wrapping_mul_val]
    have := (ZMod.natCast_eq_natCast_iff' (p0.val * x.val) 1 (2^64)).mp (by push_cast; exact ht)
    simpa using this
  step as ⟨i, hi⟩
  have hi1 : i = 1#u64 := u64_ext (by rw [hi, hone]; rfl)
  step
  step as ⟨inv, hinv⟩
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hinv, zmod_word_cast, zmod_word_sub _ (u64_lt x)]
  linear_combination (-1 : ZMod (2^64)) * ht

/-! ## safegcd's constants: `p0^-1 mod 2^62` and the limb conversions -/

/-- safegcd's own Newton loop, with a signed step counter: the same error squaring. -/
theorem inverse_word_loop_spec (p0 x : Std.U64) (step : Std.I32)
    (hs0 : 0 ≤ step.val) (hs : step.val ≤ 5)
    (hx : ∃ t : ZMod (2^64), (p0.val : ZMod (2^64)) * (x.val : ZMod (2^64))
      = 1 + 2^(3 * 2^step.val.toNat) * t) :
    safegcd.inverse_mod_2_62_loop p0 x step ⦃ r => ∃ t : ZMod (2^64),
      (p0.val : ZMod (2^64)) * (r.val : ZMod (2^64)) = 1 + 2^(3 * 2^5) * t ⦄ := by
  unfold safegcd.inverse_mod_2_62_loop
  apply loop.spec_decr_nat (fun (y : Std.U64 × Std.I32) => (5 - y.2.val).toNat)
    (fun y => 0 ≤ y.2.val ∧ y.2.val ≤ 5 ∧ ∃ t : ZMod (2^64),
      (p0.val : ZMod (2^64)) * (y.1.val : ZMod (2^64))
        = 1 + 2^(3 * 2^y.2.val.toNat) * t)
  · rintro ⟨x, step⟩ ⟨hs0, hs, t, ht⟩
    simp only at hs0 hs ht ⊢
    unfold safegcd.inverse_mod_2_62_loop.body
    split
    · rename_i hlt
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨x1, hx1⟩
      step as ⟨step1, hstep1⟩
      have hlt' : step.val < 5 := by scalar_tac
      refine ⟨by omega, by omega, ⟨-t^2, ?_⟩, by omega⟩
      have hi' : (i.val : ZMod (2^64)) = p0.val * x.val := by
        rw [hi, wrapping_mul_val, zmod_word_cast]; push_cast; ring
      have hi1' : (i1.val : ZMod (2^64)) = 2 - i.val := by
        rw [hi1, core.num.U64.wrapping_sub_val_eq, u64_size, zmod_word_cast, Nat.cast_add,
          zmod_word_sub _ (u64_lt i)]
        simp; ring
      have hx1' : (x1.val : ZMod (2^64)) = x.val * i1.val := by
        rw [hx1, wrapping_mul_val, zmod_word_cast]; push_cast; ring
      have hexp : (2 : ZMod (2^64))^(3 * 2^step1.val.toNat)
          = ((2 : ZMod (2^64))^(3 * 2^step.val.toNat))^2 := by
        rw [← pow_mul, hstep1, show (step.val + 1).toNat = step.val.toNat + 1 by omega]
        congr 1; ring
      rw [hx1', hi1', hi', hexp]
      have e : (p0.val : ZMod (2^64)) * (x.val : ZMod (2^64)) - 1
          = 2^(3 * 2^step.val.toNat) * t := by
        rw [ht]; ring
      linear_combination (-1 : ZMod (2^64)) *
        ((p0.val : ZMod (2^64)) * (x.val : ZMod (2^64)) - 1 +
          2^(3 * 2^step.val.toNat) * t) * e
    · have : step.val.toNat = 5 := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact ⟨t, ht⟩
  · obtain ⟨t, ht⟩ := hx
    exact ⟨hs0, hs, t, ht⟩

theorem m62_eq : safegcd.M62 = ok (UScalar.ofNat 4611686018427387903) := by
  unfold safegcd.M62; rfl

theorem hcast_small (x : Std.U64) (hx : x.val < 2^63) :
    (UScalar.hcast .I64 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  simp only [Int.bmod]
  split <;> omega

/-- Bits `r` and up of `lo` joined below `hi` shifted up by `s = 64 - r`, masked to 62 bits. -/
theorem join_limb (lo hi r s : Nat) (hlo : lo < 2^64) (hrs : r + s = 64)
    (hs : s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 10) :
    ((lo >>> r) ||| (hi <<< s % 2^64)) &&& (2^62 - 1) = (lo / 2^r + 2^s * hi) % 2^62 := by
  have ha : hi <<< s % 2^64 = 2^s * (hi % 2^r) := by
    rw [Nat.shiftLeft_eq, mul_comm, ← hrs, pow_add, mul_comm (2^r), Nat.mul_mod_mul_left]
  have hb : lo >>> r < 2^s := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm, hrs]
    exact hlo
  rw [ha, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hb, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  obtain rfl : r = 64 - s := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega

theorem sval_five (a : Array Std.I64 5#usize) :
    sval a = (a.val.getD 0 0#i64).val + 2^62 * (a.val.getD 1 0#i64).val
      + 2^124 * (a.val.getD 2 0#i64).val + 2^186 * (a.val.getD 3 0#i64).val
      + 2^248 * (a.val.getD 4 0#i64).val := by
  simp [sval, sv, Finset.sum_range_succ]; ring

set_option exponentiation.threshold 400 in
theorem sval_seven (a : Array Std.I64 7#usize) :
    sval a = (a.val.getD 0 0#i64).val + 2^62 * (a.val.getD 1 0#i64).val
      + 2^124 * (a.val.getD 2 0#i64).val + 2^186 * (a.val.getD 3 0#i64).val
      + 2^248 * (a.val.getD 4 0#i64).val + 2^310 * (a.val.getD 5 0#i64).val
      + 2^372 * (a.val.getD 6 0#i64).val := by
  simp [sval, sv, Finset.sum_range_succ]; ring

/-- `four_to_signed62`: the same value, in four 62-bit limbs and a top limb. -/
@[step] theorem four_to_signed62_spec (a : Array Std.U64 4#usize) :
    safegcd.four_to_signed62 a ⦃ r => sval r = val a ∧ Canonical62 r ⦄ := by
  unfold safegcd.four_to_signed62
  rw [m62_eq]
  step*
  have m : (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64).val = 2^62 - 1 := rfl
  have e0 : i.val = (a.val.getD 0 0#u64).val := by rw [i_post, getElem_eq_getD _ _ (by simp)]
  have e1 : i5.val = (a.val.getD 1 0#u64).val := by rw [i5_post, getElem_eq_getD _ _ (by simp)]
  have e2 : i11.val = (a.val.getD 2 0#u64).val := by rw [i11_post, getElem_eq_getD _ _ (by simp)]
  have e3 : i17.val = (a.val.getD 3 0#u64).val := by rw [i17_post, getElem_eq_getD _ _ (by simp)]
  have l0 : i2.val = i.val % 2^62 := by
    rw [i2_post, UScalar.val_and, m, Nat.and_two_pow_sub_one_eq_mod]
  have l1 : i8.val = (i.val / 2^62 + 2^2 * i5.val) % 2^62 := by
    rw [i8_post, UScalar.val_and, m, i7_post, UScalar.val_or, i4_post, i6_post, u64_size_eq]
    exact join_limb _ _ 62 2 (u64_lt i) rfl (by simp)
  have l2 : i14.val = (i5.val / 2^60 + 2^4 * i11.val) % 2^62 := by
    rw [i14_post, UScalar.val_and, m, i13_post, UScalar.val_or, i10_post, i12_post, u64_size_eq]
    exact join_limb _ _ 60 4 (u64_lt i5) rfl (by simp)
  have l3 : i20.val = (i11.val / 2^58 + 2^6 * i17.val) % 2^62 := by
    rw [i20_post, UScalar.val_and, m, i19_post, UScalar.val_or, i16_post, i18_post, u64_size_eq]
    exact join_limb _ _ 58 6 (u64_lt i11) rfl (by simp)
  have l4 : i22.val = i17.val / 2^56 := by rw [i22_post, Nat.shiftRight_eq_div_pow]
  have v0 : i3.val = (i2.val : Int) := by
    rw [i3_post]; exact hcast_small _ (by rw [l0]; omega)
  have v1 : i9.val = (i8.val : Int) := by
    rw [i9_post]; exact hcast_small _ (by rw [l1]; omega)
  have v2 : i15.val = (i14.val : Int) := by
    rw [i15_post]; exact hcast_small _ (by rw [l2]; omega)
  have v3 : i21.val = (i20.val : Int) := by
    rw [i21_post]; exact hcast_small _ (by rw [l3]; omega)
  have v4 : i23.val = (i22.val : Int) := by
    rw [i23_post]; exact hcast_small _ (by rw [l4]; have := u64_lt i17; omega)
  have h0 := u64_lt i; have h1 := u64_lt i5; have h2 := u64_lt i11; have h3 := u64_lt i17
  refine ⟨?_, ⟨fun k hk => ?_, ?_, ?_⟩⟩
  rotate_left
  · simp only [show (5#usize).val - 1 = 4 from rfl] at hk
    interval_cases k
    · show 0 ≤ i3.val ∧ i3.val < 2^62; rw [v0, l0]; omega
    · show 0 ≤ i9.val ∧ i9.val < 2^62; rw [v1, l1]; omega
    · show 0 ≤ i15.val ∧ i15.val < 2^62; rw [v2, l2]; omega
    · show 0 ≤ i21.val ∧ i21.val < 2^62; rw [v3, l3]; omega
  · show 0 ≤ i23.val; rw [v4]; omega
  · show i23.val < 2^8; rw [v4, l4]; omega
  rw [sval_five]
  show (i3.val + 2^62 * i9.val + 2^124 * i15.val + 2^186 * i21.val + 2^248 * i23.val : Int) = _
  rw [v0, v1, v2, v3, v4, l0, l1, l2, l3, l4, val_four a, ← e0, ← e1, ← e2, ← e3]
  push_cast
  omega

set_option exponentiation.threshold 400 in
set_option maxHeartbeats 1000000 in
/-- `six_to_signed62`: the same value, in six 62-bit limbs and a top limb. -/
@[step] theorem six_to_signed62_spec (a : Array Std.U64 6#usize) :
    safegcd.six_to_signed62 a ⦃ r => sval r = val a ∧ Canonical62 r ⦄ := by
  unfold safegcd.six_to_signed62
  rw [m62_eq]
  step*
  have m : (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64).val = 2^62 - 1 := rfl
  have e0 : i.val = (a.val.getD 0 0#u64).val := by rw [i_post, getElem_eq_getD _ _ (by simp)]
  have e1 : i5.val = (a.val.getD 1 0#u64).val := by rw [i5_post, getElem_eq_getD _ _ (by simp)]
  have e2 : i11.val = (a.val.getD 2 0#u64).val := by rw [i11_post, getElem_eq_getD _ _ (by simp)]
  have e3 : i17.val = (a.val.getD 3 0#u64).val := by rw [i17_post, getElem_eq_getD _ _ (by simp)]
  have e4 : i23.val = (a.val.getD 4 0#u64).val := by rw [i23_post, getElem_eq_getD _ _ (by simp)]
  have e5 : i29.val = (a.val.getD 5 0#u64).val := by rw [i29_post, getElem_eq_getD _ _ (by simp)]
  have l0 : i2.val = i.val % 2^62 := by
    rw [i2_post, UScalar.val_and, m, Nat.and_two_pow_sub_one_eq_mod]
  have l1 : i8.val = (i.val / 2^62 + 2^2 * i5.val) % 2^62 := by
    rw [i8_post, UScalar.val_and, m, i7_post, UScalar.val_or, i4_post, i6_post, u64_size_eq]
    exact join_limb _ _ 62 2 (u64_lt i) rfl (by simp)
  have l2 : i14.val = (i5.val / 2^60 + 2^4 * i11.val) % 2^62 := by
    rw [i14_post, UScalar.val_and, m, i13_post, UScalar.val_or, i10_post, i12_post, u64_size_eq]
    exact join_limb _ _ 60 4 (u64_lt i5) rfl (by simp)
  have l3 : i20.val = (i11.val / 2^58 + 2^6 * i17.val) % 2^62 := by
    rw [i20_post, UScalar.val_and, m, i19_post, UScalar.val_or, i16_post, i18_post, u64_size_eq]
    exact join_limb _ _ 58 6 (u64_lt i11) rfl (by simp)
  have l4 : i26.val = (i17.val / 2^56 + 2^8 * i23.val) % 2^62 := by
    rw [i26_post, UScalar.val_and, m, i25_post, UScalar.val_or, i22_post, i24_post, u64_size_eq]
    exact join_limb _ _ 56 8 (u64_lt i17) rfl (by simp)
  have l5 : i32.val = (i23.val / 2^54 + 2^10 * i29.val) % 2^62 := by
    rw [i32_post, UScalar.val_and, m, i31_post, UScalar.val_or, i28_post, i30_post, u64_size_eq]
    exact join_limb _ _ 54 10 (u64_lt i23) rfl (by simp)
  have l6 : i34.val = i29.val / 2^52 := by rw [i34_post, Nat.shiftRight_eq_div_pow]
  have v0 : i3.val = (i2.val : Int) := by
    rw [i3_post]; exact hcast_small _ (by rw [l0]; omega)
  have v1 : i9.val = (i8.val : Int) := by
    rw [i9_post]; exact hcast_small _ (by rw [l1]; omega)
  have v2 : i15.val = (i14.val : Int) := by
    rw [i15_post]; exact hcast_small _ (by rw [l2]; omega)
  have v3 : i21.val = (i20.val : Int) := by
    rw [i21_post]; exact hcast_small _ (by rw [l3]; omega)
  have v4 : i27.val = (i26.val : Int) := by
    rw [i27_post]; exact hcast_small _ (by rw [l4]; omega)
  have v5 : i33.val = (i32.val : Int) := by
    rw [i33_post]; exact hcast_small _ (by rw [l5]; omega)
  have v6 : i35.val = (i34.val : Int) := by
    rw [i35_post]; exact hcast_small _ (by rw [l6]; have := u64_lt i29; omega)
  have h0 := u64_lt i; have h1 := u64_lt i5; have h2 := u64_lt i11
  have h3 := u64_lt i17; have h4 := u64_lt i23; have h5 := u64_lt i29
  refine ⟨?_, ⟨fun k hk => ?_, ?_, ?_⟩⟩
  rotate_left
  · simp only [show (7#usize).val - 1 = 6 from rfl] at hk
    interval_cases k
    · show 0 ≤ i3.val ∧ i3.val < 2^62; rw [v0, l0]; omega
    · show 0 ≤ i9.val ∧ i9.val < 2^62; rw [v1, l1]; omega
    · show 0 ≤ i15.val ∧ i15.val < 2^62; rw [v2, l2]; omega
    · show 0 ≤ i21.val ∧ i21.val < 2^62; rw [v3, l3]; omega
    · show 0 ≤ i27.val ∧ i27.val < 2^62; rw [v4, l4]; omega
    · show 0 ≤ i33.val ∧ i33.val < 2^62; rw [v5, l5]; omega
  · show 0 ≤ i35.val; rw [v6]; omega
  · show i35.val < 2^12; rw [v6, l6]; omega
  rw [sval_seven]
  show (i3.val + 2^62 * i9.val + 2^124 * i15.val + 2^186 * i21.val + 2^248 * i27.val
    + 2^310 * i33.val + 2^372 * i35.val : Int) = _
  rw [v0, v1, v2, v3, v4, v5, v6, l0, l1, l2, l3, l4, l5, l6, val_six a, ← e0, ← e1, ← e2, ← e3,
    ← e4, ← e5]
  have d1 : (i.val / 2^62 + 2^2 * i5.val) % 2^62 = i.val / 2^62 + 2^2 * (i5.val % 2^60) := by omega
  have d2 : (i5.val / 2^60 + 2^4 * i11.val) % 2^62 = i5.val / 2^60 + 2^4 * (i11.val % 2^58) := by omega
  have d3 : (i11.val / 2^58 + 2^6 * i17.val) % 2^62 = i11.val / 2^58 + 2^6 * (i17.val % 2^56) := by omega
  have d4 : (i17.val / 2^56 + 2^8 * i23.val) % 2^62 = i17.val / 2^56 + 2^8 * (i23.val % 2^54) := by omega
  have d5 : (i23.val / 2^54 + 2^10 * i29.val) % 2^62 = i23.val / 2^54 + 2^10 * (i29.val % 2^52) := by omega
  rw [d1, d2, d3, d4, d5]
  have s0 := Nat.div_add_mod i.val (2^62)
  have s1 := Nat.div_add_mod i5.val (2^60)
  have s2 := Nat.div_add_mod i11.val (2^58)
  have s3 := Nat.div_add_mod i17.val (2^56)
  have s4 := Nat.div_add_mod i23.val (2^54)
  have s5 := Nat.div_add_mod i29.val (2^52)
  generalize i.val / 2^62 = a0, i.val % 2^62 = b0 at s0 ⊢
  generalize i5.val / 2^60 = a1, i5.val % 2^60 = b1 at s1 ⊢
  generalize i11.val / 2^58 = a2, i11.val % 2^58 = b2 at s2 ⊢
  generalize i17.val / 2^56 = a3, i17.val % 2^56 = b3 at s3 ⊢
  generalize i23.val / 2^54 = a4, i23.val % 2^54 = b4 at s4 ⊢
  generalize i29.val / 2^52 = a5, i29.val % 2^52 = b5 at s5 ⊢
  rw [← s0, ← s1, ← s2, ← s3, ← s4, ← s5]
  push_cast
  ring

theorem getD_repeat_zero {N : Std.Usize} (k : Nat) :
    (Array.repeat N 0#u64).val.getD k 0#u64 = 0#u64 := by
  rw [List.getD_eq_getElem?_getD, Array.repeat_val, List.getElem?_replicate]
  split <;> rfl

theorem getD_past {N : Std.Usize} (a : Array Std.U64 N) (k : Nat) (hk : N.val ≤ k) :
    a.val.getD k 0#u64 = 0#u64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

/-- `low_words`: the low `W` limbs, zero past the value's own. -/
@[step] theorem low_words_spec {N : Std.Usize} (W : Std.Usize) (value : Array Std.U64 N) :
    modulus.low_words W value ⦃ out =>
      ∀ k < W.val, out.val.getD k 0#u64 = value.val.getD k 0#u64 ⦄ := by
  unfold modulus.low_words modulus.low_words_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 W × Std.Usize) => W.val - y.2.val)
    (fun y => y.2.val ≤ W.val ∧ y.2.val ≤ N.val ∧ ∀ k < W.val,
      y.1.val.getD k 0#u64 = if k < y.2.val then value.val.getD k 0#u64 else 0#u64)
  · rintro ⟨out, i⟩ ⟨hiW, hiN, hout⟩
    simp only at hiW hiN hout ⊢
    unfold modulus.low_words_loop.body
    split
    · split
      · step as ⟨v, hv⟩
        step as ⟨out1, hout1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro k hk
        rw [hout1, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, hi1]
        by_cases hki : k = i.val
        · subst hki
          have hlen := out.property
          rw [ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some, ite_eq_left (by omega), hv,
            getElem_eq_getD _ _ (by simp; scalar_tac)]
        · rw [ite_eq_right (Ne.symm hki), ← List.getD_eq_getElem?_getD, hout k hk]
          by_cases hk' : k < i.val
          · rw [ite_eq_left hk', ite_eq_left (by omega)]
          · rw [ite_eq_right hk', ite_eq_right (by omega)]
      · rw [WP.spec_ok]
        intro k hk
        rw [hout k hk, ite_eq_left (by scalar_tac)]
    · rw [WP.spec_ok]
      intro k hk
      rw [hout k hk]
      split
      · rfl
      · rw [getD_past value k (by scalar_tac)]
  · refine ⟨by simp, by simp, fun k _ => ?_⟩
    rw [ite_eq_right (by simp), getD_repeat_zero]

theorem limbSum_past {N : Std.Usize} (a : Array Std.U64 N) (j : Nat) :
    limbSum a.val (N.val + j) = val a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, limbSum_succ, ih, getD_past a _ (by omega)]; simp

/-- The first `n` limbs are the value modulo `2^(64 n)`. -/
theorem limbSum_add_mod (l : List Std.U64) (n j : Nat) :
    limbSum l (n + j) % 2^(64*n) = limbSum l n := by
  induction j with
  | zero => exact Nat.mod_eq_of_lt (limbSum_lt l n)
  | succ j ih =>
    rw [← add_assoc, limbSum_succ, show 64 * (n + j) = 64 * n + 64 * j by ring, pow_add,
      ← mul_assoc, mul_comm _ (2^(64*n)), mul_assoc, Nat.add_mul_mod_self_left, ih]

/-- `low_words` keeps a value that fits in `W` limbs. -/
theorem low_words_val {N W : Std.Usize} (value : Array Std.U64 N) (lo : Array Std.U64 W)
    (h : ∀ k < W.val, lo.val.getD k 0#u64 = value.val.getD k 0#u64)
    (hfit : val value < 2^(64 * W.val)) : val lo = val value := by
  have hc : val lo = limbSum value.val W.val := limbSum_congr _ _ _ h
  rw [hc]
  rcases le_total N.val W.val with hle | hle
  · rw [← limbSum_past value (W.val - N.val), Nat.add_sub_cancel' hle]
  · have := limbSum_add_mod value.val W.val (N.val - W.val)
    rw [Nat.add_sub_cancel' hle] at this
    rw [← this]
    exact Nat.mod_eq_of_lt hfit

theorem or_shift (lo hi s : Nat) (hs : s ≤ 64) (hlo : lo < 2^s) :
    lo ||| (hi <<< s % 2^64) = lo + 2^s * (hi % 2^(64 - s)) := by
  have ha : hi <<< s % 2^64 = 2^s * (hi % 2^(64 - s)) := by
    rw [Nat.shiftLeft_eq, mul_comm,
      show (2 : Nat)^64 = 2^s * 2^(64 - s) by rw [← pow_add]; congr 1; omega,
      Nat.mul_mod_mul_left]
  rw [ha, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlo]
  ring

theorem hcast_nonneg (x : Std.I64) (hx : 0 ≤ x.val) :
    ((IScalar.hcast .U64 x).val : Int) = x.val := by
  rw [IScalar.hcast_val_eq, show UScalarTy.U64.numBits = 64 from rfl]
  have := x.hBounds
  simp only [IScalarTy.I64_numBits_eq] at this
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.emod_eq_of_lt hx (by omega)]

/-- `four_from_signed62`: a canonical value back in four 64-bit limbs. -/
@[step] theorem four_from_signed62_spec (a : Array Std.I64 5#usize) (ha : Canonical62 a) :
    safegcd.four_from_signed62 a ⦃ r => (val r : Int) = sval a ⦄ := by
  unfold safegcd.four_from_signed62
  obtain ⟨hlow, h4lo, h4hi⟩ := ha
  simp only [show (5#usize).val - 1 = 4 from rfl] at hlow h4lo h4hi
  step*
  have g : ∀ (k : Nat) (hk : k < 5), (a.val[k]'(by simp; omega)) = a.val.getD k 0#i64 :=
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  have c0 : (i1.val : Int) = (a.val.getD 0 0#i64).val := by
    rw [i1_post, i_post, g 0 (by norm_num)]; exact hcast_nonneg _ (hlow 0 (by norm_num)).1
  have c1 : (i3.val : Int) = (a.val.getD 1 0#i64).val := by
    rw [i3_post, i2_post, g 1 (by norm_num)]; exact hcast_nonneg _ (hlow 1 (by norm_num)).1
  have c2 : (i5.val : Int) = (a.val.getD 2 0#i64).val := by
    rw [i5_post, i4_post, g 2 (by norm_num)]; exact hcast_nonneg _ (hlow 2 (by norm_num)).1
  have c3 : (i7.val : Int) = (a.val.getD 3 0#i64).val := by
    rw [i7_post, i6_post, g 3 (by norm_num)]; exact hcast_nonneg _ (hlow 3 (by norm_num)).1
  have c4 : (i9.val : Int) = (a.val.getD 4 0#i64).val := by
    rw [i9_post, i8_post, g 4 (by norm_num)]; exact hcast_nonneg _ h4lo
  have b0 : i1.val < 2^62 := by have := (hlow 0 (by norm_num)).2; omega
  have b1 : i3.val < 2^62 := by have := (hlow 1 (by norm_num)).2; omega
  have b2 : i5.val < 2^62 := by have := (hlow 2 (by norm_num)).2; omega
  have b3 : i7.val < 2^62 := by have := (hlow 3 (by norm_num)).2; omega
  have b4 : i9.val < 2^8 := by omega
  have q0 : a0 = i1 := by rw [a0_post]; rfl
  have q1 : a1 = i3 := by rw [a1_post]; rfl
  have q2 : a2 = i5 := by rw [a2_post]; rfl
  have q3 : a3 = i7 := by rw [a3_post]; rfl
  have q4 : a4 = i9 := by rw [a4_post]; rfl
  subst q0 q1 q2 q3 q4
  have l0 : i11.val = a0.val + 2^62 * (a1.val % 2^2) := by
    rw [i11_post, UScalar.val_or, i10_post, u64_size_eq]; exact or_shift _ _ 62 (by norm_num) b0
  have l1 : i14.val = a1.val / 2^2 + 2^60 * (a2.val % 2^4) := by
    rw [i14_post, UScalar.val_or, i12_post, i13_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 60 (by norm_num) (by omega)
  have l2 : i17.val = a2.val / 2^4 + 2^58 * (a3.val % 2^6) := by
    rw [i17_post, UScalar.val_or, i15_post, i16_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 58 (by norm_num) (by omega)
  have l3 : i20.val = a3.val / 2^6 + 2^56 * (a4.val % 2^8) := by
    rw [i20_post, UScalar.val_or, i18_post, i19_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 56 (by norm_num) (by omega)
  rw [val_make4, l0, l1, l2, l3, sval_five, ← c0, ← c1, ← c2, ← c3, ← c4]
  push_cast
  omega

set_option exponentiation.threshold 400 in
set_option maxHeartbeats 1000000 in
/-- `six_from_signed62`: a canonical value back in six 64-bit limbs. -/
@[step] theorem six_from_signed62_spec (a : Array Std.I64 7#usize) (ha : Canonical62 a) :
    safegcd.six_from_signed62 a ⦃ r => (val r : Int) = sval a ⦄ := by
  unfold safegcd.six_from_signed62
  obtain ⟨hlow, h6lo, h6hi⟩ := ha
  simp only [show (7#usize).val - 1 = 6 from rfl] at hlow h6lo h6hi
  step*
  have g : ∀ (k : Nat) (hk : k < 7), (a.val[k]'(by simp; omega)) = a.val.getD k 0#i64 :=
    fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  have c0 : (i1.val : Int) = (a.val.getD 0 0#i64).val := by
    rw [i1_post, i_post, g 0 (by norm_num)]; exact hcast_nonneg _ (hlow 0 (by norm_num)).1
  have c1 : (i3.val : Int) = (a.val.getD 1 0#i64).val := by
    rw [i3_post, i2_post, g 1 (by norm_num)]; exact hcast_nonneg _ (hlow 1 (by norm_num)).1
  have c2 : (i5.val : Int) = (a.val.getD 2 0#i64).val := by
    rw [i5_post, i4_post, g 2 (by norm_num)]; exact hcast_nonneg _ (hlow 2 (by norm_num)).1
  have c3 : (i7.val : Int) = (a.val.getD 3 0#i64).val := by
    rw [i7_post, i6_post, g 3 (by norm_num)]; exact hcast_nonneg _ (hlow 3 (by norm_num)).1
  have c4 : (i9.val : Int) = (a.val.getD 4 0#i64).val := by
    rw [i9_post, i8_post, g 4 (by norm_num)]; exact hcast_nonneg _ (hlow 4 (by norm_num)).1
  have c5 : (i11.val : Int) = (a.val.getD 5 0#i64).val := by
    rw [i11_post, i10_post, g 5 (by norm_num)]; exact hcast_nonneg _ (hlow 5 (by norm_num)).1
  have c6 : (i13.val : Int) = (a.val.getD 6 0#i64).val := by
    rw [i13_post, i12_post, g 6 (by norm_num)]; exact hcast_nonneg _ h6lo
  have b0 : i1.val < 2^62 := by have := (hlow 0 (by norm_num)).2; omega
  have b1 : i3.val < 2^62 := by have := (hlow 1 (by norm_num)).2; omega
  have b2 : i5.val < 2^62 := by have := (hlow 2 (by norm_num)).2; omega
  have b3 : i7.val < 2^62 := by have := (hlow 3 (by norm_num)).2; omega
  have b4 : i9.val < 2^62 := by have := (hlow 4 (by norm_num)).2; omega
  have b5 : i11.val < 2^62 := by have := (hlow 5 (by norm_num)).2; omega
  have b6 : i13.val < 2^12 := by omega
  have q0 : a0 = i1 := by rw [a0_post]; rfl
  have q1 : a1 = i3 := by rw [a1_post]; rfl
  have q2 : a2 = i5 := by rw [a2_post]; rfl
  have q3 : a3 = i7 := by rw [a3_post]; rfl
  have q4 : a4 = i9 := by rw [a4_post]; rfl
  have q5 : a5 = i11 := by rw [a5_post]; rfl
  have q6 : a6 = i13 := by rw [a6_post]; rfl
  subst q0 q1 q2 q3 q4 q5 q6
  have l0 : i15.val = a0.val + 2^62 * (a1.val % 2^2) := by
    rw [i15_post, UScalar.val_or, i14_post, u64_size_eq]; exact or_shift _ _ 62 (by norm_num) b0
  have l1 : i18.val = a1.val / 2^2 + 2^60 * (a2.val % 2^4) := by
    rw [i18_post, UScalar.val_or, i16_post, i17_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 60 (by norm_num) (by omega)
  have l2 : i21.val = a2.val / 2^4 + 2^58 * (a3.val % 2^6) := by
    rw [i21_post, UScalar.val_or, i19_post, i20_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 58 (by norm_num) (by omega)
  have l3 : i24.val = a3.val / 2^6 + 2^56 * (a4.val % 2^8) := by
    rw [i24_post, UScalar.val_or, i22_post, i23_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 56 (by norm_num) (by omega)
  have l4 : i27.val = a4.val / 2^8 + 2^54 * (a5.val % 2^10) := by
    rw [i27_post, UScalar.val_or, i25_post, i26_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 54 (by norm_num) (by omega)
  have l5 : i30.val = a5.val / 2^10 + 2^52 * (a6.val % 2^12) := by
    rw [i30_post, UScalar.val_or, i28_post, i29_post, u64_size_eq, Nat.shiftRight_eq_div_pow]
    exact or_shift _ _ 52 (by norm_num) (by omega)
  rw [val_make6, l0, l1, l2, l3, l4, l5, sval_seven, ← c0, ← c1, ← c2, ← c3, ← c4, ← c5, ← c6]
  have t6 : a6.val % 2^12 = a6.val := Nat.mod_eq_of_lt b6
  rw [t6]
  have s1 := Nat.div_add_mod a1.val (2^2)
  have s2 := Nat.div_add_mod a2.val (2^4)
  have s3 := Nat.div_add_mod a3.val (2^6)
  have s4 := Nat.div_add_mod a4.val (2^8)
  have s5 := Nat.div_add_mod a5.val (2^10)
  generalize a1.val / 2^2 = u1, a1.val % 2^2 = w1 at s1 ⊢
  generalize a2.val / 2^4 = u2, a2.val % 2^4 = w2 at s2 ⊢
  generalize a3.val / 2^6 = u3, a3.val % 2^6 = w3 at s3 ⊢
  generalize a4.val / 2^8 = u4, a4.val % 2^8 = w4 at s4 ⊢
  generalize a5.val / 2^10 = u5, a5.val % 2^10 = w5 at s5 ⊢
  rw [← s1, ← s2, ← s3, ← s4, ← s5]
  push_cast
  ring

/-- A signed word masked to its low 62 bits: the non-negative residue. -/
theorem land_m62 (x m : Std.I64) (hm : m.val = 2^62 - 1) : (x &&& m).val = x.val % 2^62 := by
  have hmn : m.bv.toNat = 2^62 - 1 := by
    have h := BitVec.toInt_eq_toNat_cond m.bv
    have hmv : m.bv.toInt = 2^62 - 1 := hm
    have hlt := m.bv.isLt
    split at h <;> omega
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2^62
  have hlt := x.bv.isLt
  have h := BitVec.toInt_eq_toNat_cond x.bv
  rw [BitVec.toInt_and, hmn, Nat.and_two_pow_sub_one_eq_mod, h]
  unfold Int.bmod
  simp only []
  split <;> split <;> omega

theorem getElem_getD_i64 (l : List Std.I64) (j : Nat) (h : j < l.length) :
    l[j] = l.getD j 0#i64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_set_i64 (l : List Std.I64) (k j : Nat) (v : Std.I64) (hk : k < l.length) :
    (l.set k v).getD j 0#i64 = if j = k then v else l.getD j 0#i64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; simp [hk]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), List.getD_eq_getElem?_getD]

theorem sv_set_below (l : List Std.I64) (k n : Nat) (x : Std.I64) (hk : n ≤ k) :
    sv (l.set k x) n = sv l n := by
  unfold sv
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

theorem sv_set_at (l : List Std.I64) (k : Nat) (x : Std.I64) (hk : k < l.length) :
    sv (l.set k x) (k + 1) = sv l k + x.val * 2^(62 * k) := by
  unfold sv
  rw [Finset.sum_range_succ]
  congr 1
  · exact sv_set_below l k k x le_rfl
  · rw [getD_set_i64 _ _ _ _ hk, ite_eq_left rfl]

/-- The top limb split off the value. -/
theorem sval_split {L : Std.Usize} (a : Array Std.I64 L) (hL : 1 ≤ L.val) :
    sval a = sv a.val (L.val - 1) + 2^(62 * (L.val - 1)) * (a.val.getD (L.val - 1) 0#i64).val := by
  unfold sval
  conv => lhs; rw [show L.val = (L.val - 1) + 1 by omega]
  unfold sv
  rw [Finset.sum_range_succ]
  ring

/-- The value with its top limb replaced. -/
theorem sval_set_top {L : Std.Usize} (a b : Array Std.I64 L) (hL : 1 ≤ L.val) (v : Std.I64)
    (h : b.val = a.val.set (L.val - 1) v) :
    sval b = sv a.val (L.val - 1) + v.val * 2^(62 * (L.val - 1)) := by
  have e := sv_set_at a.val (L.val - 1) v (by simp; omega)
  rw [Nat.sub_add_cancel hL, ← h] at e
  exact e

/-- Writing limb `k` moves the value by the change at its place. -/
theorem sval_set {L : Std.Usize} (a b : Array Std.I64 L) (k : Nat) (hk : k < L.val) (v : Std.I64)
    (h : b.val = a.val.set k v) :
    sval b = sval a + (v.val - (a.val.getD k 0#i64).val) * 2^(62 * k) := by
  have hl : k < a.val.length := by simp; omega
  unfold sval sv
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk),
    ← Finset.add_sum_erase (Finset.range L.val) _ (Finset.mem_range.mpr hk)]
  have he : ∑ j ∈ (Finset.range L.val).erase k, ((a.val.set k v).getD j 0#i64).val * 2^(62 * j)
      = ∑ j ∈ (Finset.range L.val).erase k, (a.val.getD j 0#i64).val * 2^(62 * j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [getD_set_i64 _ _ _ _ hl, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [he, getD_set_i64 _ _ _ _ hl, ite_eq_left rfl]
  ring

/-- `carry`: the same value with every limb below the top in `[0, 2^62)`, for limbs within `2^63 - 2`. -/
@[step] theorem carry_spec {L : Std.Usize} (x : Array Std.I64 L) (hL : 1 ≤ L.val)
    (hx : ∀ k < L.val, -(2^63 - 2) ≤ (x.val.getD k 0#i64).val ∧ (x.val.getD k 0#i64).val ≤ 2^63 - 2) :
    safegcd.carry x ⦃ r => sval r = sval x ∧
      ∀ k < L.val - 1, 0 ≤ (r.val.getD k 0#i64).val ∧ (r.val.getD k 0#i64).val < 2^62 ⦄ := by
  unfold safegcd.carry safegcd.carry_loop
  apply loop.spec_decr_nat (fun (y : Array Std.I64 L × Std.Usize) => L.val - 1 - y.2.val)
    (fun y => y.2.val ≤ L.val - 1 ∧ sval y.1 = sval x ∧
      (∀ k < y.2.val, 0 ≤ (y.1.val.getD k 0#i64).val ∧ (y.1.val.getD k 0#i64).val < 2^62) ∧
      (∀ k < L.val, y.2.val < k → y.1.val.getD k 0#i64 = x.val.getD k 0#i64) ∧
      -2^63 ≤ (y.1.val.getD y.2.val 0#i64).val ∧ (y.1.val.getD y.2.val 0#i64).val ≤ 2^63 - 1)
  · rintro ⟨r, i⟩ ⟨hi, hv, hlow, hhigh, hcur⟩
    simp only at hi hv hlow hhigh hcur ⊢
    unfold safegcd.carry_loop.body
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt
      have hi3 : i.val < L.val - 1 := by scalar_tac
      have hlen := r.property
      have g : ∀ (j : Nat) (hj : j < L.val), (r.val[j]'(by omega)) = r.val.getD j 0#i64 :=
        fun j hj => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      step as ⟨c0, hc0⟩
      step as ⟨c, hc, _⟩
      step as ⟨i4, hi4⟩
      step as ⟨n, hn⟩
      have hnx := hhigh (i.val + 1) (by omega) (by omega)
      have hnb := hx (i.val + 1) (by omega)
      have hcb : -2 ≤ c.val ∧ c.val ≤ 1 := by
        rw [hc, hc0, g _ (by omega), Int.shiftRight_eq_div_pow]
        constructor <;> omega
      have hnv : n.val = (x.val.getD (i.val + 1) 0#i64).val := by
        rw [hn, getElem_getD_i64, hi4, hnx]
      have hr0 : c0.val = (r.val.getD i.val 0#i64).val := by rw [hc0, g _ (by omega)]
      step as ⟨s6, hs6⟩
      step as ⟨r1, hr1⟩
      rw [m62_eq]
      step as ⟨m8, hm8⟩
      have hm8v : m8.val = 2^62 - 1 := by rw [hm8, hcast_small _ (by decide)]; rfl
      have hr1v : r1.val = r.val.set (i.val + 1) s6 := by rw [hr1, Array.set_val_eq, hi4]
      step as ⟨i9, hi9⟩
      have hi9v : i9.val = (r.val.getD i.val 0#i64).val := by
        rw [hi9, getElem_getD_i64, hr1v, getD_set_i64 _ _ _ _ (by omega), ite_eq_right (by omega)]
      step as ⟨i10, hi10⟩
      have hi10v : i10.val = (r.val.getD i.val 0#i64).val % 2^62 := by
        rw [hi10, land_m62 _ _ hm8v, hi9v]
      step as ⟨a1, ha1⟩
      have ha1v : a1.val = r1.val.set i.val i10 := by rw [ha1, Array.set_val_eq]
      have hga : ∀ k, a1.val.getD k 0#i64 = if k = i.val then i10 else
          if k = i.val + 1 then s6 else r.val.getD k 0#i64 := by
        intro k
        rw [ha1v, getD_set_i64 _ _ _ _ (by simp [hr1v]; omega), hr1v,
          getD_set_i64 _ _ _ _ (by omega)]
      have hdiv := Int.emod_add_mul_ediv (r.val.getD i.val 0#i64).val (2^62)
      have hemod := Int.emod_nonneg (r.val.getD i.val 0#i64).val (by norm_num : (2:Int)^62 ≠ 0)
      have hemod' := Int.emod_lt_of_pos (r.val.getD i.val 0#i64).val (by norm_num : (0:Int) < 2^62)
      refine ⟨by scalar_tac, ?_, ?_, ?_, ?_, ?_, by scalar_tac⟩
      · rw [sval_set r1 a1 i.val (by omega) i10 ha1v, sval_set r r1 (i.val + 1) (by omega) s6 hr1v,
          hv, hr1v, getD_set_i64 _ _ _ _ (by omega), ite_eq_right (by omega), hi10v, hs6, hnv,
          ← hnx, hc, hc0, g _ (by omega), Int.shiftRight_eq_div_pow,
          show 62 * (i.val + 1) = 62 * i.val + 62 by ring, pow_add]
        push_cast
        simp only [show ((2 : Int)^62) = 4611686018427387904 by norm_num] at hdiv ⊢
        linear_combination (2^(62 * i.val) : Int) * hdiv
      · intro k hk
        rw [hga k]
        by_cases hki : k = i.val
        · rw [ite_eq_left hki, hi10v]; exact ⟨hemod, hemod'⟩
        · rw [ite_eq_right hki, ite_eq_right (by scalar_tac)]
          exact hlow k (by scalar_tac)
      · intro k hk hik
        rw [hga k, ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
        exact hhigh k hk (by scalar_tac)
      · rw [hi4, hga, ite_eq_right (by omega), ite_eq_left rfl, hs6, hnv]; omega
      · rw [hi4, hga, ite_eq_right (by omega), ite_eq_left rfl, hs6, hnv]; omega
    · rw [WP.spec_ok]
      have hi4 : i.val = L.val - 1 := by scalar_tac
      refine ⟨hv, fun k hk => hlow k (by omega)⟩
  · refine ⟨by simp, rfl, fun k hk => by simp at hk, fun k _ _ => rfl, ?_⟩
    have := hx 0 (by omega)
    simp only [show (0#usize).val = 0 from rfl]
    omega

theorem bv_of_val_zero (z : Std.I64) (hz : z.val = 0) : z.bv = 0#64 :=
  BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_zero]; exact hz)

theorem bv_of_val_ones (z : Std.I64) (hz : z.val = -1) : z.bv = BitVec.allOnes 64 :=
  BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_allOnes]; exact hz)

/-- A word masked by `0` or `-1`: zero or the word. -/
theorem land_mask (y z : Std.I64) (hz : z.val = 0 ∨ z.val = -1) :
    (y &&& z).val = if z.val = 0 then 0 else y.val := by
  show (y.bv &&& z.bv).toInt = _
  rcases hz with h | h
  · rw [bv_of_val_zero z h, BitVec.and_zero, BitVec.toInt_zero, ite_eq_left h]
  · rw [bv_of_val_ones z h, BitVec.and_allOnes, ite_eq_right (by omega)]; rfl

/-- A word flipped by `0` or `-1`, then less the flip: the word or its negation. -/
theorem lxor_mask (t z : Std.I64) (hz : z.val = 0 ∨ z.val = -1) :
    (t ^^^ z).val = if z.val = 0 then t.val else -t.val - 1 := by
  show (t.bv ^^^ z.bv).toInt = _
  rcases hz with h | h
  · rw [bv_of_val_zero z h, BitVec.xor_zero, ite_eq_left h]; rfl
  · rw [bv_of_val_ones z h, BitVec.xor_allOnes, BitVec.toInt_not, ite_eq_right (by omega)]
    show _ = -t.bv.toInt - 1
    rw [BitVec.toInt_eq_toNat_cond t.bv]
    have := t.bv.isLt
    unfold Int.bmod
    simp only []
    split <;> split <;> omega

/-- `safegcd::mask` returns its argument: the barrier is the identity, and the casts between `i64`
and `u64` keep the bits. -/
theorem safegcd_mask_ok (x : Std.I64) : safegcd.mask x = ok x := by
  unfold safegcd.mask core.num.I64.cast_unsigned ct_choice.barrier.hide core.num.U64.cast_signed
  simp only [bind_ok] <;> rfl

/-- The sign mask of a word: `0` or `-1`. -/
theorem sign_mask (y z : Std.I64) (hz : z.val = y.val / 2^63) :
    (z.val = 0 ∨ z.val = -1) ∧ (z.val = 0 ↔ 0 ≤ y.val) := by
  have := y.hBounds
  simp only [IScalarTy.I64_numBits_eq] at this
  rw [hz]
  constructor
  · by_cases h : 0 ≤ y.val
    · left; exact Int.ediv_eq_zero_of_lt h (by omega)
    · right; omega
  · constructor
    · intro h; by_contra hn; omega
    · intro h; exact Int.ediv_eq_zero_of_lt h (by omega)

/-- `add_masked`, limb by limb: `±(x + (m & mask))`, the sign negative where `negate` is `-1`. -/
@[step] theorem add_masked_spec {L : Std.Usize} (x m : Array Std.I64 L) (mask negate : Std.I64)
    (hmask : mask.val = 0 ∨ mask.val = -1) (hneg : negate.val = 0 ∨ negate.val = -1)
    (hx : ∀ k < L.val, -(2^63 - 2^62) ≤ (x.val.getD k 0#i64).val ∧
      (x.val.getD k 0#i64).val < 2^63 - 2^62)
    (hm : ∀ k < L.val, 0 ≤ (m.val.getD k 0#i64).val ∧ (m.val.getD k 0#i64).val < 2^62) :
    safegcd.add_masked x m mask negate ⦃ out => ∀ k < L.val, (out.val.getD k 0#i64).val =
      (if negate.val = 0 then 1 else -1) *
        ((x.val.getD k 0#i64).val + if mask.val = 0 then 0 else (m.val.getD k 0#i64).val) ⦄ := by
  unfold safegcd.add_masked safegcd.add_masked_loop
  apply loop.spec_decr_nat (fun (y : Array Std.I64 L × Std.Usize) => L.val - y.2.val)
    (fun y => y.2.val ≤ L.val ∧ ∀ k < y.2.val, (y.1.val.getD k 0#i64).val =
      (if negate.val = 0 then 1 else -1) *
        ((x.val.getD k 0#i64).val + if mask.val = 0 then 0 else (m.val.getD k 0#i64).val))
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout ⊢
    unfold safegcd.add_masked_loop.body
    split
    · have hi5 : i.val < L.val := by scalar_tac
      have hb := hx i.val hi5
      have hmb := hm i.val hi5
      step as ⟨xi, hxi⟩
      step as ⟨mi, hmi⟩
      rw [getElem_getD_i64] at hxi hmi
      step as ⟨a3, ha3⟩
      have ha3v : a3.val = if mask.val = 0 then 0 else mi.val := by rw [ha3, land_mask _ _ hmask]
      have hsum : -(2^63 - 2^62) ≤ xi.val + a3.val ∧ xi.val + a3.val < 2^63 := by
        rw [ha3v, hxi, hmi]; split <;> omega
      step as ⟨a4, ha4⟩
      step as ⟨a5, ha5⟩
      have ha5v : a5.val = if negate.val = 0 then a4.val else -a4.val - 1 := by
        rw [ha5, lxor_mask _ _ hneg]
      have hb6 : -2^63 ≤ a5.val - negate.val ∧ a5.val - negate.val < 2^63 := by
        rw [ha5v, ha4]; rcases hneg with h | h <;> rw [h] <;> simp <;> omega
      step as ⟨a6, ha6⟩
      step as ⟨out1, hout1⟩
      step as ⟨i7, hi7⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      have hlen := out.property
      rw [hout1, Array.set_val_eq, getD_set_i64 _ _ _ _ (by simp; omega)]
      by_cases hki : k = i.val
      · rw [ite_eq_left hki, ha6, ha5v, ha4, ha3v, hki, ← hxi, ← hmi]
        rcases hneg with h | h <;> rw [h] <;> simp
      · rw [ite_eq_right hki]; exact hout k (by scalar_tac)
    · rw [WP.spec_ok]
      intro k hk
      exact hout k (by scalar_tac)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

theorem sv_bounds (l : List Std.I64) (n : Nat)
    (h : ∀ j < n, 0 ≤ (l.getD j 0#i64).val ∧ (l.getD j 0#i64).val < 2^62) :
    0 ≤ sv l n ∧ sv l n < 2^(62 * n) := by
  induction n with
  | zero => simp [sv]
  | succ n ih =>
    have hn := h n (by omega)
    have h' := ih fun j hj => h j (by omega)
    have hs : sv l (n + 1) = sv l n + (l.getD n 0#i64).val * 2^(62 * n) := by
      simp only [sv, Finset.sum_range_succ]
    have hW : (0 : Int) < 2^(62 * n) := by positivity
    rw [hs, show 62 * (n + 1) = 62 * n + 62 by ring, pow_add]
    constructor
    · exact add_nonneg h'.1 (mul_nonneg hn.1 hW.le)
    · have := mul_le_mul_of_nonneg_right (by omega : (l.getD n 0#i64).val ≤ 2^62 - 1) hW.le
      linarith [h'.2]

/-- With every limb below the top in `[0, 2^62)`, the top limb is the value's multiple of
`2^(62 (L - 1))`. -/
theorem sval_top {L : Std.Usize} (a : Array Std.I64 L) (hL : 1 ≤ L.val)
    (hl : ∀ k < L.val - 1, 0 ≤ (a.val.getD k 0#i64).val ∧ (a.val.getD k 0#i64).val < 2^62) :
    0 ≤ sval a - 2^(62 * (L.val - 1)) * (a.val.getD (L.val - 1) 0#i64).val ∧
      sval a - 2^(62 * (L.val - 1)) * (a.val.getD (L.val - 1) 0#i64).val < 2^(62 * (L.val - 1)) := by
  have h := sv_bounds a.val _ hl
  rw [sval_split a hL]
  constructor <;> linarith [h.1, h.2]

/-- Bounds on `x` in units of `W` are bounds on its top part `t`. -/
theorem top_lt {W x t : Int} (hW : 0 < W) (h : 0 ≤ x - W * t) (c : Int) (hx : x < W * c) : t < c :=
  lt_of_mul_lt_mul_left (by linarith : W * t < W * c) hW.le

theorem le_top {W x t : Int} (hW : 0 < W) (h : x - W * t < W) (c : Int) (hx : W * c ≤ x) : c ≤ t := by
  have : W * c < W * (t + 1) := by linarith [mul_add W t 1]
  have := lt_of_mul_lt_mul_left this hW.le
  omega

theorem top_nonneg {W x t : Int} (hW : 0 < W) (h0 : 0 ≤ x - W * t) (h1 : x - W * t < W) :
    0 ≤ t ↔ 0 ≤ x :=
  ⟨fun ht => by linarith [mul_nonneg hW.le ht], fun hx => le_top hW h1 0 (by simpa using hx)⟩

/-- A modulus below `2^(64 (L - 1))` in units of the top limb. -/
theorem modulus_units {P T : Nat} (h : P < 2^(64 * T)) : (P : Int) < 2^(62 * T) * 2^(2 * T) := by
  rw [← pow_add, show 62 * T + 2 * T = 64 * T by ring]; exact_mod_cast h

/-- The top limb of a canonical value holds at most 32 bits, in seventeen limbs or fewer. -/
theorem units_le {T : Nat} (hT : T ≤ 16) : (1 : Int) ≤ 2^(2 * T) ∧ (2 : Int)^(2 * T) ≤ 2^32 :=
  ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) (by omega)⟩

/-- Limb-wise `±(x + m)` or `±x` is the same on the values. -/
theorem sval_lin {L : Std.Usize} (a x m : Array Std.I64 L) (s : Int) (c : Prop) [Decidable c]
    (h : ∀ k < L.val, (a.val.getD k 0#i64).val =
      s * ((x.val.getD k 0#i64).val + if c then 0 else (m.val.getD k 0#i64).val)) :
    sval a = s * (sval x + if c then 0 else sval m) := by
  have e : sval a = ∑ j ∈ Finset.range L.val,
      s * ((x.val.getD j 0#i64).val + if c then 0 else (m.val.getD j 0#i64).val) * 2^(62 * j) := by
    unfold sval sv
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  rw [e]
  unfold sval sv
  split
  · rw [add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- `normalize`: `±x mod P` in canonical limbs, for `x` in `(-2P, P)` with every limb below
the top in `[0, 2^62)`, the sign that of `sign`. -/
@[step] theorem normalize_spec {L : Std.Usize} (x : Array Std.I64 L) (sign : Std.I64)
    (sg : safegcd.SignedModulus L) (P : Nat) (hL : 1 ≤ L.val) (hL17 : L.val ≤ 17)
    (hsg : sval sg.limbs = P) (hP : 0 < P) (hPL : P < 2^(64 * (L.val - 1)))
    (hm : ∀ k < L.val, 0 ≤ (sg.limbs.val.getD k 0#i64).val ∧ (sg.limbs.val.getD k 0#i64).val < 2^62)
    (hxl : ∀ k < L.val - 1, 0 ≤ (x.val.getD k 0#i64).val ∧ (x.val.getD k 0#i64).val < 2^62)
    (hx4 : -2^62 < (x.val.getD (L.val - 1) 0#i64).val ∧ (x.val.getD (L.val - 1) 0#i64).val < 2^62)
    (hrange : -(2 * (P : Int)) < sval x ∧ sval x < P) :
    safegcd.normalize x sign sg ⦃ r => Canonical62 r ∧
      sval r = (if 0 ≤ sign.val then sval x else -sval x) % P ⦄ := by
  unfold safegcd.normalize
  simp only [safegcd_mask_ok]
  have g : ∀ (y : Array Std.I64 L) (j : Nat) (hj : j < L.val), (y.val[j]'(by simp; omega))
      = y.val.getD j 0#i64 := fun y j hj => getElem_getD_i64 _ _ _
  have hW : (0 : Int) < 2^(62 * (L.val - 1)) := by positivity
  have hPW := modulus_units hPL
  obtain ⟨hK1, hK⟩ := units_le (T := L.val - 1) (by omega)
  step as ⟨i, hi⟩
  have hiv : i.val = L.val - 1 := by scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  have hi2' := sign_mask i1 i2 (by rw [hi2, Int.shiftRight_eq_div_pow]; rfl)
  step as ⟨i3, hi3, _⟩
  have hi3' := sign_mask sign i3 (by rw [hi3, Int.shiftRight_eq_div_pow]; rfl)
  have hi1v : i1.val = (x.val.getD (L.val - 1) 0#i64).val := by rw [hi1, g x _ (by omega), hiv]
  have hxt := sval_top x hL hxl
  have hxs : i2.val = 0 ↔ 0 ≤ sval x := by rw [hi2'.2, hi1v]; exact top_nonneg hW hxt.1 hxt.2
  have hxk : ∀ k < L.val, -2^62 < (x.val.getD k 0#i64).val ∧ (x.val.getD k 0#i64).val < 2^62 := by
    intro k hk
    by_cases h4 : k = L.val - 1
    · subst h4; exact hx4
    · have := hxl k (by omega); constructor <;> omega
  step with add_masked_spec x sg.limbs i2 i3 hi2'.1 hi3'.1
    (fun k hk => by have := hxk k hk; constructor <;> omega) hm as ⟨a, ha⟩
  step with carry_spec a hL (fun k hk => by
      rw [ha k hk]
      have hmk := hm k hk
      have hxk' := hxk k hk
      split <;> split <;> constructor <;> omega) as ⟨r, hrv, hrl⟩
  have hav := sval_lin a x sg.limbs _ _ ha
  rw [hsg] at hav
  have hrt := sval_top r hL hrl
  have hY : -(P : Int) < sval r ∧ sval r < P := by
    rw [hrv, hav]
    rcases hi3'.1 with h3 | h3 <;> by_cases h2 : i2.val = 0 <;> simp only [h3, h2] <;>
      simp <;> constructor <;> omega
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  have hi5' := sign_mask i4 i5 (by rw [hi5, Int.shiftRight_eq_div_pow]; rfl)
  have hi4v : i4.val = (r.val.getD (L.val - 1) 0#i64).val := by rw [hi4, g r _ (by omega), hiv]
  have hys : i5.val = 0 ↔ 0 ≤ sval r := by rw [hi5'.2, hi4v]; exact top_nonneg hW hrt.1 hrt.2
  have hr4 : -2^32 ≤ (r.val.getD (L.val - 1) 0#i64).val ∧
      (r.val.getD (L.val - 1) 0#i64).val < 2^32 := by
    have h1 := le_top hW hrt.2 (-2^(2 * (L.val - 1))) (by linarith)
    have h2 := top_lt hW hrt.1 (2^(2 * (L.val - 1))) (by linarith)
    constructor <;> linarith
  have hrk : ∀ k < L.val, -2^32 ≤ (r.val.getD k 0#i64).val ∧ (r.val.getD k 0#i64).val < 2^62 := by
    intro k hk
    by_cases h4 : k = L.val - 1
    · subst h4; constructor <;> omega
    · have := hrl k (by omega); constructor <;> omega
  step with add_masked_spec r sg.limbs i5 0#i64 hi5'.1 (Or.inl rfl)
    (fun k hk => by have := hrk k hk; constructor <;> omega) hm as ⟨a1, ha1⟩
  step with carry_spec a1 hL (fun k hk => by
      rw [ha1 k hk]
      have hmk := hm k hk
      have hrk' := hrk k hk
      simp only [show (0#i64).val = 0 from rfl, ite_true, one_mul]
      split <;> constructor <;> omega) as ⟨r1, hr1v, hr1l⟩
  have hav1 := sval_lin a1 r sg.limbs _ _ ha1
  rw [hsg, ite_true, one_mul] at hav1
  have hZ : 0 ≤ sval r1 ∧ sval r1 < P := by
    rw [hr1v, hav1]
    by_cases h5 : i5.val = 0 <;> simp only [h5, ite_true, ite_false] <;> constructor <;> omega
  have hr1t := sval_top r1 hL hr1l
  refine ⟨⟨hr1l, (top_nonneg hW hr1t.1 hr1t.2).mpr hZ.1, top_lt hW hr1t.1 _ (by linarith)⟩, ?_⟩
  have e2 : (if i2.val = 0 then (0 : Int) else P) = P * (if i2.val = 0 then 0 else 1) := by
    split <;> ring
  have e5 : (if i5.val = 0 then (0 : Int) else P) = P * (if i5.val = 0 then 0 else 1) := by
    split <;> ring
  have es : (if 0 ≤ sign.val then sval x else -sval x)
      = (if i3.val = 0 then 1 else -1) * sval x := by
    by_cases h : 0 ≤ sign.val
    · rw [ite_eq_left h, ite_eq_left (hi3'.2.mpr h), one_mul]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hi3'.2.mp h')), neg_one_mul]
  rw [es]
  symm
  rw [show (if i3.val = 0 then (1 : Int) else -1) * sval x = sval r1 + P *
      -((if i3.val = 0 then 1 else -1) * (if i2.val = 0 then 0 else 1) +
        (if i5.val = 0 then 0 else 1)) by
    rw [hr1v, hav1, hrv, hav, e2, e5]; ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hZ.1 hZ.2]

/-- `inverse_mod_2_62` returns normally for an odd word, with `p0 inv = 1 mod 2^62`. -/
@[step] theorem inverse_mod_2_62_spec (p0 : Std.U64) (hodd : p0.val % 2 = 1) :
    safegcd.inverse_mod_2_62 p0 ⦃ inv => p0.val * inv.val % 2^62 = 1 ⦄ := by
  unfold safegcd.inverse_mod_2_62
  have h8 := odd_square _ hodd
  obtain ⟨q, hq⟩ : ∃ q, p0.val * p0.val = 1 + 8 * q := ⟨p0.val * p0.val / 8, by omega⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1 = 1#u64 := by
    apply u64_ext
    rw [hi1, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hodd]
  step
  step with inverse_word_loop_spec p0 p0 0#i32 (by simp) (by simp)
    ⟨(q : ZMod (2^64)), by
      rw [show (0#i32).val.toNat = 0 from rfl, pow_zero, mul_one, ← Nat.cast_mul, hq]
      push_cast; norm_num⟩ as ⟨x, t, ht⟩
  rw [word_zero, zero_mul, add_zero] at ht
  have hone : p0.val * x.val % 2^64 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (p0.val * x.val) 1 (2^64)).mp (by push_cast; exact ht)
    simpa using this
  step as ⟨i3, hi3⟩
  have hi3' : i3 = 1#u64 := u64_ext (by rw [hi3, wrapping_mul_val, hone]; rfl)
  step
  rw [m62_eq]
  simp only [bind_ok, WP.spec_ok]
  rw [UScalar.val_and, show (UScalar.ofNat 4611686018427387903 : Std.U64).val = 2^62 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    ← Nat.mod_mod_of_dvd _ (by norm_num : 2^62 ∣ 2^64), hone]
  norm_num

/-- `modulus_four_words` returns normally for an odd low word: `p` in signed 62-bit limbs, and
`p0 inv62 = 1 mod 2^62`. -/
@[step] theorem modulus_four_words_spec (p : Array Std.U64 4#usize)
    (hodd : (p.val.getD 0 0#u64).val % 2 = 1) :
    safegcd.modulus_four_words p ⦃ m =>
      sval m.limbs = val p ∧ (p.val.getD 0 0#u64).val * m.inv62.val % 2^62 = 1 ∧
        Canonical62 m.limbs ⦄ := by
  unfold safegcd.modulus_four_words
  step as ⟨sl, hsl, hcan⟩
  step as ⟨i, hi⟩
  have hi0 : i.val = (p.val.getD 0 0#u64).val := by rw [hi, getElem_eq_getD _ _ (by simp)]
  step with inverse_mod_2_62_spec i (by rw [hi0]; exact hodd) as ⟨inv, hinv⟩
  exact ⟨hsl, by rw [← hi0]; exact hinv, hcan⟩

/-- `modulus_six_words`: the same for six words. -/
@[step] theorem modulus_six_words_spec (p : Array Std.U64 6#usize)
    (hodd : (p.val.getD 0 0#u64).val % 2 = 1) :
    safegcd.modulus_six_words p ⦃ m =>
      sval m.limbs = val p ∧ (p.val.getD 0 0#u64).val * m.inv62.val % 2^62 = 1 ∧
        Canonical62 m.limbs ⦄ := by
  unfold safegcd.modulus_six_words
  step as ⟨sl, hsl, hcan⟩
  step as ⟨i, hi⟩
  have hi0 : i.val = (p.val.getD 0 0#u64).val := by rw [hi, getElem_eq_getD _ _ (by simp)]
  step with inverse_mod_2_62_spec i (by rw [hi0]; exact hodd) as ⟨inv, hinv⟩
  exact ⟨hsl, by rw [← hi0]; exact hinv, hcan⟩

/-- The constants computed from the low words of an odd `p` that fits in them are safegcd's
constants for `p`. -/
theorem safegcdFor_low {N W L : Std.Usize} (p : Array Std.U64 N) (hN : 0 < N.val) (hW : 0 < W.val)
    (lo : Array Std.U64 W) (hlo : ∀ k < W.val, lo.val.getD k 0#u64 = p.val.getD k 0#u64)
    (hfit : val p < 2^(64 * W.val)) (sg : safegcd.SignedModulus L)
    (h : sval sg.limbs = val lo ∧ (lo.val.getD 0 0#u64).val * sg.inv62.val % 2^62 = 1 ∧
      Canonical62 sg.limbs) : SafegcdFor sg (val p) := by
  obtain ⟨hsv, hsinv, hscan⟩ := h
  refine ⟨hsv.trans (by rw [low_words_val p lo hlo hfit]), ?_, hscan⟩
  rw [hlo 0 hW, ← val_mod_word p hN] at hsinv
  rw [← hsinv, Nat.mul_mod, Nat.mul_mod (val p % 2^64),
    Nat.mod_mod_of_dvd _ (by norm_num : 2^62 ∣ 2^64)]

/-! ## Powers of two modulo `p` -/

theorem double_mod_eq {N : Std.Usize} (a p : Array Std.U64 N) :
    modulus.double_mod a p = (do
      let (doubled, carry) ← limbs.add a a
      mont.reduce_once doubled carry p) := by
  unfold modulus.double_mod mont.reduce_once
  rfl

@[step] theorem double_mod_spec {N : Std.Usize} (a p : Array Std.U64 N) (hp : 0 < val p)
    (ha : val a < val p) :
    modulus.double_mod a p ⦃ r => val r = 2 * val a % val p ⦄ := by
  rw [double_mod_eq]
  step as ⟨d, c, hc, hd⟩
  step with reduce_once_spec d c p hc hp (by unfold R; omega) as ⟨r, hr⟩
  unfold R at hr
  rw [hr, hd, two_mul]

theorem power_of_two_loop_spec {N : Std.Usize} (p : Array Std.U64 N) (exponent : Std.Usize)
    (r : Array Std.U64 N) (i : Std.Usize) (hp : 3 ≤ val p) (hi : i.val ≤ exponent.val)
    (hr : val r = 2^i.val % val p) :
    modulus.power_of_two_loop p exponent r i ⦃ out => val out = 2^exponent.val % val p ⦄ := by
  unfold modulus.power_of_two_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => exponent.val - x.2.val)
    (fun x => x.2.val ≤ exponent.val ∧ val x.1 = 2^x.2.val % val p)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold modulus.power_of_two_loop.body
    split
    · step with double_mod_spec r p (by omega) (by rw [hr]; exact Nat.mod_lt _ (by omega))
        as ⟨r1, hr1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hr1, hr, hi1, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]
    · have : i.val = exponent.val := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact hr
  · exact ⟨hi, hr⟩

theorem val_unit {N : Std.Usize} (hN : 0 < N.val) (v : Std.U64) :
    val ((Array.repeat N 0#u64).set 0#usize v) = v.val := by
  have hz := val_repeat_zero N
  unfold val at hz ⊢
  obtain ⟨k, hk⟩ : ∃ k, N.val = k + 1 := ⟨N.val - 1, by omega⟩
  rw [hk] at hz ⊢
  have hlen : 0 < (Array.repeat N 0#u64).val.length := by simp; omega
  rw [Array.set_val_eq]
  rw [show k + 1 = (0 + 1) + k by ring]
  have : ∀ j, limbSum ((Array.repeat N 0#u64).val.set 0 v) (1 + j) = v.val := by
    intro j
    induction j with
    | zero => rw [show (1 + 0) = 0 + 1 from rfl, limbSum_set _ _ _ hlen, limbSum_zero]; simp
    | succ j ih =>
      rw [show 1 + (j + 1) = (1 + j) + 1 by ring, limbSum_succ, ih]
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp
  simpa using this k

@[step] theorem power_of_two_spec {N : Std.Usize} (p : Array Std.U64 N) (exponent : Std.Usize)
    (hN : 0 < N.val) (hp : 3 ≤ val p) :
    modulus.power_of_two p exponent ⦃ out => val out = 2^exponent.val % val p ⦄ := by
  unfold modulus.power_of_two
  step as ⟨a, ha⟩
  apply power_of_two_loop_spec p exponent a 0#usize hp (by simp)
  rw [ha, val_unit hN]
  simp [Nat.mod_eq_of_lt (by omega : 1 < val p)]

/-! ## `Modulus::new` -/

theorem val_top {N : Std.Usize} (a : Array Std.U64 N) (hN : 0 < N.val) :
    val a = limbSum a.val (N.val - 1) + (a.val.getD (N.val - 1) 0#u64).val * 2^(64*(N.val - 1)) := by
  unfold val
  conv => lhs; rw [show N.val = (N.val - 1) + 1 by omega]
  rw [limbSum_succ]

/-- `Modulus::new` returns normally for an odd `p ≥ 3` of `1` to `64` limbs that fills its top
limb, and its constants are valid. -/
theorem new_spec {N : Std.Usize} (p : Array Std.U64 N) (hN : 0 < N.val) (hN64 : N.val ≤ 64)
    (hodd : val p % 2 = 1) (hp3 : 3 ≤ val p) (htop : 2^(64*(N.val - 1)) ≤ val p) :
    modulus.Modulus.new p ⦃ m => m.p = p ∧ Valid m ⦄ := by
  unfold modulus.Modulus.new
  have hmax : modulus.MAX_LIMBS = 64#usize := by unfold modulus.MAX_LIMBS; rfl
  have hlow := val_mod_word p hN
  have hlimbs := limbSum_lt p.val (N.val - 1)
  have hv := val_top p hN
  have hR : 2^(64*N.val) = 2^(64*(N.val-1)) * 2^64 := by
    rw [← pow_add]; congr 1; omega
  have hpR := val_lt p
  have hN1 : N ≥ 1#usize := by scalar_tac
  step
  have hNmax : N ≤ modulus.MAX_LIMBS := by rw [hmax]; scalar_tac
  step
  step as ⟨i, hi⟩
  have hi0 : i.val = (p.val.getD 0 0#u64).val := by
    rw [hi, getElem_eq_getD _ _ (by simp; omega)]
  have hiodd : i.val % 2 = 1 := by
    rw [hi0, ← hlow, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2^64)]; exact hodd
  step as ⟨i1, hi1⟩
  have hi1' : i1 = 1#u64 := by
    apply u64_ext
    rw [hi1, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hiodd]
  step
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have htop0 : i3.val ≠ 0 := by
    rw [hi3, getElem_eq_getD _ _ (by simp; scalar_tac), hi2]
    intro h0
    rw [h0, zero_mul, add_zero] at hv
    omega
  have hi3' : (i3 != 0#u64) = true := by rw [bne_zero]; simpa using htop0
  step
  step as ⟨two, htwo⟩
  have hval2 : val two = 2 := by rw [htwo, val_unit hN]; rfl
  step as ⟨pm2, br, hbr, hpm2⟩
  rw [hval2] at hpm2
  have hbr0 : br.val = 0 := by
    rcases (by omega : br.val = 0 ∨ br.val = 1) with h | h
    · exact h
    · rw [h] at hpm2; have := val_lt pm2; omega
  have hbr0' : br = 0#u64 := u64_ext (by rw [hbr0]; rfl)
  step
  have hbig : ((N > 1#usize) || (i > 2#u64)) = true := by
    have : N.val > 1 ∨ i.val > 2 := by
      rcases (by omega : N.val = 1 ∨ N.val > 1) with h1 | h1
      · right
        rw [hi0, ← hlow]
        rw [h1] at hpR; simp at hpR
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left; exact h1
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    scalar_tac
  step
  have hfinish : ∀ (inv : Std.U64) (one r2 : Array Std.U64 N),
      (i.val * inv.val + 1) % 2^64 = 0 →
      val one = 2^(64 * N.val) % val p → val r2 = 2^(128 * N.val) % val p →
      ∀ sg : safegcd.SignedModulus 5#usize,
      (N.val ≤ 4 → SafegcdFor sg (val p)) →
      ({ p, inv, one, r2, p_minus_2 := pm2, safegcd := sg } : modulus.Modulus N).p = p ∧
      Valid ({ p, inv, one, r2, p_minus_2 := pm2, safegcd := sg } : modulus.Modulus N) := by
    intro inv one r2 hinv hone hr2 sg hsg
    refine ⟨rfl, hN, by omega, hp3, hodd, ?_, ?_, ?_, ?_, ?_⟩
    · unfold NegInv
      have hc : (val p % 2^64 * inv.val + 1) % 2^64 = (val p * inv.val + 1) % 2^64 :=
        ((Nat.mod_modEq _ _).mul_right _).add_right 1
      rw [← hc, hlow, ← hi0]; exact hinv
    · simpa [R] using hone
    · simp only [R]; rw [hr2, ← pow_add]; congr 2; ring
    · simp only; rw [hbr0, zero_mul, add_zero] at hpm2; omega
    · exact hsg
  step with neg_inverse_word_spec i hiodd as ⟨inv, hinv⟩
  step as ⟨e1, he1⟩
  step with power_of_two_spec p e1 hN hp3 as ⟨one, hone⟩
  step as ⟨e2, he2⟩
  step with power_of_two_spec p e2 hN hp3 as ⟨r2, hr2⟩
  step with low_words_spec 4#usize p as ⟨lo, hlo⟩
  step with modulus_four_words_spec lo (by rw [hlo 0 (by simp), ← hi0]; exact hiodd)
    as ⟨sg, hsv, hsinv, hscan⟩
  exact (hfinish _ _ _ hinv (by rw [hone, he1]) (by rw [hr2, he2]) sg fun hN4 =>
    safegcdFor_low p hN (by simp) lo hlo
      (hpR.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp; omega))) sg
      ⟨hsv, hsinv, hscan⟩).2

end ecc_field
