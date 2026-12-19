/-
The reductions modulo `L = 2^252 + C` (RFC 8032 §5.1) of `src/scalar.rs`, proven on the extracted
code against natural-number arithmetic: `reduce_259` takes a value below `2^259` to its canonical
residue, and `reduce_512` takes 64 little-endian octets to theirs. Both fold the bits from 252 up
with `2^252 = -C mod L`; the theorems state the residue, not the folds.
-/
import Ecc25519.Proofs.ScalarLimbs
import EccField.Proofs.Choice

open Aeneas Aeneas.Std Result WP

namespace ecc_25519

set_option exponentiation.threshold 1024

open _root_.ecc_field (val limbSum limbSum_succ limbSum_zero limbSum_lt val_lt limbSum_set
  getElem_eq_getD u64_lt pow_succ_limb IsMask)

namespace scalar

theorem L_eq : Ecc.Spec.Ed25519.L =
    7237005577332262213973186563042994240857116359379907606001950938285454250989 := by
  unfold Ecc.Spec.Ed25519.L; norm_num

theorem Cnat_lit : Cnat = 27742317777372353535851937790883648493 := by
  unfold Cnat; rw [L_eq]; norm_num

/-- `L` as limbs is `L`. -/
theorem val_L : val scalar.L = Ecc.Spec.Ed25519.L := by
  unfold scalar.L
  rw [_root_.ecc_field.val_make4, L_eq]
  rfl

/-- `L5`, `L` in five limbs, is `L`. -/
theorem L5_eq : scalar.L5 = ok (Array.make 5#usize [6346243789798364141#u64,
    1503914060200516822#u64, 0#u64, 1152921504606846976#u64, 0#u64]) := by
  unfold scalar.L5 scalar.L
  simp [Array.make, Array.index_usize]

@[step] theorem L5_spec : scalar.L5 ⦃ a => val a = Ecc.Spec.Ed25519.L ⦄ := by
  rw [L5_eq, spec_ok, val_make5, L_eq]
  rfl

/-- `C`, the low two limbs of `L`, is `L - 2^252`. -/
@[step] theorem C_spec : scalar.C ⦃ c => val c = Cnat ⦄ := by
  rw [C_eq, spec_ok, Cnat_lit]
  unfold val
  simp [limbSum_succ, limbSum_zero]

theorem val_five (a : Array Std.U64 5#usize) :
    val a = (a.val.getD 0 0#u64).val + 2^64 * (a.val.getD 1 0#u64).val
      + 2^128 * (a.val.getD 2 0#u64).val + 2^192 * (a.val.getD 3 0#u64).val
      + 2^256 * (a.val.getD 4 0#u64).val := by
  unfold val
  simp only [show (5#usize).val = 5 by rfl, limbSum_succ, limbSum_zero]
  ring

theorem choice_from_eq_spec (a b : Std.U64) :
    _root_.ct_choice.choice.Choice.from_eq a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ :=
  _root_.ecc_field.choice_from_eq_spec a b

theorem eq_one_iff (x : Std.U64) : x = 1#u64 ↔ x.val = 1 := by
  constructor
  · intro h; simp [h]
  · intro h; apply UScalar.eq_of_val_eq; simp [h]

/-- `reduce_259`'s selection: limb by limb, `shifted` when `keep` is set and `reduced` when not. -/
theorem reduce_259_loop_spec (shifted reduced : Array Std.U64 4#usize) (keep : Std.U64)
    (hk : IsMask keep) (out : Array Std.U64 4#usize) (i : Std.Usize) (hi : i.val ≤ 4)
    (hinv : limbSum out.val i.val =
      limbSum (if keep.val = 0 then reduced else shifted).val i.val) :
    scalar.reduce_259_loop shifted reduced keep out i ⦃ r =>
      val r = if keep.val = 0 then val reduced else val shifted ⦄ := by
  have hL : scalar.LIMBS = 4#usize := by unfold scalar.LIMBS; rfl
  unfold scalar.reduce_259_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ limbSum x.1.val x.2.val =
      limbSum (if keep.val = 0 then reduced else shifted).val x.2.val)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold scalar.reduce_259_loop.body
    rw [hL]
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hsel : i5.val =
          ((if keep.val = 0 then reduced else shifted).val.getD i.val 0#u64).val := by
        rw [i5_post, UScalar.val_xor, i4_post, UScalar.val_and, i3_post, ← UScalar.val_and,
          ← UScalar.val_xor, _root_.ecc_field.select_word _ _ _ hk, i1_post, i2_post,
          getElem_eq_getD, getElem_eq_getD]
        split <;> rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, i6_post, limbSum_set _ _ _ hlen, hinv, hsel, ← limbSum_succ]
    · have : i.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      show limbSum out.val 4 = _
      have e : limbSum out.val 4 = limbSum out.val i.val := by rw [this]
      rw [e, hinv, this]
      split <;> rfl
  · exact ⟨hi, hinv⟩

/-- `reduce_259`: `value mod L`, canonical, for `value` below `2^259`. -/
@[step] theorem reduce_259_spec (value : Array Std.U64 5#usize) (hv : val value < 2 ^ 259) :
    scalar.reduce_259 value ⦃ r => val r = val value % Ecc.Spec.Ed25519.L ⦄ := by
  unfold scalar.reduce_259
  have hT : scalar.TOP_SHIFT = 60#u32 := by unfold scalar.TOP_SHIFT; rfl
  have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
  have h5 := val_five value
  have hv3 := u64_lt (value.val.getD 3 0#u64)
  have hv4 : (value.val.getD 4 0#u64).val < 8 := by omega
  rw [hT, C_eq]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨h, hh⟩
  have hiv : i.val = (value.val.getD 3 0#u64).val := by rw [hi, getElem_eq_getD]
  have hi2v : i2.val = (value.val.getD 4 0#u64).val := by rw [hi2, getElem_eq_getD]
  have hi1v : i1.val = i.val / 2 ^ 60 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  have hi4v : i4.val = 2 ^ 4 * i2.val := by
    rw [hi4, hi3, hs, show 64 - 60 = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      mul_comm]
  have hlo : i1.val < 2 ^ 4 := by have := u64_lt i; omega
  have hhv : h.val = i.val / 2 ^ 60 + 2 ^ 4 * i2.val := by
    rw [hh, UScalar.val_or, hi4v, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlo, hi1v]; ring
  have hh32 : h.val < 2 ^ 32 := by omega
  step as ⟨i5, hi5⟩
  step as ⟨p0, carry, hp0⟩
  step as ⟨i6, hi6⟩
  step as ⟨p1, p2, hp1⟩
  have hi5v : i5.val = 6346243789798364141 := by rw [hi5]; rfl
  have hi6v : i6.val = 1503914060200516822 := by rw [hi6]; rfl
  rw [hi5v] at hp0
  rw [hi6v] at hp1
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  have hi12v : i12.val = i.val % 2 ^ 60 := by
    rw [hi12, UScalar.val_and, hi11, hi10, hs, Nat.shiftLeft_eq, one_mul,
      Nat.mod_eq_of_lt (by norm_num), Nat.and_two_pow_sub_one_eq_mod]
  have hlow : val (Array.make 4#usize [i7, i8, i9, i12] (by simp)) =
      (value.val.getD 0 0#u64).val + 2^64 * (value.val.getD 1 0#u64).val
        + 2^128 * (value.val.getD 2 0#u64).val + 2^192 * (i.val % 2 ^ 60) := by
    rw [_root_.ecc_field.val_make4, hi7, hi8, hi9, getElem_eq_getD, getElem_eq_getD,
      getElem_eq_getD, hi12v]
  have hlowb : val (Array.make 4#usize [i7, i8, i9, i12] (by simp)) < 2 ^ 252 := by
    rw [hlow]
    have := u64_lt (value.val.getD 0 0#u64); have := u64_lt (value.val.getD 1 0#u64)
    have := u64_lt (value.val.getD 2 0#u64)
    omega
  step with add_spec (Array.make 4#usize [i7, i8, i9, i12] (by simp)) scalar.L (by
    rw [val_L, L_eq]; simp only [show (4#usize : Std.Usize).val = 4 from rfl]; omega) as ⟨a1, ha1⟩
  rw [val_L, L_eq] at ha1
  step as ⟨shifted, br, hbr1, hsh1, hsh2⟩
  have hprod : val (Array.make 4#usize [p0, p1, p2, 0#u64] (by simp)) =
      h.val * 27742317777372353535851937790883648493 := by
    rw [_root_.ecc_field.val_make4]
    simp only [show (0#u64 : Std.U64).val = 0 from rfl]
    omega
  rw [hprod] at hsh1 hsh2
  have hbr0 : br.val = 0 := by
    have : ¬ (val a1 < h.val * 27742317777372353535851937790883648493) := by omega
    rw [← hsh2] at this; omega
  rw [hbr0] at hsh1
  step as ⟨reduced, borrow, hb1, hred1, hred2⟩
  rw [val_L, L_eq] at hred1 hred2
  step with _root_.ecc_field.choice_from_bit_spec borrow hb1 as ⟨c, hc, hceq⟩
  unfold _root_.ct_choice.choice.Choice.mask
  simp only [bind_ok]
  apply spec_mono (reduce_259_loop_spec shifted reduced c hc _ 0#usize (by simp)
    (by simp [limbSum_zero]))
  intro r hr
  rw [hr, L_eq]
  have hV : val value = val (Array.make 4#usize [i7, i8, i9, i12] (by simp)) + 2 ^ 252 * h.val := by
    rw [h5, hlow, hhv, hiv, hi2v]
    have := Nat.mod_add_div (value.val.getD 3 0#u64).val (2 ^ 60)
    linarith
  rw [zero_mul, add_zero, ha1] at hsh1
  -- `shifted + h L = value + L`, so `shifted ≡ value (mod L)`.
  have hcong : val shifted + 7237005577332262213973186563042994240857116359379907606001950938285454250989 * h.val =
      val value + 7237005577332262213973186563042994240857116359379907606001950938285454250989 := by
    linarith
  split
  · rename_i hc0
    have hb0 : borrow.val ≠ 1 := fun h1 => (hceq.mpr h1) hc0
    have hb : borrow.val = 0 := by omega
    rw [hb, zero_mul, add_zero] at hred1
    have hrl : val reduced < 7237005577332262213973186563042994240857116359379907606001950938285454250989 := by
      linarith
    have e : val value = val reduced +
        7237005577332262213973186563042994240857116359379907606001950938285454250989 * h.val := by
      linarith
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrl]
  · rename_i hc0
    have hlt' := hred2.mp (hceq.mp hc0)
    obtain ⟨h', hh'⟩ : ∃ h', h.val = h' + 1 := by
      rcases Nat.eq_zero_or_pos h.val with h0 | h0
      · rw [h0, mul_zero, add_zero] at hcong; linarith
      · exact ⟨h.val - 1, by omega⟩
    rw [hh'] at hcong
    have e : val value = val shifted +
        7237005577332262213973186563042994240857116359379907606001950938285454250989 * h' := by
      linarith
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']

/-- The arithmetic of `reduce_512`'s folds: with `X = A + 2^252 B` and `B C = P0 + 2^252 P1`,
`A + P1 C + L - P0` is below `2^259` and is `X` modulo `L`. -/
theorem reduce_512_arith (X B prod P1 A P0 sum : Nat) (hX : X < 2 ^ 512)
    (hB : B = X / 2 ^ 252 % 2 ^ 320) (hprod : prod = B * 27742317777372353535851937790883648493)
    (hP1 : P1 = prod / 2 ^ 252 % 2 ^ 192) (hA : A = X % 2 ^ 252) (hP0 : P0 = prod % 2 ^ 252)
    (hsum : sum + P0 = A + P1 * 27742317777372353535851937790883648493 +
      7237005577332262213973186563042994240857116359379907606001950938285454250989) :
    P1 < 2 ^ 192 ∧ P0 < 2 ^ 252 ∧ sum < 2 ^ 259 ∧
      sum % 7237005577332262213973186563042994240857116359379907606001950938285454250989 =
        X % 7237005577332262213973186563042994240857116359379907606001950938285454250989 := by
  have hB' : B = X / 2 ^ 252 := by omega
  have hBlt : B < 2 ^ 260 := by omega
  have hP1' : P1 = prod / 2 ^ 252 := by omega
  have hP1lt : P1 < 2 ^ 133 := by omega
  have hXs := Nat.mod_add_div X (2 ^ 252)
  have hps := Nat.mod_add_div prod (2 ^ 252)
  have hP0lt : P0 < 2 ^ 252 := by rw [hP0]; exact Nat.mod_lt _ (by norm_num)
  refine ⟨by omega, hP0lt, by omega, ?_⟩
  have e : sum + 7237005577332262213973186563042994240857116359379907606001950938285454250989 * B =
      X + 7237005577332262213973186563042994240857116359379907606001950938285454250989 * (P1 + 1) := by
    rw [← hB'] at hXs
    rw [← hP1', ← hP0, hprod] at hps
    rw [← hA] at hXs
    linarith
  have := congrArg (· % 7237005577332262213973186563042994240857116359379907606001950938285454250989) e
  simp only [Nat.add_mul_mod_self_left] at this
  exact this

theorem val_make8 (x0 x1 x2 x3 x4 x5 x6 x7 : Std.U64)
    (h : [x0, x1, x2, x3, x4, x5, x6, x7].length = (8#usize).val) :
    val (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h)
      = x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val +
        2^256 * (x4.val + 2^64 * x5.val + 2^128 * x6.val + 2^192 * x7.val) := by
  unfold val
  simp only [show (8#usize).val = 8 by rfl, limbSum_succ, limbSum_zero, Array.make]
  simp
  ring

/-- `reduce_512`: the 64 little-endian octets' value modulo `L`, canonical. -/
@[step] theorem reduce_512_spec (bytes : Array Std.U8 64#usize) :
    scalar.reduce_512 bytes ⦃ r => val r = Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L ⦄ := by
  unfold scalar.reduce_512
  have hX : Ecc25519.leNat bytes < 2 ^ 512 := by
    have := leNat_lt bytes; simpa using this
  step with le_limbs_spec 0#usize bytes (by simp) as ⟨low, hlow⟩
  step with le_limbs_spec 32#usize bytes (by simp) as ⟨high, hhigh⟩
  step as ⟨x0, hx0⟩
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨x5, hx5⟩
  step as ⟨x6, hx6⟩
  step as ⟨x7, hx7⟩
  have h8 : val (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] (by simp)) =
      Ecc25519.leNat bytes := by
    rw [val_make8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, getElem_eq_getD, getElem_eq_getD,
      getElem_eq_getD, getElem_eq_getD, getElem_eq_getD, getElem_eq_getD, getElem_eq_getD,
      getElem_eq_getD, ← _root_.ecc_field.val_four, ← _root_.ecc_field.val_four, hlow, hhigh]
    have := Nat.mod_add_div (Ecc25519.leNat bytes) (2 ^ 256)
    omega
  step with above_252_spec 5#usize (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] (by simp))
    (by simp) as ⟨a, ha⟩
  step with mul_c_spec 7#usize a (by simp) as ⟨product, hprod⟩
  step with above_252_spec 3#usize product (by simp) as ⟨a1, ha1⟩
  step with mul_c_spec 5#usize a1 (by simp) as ⟨folded, hfold⟩
  step with below_252_spec (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] (by simp))
    (by simp) as ⟨a2, ha2⟩
  rw [h8] at ha ha2
  rw [Cnat_lit] at hprod hfold
  have hP1 : val a1 < 2 ^ 192 := by rw [ha1]; exact Nat.mod_lt _ (by norm_num)
  have hA : val a2 < 2 ^ 252 := by rw [ha2]; exact Nat.mod_lt _ (by norm_num)
  have hF : val folded < 2 ^ 318 := by
    rw [hfold]
    calc val a1 * 27742317777372353535851937790883648493
        < 2 ^ 192 * 27742317777372353535851937790883648493 :=
          Nat.mul_lt_mul_of_pos_right hP1 (by norm_num)
      _ ≤ 2 ^ 318 := by norm_num
  step with add_spec a2 folded (by simp only [show (5#usize).val = 5 from rfl]; omega)
    as ⟨a3, ha3⟩
  step with L5_spec as ⟨l5, hl5⟩
  have hLv : Ecc.Spec.Ed25519.L < 2 ^ 253 := by rw [L_eq]; norm_num
  step with add_spec a3 l5 (by simp only [show (5#usize).val = 5 from rfl]; omega) as ⟨a5, ha5⟩
  step with below_252_spec product (by simp) as ⟨a6, ha6⟩
  step with sub_spec a5 a6 as ⟨sum, bw, hb1, hb2, hb3⟩
  have hP0 : val a6 < 2 ^ 252 := by rw [ha6]; exact Nat.mod_lt _ (by norm_num)
  have hL252 : 2 ^ 252 < Ecc.Spec.Ed25519.L := by rw [L_eq]; norm_num
  have hn : ¬ val a5 < val a6 := by omega
  have hbw : bw.val = 0 := by
    rcases (by omega : bw.val = 0 ∨ bw.val = 1) with h | h
    · exact h
    · first | exact absurd (hb2.mp h) hn | exact absurd (hb3.mp h) hn
  have heq : val sum + val a6 = val a5 := by
    first
      | (rw [hbw, zero_mul, add_zero] at hb3; exact hb3)
      | (rw [hbw, zero_mul, add_zero] at hb2; exact hb2)
  obtain ⟨-, -, hlt, hmod⟩ := reduce_512_arith (Ecc25519.leNat bytes) (val a) (val product)
    (val a1) (val a2) (val a6) (val sum) hX ha hprod ha1 ha2 ha6
    (by rw [heq, ha5, ha3, hl5, hfold, L_eq])
  step with reduce_259_spec sum hlt as ⟨r, hr⟩
  rw [hr, L_eq, hmod]

end scalar

end ecc_25519
