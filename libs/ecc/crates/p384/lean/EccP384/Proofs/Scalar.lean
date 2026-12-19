/-
The scalar field's operations against the specification's `Fp P384.n`, and `src/ecdsa.rs`'s
reduction of a 384-bit value and of a digest modulo `n`.
-/
import EccP384.Proofs.Sec1
import EccEcdsa.Proofs.Digest
import EccField.Proofs.Choice

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Curve

-- `2^384` is past the default threshold of 256.
set_option exponentiation.threshold 400

namespace ecc_p384

/-- An element of the scalar field in the extracted code. -/
abbrev FeS := _root_.ecc_field.element.Fe field.ScalarField 6#usize

/-! ## The scalar field's operations, with the modulus fixed -/

theorem addS (x y : FeS) (a b : P384.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.add field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x y
      ⦃ z => ReprS z (a + b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact add_q _ m hm hv hp x y a b hx hy

theorem mulS (x y : FeS) (a b : P384.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.mul field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x y
      ⦃ z => ReprS z (a * b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact mul_q _ m hm hv hp x y a b hx hy

theorem invertS (x : FeS) (a : P384.Fn) (hx : ReprS x a) :
    ecc_field.element.Fe.invert field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ z => ReprS z (Fp.inv a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact invert_q _ m hm hv hp EccP384.Primes.n_prime (by decide) x a hx

theorem is_zeroS (x : FeS) (a : P384.Fn) (hx : ReprS x a) :
    ecc_field.element.Fe.is_zero field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact is_zero_q _ m hm hv hp x a hx

theorem ct_eqS (x y : FeS) (a b : P384.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.ct_eq field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x y
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact ct_eq_q _ m hm hv hp x y a b hx hy

theorem selectS (x y : FeS) (a b : P384.Fn) (hx : ReprS x a) (hy : ReprS y b)
    (c : _root_.ct_choice.choice.Choice) (hc : _root_.ecc_field.IsMask c) :
    ecc_field.element.Fe.select field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x y c
      ⦃ z => ReprS z (if c.val = 0 then a else b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact select_q _ m hm hv hp x y a b hx hy c hc

theorem zeroS : ecc_field.element.Fe.ZERO field.ScalarField.Insts.Ecc_fieldElementFieldParams6
    ⦃ x => ReprS x 0 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact zero_q _ m hm hv hp

theorem write_be_bytesS (x : FeS) (a : P384.Fn) (hx : ReprS x a) (out : Slice Std.U8)
    (hlen : out.val.length = 48) :
    ecc_field.element.Fe.write_be_bytes field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 48 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact write_be_bytes_q _ m hm hv hp x a hx out hlen

/-- `from_canonical` on the scalar field: the mask says whether the value is below `n`. -/
theorem from_canonicalS (value : Array Std.U64 6#usize) :
    ecc_field.element.Fe.from_canonical field.ScalarField.Insts.Ecc_fieldElementFieldParams6 value
      ⦃ r => _root_.ecc_field.IsMask r.2 ∧ (r.2.val ≠ 0 ↔ _root_.ecc_field.val value < P384.n) ∧
        ReprS r.1 (if _root_.ecc_field.val value < P384.n
          then Fp.ofNat (_root_.ecc_field.val value) else 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact from_canonical_q _ m hm hv hp value

/-- `from_be_bytes` for a field of modulus `q`: the integer of 48 octets and whether it is below
`q`; at or above `q` the element is zero. -/
theorem from_be_bytes_z {F : Type} (inst : ecc_field.element.FieldParams F 6#usize)
    (m : _root_.ecc_field.modulus.Modulus 6#usize) (hm : inst.MODULUS = ok m)
    (hv : _root_.ecc_field.Valid m) {q : Nat} [NeZero q] (hq : _root_.ecc_field.val m.p = q)
    (bytes : Slice Std.U8) (hlen : bytes.val.length = 48) :
    ecc_field.element.Fe.from_be_bytes inst bytes ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ octetsToInteger (_root_.ecc_field.toBytes bytes) < q) ∧
      ReprQ q r.1 (if octetsToInteger (_root_.ecc_field.toBytes bytes) < q
        then Fp.ofNat (octetsToInteger (_root_.ecc_field.toBytes bytes)) else 0) ⦄ := by
  have := neZero_of_valid m hv
  unfold ecc_field.element.Fe.from_be_bytes
  apply spec_mono (_root_.ecc_field.fe_from_be_bytes_spec inst.toEccField m hm hv bytes hlen)
  rintro r ⟨hc, hiff, hr⟩
  rw [hq] at hiff
  refine ⟨hc, hiff, ?_⟩
  unfold ReprQ
  unfold _root_.ecc_field.Repr at hr
  rw [hr]
  have hval : ∀ (a : Fp (_root_.ecc_field.val m.p)) (b : Fp q), a.val = b.val →
      a.val * _root_.ecc_field.R 6#usize % _root_.ecc_field.val m.p =
        b.val * _root_.ecc_field.R 6#usize % q := by
    intro a b h; rw [h, hq]
  apply hval
  by_cases hk : octetsToInteger (_root_.ecc_field.toBytes bytes) < q
  · have hk' : octetsToInteger (_root_.ecc_field.toBytes bytes) < _root_.ecc_field.val m.p := by
      rw [hq]; exact hk
    simp only [hk, hk', ite_true, Fp.ofNat]
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk']
  · have hk' : ¬ octetsToInteger (_root_.ecc_field.toBytes bytes) < _root_.ecc_field.val m.p := by
      rw [hq]; exact hk
    simp only [hk, hk', ite_false]
    show 0 % _ = 0 % _
    simp

theorem from_be_bytesS (bytes : Slice Std.U8) (hlen : bytes.val.length = 48) :
    ecc_field.element.Fe.from_be_bytes field.ScalarField.Insts.Ecc_fieldElementFieldParams6 bytes
      ⦃ r => _root_.ecc_field.IsMask r.2 ∧
        (r.2.val ≠ 0 ↔ octetsToInteger (_root_.ecc_field.toBytes bytes) < P384.n) ∧
        ReprS r.1 (if octetsToInteger (_root_.ecc_field.toBytes bytes) < P384.n
          then Fp.ofNat (octetsToInteger (_root_.ecc_field.toBytes bytes)) else 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact from_be_bytes_z _ m hm hv hp bytes hlen

theorem to_canonicalB (x : FeB) (a : P384.Fp) (hx : ReprB x a) :
    ecc_field.element.Fe.to_canonical field.BaseField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact to_canonical_q _ m hm hv hp x a hx

/-! ## Octets and limbs -/

/-- An octet array as the specification's octet string. -/
def octs {N : Std.Usize} (a : Array Std.U8 N) : Bytes := a.val.map fun b => UInt8.ofNat b.val

theorem toBytes_to_slice {N : Std.Usize} (a : Array Std.U8 N) :
    _root_.ecc_field.toBytes (Array.to_slice a) = octs a := by
  simp [_root_.ecc_field.toBytes, octs, Array.to_slice]

theorem limbs_eq : field.LIMBS = 6#usize := by unfold field.LIMBS; rfl

theorem field_bytes_eq : field.FIELD_BYTES = 48#usize := by unfold field.FIELD_BYTES; rfl

/-- `minus_order`'s loop: the difference over six limbs and the borrow out. -/
theorem minus_loop_spec (a b : Array Std.U64 6#usize) :
    ecdsa.minus_order_loop a b (Array.repeat 6#usize 0#u64) 0#u64 0#usize ⦃ r => r.2.val ≤ 1 ∧ _root_.ecc_field.val r.1 + _root_.ecc_field.val b =
      _root_.ecc_field.val a + r.2.val * 2^384 ⦄ := by
  unfold ecdsa.minus_order_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 6#usize × Std.U64 × Std.Usize) => 6 - x.2.2.val)
    (fun x => x.2.2.val ≤ 6 ∧ x.2.1.val ≤ 1 ∧
      _root_.ecc_field.limbSum x.1.val x.2.2.val + _root_.ecc_field.limbSum b.val x.2.2.val
        = _root_.ecc_field.limbSum a.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val))
  · rintro ⟨out, borrow, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold ecdsa.minus_order_loop.body
    rw [limbs_eq]
    split
    · have hlt : i.val < 6 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨d, b1, hb1⟩
      step as ⟨d1, b2, hb2⟩
      step as ⟨out', hout⟩
      step as ⟨bo, hbo⟩
      step as ⟨i', hi'⟩
      have hw : d1.val + y.val + borrow.val = x.val + 2^64 * bo.val ∧ bo.val ≤ 1 := by
        rw [hbo]
        have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
        have hyb : y.val < 2^64 := by scalar_tac
        rw [hs] at hb1 hb2
        split_ifs at hb1 hb2 <;> obtain ⟨h1, rfl⟩ := hb1 <;> obtain ⟨h2, rfl⟩ := hb2 <;>
          norm_num <;> omega
      have hlen : i.val < out.val.length := by simp; omega
      refine ⟨by omega, hw.2, ?_, by omega⟩
      subst hout hx hy
      simp only [Array.set_val_eq, hi', _root_.ecc_field.limbSum_set _ _ _ hlen,
        _root_.ecc_field.limbSum_succ]
      have h2 := congrArg (· * 2^(64*i.val)) hw.1
      rw [_root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD] at h2
      simp only [add_mul] at h2
      rw [_root_.ecc_field.pow_succ_limb]
      linarith
    · have : i.val = 6 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact ⟨hc, hinv⟩
  · exact ⟨by simp, by simp, by simp [_root_.ecc_field.limbSum_zero]⟩

/-- `minus_order` subtracts `n` from a value at or above it. -/
theorem minus_order_spec (value : Array Std.U64 6#usize)
    (h : P384.n ≤ _root_.ecc_field.val value) :
    ecdsa.minus_order value ⦃ r => _root_.ecc_field.val r =
      _root_.ecc_field.val value - P384.n ⦄ := by
  unfold ecdsa.minus_order field.order
  simp only [bind_ok]
  step with minus_loop_spec value field.N as ⟨out, borrow, hb1, hb⟩
  rw [val_N] at hb
  have hlt := _root_.ecc_field.val_lt out
  rw [show (2 : Nat)^(64 * (6#usize : Std.Usize).val) = 2^384 by norm_num] at hlt
  have h0 : borrow.val = 0 := by
    rcases (by omega : borrow.val = 0 ∨ borrow.val = 1) with h0 | h1
    · exact h0
    · rw [h1] at hb; omega
  have hb0 : borrow = 0#u64 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
  rw [h0] at hb
  simp only [hb0, massert, ↓reduceIte, bind_ok, WP.spec_ok]
  omega

theorem two_n : 2^384 < 2 * P384.n := by decide +kernel

/-- **`reduced` is a 384-bit value modulo `n`.** -/
theorem reduced_spec (value : Array Std.U64 6#usize) :
    ecdsa.reduced value ⦃ r => ReprS r (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  unfold ecdsa.reduced
  step with from_canonicalS value as ⟨x, below, hm, hb, hx⟩
  step with to_bool_spec' below as ⟨b, hbv⟩
  by_cases h : _root_.ecc_field.val value < P384.n
  · rw [ite_eq_left (by rw [hbv]; simpa using hb.mpr h), WP.spec_ok]
    rwa [ite_eq_left h] at hx
  · rw [ite_eq_right (by rw [hbv]; simpa using fun hc => h (hb.mp hc))]
    step with minus_order_spec value (by omega) as ⟨a, ha⟩
    have hlt := _root_.ecc_field.val_lt value
    rw [show (2 : Nat)^(64 * (6#usize : Std.Usize).val) = 2^384 by norm_num] at hlt
    have hn := two_n
    have hlt' : _root_.ecc_field.val a < P384.n := by omega
    step with from_canonicalS a as ⟨x1, below1, hm1, hb1, hx1⟩
    rw [_root_.ecc_field.choice_to_bool_eq, bind_ok]
    have hb' : below1.val ≠ 0 := hb1.mpr hlt'
    simp only [hb', ne_eq, not_false_eq_true, decide_true, massert, ↓reduceIte, bind_ok,
      WP.spec_ok]
    rw [ite_eq_left hlt', ha] at hx1
    have : (Fp.ofNat (_root_.ecc_field.val value - P384.n) : P384.Fn) =
        Fp.ofNat (_root_.ecc_field.val value) := by
      apply _root_.ecc_field.fp_ext
      exact (Nat.mod_eq_sub_mod (by omega)).symm
    rwa [this] at hx1

/-- The `digest_scalar` loop: after `i` octets, the limbs hold their integer at its place above the
octets still to come. -/
theorem digest_scalar_loop_spec (digest : Slice Std.U8) (used : Std.Usize)
    (hu : used.val ≤ digest.val.length) (hu48 : used.val ≤ 48) :
    ecdsa.digest_scalar_loop digest used (Array.repeat 6#usize 0#u64) 0#usize ⦃ e =>
      _root_.ecc_field.val e =
        octetsToInteger ((_root_.ecc_field.toBytes digest).take used.val) ⦄ := by
  unfold ecdsa.digest_scalar_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 6#usize × Std.Usize) => used.val - x.2.val)
    (fun x => x.2.val ≤ used.val ∧ _root_.ecc_field.val x.1 =
      octetsToInteger ((_root_.ecc_field.toBytes digest).take x.2.val) *
        256 ^ (used.val - x.2.val))
  · rintro ⟨e, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold ecdsa.digest_scalar_loop.body
    split
    · have hlt : i.val < used.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨position, hposition⟩
      step as ⟨i2, hi2⟩
      step with _root_.ecc_field.from_u8_spec i2 as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨a, ha⟩
      step as ⟨i10, hi10⟩
      refine ⟨by omega, ?_, by omega⟩
      set O := octetsToInteger ((_root_.ecc_field.toBytes digest).take i.val) with hO
      have hp : position.val = used.val - 1 - i.val := by rw [hposition, hi1]
      have hk : position.val / 8 < (6#usize : Std.Usize).val := by
        rw [show (6#usize : Std.Usize).val = 6 from rfl]; omega
      have hj : position.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have hb : i3.val < 2 ^ 8 := by rw [hi3]; scalar_tac
      have hstep : octetsToInteger ((_root_.ecc_field.toBytes digest).take (i.val + 1)) =
          256 * O + i3.val := by
        rw [_root_.ecc_field.octets_take_succ _ _ (by simp [_root_.ecc_field.toBytes]; omega),
          hi3, hi2]
        simp only [_root_.ecc_field.toBytes, List.getElem_map]
        congr 1
        exact Nat.mod_eq_of_lt (by scalar_tac)
      -- the octet shifted to its place in the limb
      have h6 : i6.val = i3.val * 2 ^ (8 * (position.val % 8)) := by
        rw [hi6, Nat.shiftLeft_eq, hi5, hi4]
        apply Nat.mod_eq_of_lt
        calc i3.val * 2 ^ (8 * (position.val % 8))
            < 2 ^ 8 * 2 ^ (8 * (position.val % 8)) :=
              Nat.mul_lt_mul_of_pos_right hb (by positivity)
          _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = _ := by simp [U64.size, U64.numBits]
      -- the limb holds only octets above it
      have hval : _root_.ecc_field.val e =
          2 ^ (64 * (position.val / 8)) * (2 ^ (8 * (position.val % 8 + 1)) * O) := by
        rw [hinv, show used.val - i.val = position.val + 1 by omega,
          show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul,
          show 8 * (position.val + 1) =
            64 * (position.val / 8) + 8 * (position.val % 8 + 1) by omega, pow_add]
        ring
      have h8 : i8.val = 2 ^ (8 * (position.val % 8 + 1)) *
          (O % 2 ^ (64 - 8 * (position.val % 8 + 1))) := by
        have hl := _root_.ecc_field.limbSum_limb e.val (position.val / 8) (6#usize : Std.Usize).val hk
        rw [_root_.ecc_field.limbSum_eq_val, hval,
          Nat.mul_div_cancel_left _ (by positivity)] at hl
        rw [hi8, _root_.ecc_field.getElem_eq_getD, hi7, ← hl, ← Nat.mul_mod_mul_left, ← pow_add]
        congr 2
        omega
      have h9 : i9.val = i8.val + i6.val := by
        rw [hi9, UScalar.val_or, h8]
        refine (Nat.two_pow_add_eq_or_of_lt ?_ _).symm
        rw [h6, show 8 * (position.val % 8 + 1) = 8 + 8 * (position.val % 8) by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
      have hset := _root_.ecc_field.val_set e (position.val / 8) i9 hk
      have hget : (e.val.getD (position.val / 8) 0#u64).val = i8.val := by
        rw [hi8, _root_.ecc_field.getElem_eq_getD, hi7]
      have hnew : _root_.ecc_field.val a =
          _root_.ecc_field.val e + i6.val * 2 ^ (64 * (position.val / 8)) := by
        rw [hget, h9, add_mul] at hset
        have hsame : _root_.ecc_field.val a =
            _root_.ecc_field.limbSum (e.val.set (position.val / 8) i9)
              (6#usize : Std.Usize).val := by
          rw [ha]
          unfold _root_.ecc_field.val
          rw [Array.set_val_eq, hi7]
        rw [hsame]
        omega
      rw [hnew, hi10, hstep, h6, hinv, show used.val - i.val = position.val + 1 by omega,
        show used.val - (i.val + 1) = position.val by omega]
      have hpow : (256 : Nat) ^ position.val =
          2 ^ (8 * (position.val % 8)) * 2 ^ (64 * (position.val / 8)) := by
        rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        omega
      rw [pow_succ, hpow]
      ring
    · have hiu : i.val = used.val := by scalar_tac
      rw [WP.spec_ok]
      show _root_.ecc_field.val e = _
      rw [hinv, hiu, Nat.sub_self, pow_zero, mul_one]
  · refine ⟨by simp, ?_⟩
    simp [octetsToInteger, _root_.ecc_field.val_repeat_zero]

theorem bitLen_n : Ecdsa.bitLen P384.curve.n = 8 * 48 := by decide +kernel

/-- **`digest_scalar` is FIPS 186-5 §6.4.2 step 3's `e` modulo `n`**, for a digest of any
length. -/
theorem digest_scalar_spec (digest : Slice Std.U8) :
    ecdsa.digest_scalar digest ⦃ e => ReprS e
      (Fp.ofNat (Ecdsa.bitsToInt P384.curve.n (_root_.ecc_field.toBytes digest))) ⦄ := by
  unfold ecdsa.digest_scalar
  rw [ecc_ecdsa.Digest.bitsToInt_eq _ 48 bitLen_n, field_bytes_eq]
  step with (show (if Slice.len digest < 48#usize then ok (Slice.len digest) else ok 48#usize)
      ⦃ used => used.val = min digest.val.length 48 ⦄ by
    split
    · rename_i h; rw [WP.spec_ok]; have := Slice.len_val digest; scalar_tac
    · rename_i h; rw [WP.spec_ok]; have := Slice.len_val digest; scalar_tac) as ⟨used, hu⟩
  step with digest_scalar_loop_spec digest used (by omega) (by omega) as ⟨e, he⟩
  have h := reduced_spec e
  have htake : (_root_.ecc_field.toBytes digest).take used.val =
      (_root_.ecc_field.toBytes digest).take 48 := by
    rw [hu]
    rcases Nat.le_total digest.val.length 48 with h' | h'
    · rw [Nat.min_eq_left h', List.take_of_length_le (by simp [_root_.ecc_field.toBytes]),
        List.take_of_length_le (by simpa [_root_.ecc_field.toBytes] using h')]
    · rw [Nat.min_eq_right h']
  rwa [he, htake] at h

end ecc_p384
